import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2644774 : Store4 := (node (node (node (node (node (lf 286725) (lf 12953460911) (lf 140202699579599) (lf 15033172035)) (node (lf 7674638256168252833928) (lf 139101174472891) (lf 17114718415) (lf 7674638256168252833928)) (node (lf 12684845197) (lf 14430101703) (lf 141304224555201) (lf 12684845197)) (node (lf 8412526040113556504708) (lf 121510330785941) (lf 1597603) (lf 8412526040113556504708))) (node (node (lf 13221601413) (lf 12282388627) (lf 8634112179769926238370) (lf 1925332)) (node (lf 12147957909) (lf 69823350956091) (lf 2056439) (lf 12147957909)) (node (lf 14966546583) (lf 1044953874094915720) (lf 3318163) (lf 14966546583)) (node (lf 26940786663433) (lf 9076798002144061472918) (lf 17046986878) (lf 26940786663433))) (node (node (lf 1122313) (lf 135802102669463) (lf 9076843046387410583718) (lf 2064612)) (node (lf 100615582834835) (lf 140200551833775) (lf 16577650871) (lf 100615582834835)) (node (lf 1319057) (lf 14027448519) (lf 117657408552976) (lf 1319057)) (node (lf 1532067) (lf 191321265094732) (lf 14362771542) (lf 1532067))) (node (node (lf 9731940485) (lf 101716973658265) (lf 1958123) (lf 9731940485)) (node (lf 17593863946260) (lf 1614019) (lf 8523726910) (lf 17593863946260)) (node (lf 303139) (lf 14027432081) (lf 123155503644696) (lf 303139)) (node (lf 12819226791) (lf 16980353229) (lf 12214689846) (lf 12819226791)))) (node (node (node (lf 1335429) (lf 11879686313) (lf 1843297) (lf 15435874371)) (node (lf 10403111059) (lf 106115557138605) (lf 140203773255855) (lf 10403111059)) (node (lf 12684796045) (lf 14430036103) (lf 3293443) (lf 12684796045)) (node (lf 88859811084653856798556166) (lf 972894631594852500) (lf 14362632278) (lf 88859811084653856798556166))) (node (node (lf 7231862348606289805445) (lf 846777897163571364) (lf 1062977070778040484) (lf 15302574166)) (node (lf 117110136316053) (lf 12953575611) (lf 2056419) (lf 117110136316053)) (node (lf 14966841487) (lf 1695939) (lf 3252619) (lf 14966841487)) (node (lf 101716705222821) (lf 15101272279) (lf 13087604776) (lf 101716705222821))) (node (node (lf 9739988966106397196292) (lf 7010591510958326464662) (lf 7047274537) (lf 2064619)) (node (lf 14429659287) (lf 35738289143840) (lf 17114816731) (lf 14429659287)) (node (lf 15100813465) (lf 14966972559) (lf 16912613392) (lf 15100813465)) (node (lf 12685025453) (lf 139103053766869) (lf 1474667) (lf 12685025453))) (node (node (lf 918828891648401540) (lf 4228358203) (lf 15906676941) (lf 918828891648401540)) (node (lf 101715094462601) (lf 14295867589) (lf 9445881521099734106302) (lf 101715094462601)) (node (lf 1466531) (lf 1843409) (lf 16912678936) (lf 1466531)) (node (lf 16040583343) (lf 69825498701903) (lf 13087801408) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 106114751733905) (lf 53332488618016) (lf 2064579)) (node (lf 1220629) (lf 139101174472877) (lf 17248919729) (lf 1220629)) (node (lf 990895282853200012) (lf 14564253893) (lf 3162411) (lf 990895282853200012)) (node (lf 100616656707719) (lf 52232641372183) (lf 1867939) (lf 100616656707719))) (node (node (lf 10134560903) (lf 846777897163456660) (lf 61029808136231) (lf 16913186902)) (node (lf 117110136283269) (lf 140200686117047) (lf 1859763) (lf 117110136283269)) (node (lf 999903581619568782) (lf 14832738501) (lf 10939924496) (lf 999903581619568782)) (node (lf 8560118005452542083208) (lf 14564368537) (lf 15302197288) (lf 8560118005452542083208))) (node (node (lf 10268778631) (lf 9076653869361651826838) (lf 15638257833) (lf 10268778631)) (node (lf 12282159251) (lf 7121298999747529801888) (lf 141304224768189) (lf 12282159251)) (node (lf 15100813465) (lf 15101206735) (lf 92369177608216) (lf 15100813465)) (node (lf 15906218149) (lf 139103322218709) (lf 105565330604086) (lf 15906218149))) (node (node (lf 11745222791) (lf 16845889723) (lf 139104127590573) (lf 11745222791)) (node (lf 7969822190145161576584) (lf 15369543813) (lf 9408965512754617893054) (lf 7969822190145161576584)) (node (lf 125905692598437) (lf 14430150867) (lf 1474595) (lf 125905692598437)) (node (lf 35737416622121) (lf 140202833862871) (lf 12885778496) (lf 35737416622121)))) (node (node (node (lf 10000343173) (lf 12282405043) (lf 9445746397716005126304) (lf 15034122336)) (node (lf 12147925139) (lf 16980091061) (lf 1071986469257216176) (lf 12147925139)) (node (lf 12819112091) (lf 14564335753) (lf 3350935) (lf 12819112091)) (node (lf 127005875298439) (lf 51682885550102) (lf 1925283) (lf 127005875298439))) (node (node (lf 11208417415) (lf 3691298838) (lf 131407277777063) (lf 16913268832)) (node (lf 47832447000599) (lf 12819325111) (lf 17114783959) (lf 47832447000599)) (node (lf 53328528744465) (lf 14832738445) (lf 105562780467216) (lf 53328528744465)) (node (lf 10994736881380318609442) (lf 14832853147) (lf 12886376512) (lf 10994736881380318609442))) (node (node (lf 10268778629) (lf 101717107974297) (lf 15638241449) (lf 10268778629)) (node (lf 14429642887) (lf 9445602264933327044768) (lf 1139548160517701820) (lf 14429642887)) (node (lf 123705863905425) (lf 123709085573265) (lf 10201096216) (lf 123705863905425)) (node (lf 7449468967) (lf 16980386013) (lf 117659958689846) (lf 7449468967))) (node (node (lf 7674566190327676371080) (lf 1548349) (lf 13503584176538449985582) (lf 7674566190327676371080)) (node (lf 1794203) (lf 1630279) (lf 17249067233) (lf 1794203)) (node (lf 125906229502117) (lf 14430134419) (lf 12885426211) (lf 125906229502117)) (node (lf 106114751783081) (lf 17114603743) (lf 1736771) (lf 106114751783081))))) (node (node (node (node (lf 286727) (lf 11879702673) (lf 14967038159) (lf 15033983072)) (node (lf 10134659219) (lf 12685107381) (lf 17114718383) (lf 10134659219)) (node (lf 14832607387) (lf 15503843527) (lf 1157564759124213952) (lf 14832607387)) (node (lf 1368103) (lf 121510599237781) (lf 1736739) (lf 1368103))) (node (node (lf 11074183301) (lf 103916265447589) (lf 130307497681061) (lf 2064596)) (node (lf 14295441557) (lf 35738356211759) (lf 2023651) (lf 14295441557)) (node (lf 12819062927) (lf 1044953874766020744) (lf 3285391) (lf 12819062927)) (node (lf 468400752277372964) (lf 9076798001593970114710) (lf 12080971816) (lf 468400752277372964))) (node (node (lf 22541666164743) (lf 105015642742935) (lf 9076870068535266164902) (lf 17047519358)) (node (lf 118207768879251) (lf 17114325175) (lf 17114833147) (lf 118207768879251)) (node (lf 1581217) (lf 16040730831) (lf 123154966773776) (lf 1581217)) (node (lf 1053944579064430754) (lf 123709890978005) (lf 15033860192) (lf 1053944579064430754))) (node (node (lf 11611021453) (lf 833265998702641304) (lf 1925347) (lf 11611021453)) (node (lf 13745371906056) (lf 1630403) (lf 8523595838) (lf 13745371906056)) (node (lf 319523) (lf 15101206733) (lf 15302066200) (lf 319523)) (node (lf 11745419407) (lf 1826911) (lf 16912924726) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 106114751766673) (lf 53332622934096) (lf 1925187)) (node (lf 14161207443) (lf 12953559221) (lf 17248936173) (lf 14161207443)) (node (lf 846764701211852940) (lf 15503777927) (lf 3326217) (lf 846764701211852940)) (node (lf 100617059377319) (lf 990909030104334484) (lf 15033172003) (lf 100617059377319))) (node (node (lf 2617319431) (lf 846777897163571348) (lf 1044961022799544484) (lf 126458199326806)) (node (lf 12147925125) (lf 140200686117051) (lf 2056403) (lf 12147925125)) (node (lf 855771900466610318) (lf 1053962173398220994) (lf 3187075) (lf 855771900466610318)) (node (lf 128105521160357) (lf 123709622509721) (lf 14228455464) (lf 128105521160357))) (node (node (lf 92918464454791) (lf 9076653869361651925158) (lf 15638257893) (lf 17046683755)) (node (lf 100615582834823) (lf 35738289045536) (lf 17114816699) (lf 100615582834823)) (node (lf 12953329809) (lf 16040714383) (lf 139647641436176) (lf 12953329809)) (node (lf 15906250925) (lf 14832853205) (lf 1925300) (lf 15906250925))) (node (node (lf 9731956871) (lf 12819341499) (lf 15906676909) (lf 9731956871)) (node (lf 6789122479188201341064) (lf 15369609413) (lf 9445881521099733975230) (lf 6789122479188201341064)) (node (lf 1859747) (lf 15101206673) (lf 139648178307096) (lf 1859747)) (node (lf 16040452239) (lf 69825364451415) (lf 14228652096) (lf 16040452239)))) (node (node (node (lf 1597587) (lf 12953460905) (lf 9445746397716005191888) (lf 17046683715)) (node (lf 151734014066692) (lf 16980123837) (lf 17248886961) (lf 151734014066692)) (node (lf 990895282450497676) (lf 14564335813) (lf 3244331) (lf 990895282450497676)) (node (lf 127005875314855) (lf 6308945990) (lf 15435874339) (lf 127005875314855))) (node (node (lf 11208302727) (lf 1499191) (lf 60480119693350) (lf 139652339056726)) (node (lf 1237015) (lf 12953575599) (lf 1728691) (lf 1237015)) (node (lf 999903581619536014) (lf 15906480325) (lf 92368640737296) (lf 999903581619536014)) (node (lf 8560118009301034123400) (lf 15101272217) (lf 16912810024) (lf 8560118009301034123400))) (node (node (lf 92918464454789) (lf 9076653868811560468630) (lf 15638257833) (lf 92918464454789)) (node (lf 14429642899) (lf 9445602264933595545776) (lf 1153060609606910172) (lf 14429642899)) (node (lf 12953329809) (lf 1712335) (lf 12080840728) (lf 12953329809)) (node (lf 15906349229) (lf 15101305045) (lf 12214362166) (lf 15906349229))) (node (node (lf 13892968591) (lf 12550824091) (lf 1957999) (lf 13892968591)) (node (lf 7969822190145161560200) (lf 125908377247941) (lf 17249067261) (lf 7969822190145161560200)) (node (lf 99517145063557) (lf 14698586323) (lf 1474723) (lf 99517145063557)) (node (lf 35737416605737) (lf 15101321431) (lf 15772155968) (lf 35737416605737)))) (node (node (node (lf 11074084997) (lf 12550840499) (lf 9445746397715736690848) (lf 1867988)) (node (lf 14295408787) (lf 16980091053) (lf 1153052362329948336) (lf 14295408787)) (node (lf 14966595735) (lf 1044953874766020804) (lf 3293511) (lf 14966595735)) (node (lf 6715398561535624495238) (lf 8191327264458147414166) (lf 2064419) (lf 6715398561535624495238))) (node (node (lf 13355901063) (lf 34088551759894) (lf 9076870068535266394310) (lf 15436906598)) (node (lf 47832446984211) (lf 140200551866551) (lf 17114783927) (lf 47832446984211)) (node (lf 53330676293657) (lf 5436465223) (lf 9664225296) (lf 53330676293657)) (node (lf 1433773) (lf 14698569883) (lf 1474627) (lf 1433773))) (node (node (lf 10268844169) (lf 106115288719529) (lf 1908905) (lf 10268844169)) (node (lf 14429905047) (lf 9445602263833815416992) (lf 1153060608667254972) (lf 14429905047)) (node (lf 123708011454617) (lf 14027448465) (lf 13087473688) (lf 123708011454617)) (node (lf 7449600047) (lf 139103053717709) (lf 123157516910646) (lf 7449600047))) (node (node (lf 7674638247921714299016) (lf 173726931304492) (lf 17114718439) (lf 7674638247921714299016)) (node (lf 14698373275) (lf 56630687948871) (lf 17249067201) (lf 14698373275)) (node (lf 125906229436549) (lf 14698569875) (lf 12886237248) (lf 125906229436549)) (node (lf 97318524493969) (lf 140202699612375) (lf 1736899) (lf 97318524493969))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751766697) (lf 17114587351) (lf 1867843)) (node (lf 10403094675) (lf 139100906021045) (lf 16040714415) (lf 10403094675)) (node (lf 10805747853) (lf 13893165191) (lf 3162371) (lf 10805747853)) (node (lf 56628540153895) (lf 990910679573217476) (lf 1736867) (lf 56628540153895))) (node (node (lf 13221666949) (lf 101716973625493) (lf 130307497435301) (lf 17047388286)) (node (lf 99516071190661) (lf 69823350956087) (lf 2023635) (lf 99516071190661)) (node (lf 14966546575) (lf 1044953874766004360) (lf 3309935) (lf 14966546575)) (node (lf 468396903785332744) (lf 14564384981) (lf 100066832859176) (lf 468396903785332744))) (node (node (lf 22541666164741) (lf 135802505322663) (lf 9076870067985174806694) (lf 16913317990)) (node (lf 10268893319) (lf 17114325167) (lf 16980599003) (lf 10268893319)) (node (lf 1843361) (lf 16040714439) (lf 15302000656) (lf 1843361)) (node (lf 1417261) (lf 139103322218715) (lf 1867956) (lf 1417261))) (node (node (lf 13758505101) (lf 864792845495894168) (lf 2056427) (lf 13758505101)) (node (lf 17593863946248) (lf 1728707) (lf 69826371108926) (lf 17593863946248)) (node (lf 1351843) (lf 123709085556881) (lf 126454038577176) (lf 1351843)) (node (lf 16040452263) (lf 69825498701915) (lf 139650191573046) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 12953460909) (lf 53332622934048) (lf 1597547)) (node (lf 14161240211) (lf 139101174472885) (lf 17248919785) (lf 14161240211)) (node (lf 990879889287708812) (lf 118211393151111) (lf 3178773) (lf 990879889287708812)) (node (lf 96218610196615) (lf 990910679573102740) (lf 15033720928) (lf 96218610196615))) (node (node (lf 4765048839) (lf 828761849185206420) (lf 1062977070777794724) (lf 14362173526)) (node (lf 14295408773) (lf 106115691372719) (lf 2056371) (lf 14295408773)) (node (lf 999887088542466190) (lf 6241787981) (lf 83572547584016) (lf 999887088542466190)) (node (lf 8560118009301034123428) (lf 14564384921) (lf 117659019165736) (lf 8560118009301034123428))) (node (node (lf 9731907719) (lf 9076653869361651925142) (lf 15638257893) (lf 17047576702)) (node (lf 118207768879239) (lf 35738154827808) (lf 16846119099) (lf 118207768879239)) (node (lf 15100813457) (lf 8781650092566125265038) (lf 10200834072) (lf 15100813457)) (node (lf 12684992677) (lf 16980353243) (lf 2064564) (lf 12684992677))) (node (node (lf 11745239183) (lf 12685107379) (lf 16980484301) (lf 11745239183)) (node (lf 7969714099905612644488) (lf 15369674949) (lf 9445881521099197104318) (lf 7969714099905612644488)) (node (lf 1351717) (lf 1712273) (lf 11274616867) (lf 1351717)) (node (lf 8781505959783715618958) (lf 15101321435) (lf 15302393920) (lf 8781505959783715618958)))) (node (node (node (lf 873787397950718084) (lf 11879653521) (lf 8302034753247350751392) (lf 17047249022)) (node (lf 99516071190675) (lf 12685058221) (lf 1153052362330144976) (lf 99516071190675)) (node (lf 990895282853150860) (lf 15638143173) (lf 3309867) (lf 990895282853150860)) (node (lf 100617059360903) (lf 6308945942) (lf 1925155) (lf 100617059360903))) (node (node (lf 13355786375) (lf 4161200166) (lf 57181517430822) (lf 15302656096)) (node (lf 30238247673863) (lf 140200686117039) (lf 1126035161941164210) (lf 30238247673863)) (node (lf 1318945) (lf 13758931085) (lf 12080775184) (lf 1318945)) (node (lf 8560118009301034107016) (lf 14967087323) (lf 139649252048936) (lf 8560118009301034107016))) (node (node (lf 9731907717) (lf 106115288719541) (lf 1908965) (lf 9731907717)) (node (lf 118209782145171) (lf 9445602264933595545760) (lf 1153060609606910140) (lf 118209782145171)) (node (lf 15100813457) (lf 14027448465) (lf 100065759117336) (lf 15100813457)) (node (lf 15906218125) (lf 139103322218701) (lf 13087719478) (lf 15906218125))) (node (node (lf 927837190414786694) (lf 16845856923) (lf 69826438291535) (lf 927837190414786694)) (node (lf 1269907) (lf 117111747289221) (lf 141304359002337) (lf 1269907)) (node (lf 125906229469349) (lf 14295916691) (lf 12214255651) (lf 125906229469349)) (node (lf 35737416605713) (lf 140202833862863) (lf 16913006656) (lf 35737416605713)))) (node (node (node (lf 13221568645) (lf 12148170899) (lf 9445746396616225063072) (lf 15436775526)) (node (lf 117110136283283) (lf 1564735) (lf 1153052362061512880) (lf 117110136283283)) (node (lf 10403111055) (lf 972891882010476680) (lf 3260747) (lf 10403111055)) (node (lf 8486285992611741450374) (lf 9076798002144061571222) (lf 2064547) (lf 8486285992611741450374))) (node (node (lf 13356032135) (lf 105015777091751) (lf 9076870068535266394278) (lf 1867883)) (node (lf 47832446984199) (lf 17114325179) (lf 16577781975) (lf 47832446984199)) (node (lf 53330676293649) (lf 7449747535) (lf 13087408144) (lf 53330676293649)) (node (lf 1532077) (lf 9224371956933029675162) (lf 1597620) (lf 1532077))) (node (node (lf 11342585993) (lf 106115288703145) (lf 909419) (lf 11342585993)) (node (lf 118209782145159) (lf 1597507) (lf 2089087) (lf 118209782145159)) (node (lf 123708011454609) (lf 15101206733) (lf 14228324376) (lf 123708011454609)) (node (lf 11879702695) (lf 14832804045) (lf 15302311990) (lf 11879702695))) (node (node (lf 7674638256168252850316) (lf 106115557187765) (lf 16040911055) (lf 7674638256168252850316)) (node (lf 10403094669) (lf 12027664488512300269574) (lf 17249050849) (lf 10403094669)) (node (lf 6641602578041397330052) (lf 8043744303020015894674) (lf 1597475) (lf 6641602578041397330052)) (node (lf 11879702697) (lf 14967070935) (lf 14362001475) (lf 11879702697))))) (node (node (node (node (lf 1106053) (lf 97318390276241) (lf 17114587343) (lf 1867971)) (node (lf 14161191059) (lf 16980091067) (lf 140203773452463) (lf 14161191059)) (node (lf 14832607393) (lf 15503909063) (lf 3187075) (lf 14832607393)) (node (lf 56627600613383) (lf 990910679573217428) (lf 14362001443) (lf 56627600613383))) (node (node (lf 13221798021) (lf 103915996881045) (lf 1062977070778040516) (lf 123159664394326)) (node (lf 117108257235077) (lf 106115691405495) (lf 2023603) (lf 117108257235077)) (node (lf 14966841499) (lf 12175328519692063703106) (lf 3342703) (lf 14966841499)) (node (lf 468400752277356552) (lf 119311441764505) (lf 105564391079976) (lf 468400752277356552))) (node (node (lf 22541666230281) (lf 135801968320663) (lf 1908841) (lf 2064491)) (node (lf 12282175639) (lf 1581121) (lf 16980598971) (lf 12282175639)) (node (lf 12953329817) (lf 16040845519) (lf 15771762704) (lf 12953329817)) (node (lf 11879686309) (lf 15101305051) (lf 15436513382) (lf 11879686309))) (node (node (lf 13758472325) (lf 864792845361676440) (lf 16980484325) (lf 13758472325)) (node (lf 17593863929864) (lf 1859779) (lf 9445881521099734106334) (lf 17593863929864)) (node (lf 1368227) (lf 14027432081) (lf 15771828248) (lf 1368227)) (node (lf 12819226767) (lf 69825498701911) (lf 12885450816) (lf 12819226767)))) (node (node (node (lf 1597575) (lf 11879686289) (lf 53332622835744) (lf 2064451)) (node (lf 7748434236364146507923) (lf 12953559213) (lf 17248919761) (lf 7748434236364146507923)) (node (lf 990895282853200020) (lf 8486466157489704943750) (lf 3227943) (lf 990895282853200020)) (node (lf 127005338443943) (lf 1761367) (lf 1867811) (lf 127005338443943))) (node (node (lf 9597689991) (lf 846776247694688404) (lf 1892455) (lf 15772336214)) (node (lf 14295670933) (lf 12953575607) (lf 1859795) (lf 14295670933)) (node (lf 999903581619568790) (lf 14832771277) (lf 9663963152) (lf 999903581619568790)) (node (lf 8560081976655523119240) (lf 15101272277) (lf 123156577386536) (lf 8560081976655523119240))) (node (node (lf 92919001325703) (lf 9076626847213796245654) (lf 1908967) (lf 17047715966)) (node (lf 118209782161559) (lf 106115691389105) (lf 9372081034554964132026) (lf 118209782161559)) (node (lf 15101075617) (lf 1712209) (lf 10939990040) (lf 15101075617)) (node (lf 11611185293) (lf 123709890928845) (lf 17047126142) (lf 11611185293))) (node (node (lf 13892722831) (lf 16845873339) (lf 16980484269) (lf 13892722831)) (node (lf 7969822190145161576596) (lf 14295801989) (lf 9445881518900173848766) (lf 7969822190145161576596)) (node (lf 99517413531813) (lf 15101206673) (lf 11275624488) (lf 99517413531813)) (node (lf 1450033) (lf 123710025162959) (lf 126456722931776) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 12953460881) (lf 9445746397716005191840) (lf 14363033686)) (node (lf 117108257235091) (lf 139100905971885) (lf 1153052362330144944) (lf 117108257235091)) (node (lf 10805797015) (lf 14564237449) (lf 3178813) (lf 10805797015)) (node (lf 127005875364007) (lf 5839044630) (lf 1335403) (lf 127005875364007))) (node (node (lf 11208351879) (lf 4161200150) (lf 495453140528185382) (lf 15772418144)) (node (lf 47830433718279) (lf 17114341567) (lf 17114783975) (lf 47830433718279)) (node (lf 35736342700049) (lf 15906611405) (lf 100065222246416) (lf 35736342700049)) (node (lf 385059) (lf 16846135515) (lf 12215287862) (lf 385059))) (node (node (lf 92919001325701) (lf 101717107974313) (lf 15638241449) (lf 92919001325701)) (node (lf 12282159239) (lf 9445602264933595480224) (lf 1153060609606779068) (lf 12282159239)) (node (lf 15101075617) (lf 15101206735) (lf 105563317338136) (lf 15101075617)) (node (lf 8707709976289488437388) (lf 15101305037) (lf 14228570166) (lf 8707709976289488437388))) (node (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 13503516619794991923246) (lf 6493974569610265067656)) (node (lf 1532059) (lf 125908377182341) (lf 141304359002305) (lf 1532059)) (node (lf 99517413499013) (lf 14698602707) (lf 12215148598) (lf 99517413499013)) (node (lf 35737416572945) (lf 15101321423) (lf 139650862661696) (lf 35737416572945)))) (node (node (node (lf 11074117765) (lf 12550856883) (lf 15504023779) (lf 1736811)) (node (lf 10268876933) (lf 35738356244535) (lf 1153051262549885104) (lf 10268876933)) (node (lf 12819062935) (lf 1044949476048404616) (lf 3277149) (lf 12819062935)) (node (lf 1384489) (lf 9076770979996205891734) (lf 17046683683) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 101717107859607) (lf 8781695141208057757862) (lf 1925348)) (node (lf 10268893331) (lf 12819292335) (lf 16577781943) (lf 10268893331)) (node (lf 1319065) (lf 7449731143) (lf 14228258832) (lf 1319065)) (node (lf 1532079) (lf 1810525) (lf 1736884) (lf 1532079))) (node (node (lf 11342651529) (lf 106115288703129) (lf 1941739) (lf 11342651529)) (node (lf 1253401) (lf 581699) (lf 8523726942) (lf 1253401)) (node (lf 1335331) (lf 1712333) (lf 117657945423896) (lf 1335331)) (node (lf 12819243183) (lf 16980353237) (lf 126456051843126) (lf 12819243183))) (node (node (lf 7674638256168252850312) (lf 12953559227) (lf 16040911023) (lf 7674638256168252850312)) (node (lf 14832328853) (lf 12027736546106338197510) (lf 17249050817) (lf 14832328853)) (node (lf 8412490009117514285188) (lf 121510599237843) (lf 1335363) (lf 8412490009117514285188)) (node (lf 106114751783057) (lf 17114587355) (lf 14362894422) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x92612484a704a1 0x2ac0bb82950461 0x194610c824c84a3 0x194e05581730461) (w 0xaae15582b50385 0x1d215ac33500d1 0x12c421e41eb83d6 0x2e40704655894e)) (q (w 0xfdc1f6832a8caf 0x196e26184d28cb3 0x197607a80990215 0xe6e1cd84a50741) (w 0xe221d0c3ef0602 0x171232fc0b105de 0x186a330c5cd08ce 0x3c2331c62308ce))) (q (q (w 0x97c2d340f18292 0xacc0e1466584c2 0xec42df42a98552 0x130c27b84d68ccf) (w 0x12ec161824c8cd3 0xbb423384268cd7 0x154412e85568cdb 0xba41c245518cca)) (q (w 0x19be26184d48ccb 0x70a338c3090735 0xba41c64673840a 0x19d61b4841c85d3) (w 0xb4a33bc46709b5 0x5bc11846798426 0x19f61b883868cf7 0x92233fc4bb0499)))) (q (q (q (w 0x135a340c2af0322 0x131c0e146838532 0x1a1e09f80ec8d0b 0x1a2605080a30b7d) (w 0x136a345c3df070d 0xe7a346c3e108da 0x3d4047468f8612 0x26c349c2210d23)) (q (w 0x1a5e14c822a8d2b 0x62c1244699815e 0x1a5e10c86968d37 0xaec0e1469d815e) (w 0x8bc259838a8577 0x93234fc17505da 0x13fc16d46a1855e 0x14540dc46a38426))) (q (q (w 0x1a961ec86828a2b 0x1a9e2378209093d 0x8d2354c3dd05d1 0xbb421546ab854a) (w 0x1abe26684b48d5b 0x70a358c4c309cd 0xe4a142c285052e 0xf341de46b387ce)) (q (w 0xa6c0e146b581f2 0x1ade08a8287850e 0x70a35cc21d011d 0x8b411582b9039a) (w 0x12d235dc2190ca2 0x87c0e146bd843e 0x1b0626284b48d7f 0xe62361c4cb0385))))) (q (q (q (q (w 0xa3c15446c58172 0x1b1e0a182db05b2 0x392364c0f7025d 0x2cc07046cb808e) (w 0x65c35f824c8d9b 0x86411446cf82ce 0x144e28981b88da3 0x70a13ec27d0385)) (q (w 0xef2369c2950506 0x13241ff86d581f2 0x7360e6822a8daf 0x10a236cc0610229) (w 0x141400246db88e2 0x2cc1cc45058a0e 0x141e23286c28733 0x392361c3ff09e1))) (q (q (w 0x52c16840b5816a 0x1b7e10f82768dbb 0x8aa370c4c309d1 0x3d408746e38516) (w 0x1b9e031807c8dcb 0x1ba62d683e70b69 0x1bae1ba82210969 0x1a52348c09b0d21)) (q (w 0xaf4278469586ea 0x9d413984b48ddb 0x9d626586ec84e7 0xe5a03ac1e300e9) (w 0x7dc16646ed8166 0x9f6144827c8ddf 0x1fa378c3f30829 0x18c08a46f380da)))) (q (q (q (w 0x1bde24381c28deb 0x10e624d8439093d 0x1926146864904f9 0x9fe13f828f0385) (w 0x6f410d817f0451 0xec01e824e837b 0x1be620f843c851f 0x294079801b0459)) (q (w 0xf541ae841c8df7 0x16f42e586588dfb 0xb6c10682a88b97 0x82c154465985aa) (w 0x7b237fc2d505b6 0x8340e141ed80da 0xb5416d82a7055a 0x1c0e0cb824a8e03))) (q (q (w 0x70a382c47309bd 0x3dc13b4707854e 0x6400d82308e13 0x1c3623384d48e17) (w 0x8a2387c0a90711 0x12c411647118962 0x1c3e1b8870e8e27 0x107c22584bd0881)) (q (w 0x1c5e019824e8e2b 0xaea38cc06d0265 0x5ec11642bb8582 0x1c6e0f2824a8583) (w 0x86432881e1049d 0x128426381c303c3 0x1c7e25f86508e3b 0x1aea0e6c1cd0459)))))) (q (q (q (q (q (w 0x12ec32846bb83c2 0x113c19147218562 0xdc03b472386d2 0xf441c347258066) (w 0x11a417584268e4f 0xa4414081c28e53 0x1cb620f843a8e57 0x1c8a397c01d0711)) (q (w 0x31c33547238616 0xaf427547318432 0x13ba399c5070386 0x5fa276c4ed0942) (w 0x7aa00fc01f039e 0x8415a41cf8696 0x1d601b807483d7 0x133a00fc165003d))) (q (q (w 0xb8c18742b588ca 0xd2e1738420861f 0xe821bec2e506f9 0x59c0cd43a18752) (w 0x6760b3819c8337 0x5f20bfc16502fd 0x5940c0417d82ca 0x108612a87208303)) (q (w 0x1c3a267c2590e61 0x58c0c444ef874e 0xbf616f82fc8313 0x11e217fc2df05fd) (w 0x117423b447988ba 0x1a0606b868088ef 0x6f2367c4bf0d9d 0x52c37f41bd8382)))) (q (q (q (w 0x1628480048383 0xc9a0dcc5110371 0x14ac0dc43278a3a 0x1426294850e8373) (w 0x146a193c523064d 0x1484002450f8a42 0x142e28c850a800b 0x52194c3290029)) (q (w 0xb8400a42e585ca 0x14462be801485c3 0x5228cc60d0029 0xb8c00a42dd85ba) (w 0xb9e173801485c7 0x5228dc5a90029 0x17ec00a451d8c0e 0x148e2f480148a43))) (q (q (w 0x52294c6110029 0x17fc00a452b8c2a 0x16a62ea80148afb 0x522adc55b0029) (w 0x16f400a45d58c06 0x5629e80148b7b 0xcaa009c0130655 0x2c195453d8b02)) (q (w 0x3e007832a8017 0xd2a195c5990a79 0x57c288434b82d6 0x14662cb85188a23) (w 0xb9a16ec57f05b9 0x96c34042e782d6 0x146e2b7851a8a7b 0x148228ec5910a39))))) (q (q (q (q (w 0x15ec29145218b0a 0x14a62ce85288a47 0x15f2295c5a10a55 0x15dc2d4457d8b12) (w 0x156e2a7855a8b03 0x16f22ccc58d0ba9 0x14c400a45a98ae6 0x14c63678248802b)) (q (w 0x5fa2dec0510e45 0x175611681cd0036 0x64c2f4c4bf0881 0x17fe0e984d68bf7) (w 0x8b2301c2bb0cfd 0x183610c860782e6 0x184623d81930879 0x1c1a30ac047034d))) (q (q (w 0xb6c16a81ff0416 0xb6615682d88cff 0x19fe33f872b03fe 0x130406e8725049d) (w 0x1b3e1d283888d03 0x86c37fc0230451 0x7c08a41bd837a 0x135c0e586848e0f)) (q (w 0x130c27541cb89b6 0x6e428b827a8d0b 0x86c0de822a8373 0x82c0ff81c2837b) (w 0x9ee1f284e28417 0x1c221f2c0990a41 0x5840d145178436 0xddc35a470f82c6)))) (q (q (q (w 0x23a35ac4c507fa 0x8741bc872181a6 0x1a82391c09901ea 0x130410c825501b6) (w 0x12e420286848d43 0xabc15b85e4880b 0x1cc612a86d08e4b 0x2bc39ac3a5070d)) (q (w 0x136239bc37107be 0x2c416e473987be 0x2bc1c3473b813a 0x135a39fc3df0e7b) (w 0xf6c3324337866e 0x3c00985228ccb 0x3c29547418016 0x1a123a1c64d0016))) (q (q (w 0x18c03b474589ee 0x954126474780d6 0x1d2e06c86708e93 0xe6a347c0d90d1d) (w 0x864132474d8806 0x8aa3a7c231045e 0x24a3a8c21904aa 0x7b2049c5050a1a)) (q (w 0x13cc35841ed857e 0x143616186848a0b 0x1d4e0b181610349 0x1b423aac28d0ea1) (w 0x17423abc255051a 0x179a3acc5e309fe 0x94a3adc60f09fe 0xaa23aec4c101b6))))))) (q (q (q (q (q (q (w 0x12b426b475f88de 0x117426f4761845e 0x13cc27f85f688bb 0x17d427d864e8ec7) (w 0xc1c21d47638ec6 0x137a3b2c47b089e 0xcf61f4840f067a 0xb823a4c2190e91)) (q (w 0x10c05a4767804e 0x190439b861a816b 0x1da625e83a28e6f 0xe123b5c47b09e1) (w 0x13cc26b476d874a 0x2bc1c5476f8986 0x1c1e383874e8ee3 0x1d9a3b9c29d09c5))) (q (q (w 0x17cc3a0476782ca 0xa5c237866e8be7 0x1bc1ad807c8e83 0x1dd600982e286b7) (w 0x1d7e16b875f093d 0x1dde0f881f30a29 0x1de623f81970879 0x15f23bdc2990edd)) (q (w 0x18bc009800b001e 0x1d4605787508c5f 0x1df612a82af05a5 0x13c239bc7370c51) (w 0x131c26c477f8952 0x1d4614587508f03 0xb5a23bc52508ed 0x52c3af45258296)))) (q (q (q (w 0x52e27f821706da 0x110421d81e50385 0x135c23784a9098e 0xc1c191475f89b6) (w 0x18403e4783889e 0x1e1e26384d48f0b 0x13523c4c47f0885 0x1e2e0e1828508de)) (q (w 0x1d0a3c6c00f0ecd 0x70a326c64d0026 0x8a2106c20d0402 0xaaa3a1c16902ca) (w 0x83416947418e82 0xc0418487748f1f 0x1e46101807c8eeb 0x197a3c9c09d05c5))) (q (q (w 0xa9411b479586e2 0x10ec0f2819a8f2f 0x118c1a5419b8882 0xc8c00e831a8697) (w 0x1e6604e83888647 0x196a37fc6ff0455 0x1f23cdc46d07b6 0x13a23cec20300da)) (q (w 0x1c0a3cfc483058a 0x1b4c1154703857e 0x6f43c747a1815e 0x1e8e0b182388f1f) (w 0x20403580610a45 0x14c29147a580fe 0x7d416640538096 0x1e9e0c5824a83eb))))) (q (q (q (q (w 0x18423b2c4b90ec9 0xbb40bf461188a2 0x1eae15282c88f53 0x1eb61fb83510835) (w 0x134a3d7c3e30725 0x83416c47b188ce 0x1c0638082810e56 0x1b823d9c1950491)) (q (w 0x13fc38047b589ee 0x1ede02882e48e03 0xe2a3d4c2ef0f51 0x5e421447b986e6) (w 0x7a438d47bb88d6 0x34406b851a8e37 0x1ea63d4838c8f7b 0x19a614983df0cd1))) (q (q (w 0xe123dfc3710709 0x1ea23e0c3af05da 0x127a3d4c22d075e 0x57433f47c386d2) (w 0x19fe05582c082bb 0x48608d81210219 0xe5a3e2c1630469 0x1f2616f87c78172)) (q (w 0xe1a3e5c41f0969 0x1d9a012c385004a 0x1f36118822b043a 0xe2a3e7c13b01c1) (w 0x21416e47d18f9a 0x1f5624184ec8fa7 0x17f23e9c0a70fa5 0xbbc1c647d78f92)))) (q (q (q (w 0x1f1c2ac47d9815a 0xe941d885fd0fb7 0x1f7e1c387dd85be 0x1f7c04280ad05b9) (w 0x1f8e1b784188fc3 0x1ada3b5c4b70ed5 0x182c2bf806100da 0x13c425287de8d6f)) (q (w 0x1adc0e747df8986 0x73c3768132839f 0x3d41ef82dd0fbe 0x1f4c14e82df027e) (w 0x10ea0e7c2a50c26 0x73c30746b78606 0x1b6416e41cf8bf2 0x14ec07a83df0532))) (q (q (w 0x1ebc0e7453b827a 0xf7c3b741cf85be 0x139a36cc2c904f2 0x1aca3d7c4b708f6) (w 0x1b642fc47df85be 0x73e0e787df0c26 0x73c09a853b0b75 0x174c2f385f90fa6)) (q (w 0xe9c39f41cf8c1e 0x183c2fc85bb06e2 0x73e30081cf0bfa 0xe8420a835d0015) (w 0xe861d580c907e6 0xfbe1f783510829 0xe8630583a105b9 0xe84009835d0de1)))))) (q (q (q (q (q (w 0x5241d5860b07de 0xeae16f83968743 0x16407680a70bf1 0x5241d580b30766) (w 0x3e40e783a10bfa 0xe8407a82dc8743 0x12041fa84ec8743 0x4c00582dc87df)) (q (w 0x73c1e983a087eb 0xf442fc41cf8bf2 0x5ec30243a18c1e 0x1f4c16e828b0462) (w 0xec4077453b84be 0x97c29d8089028e 0xbb41c440898fa6 0xc1c20f819a8713))) (q (q (w 0xa4c26d453b897a 0x17e404485ba8db3 0x10941c54089839e 0x120420384ec839f) (w 0x1f241d485fc8e7f 0x1f841b887d68fa7 0x156430785f907be 0x1032044c5d30112)) (q (w 0x7dc16547df8276 0x364186839a8fc3 0x1f962338428861b 0x3923f3c2ed084d) (w 0x2cc34347e98172 0x1f242ac83b10756 0x17e43e485590146 0x1443ed46878ba6)))) (q (q (q (w 0x174c04482df0d0e 0xbb41b886ce8d0f 0xee4201800e8d9f 0xe941c2839b0cca) (w 0xdc406c830905da 0x182c30786050bf2 0xdc41d2866481b3 0x19960c1823a8773)) (q (w 0x22434380d90bf9 0x366051868a8113 0x1db2343c2a905a1 0xefc3e485fd06e2) (w 0x100c3a5468b881a 0xfcc1d4874a8edb 0x1f6e05185f88f93 0x174a3f5c3690831))) (q (q (w 0x84c24f47d38fa6 0x1f4c1d985588fdb 0x1fbe02380e68fa7 0xda420e84fd0c1d) (w 0x23a3e9c7d3028a 0x30c04a821d06f2 0xe861d087d2811f 0xfd23e9c4c70419)) (q (w 0x119c3c343f5801e 0xfd630583f48f0f 0xe223f8c1df0935 0xfdc20a47f386ea) (w 0xf5c0a284148feb 0x1fe614c86768fef 0x1fee26182990e19 0x125a3fec3530939))))) (q (q (q (q (w 0x11543ffc49f0686 0x13141ed820d07ea 0x119c38686770f0e 0x17e4305857f0c0a) (w 0x179c307875b0526 0x174c3ee879487eb 0x87439045e78bf2 0x22439d85e705ba)) (q (w 0x1a2a2f3c5f906e2 0x1f74176874b07c6 0xfd409d85f90ba6 0x179c30283a10c02) (w 0xbb420f842687eb 0x174c1fa87d68bcf 0xbb418d43f58b76 0x174e180835308aa))) (q (q (w 0x30e06680c305b9 0xfd42ac80c901d9 0x7402882dc8c0b 0xe9c04784ef0c0a) (w 0xe4c20685fd026a 0xe84300808905be 0x761fa85590152 0x197c061867105b9)) (q (w 0x15640448371011e 0x23e00e83e307ea 0x30e1fa813f0ab1 0x16416e83750d71) (w 0x30c09680ed005e 0x23c2fe83ab0166 0xfd42ac80a90112 0x16ec1d8801d07c6)))) (q (q (q (w 0x17e41df83f50ab2 0xa1c3ed810e803b 0x15fc09f812f058a 0xfd42ac80890c16) (w 0x1acc309860f003a 0xe4c1f183ab0166 0xbe1d0860105be 0x22605483a70cf9)) (q (w 0x16ea047c2ed0f7d 0xfd42ac85f90112 0x7601785fd003a 0x3ba017c0970fe5) (w 0xb0c129408982a2 0x30e2608252812f 0x130c23384f309a5 0xb760c9824e82a3))) (q (q (w 0x2221d0c2190459 0x12ec04b40898766 0xe9e12b822a812f 0xeae12b81750741) (w 0x3c00580130a41 0xaf428b43f58c42 0x70c28386d309df 0x148228bc20f0406)) (q (w 0x19ca2acc095014a 0x12fc125457f83f2 0xd1401a830e8b77 0x10ea01ac31b064a) (w 0x12fc35e430f896e 0x17e6013817c8877 0x89c0da81dd0361 0xa1c3c045fd850a)))))))) (q (q (q (q (q (q (q (w 0x4c2ad46018386 0x159e2b3800b001e 0x18161a8835d001d 0x70a305c0b9046d) (w 0x135c26981d304d6 0x17c1d880f28c27 0x16e02d80ea8ce3 0xe5219dc33b05fd)) (q (w 0xeac2c7467387ce 0x1a2e224856d0cfb 0x1af611580830a21 0x1ea390c0ab0a21) (w 0x181a082c07f020a 0xe943ca46078162 0x1af637f86bc8e77 0x160a37fc28b0af1))) (q (q (w 0x95c34e46998d32 0x166c10c86988d3b 0x11542c7469984b2 0x1c040ad854c8f03) (w 0x5840b181a5008e 0x57c280815d0a5e 0x12fc381415b8b2a 0x32c060851082bb)) (q (w 0x25405285108e03 0x1e5604c87208e07 0x95c10c824f0322 0x5cc00c81b08f7f) (w 0x6406b85108033 0x95c3c082430033 0xe439041738106 0x1efc04181730496)))) (q (q (q (w 0x620b9c2570432 0x95c3c08083048e 0x57c369401982e6 0x95c10c82290b2a) (w 0x9240ef81ac8487 0x95c3c082430316 0xafc12442438032 0x1442390c18b048f)) (q (w 0x92413b8191010a 0x5bc39081c30572 0x641218023044e 0x16540af81730942) (w 0x6633e82570432 0x14ba0b9c2190dc5 0x7dc0f6c47303da 0x15e4387843303de))) (q (q (w 0x642b6816302e6 0x5ce25f85930d16 0x126418f8425003d 0xbe4297836d00f6) (w 0x69421a81f70082 0x15b40b081630e1e 0x643c086ff00f7 0x7940f181dd0d16)) (q (w 0x164c10c822d0456 0x197a0b9c173097e 0x65c37c41e58762 0x77c0f3807a8487) (w 0x78c0ee807a8cbf 0x90c2c9865f0496 0x166c2c787550af2 0x5cc10c871b045a))))) (q (q (q (q (w 0x163a03dc7810032 0x11242c9865f8486 0x8640b9871b00f6 0x1ee00c856d0f02) (w 0x7b20b9c21902b9 0x1c3c219804703de 0x2440b180b301c6 0x5cc2c9844900f6)) (q (w 0x7b612380190ada 0x10d402082f9007d 0x144412481e7034a 0x153404a80a50e02) (w 0x1ec0b0816303da 0x15b40b985930892 0x6543ca41738032 0x160a03dc07b02e6))) (q (q (w 0x11fc32f4173815e 0x1c520cac593097e 0x119c2cd41e7860e 0xdb424c81ed8b1e) (w 0x7bc0fb84730a5e 0x91e0b1870f0866 0x642b687810d16 0x1ec12a857902e6)) (q (w 0x160a03dc781032a 0x4a0b9c59b0cda 0x1d9c17583790d82 0x6562338429084e) (w 0x163c20f878102e5 0x642b684490b26 0xdbc0ac807e82e7 0x9f406b86bc8b07)))) (q (q (q (w 0x8642ca815f04aa 0x13f42cd465f80f6 0xe541f3858b0cfb 0x126424f847b0b3e) (w 0x15e4123859306da 0x7bc3c080b30cbe 0x1534023852f0e1e 0x5840b181a50d32)) (q (w 0x197e00c856d02e6 0x11cc2c583e709bd 0xdb424c847b0b3e 0x58c0d280470a5e) (w 0x164c38781ef02c2 0x5cc2a68579048e 0x1e0400c856d0d32 0x1e041b6849f0cfa))) (q (q (w 0x11c297870f03de 0x58c0d286990a9a 0x642b6817302c2 0x56e0ad859a848f) (w 0x7bc271829d0db9 0x1534023852f0e1e 0x5840b181a50d32 0x95400c856d02e6)) (q (w 0x57c03d859504fa 0x162c1f384210b3e 0x954210859f02b6 0x15b40b9865f048e) (w 0x1af20adc1ed0032 0x70c153874901ba 0x6640ca8502848f 0x1d9423e87150752)))))) (q (q (q (q (q (w 0x1304183841f0f06 0x6542198592832b 0xdb424f849908e6 0x6560f7859502c6) (w 0x9f43988179048d 0x16540af819504aa 0x5cc03d87810432 0x161c0f6858f0982)) (q (w 0x1534023852f02b6 0x1c3c0d280410d32 0x642b6816102c6 0x58c355401982e6) (w 0x164c29d858e80f7 0x1aac2cf415b8892 0x111c0ad856c82e7 0x12e41f8868482b7))) (q (q (w 0x1aac3e2859f053a 0x2cc078419582c6 0x3c4020875281e3 0x116c123c56d0f46) (w 0x9f600c8575088e 0x91e00c82470ae9 0x13c0a4870301dd 0x15d2027c0b301e2)) (q (w 0x91c02780190f46 0x1c4402f85fc809f 0x57c23384290e26 0x17e2c781750b2a) (w 0xa143e640f184fa 0x1254381842708fe 0xda420f85bd08ce 0x15b422485930b1e)))) (q (q (q (w 0x57c13e804f01e2 0x5cc2bc404f8b2a 0x13c078c50109ea 0x13e00c857502c6) (w 0x2c00780130a21 0x10741a48339076a 0xdbc2c180810836 0x7bc0fb852f02b2)) (q (w 0x16543a9870f0082 0x1e1c0e1408189fa 0x1254111817908fe 0xda420f84670852) (w 0x111c22485930b1e 0x15b42bc84fd0102 0x57c027826104be 0x3c2027c3b30b2a))) (q (q (w 0x20600c857502c6 0x65411c80b90b0d 0x13c2a6808102c6 0x164a078c0190aea) (w 0xe6c17c8307086a 0x2e42c383a907e6 0x15340b187a30166 0x13e00c8575009e)) (q (w 0x1f0a0a4c0b90471 0x10a40bc81c30402 0x119c26a84a9098e 0xa34040859502be) (w 0x13c22380f10af2 0x115439b404f8b1e 0x642ba87a30172 0x149429740818a9a))))) (q (q (q (q (w 0x694387804703de 0x1a3a078c16102c6 0x83421c84270626 0x1c5425e841f0956) (w 0xc242c984d50f0e 0x3c40ad844908ce 0xa3412e856d0e6e 0x57c14e82a50af2)) (q (w 0x153400c85750b2a 0x15d43e285870102 0xa7420240818032 0x161c040859f0f8a) (w 0x15340a480190aea 0x20600c857502c6 0x3c623d84b70dc1 0x7dc293850b0091))) (q (q (w 0xbec0d2870f08f2 0x1262248433086a 0x10142c380f10b26 0x1f14355829d0b3e) (w 0x98412f856d0af2 0x40b1808101be 0x15d40db81610006 0x58c02440818032)) (q (w 0x6dc0b080030002 0x103c09e852e8003 0x1252001c34f06da 0xe4422d800303da) (w 0x58c219843508e6 0xc223805e8007 0x2e42a680010ada 0x13c2c584050b0e)))) (q (q (q (w 0x8e414e859f0102 0x60b180190aea 0xb4c38682130f1d 0x2042ca815f051a) (w 0xc00085788007 0x1f142cf84c3053a 0x1f12000c0190aea 0x164c0788049853a)) (q (w 0x642ba859f0002 0xc3e982d28003 0xa34040859502be 0xe00c85750092) (w 0x4001807b0af1 0x13cc000c0190aea 0x1aac27f85788007 0x400c857502c6))) (q (q (w 0x1ae2000c0030b3e 0x13aa001c37501ea 0xea41cd4019896e 0x13e0c787888093) (w 0x166a02fc1470d0d 0xbb41c540018002 0x20624087fc80f7 0xe2a0acc3b30ce9)) (q (w 0x7ec379415b8956 0x58619683c082bf 0x10720b1c3e70fbd 0x90a0b9c369075e) (w 0x87c384418f897e 0x9240598394832b 0xdc439a41b787ce 0x6000857083db))))))) (q (q (q (q (q (q (w 0x1562078c4f301e1 0xe9404741fb8152 0xbe1d8802e811f 0x1842121c2570c19) (w 0x13cc3fd4247896e 0xbee1d285d284fb 0x1d02027c451009d 0x4dc3f0430989f6)) (q (w 0xe460a087a48693 0x110a1d9c1cd0f51 0x18ea1dac43f0946 0xf643fc43c18892) (w 0x1d8425581ce87e3 0xa641ef84d709b6 0x4c3c641cf815e 0xc4c24e8485080b))) (q (q (w 0xccc0bf81ab0352 0xe2c11581c3004e 0x13140b281d1070e 0x119425584ad098e) (w 0xa64341876109b6 0x692013c3df015e 0x1ac2021c1870086 0x13e43f1418789ea)) (q (w 0x11bc107849e8353 0xc4e1b5841c8357 0x6220dc4bb0a19 0x12d200cc4c309ee) (w 0x1086261841d8976 0x104e1b483af0825 0x1e4a21cc3bf0821 0xc441c340b18162)))) (q (q (q (w 0x110e05d8238887f 0x12dc22284610ded 0x2c009801488c3 0x1062232c547001e) (w 0x9221b1c36307ae 0xe9a1ebc2af04b6 0x4dc0fa43a78432 0xfae1f584de83eb)) (q (w 0xd661b283590015 0x103223cc4af0715 0x12196c40f065a 0x428a40058002) (w 0x127e0008512890b 0x6e227dc0010eed 0x404941b98002 0x584193851e8003))) (q (q (w 0x2c00785988127 0x159a0b0c6370026 0x6b2193c3e1079a 0x452281c1b30036) (w 0x7820eac1d503a6 0x95c36841e184b2 0x180c0c586be8a17 0x964160450d8492)) (q (w 0x12fc16e42c1814a 0x29c1d8838c85bb 0x95c303451185de 0x145622786548a27) (w 0x1884231845f0fcd 0x1154213445f88aa 0x117e22f863e88c7 0xed228fc1850291))))) (q (q (q (q (w 0xbe41cc452585f2 0xe6625f844504a6 0x109a222c1830471 0xe52293c4290bf2) (w 0x12dc3da452f8176 0x151e05c87968a77 0xb2a2a6c1850d55 0xf9c20542cb8276)) (q (w 0x15661f386c48817 0xfa61f4847509bd 0xdd411080d10d21 0xa8615084e088eb) (w 0x10522b6c3a90de1 0x19422b8c3af06d6 0xebc20a457584ae 0x2e401582388af3))) (q (q (w 0x14041ec86d88057 0x161e14982d68b07 0x4cc01b81e30339 0x51404b82c3033b) (w 0x163e27e86a48b17 0x6a22c5c3f90b15 0x13e427641a987f2 0x164e23d83f90586)) (q (w 0x622cac2c301e1 0x13f41f84019856e 0x166e33585ce87e3 0xbfe17f850f08ed) (w 0x12dc24382c50dc1 0x16f602885288b3f 0x174e05082590d2d 0x11022fcc45f0e39)))) (q (q (q (w 0x1dcc12645fd8332 0x5540d446038942 0xfe035803e82ab 0xc3a0d4c26909c5) (w 0x9a6225847b083e 0x10b2187c2930ba1 0x1732271c46708aa 0x181e2e785c502a2)) (q (w 0x106a306c25f0461 0x5143f5461189e6 0x12ec15887448c43 0x5a40b3824a8c6f) (w 0x18fe27e85c28c77 0x22232ac4a9084d 0x13f42ed4089818e 0x173c30885b68cbf))) (q (q (w 0x12dc24381868c23 0x19d62258426830f 0x19d205dc0bb046d 0x117c1554675883e) (w 0x70e22f81c28557 0x14c2154c45f0551 0x117c35d453188be 0x1a0e22f86c68cfb)) (q (w 0x1b4a143c45f050d 0x117c13f468788be 0x196622f865884ff 0x70215dc45f0575) (w 0x117c39541c188be 0xa1622f82848d17 0x2a347c45f0e65 0x117c0e5400b88be)))))) (q (q (q (q (q (w 0x82e22f820a8397 0x4a007c45f001d 0x117c0a5401388be 0x1a4622f875e8297) (w 0x1e8234cc45f0f15 0x117c10646a588be 0xc2622f8308841b 0x184a355c45f0ee9)) (q (w 0x117c2bf461388be 0x145e22f85168aff 0x1802302c45f0c09 0x117c1ac460188be) (w 0x17e22f805e86b3 0x1432202c45f0809 0x642e3445f88be 0x14a200cc5b90b9e))) (q (q (w 0x2c2d4450d817e 0x1ac606b82488b8f 0x1aee00580130b01 0x2c35ec0130a51) (w 0xd761ae83510c0a 0x171e009800f0b8d 0x10b2302c46b0851 0x1afe22b817108d6)) (q (w 0x1b06154857f05a1 0x146a184c3090cf1 0xc2233cc00b0026 0xc26146874309ee) (w 0xb6c16a82a70afd 0x1a2c2bf82d88d8b 0x1a3a140c6c50502 0xb143ea42d98f3e)))) (q (q (q (w 0x70a347c2850aff 0x45c13b46c5858a 0x117e22f81c3043e 0x1af2014c0610051) (w 0x8b235ec00b001e 0x1062363c16902ca 0x1a3c3b746d3828a 0x1164216468f89e6)) (q (w 0x1b7615d87a68db3 0x1b860fe82090385 0x70a0d7c45b035e 0x454087806301ee) (w 0x5d428546e3850e 0xafc15c81c28a17 0x96c0ab82808573 0x7e4102845e8de3))) (q (q (w 0xb5a102c2b105a6 0x101c2f942b18426 0x2ac2ad445f87fe 0x82424b45f38132) (w 0x19e2104c45108f6 0x3c35d447b801e 0xa9e15381c28cf3 0x1b0216ec21905b9)) (q (w 0x1b0608786bb81ee 0xb4419c821100d1 0x1aec15486c10216 0x195c0a785da80d3) (w 0x5943ab859c8673 0x35c06885228d77 0xa140c582bf0492 0x90e2bd8243074e))))) (q (q (q (q (w 0x1bc2358c1910d61 0xab415346c18a02 0x34406b8598854f 0x13f41ab8418855b) (w 0xae436481c286af 0x115c23386548833 0x6040d646558f62 0x83416b41818a06)) (q (w 0x5c60b886da8a07 0xa2c329867b00d1 0x194e23f843c80d3 0x13be0e1850709dd) (w 0x141e0fe818d0365 0x1d1a1abc3f706ad 0x1a1c118467b8096 0x81c33d40a18142))) (q (q (w 0x122624484f0840f 0x10b233dc6bb0af5 0x1b8235dc46905d6 0xf542e346c9857a) (w 0x31428643d5878a 0x1b6e23983b48a1b 0xb8a370c4a30855 0xafc129428f851e)) (q (w 0x10417c831e8de3 0x1bde07c810c8de7 0x72a36dc2f90db5 0x194c0e141f983f2) (w 0xae412984b1043e 0x130c1024653897e 0x1a42102c25b0502 0x19e2027c04f050e)))) (q (q (q (w 0x135a140c3ff080e 0x77c0e54691850e 0x1bfe0f781a68df3 0x130c27483470d09) (w 0x1c0609c86ca868f 0xed2381c1390fdd 0x65c329470988fa 0x17602e815e8e1f)) (q (w 0x1354169846f0551 0x135602880ea82bf 0xbc6178817b0855 0x101201cc0390881) (w 0x131410682eb0ffe 0x1e1c2548429084e 0x14ea202c4670e1a 0x131c36f4487890e))) (q (q (w 0xaac243453b81ee 0x1012155c68b0522 0xaa4281440588aa 0x7e60fc82d6890f) (w 0x18ea36fc3690d4d 0x62c0c04711855e 0x1e1c106418184b6 0x1c2618187088e27)) (q (w 0x1262104c46f0411 0x11bc0e1471583fa 0x131c3bc84db0e37 0x1ada38ec4d70952) (w 0x6540e146b788fa 0x13141e684d8832b 0x1b6e0c186da8e43 0x14c2362c2bd0d89))))))))) (q (q (q (q (q (q (q (q (w 0xf8c20d472b8572 0x11c415c81948e63 0xffc23d419589b2 0x134c254852688e3) (w 0x105c37e85ca8a4f 0x1bc21eac7ad07aa 0xdf220bc4bf032e 0x10ec13b808d0776)) (q (w 0x864289408d843e 0xb0610c82c084ef 0x1aea16ec25705b9 0x113c384437d88aa) (w 0xc2612e83088777 0x1ada21dc4bf0ef1 0x1a1c2774513889e 0x172e363867c89df))) (q (q (w 0x1a2121c7550485 0x12b4301406984ba 0x81627b82048c07 0x141a027c451009d) (w 0x70c1c38317062a 0x7440bf87430436 0xe2c21287d1000e 0x8ac25684d90966)) (q (w 0xa64057823107be 0x9e0e78026800f 0x90a0bfc141040d 0x50c03441cf84ae) (w 0x656143819480d3 0x61e34281870c25 0x1a620e8c3ff0acd 0x59c1424207857a)))) (q (q (q (w 0x136c263871a8487 0xc5614382bd89ae 0x12a426381710385 0xd424a4171832a) (w 0x12842568252806b 0x20436484ec862f 0x1c6420c40818902 0x81c07844258572)) (q (w 0x125627984c30b3e 0x4ba19bc3370cdd 0x6a40dc412f81f2 0xb2c16481f103e6) (w 0xb1424441a98276 0xdb402e41f1880e 0xb2e1e085b080bb 0x1acc11a86db09c9))) (q (q (w 0xd443fa43c187ce 0x122615283c086a3 0xaea171c30b05c5 0x82627980f10412) (w 0x826104816b048d 0x11cc129829d09c9 0x2cc22083b50962 0x12fc359839505f2)) (q (w 0x35c295424787ce 0x11062bb8494876b 0x3c009800b05cd 0x125625484d685cf) (w 0xcee287833b0725 0x2de19d80b70729 0x11ea0aec4b302b9 0xfa19dc3c907b6))))) (q (q (q (q (w 0xf9c00c403f809a 0x18dc374401987c6 0x18dc2b544ed87c6 0x127227bc3e307ce) (w 0x52c10b868b08fe 0x127610b85868297 0x7fe16b81ff0395 0xcaa283c5950c49)) (q (w 0x113c38e851308da 0x131426d8495097e 0xf9c301449589ae 0xdb40d5872a8b0f) (w 0x1c0c07085350166 0x6ae2db844f0ae6 0x58c20687310b69 0x130c2ff865a8b2b))) (q (q (w 0x135c0e984d28b3f 0xefc2cf85b50b0e 0x384059872b0b2a 0x99c0d5856f0b4a) (w 0x113c0a541ab858e 0x152c2d0836d0297 0x14d22cac72501e2 0x103c1a785730296)) (q (w 0x16e4381859507ce 0x1c3c345414b8356 0xefc22784950522 0x13b4070840d0166) (w 0xe3c0a5856f0b4e 0xc3c0e0414b8356 0x98c38181c18a6e 0x52c2e885a50aee)))) (q (q (q (w 0x4ec2dc414b8356 0x341ef85208357 0x82a24ac0110012 0x14fc14982d70a76) (w 0x82e24a83df055e 0xa4c18a820105ad 0x127400a4495855e 0x12540088009001a)) (q (w 0x4d40d5820b055e 0x98c0e041ab8272 0x4e40d585d10aee 0x141a0a5c14b0276) (w 0xefc1ef85eb02c6 0x12b423787388357 0x12fc298824d0536 0x161c2cd41c184ce))) (q (q (w 0x11bc26c420b895a 0x93a24ac72b050e 0x125224ec16902ce 0x1cac0dd81ab0416) (w 0x2cc13384bf093a 0x161c24a41ab81c2 0x52c27f81aa8417 0x82c2fb41ab8b6e)) (q (w 0x1cac0e081bb0586 0x17ac1ef857b04ce 0xa1c0ae838a8383 0x184056811505de) (w 0x70406b80d10a46 0x14e42f5857b07be 0x4e409d813504ce 0x664185803e82bb)))))) (q (q (q (q (q (w 0x6ac27f815c807f 0x13fc2d3415d8296 0x4ec0ae87588383 0x52e2a9814b0356) (w 0xf520aec1450ae1 0x11c29a814d0c7e 0x168c2e183af01ce 0x16a20d5c14b0b7e)) (q (w 0x18c08a80ad007e 0x1cac29a86950536 0x16e42e1813707a2 0x52c059849d0b7e) (w 0x12fc0d5813504ce 0xc4e1d78312892b 0x13b603080ad0229 0xdac20a83e30729))) (q (q (w 0x170c29a83d1075e 0x125407180470b7e 0x12560d581350296 0x454056803f0a35) (w 0x1cac34a829b00c6 0x1e201fc3d10ade 0xa6e07c811d06b2 0x1840568041021a)) (q (w 0xfc05987bd01c6 0x16bc09b83d10a66 0x52c24a85ab0b4e 0xfe0d5813504ce) (w 0x14dc32f83d10625 0x175c2ed85d1026e 0x52c0d58135007e 0x6ae0378132807f)))) (q (q (q (w 0x1134356435987ee 0x65c18b4495883e 0x72e16b84d70396 0xc5a283c14b0b85) (w 0x72e26b81cb02ce 0x72a18bc3af07a9 0xf4405982af0526 0xc4c29a41cb8a02)) (q (w 0xf440e580e3008e 0x141c0a785a30a02 0xc3a071c03f0b7e 0x1be416d41cb858e) (w 0x4d419c42db85aa 0xf4428081cb05b6 0x15dc2eb82630bb6 0x154c0a5803f01c6))) (q (q (w 0x38e0ef81c2807f 0x52e0c986df0ca5 0x46e0b9811b0825 0x8842fd802505c5) (w 0x194a0e5c4b10966 0x103c1a786a70d9a 0x170c2e7813b07ce 0x16e410481930ae6)) (q (w 0x170c12385ce83bf 0x77c0c984f30443 0x15cc0a541df807e 0xf4427e811b09fa) (w 0x52e0ef803f0b7e 0x77e03081450535 0x52e01f84530295 0x81214dc0b307ad))))) (q (q (q (q (w 0x12fc12d87110556 0x1b040c98220840b 0x96c3888453040a 0x52e01f84bf0296) (w 0x12dc27a83f9030d 0x52c2db41878986 0x4d427e81728297 0x94a0b9c55d07a2)) (q (w 0x72c164829d0236 0x114438e8279075e 0x64c25f854f09fa 0x5cc2ae83d10aaa) (w 0x52c2ab803f0296 0x64c22982468237 0x15ac104855482e7 0x46c2b0855502e6))) (q (q (w 0x1b0208dc14b007e 0x13dc1ca41cb8a9e 0x46c14d81cb0ac2 0xfc0a585550326) (w 0x11cc29287c6807f 0x46e05c866509c2 0x1f3c2e183d9030d 0xc5a0a5c5730172)) (q (w 0x641ca41878a02 0x38409a81870b86 0x16fc16380b9085e 0x52c3cb85ce830f) (w 0x61c2dc414b8172 0x1b9201fc03f0296 0x2e41ca414b8136 0x12220c9c3e7030f)))) (q (q (q (w 0xfc2a941cb88a2 0x8161ef8690807f 0x10ec257843f08f1 0x12fc228804f062a) (w 0x1c141cc404f87be 0x8263b984a9095a 0x88625583af0e4d 0xcac007801305c1)) (q (w 0xc52123c2f705e6 0xb2214dc167032e 0xb7c1c942ab8276 0x82e059820a8593) (w 0x7fa110c22109ad 0x4540ea81eb054e 0x14542dd41d58526 0x13c23f82bf04ce))) (q (q (w 0x2441ef83150536 0x16dc2b985bf007e 0x65c1058672809f 0x168c0d4829d036e) (w 0xf9c1ef817304ce 0x16fc2dc804f0c7e 0x13e2db85730b92 0x160c26b81d502b5)) (q (w 0xf7c149850102ae 0x56e2b985bf0122 0xf7c26b829b0411 0x56c2e180190526) (w 0x16dc02782c709fe 0x6601f842f0b7e 0xf7c26283730da9 0xa94227811a809f))))))) (q (q (q (q (q (q (w 0x88208dc0190b72 0x170c1e884ff0526 0x46c2df80910326 0xaa200cc03f0032) (w 0xfe0a982cf0dce 0x101c08dc3db0b8d 0x1ebc3cf861307fe 0x130c2b984f301e2)) (q (w 0x642e785bf096e 0x3c61e4811a8033 0x154a08dc1410dc5 0x1ac03c40198032) (w 0x56e19a838a80f3 0x136c263846f090d 0x15fc102417389ae 0x15ec261879b08be))) (q (q (w 0x50c0b941a98cd2 0x5ce2d0829307be 0x6de109825d05a5 0x12b412e816f0451) (w 0x9740db815f0552 0x12d20afc28d0426 0x5a40b5832b06e6 0x19542628246836f)) (q (w 0xf242b341d58f62 0x7fe203857e83d7 0xb92104c68b0579 0x9c2e1420b8656) (w 0x91e01385c48443 0xe1c07683750f6d 0x6a40b985f684bb 0xec4288825c82e7)))) (q (q (q (w 0x31405f82e08353 0x14441d881a9071a 0x1cfc0ff8206817f 0xcfc17f41ff8986) (w 0x8d4359843103b2 0x19cc15280bd09ca 0xf7c05f40bd87ce 0x28c0d440bf8146)) (q (w 0x115429341a9827e 0x19dc233828d0522 0x76414c85b883b3 0x76612383df0cee) (w 0xb341a781ef0935 0x1fe42e74207881e 0x199c06c425d82a2 0x11cc103813b0aa6))) (q (q (w 0x1ec4255846709be 0x9741f3867704f2 0x91c0ec83df004e 0x76610181c281b3) (w 0x1bfa06cc0d90441 0x1d0c2b942078082 0x9761d883888443 0xa4620481c101b1)) (q (w 0x6a61ca80b30351 0x17b214dc3df0ef5 0xa9e20480d909fe 0x192a15ec3e70ec5) (w 0x7dc30a42cf88ba 0x2de05b847685a7 0xf7c05782990e0d 0xf9c2c881a885b7))))) (q (q (q (q (w 0x102406c84f30c86 0xb4c2a241a987be 0xb6c3a7814102da 0xb1c2e280af0532) (w 0x16c415381a90ac6 0x6640bb851c85a7 0x3d412984170386 0x44c08c811701ee)) (q (w 0x1d3c25f8219003e 0x2bc14c82db0bba 0xb4c1658019017a 0xa9c16381a907be) (w 0x36427986430b22 0x13fc06c401f8812 0x5b410341138812 0x11542718499063e))) (q (q (w 0xe4c23982f905da 0x103c1a7809307d6 0x17c41f3833d081a 0x13fc233875b0ec6) (w 0xa4400f840901b2 0x466051838c822f 0xaf419641a98762 0x45e20480d9022e)) (q (w 0x13fc23385e70bdd 0xa4408b84470892 0x45e00f840901b2 0x81e1b083550c99) (w 0xbb41d883df0231 0x4243ce4119803e 0x12a423c819509b2 0x11541b68109884e)))) (q (q (q (w 0xbb42bd85d108ce 0x1c2dc419587be 0x14e40ca823304ca 0x46408985570272) (w 0x44e08b8135003e 0x24411380e70aa5 0x12a423c804109b2 0x11542718427063e)) (q (w 0x119c1c982f905da 0x103c1a7840d077e 0x181a08bc119003e 0x11542138479015e) (w 0xf9c23383df05da 0x155208bc01f022e 0xbb422a836d0212 0x13cc233856b017a))) (q (q (w 0x4f4296854f026a 0x36408c813b07be 0x44c08b801f0812 0x36612c85ca803f) (w 0x1fb2084c00f05c9 0xf7c0a8411389fe 0xd0c21c81d4822f 0x84c0898497069e)) (q (w 0x44e233845709fe 0x2fa08cc4f302e5 0x4fc33882610ae6 0x70a05fc01f0d12) (w 0xdcc1de80fb0b3e 0x15dc04086790792 0x1e6c22d841b0afe 0x462040c4c309e6)))))) (q (q (q (q (q (w 0x7fc0e840fb89ba 0x153c279879b0d1e 0x2fc2a9840d077e 0x1a3c0ff81ea8233) (w 0xf8c2a784f30f36 0x46605f85530232 0x8cc00e852f0001 0x15cc1024173802e)) (q (w 0x130c279857f004e 0x394015817307c6 0x3ec08c80b90f9e 0x4ec14d85528233) (w 0x3ee05f80fb0232 0x1a08cc4ff02bd 0x7c0cf85530aa2 0x1a42e74007817e))) (q (q (w 0xe541f385a10bee 0x1c05c80e10122 0x1a20afc0fb003e 0x61c0034069815e) (w 0x1ac103807e82e7 0x844276852b0096 0xa4c1ef814b009e 0xf8c1f385f70a96)) (q (w 0x4d4003813902e6 0x1e07d801f02be 0xe4c21881cb0ac9 0xf9c152823509ca) (w 0x1c07d801f0ad6 0x1a7c321404b817e 0x2441ef85cf0532 0x12c05c87cf0a8e)))) (q (q (q (w 0x1e00f80fb000e 0x116c10486a70301 0xefc08984ff0426 0x12e207840d069e) (w 0x95c14b86dd0509 0x7a027c4bb0432 0x154c00385550d3a 0x12c00f407f817e)) (q (w 0x16e42b980070b6e 0x1e6c14080808097 0x206003801f09e6 0xffc25a800b0211) (w 0x120c0db81c304da 0xa7434284e9068e 0x9e41a582ab0dd6 0x1e6c3b781510b3e))) (q (q (w 0x1fc05f801909e6 0xefc04084bb0986 0x5c2025c04b081a 0x15cc2e286610e2a) (w 0x116c04983eb08e6 0x10341df840f069e 0xb24196833d0b6e 0x7c02582cf0b9e)) (q (w 0x1c308404b800e 0x12e02583e707c6 0x1082040c3090ba1 0x142c26b83810696) (w 0x86433d804f0456 0x130c279808104ae 0x20614d804a809f 0x7c2bb81190ba1))))) (q (q (q (q (w 0x12a05fc04b000e 0x2fe05f801f0d3a 0x2bc14c869f0bb9 0x12c20683bf000e) (w 0x90c12440fb803e 0x9e4155829d0d36 0x142c28e410984ae 0x123424881b30322)) (q (w 0x39c26b84d90082 0x24404e816f0bf2 0x4241d386d10e86 0x3ec073c25704ee) (w 0x10341ca83bf0166 0x12c03f801f017e 0x14f404e852a817f 0x17942fb8277039e))) (q (q (w 0x1164356404f809e 0x44e06883b481f7 0x5bc19482b90d61 0xe9c368864d013a) (w 0x39c08483c907b6 0x179412b82770226 0xf9c02780810b42 0x1fc003801f017e)) (q (w 0x177a027c42f0096 0x1c025804f0882 0xfac0ed80b68103 0x13c2f0809304f6) (w 0xcb4206840f067a 0x1fc00380810bca 0xf9c22085e48103 0x12c00385df0102)))) (q (q (q (w 0x7c025869d009e 0x182437682dc8103 0x13c04082df003a 0x7e2025c01f0096) (w 0x16040bf82a90eb2 0x14dc1ef84ed0296 0x7c2bb85d1061e 0x4e409d8135000e)) (q (w 0x1a8a003c07f0096 0x13e09a825b0526 0x1802040c13500b9 0x14c1c8817f091e) (w 0xc54056809b0a46 0xf7c10a80810dc6 0x7c027857b0a72 0x12c09c813b026a))) (q (q (w 0x15aa003c00700fe 0x109a00fc555017a 0x13f4123404b88f2 0x14e00385c2809f) (w 0x119c17684550095 0xf7c00380af0c6a 0x115401a404b80a6 0xda4123846705da)) (q (w 0xe3c02584fd075e 0x12e1b986d6806b 0x2a029c0d704a5 0x18d203fc35306be) (w 0x14a003c04f000e 0x1134336404f8332 0x1e0038035083e 0x1cb201ac13d0ddd)))))))) (q (q (q (q (q (q (q (w 0x37428c405388fa 0x1aac1cf408181aa 0xee41d283c90102 0x13042cb808f0e76) (w 0x191c30f863d06e2 0x2062f085c90c5a 0x1882049c20f0385 0xf4129409b878a)) (q (w 0x2760038520807b 0x16fa04dc3ed0135 0xf2c02540ad800e 0x2de17686d88097) (w 0x5e072801701c1 0x14e25e830300a5 0x186205ec2990a51 0x2b42e040bf800e))) (q (q (w 0x35615284e0815b 0x15cc0fd80bd045d 0x24008816502d2 0x1c3205ec54f001a) (w 0x1ab206ec4c309e6 0x39e0b5816508aa 0x4262b9828d0441 0x5940b480af0459)) (q (w 0x46606d84248227 0x10720a5c3bf0ee1 0x32c2be41518432 0x2ec00040c18182) (w 0x1e200ec233003a 0x134411540bb809a 0xe40cd40cb895a 0xf741e5800a8073)))) (q (q (q (w 0x5ae1ba879882bf 0x8320b8c3c30f71 0xf2c1c34173837a 0x6061e9857882ff) (w 0x65635583010015 0x9fa04fc09f01d9 0x1a0c0a186590402 0x80434587128333)) (q (w 0x6de23486748367 0xe8a0e5c1ef0931 0x19d20e7c0db0982 0x13fc0d941d188d6) (w 0x23c17d80f08367 0x1eda047c5bf015a 0x12e428240ad80b2 0x1712078c4810802))) (q (q (w 0x112c029408f811e 0x4660a0811880a7 0x1cba0eac13b0f55 0xf2c37b40a7814e) (w 0x1e143ce809283b7 0x1ac03e409380c2 0x23e04785cc83d7 0x38e13581c901c5)) (q (w 0x1af20e4c3610175 0x17f20fcc35107da 0x1eea0fdc4bf0616 0x1aba0ffc44d083e) (w 0x10ec35e81c306f6 0x80625f859d0a26 0x864115823f0d71 0x8642348200840b))))) (q (q (q (q (w 0x107c0fd82f10a52 0x94a0ffc1ff089a 0x12fc0cb818f03d2 0xd143948012831f) (w 0xdec20f85e903d3 0x9ac11e822a8403 0x144c00942078432 0x82621584290666)) (q (w 0x12fc046871f0446 0xde41ba84ab083e 0x10f2045c37b0116 0x21c04582070402) (w 0x10f2043c41f097e 0x12d426685e903d2 0x12fc20f8219010e 0x1c7c11282088117))) (q (q (w 0x9c404582050106 0x12d4139826f099a 0x86420f84bf010e 0x74c04c822e810f) (w 0x65c0e181790852 0x21c0088219083e 0x70c11286048117 0x864041818f049e)) (q (w 0x107c04580870022 0x74c1174083897e 0x63a045c1790852 0x20c04581c301a2) (w 0x86420f8011010e 0x148420f81fa8107 0x20e20f82f10106 0xbb4213846703fd)))) (q (q (q (w 0x20e226841f0106 0x13a043c4cb08c1 0x864133404f897e 0x742045c2530492) (w 0x1a341fa408d85da 0xf6414c814506ae 0x6427e80070136 0x1154214401981be)) (q (w 0xb400e409b88ce 0x1f1c32b823b002e 0x33c060401d8172 0x3060a68358805b) (w 0x21a0a6c4ff0809 0x7e420a40878952 0x65e17581b6831f 0x6de1e383ed0da5))) (q (q (w 0x7220e8c0a50c19 0xdbc3c841c980ca 0x7a6003861c83a7 0x1c2d541f98c56) (w 0x16404f41fb8b66 0x7fe1e987d8813f 0x80607c83c70779 0x8161b983c30f81)) (q (w 0x13ac103c48b09e1 0xa741f183e70c9e 0x1b842548237072a 0x5d422c80b701f6) (w 0xbb411c81850b66 0x188c31c86410b9a 0x16cc0ba81ae816f 0x60c2ce81850c82)))))) (q (q (q (q (q (w 0x21c3b540fb8886 0xf8c17c80fb0c8a 0x14bc0df83970306 0x173400084ef0886) (w 0x2e42ce860f038a 0xa8c14e86470372 0x622043c5f5053e 0x142422181a1016e)) (q (w 0xa8c242849f000a 0xac04382cd053e 0x193c00b80e50082 0x2e411b80e10f2e) (w 0x4ec20486470c1e 0x50402e40058bea 0x15242ce85cd09de 0x7140f981f50b66))) (q (q (w 0xac04382cd000a 0x193c07280170082 0x4ec3cb823701c2 0x16f2002c0b90bea) (w 0xffc275401780b2 0x12cc37d402b8992 0x106079850d014e 0x1f2c25b85590c9d)) (q (w 0x178c29483b7043a 0x20c17880b10f72 0xbe4176841f0b3a 0xf2c03d405986e6) (w 0x16602c817d0046 0xff41d181cf0071 0xe2201cc377097a 0x1af429483730046)))) (q (q (q (w 0xc9419083530616 0x12541d8802f002e 0x1f2a011c19705da 0x1af410f84cd06e6) (w 0x12fc21d85130386 0x65c046841f0b3a 0xbac1af831e80bb 0x66c01980390d7a)) (q (w 0x17602e86228073 0x79c02984bd0071 0xeea01cc05d083e 0x64c31c4087888a) (w 0x2e404386bd040a 0x188c01181970ad2 0x1742f180390c62 0x18e201cc2690c9e))) (q (q (w 0x1af4102837300b2 0x23401181970ad2 0xc2c3188623092a 0x8e01c83070606) (w 0xe6054804101dd 0x2a40768003002d 0xbe403f831c8007 0x7943188373072e)) (q (w 0x3a428680c905de 0x4fc01c80030166 0xaa2001c6230762 0x83c0ec401782f2) (w 0x1061d781fe8073 0x5ca02cc4ff0a05 0x176109828d0366 0x1a2043c28d011d))))) (q (q (q (q (w 0x178a034c0070b3a 0x5c39b408d8ea2 0xe3c14580af0462 0x5e411840178b3a) (w 0x29e15982a90c92 0x15a400b860b0c61 0x5e046829d0006 0x1b3a011c44d0045)) (q (w 0x2a61c78737015e 0x2c62ce820d05a1 0x4d40a986cb0a91 0x2bc115821b0162) (w 0x2a431880b90516 0xc2b485b3002e 0x1b3c3184017811a 0x2bc058c0b90153))) (q (q (w 0x15a438080030ad2 0x1cda05bc6390006 0x2dc09c80470fd2 0xc2b486390a92) (w 0x2c605880e4816f 0x195c0c284430001 0x1b3c01186310c8a 0x183c05a80b1008a)) (q (w 0x61c05440018b66 0x8e0018569015e 0x190401183e70151 0x2dc10b82d70ec6) (w 0x50c057828b058e 0x8e2d9808d0c72 0x11614e81850469 0x1cda054c59d0551)))) (q (q (q (w 0x15a40578001003a 0xdc43b440018006 0xd3c1a0840b0c62 0x47c09186bd007e) (w 0x76c1df83dd024e 0x152403181150216 0xadc32780010272 0xa7402280a90c8a)) (q (w 0x167431c81430046 0xc2b485b3011a 0x6057828b002e 0xebc1ae86a9031d) (w 0x2bc08780f907a6 0xa2c00083d302ae 0x4c4080879c8003 0x36200ec06d0282))) (q (q (w 0x143c17e4023894a 0x1161f68200807f 0xc6a046c3cf05d1 0x15401440a9860a) (w 0x2d620181ce8163 0x2de01980310491 0x5a046c3af0119 0x1a84318862300d2)) (q (w 0x15a200bc08f04aa 0x5dc0e840038006 0xa3402e877c80d3 0x95400b810909fe) (w 0x2fc3134017811e 0x50c29d805880bb 0x162202cc293055e 0x340b3809d0eba))))))) (q (q (q (q (q (q (w 0x16400881690012 0xffc0974059855e 0x2fe3438114813b 0x3661e683e107e9) (w 0x1d32072c0ab07c9 0xdcc0bf40e98192 0x1b4162813081df 0x42c03184ee81e7)) (q (w 0x2c10540fb81e6 0x2141704109801e 0x961c28025077a 0xad2042c28b011d) (w 0x52c047411f84de 0x49e20384708247 0x16b2097c4070355 0xc04074413183f6))) (q (q (w 0x3a62d583b10262 0x1d2c1cd80d30a35 0xc042d583a50e76 0x4c60fd85ad0806) (w 0x16409882630331 0xb1c2b785b30382 0x1d2c012405981d2 0x7b423d84c507fa)) (q (w 0x16b41b883a50772 0x15bc2d981fb0676 0x23a012c0590b56 0x1fc42744059815e) (w 0x87404740e98906 0x2be05780be8263 0x13fc00c81590ab9 0x7ec14e82b0817f)))) (q (q (q (w 0x157405c851f046e 0x187427f829302b2 0x1740a783d9017e 0x52205cc38f0326) (w 0x2e42f580d50862 0x17205cc61d0f8e 0x2e41c781930032 0x2e612f808e8033)) (q (w 0x23a05fc36307e9 0x5dc04740d5852a 0x50e0b7808e8283 0x23a0a4c229011d) (w 0x944047414b845a 0x54e328808e829f 0x23a0abc22b011d 0x8bc04741598512))) (q (q (w 0x5be32e808e82d3 0x23a055c0ab011d 0x25404740998132 0x296052808e812b) (w 0x23a0b9c225011d 0x95c047417784c2 0x5fe12c808e82fb 0x23a0c3c219011d)) (q (w 0xa0c04741898436 0x5d60ba808e831f 0x23a0bcc179011d 0x88c047417b82f6) (w 0x66614c808e832f 0x23a0cdc697011d 0x1a1c04741a18da2 0x6be385808e8357))))) (q (q (q (q (w 0x23a0d9c4cf011d 0x1c8c04741b9839a 0x6f60de808e837f 0x23a0e0c5d5011d) (w 0x1a9404741c58e9e 0x73e1d9808e839b 0x23a0ecc67f011d 0x1cec04741db84fa)) (q (w 0x79e1d5808e83cb 0x23a0f6c3a1011d 0xfc404741f38a2e 0x9e013808e83eb) (w 0x23a0f0c1e1011d 0x15d404741fb8582 0x8062e9808e83ff 0x23a102c58f011d))) (q (q (w 0x13bc04742098be6 0x846285808e8417 0x23a050c0a1011d 0x44c047421585e2) (w 0x85e306808e8227 0x23a0a8c151011d 0x5ac04740cb8196 0x20e041808e82d7)) (q (w 0x23a0e8c1d1011d 0x8c04740038006 0x29e053808e8047 0x23a034c069011d) (w 0x404740e581ca 0x3ee07d808e8003 0x23a10cc73d011d 0x3442be408f815e)))) (q (q (q (w 0x1bd410540af81ae 0x63c0b4421b8356 0x3cc0d541898312 0x5141b140f381f6) (w 0x6dc1fc80be81f7 0xfec27340bf89f2 0x5320c7c4b90992 0x129c0a54087810e)) (q (w 0xbac2348462829b 0xeb406680ec836f 0x5d4216405180a2 0x4c40ab40cd88b2) (w 0x28e051825c81db 0x2b41d884550649 0x2b6176802f01ce 0xdcc19783530211))) (q (q (w 0xbb40d480ad005e 0xd4c054402f8146 0x85419440a3801e 0x3bc25781090146) (w 0x39c02c86a90712 0x28e176816b08aa 0x1194025840b0a95 0x15aa054c1390a82)) (q (w 0x157c2b3804b0816 0xe9401784110152 0x2b602c87b88153 0x3c00982e50245) (w 0x2b41a9835f00fe 0xbb407380a9077e 0xd7c1b6834f0146 0x17431c407f86a6)))))) (q (q (q (q (q (w 0x1fc054c3a500bb 0x1b0a03fc0a3075e 0x94a056c02b0916 0xc618f80330062) (w 0xd3413a80730385 0xf2039c481080e 0x5e4216403b8076 0xebc054403d88d6)) (q (w 0x64c2b440a98146 0x18c401784670152 0x3be23380a3074a 0x10d2066c2ed019a) (w 0x11240c281a50de6 0x1912084c5ad0c56 0x151c2d341238a3e 0x15a40038123004a))) (q (q (w 0x5b40668109000e 0xbb40778675085a 0x28c1d28455005e 0x81c16c402580fe) (w 0x3362da81270d8a 0xbc2b480010009 0x1dfa000c0070152 0x45c31840058946)) (q (w 0x28c1d280250c66 0x12000c00101df 0x1b12002c481080e 0xbb400086bf01ce) (w 0x2b41734005800a 0x11541be842d000a 0x1afc36284a90946 0x5d407382ed0002)))) (q (q (q (w 0x1c012864f0002 0x5d4356400581de 0x622a8001000a 0x1631881630be9) (w 0xe942ec80070bc5 0x15a2012c0a30002 0x1632783bf000a 0x10cc0d184730395)) (q (w 0x2bc15c808b0306 0x5ec2d684a30892 0x1c0fc842702da 0x79c002846709c6) (w 0x39c0128083002e 0x2a403f83a5005e 0x115401e80a30706 0xec294400585da))) (q (q (w 0xedc35e847500e6 0x28c1bf8151042a 0x115401e82bb030e 0x45c25d80e705da) (w 0x1ce234807f000a 0x10341f1810701e5 0xd42b485490276 0x3340e282790206)) (q (w 0x137403984a90846 0x39c01e80170976 0x1408b838303ce 0x115405180a9077e) (w 0x17d423482ed005e 0xbe0028117002e 0xf741e581f105cd 0xbc21384a90416))))) (q (q (q (q (w 0x39c1768455007a 0x178a017c0050976 0x14000802f022e 0xae401d80308003) (w 0x854252837505ca 0x1fc073847900f6 0xbb422a803d0002 0x602c8025030e)) (q (w 0xda40c040058b62 0xbe27c83ee804b 0xd6a018c14102d1 0x45201ac1f300c2) (w 0x136a01dc0610156 0x16aa01ec4fd0332 0x1c2ae4005800a 0x84400240738ad2))) (q (q (w 0xd5c0db862e80f7 0xf643d884a9098a 0x1203fc14509fa 0x12c40ab408b836a) (w 0x2b60ba80048147 0x2be04a81310295 0x742034c15900d1 0x25407640cd82f6)) (q (w 0x33e06781e0812b 0x1474062c0c509a9 0x17a073c0b9028e 0x59405c81430426) (w 0x124421340ed842e 0xb8402f82d50926 0x39c0628179014e 0x59405c80a3028e)))) (q (q (q (w 0x25605c8095042e 0x17c05c81bd0419 0x2e404a8069019a 0x21410b816501da) (w 0x6c4002405f8d12 0x92c0c581aa80d3 0x2160be81870c76 0x62c0ee81c100ed)) (q (w 0x764030820b00da 0x344104855b029e 0x61c335824b01ae 0x1f204ac2c30976) (w 0x23c03681dd06ce 0x1942ae807d87ba 0x94c04e812f0ace 0xb0c05e84bb030e))) (q (q (w 0x18402a8076811f 0x57c09040a380da 0x65c01440a7880e 0x159c08a82f500aa) (w 0x12c01a806102be 0x344104855b0aba 0x14b404a808f01ae 0x2f409a813d0366)) (q (w 0x35c020855a8053 0xa42b0855d01a2 0x7fc0ce825280ab 0x61c1fc82c300aa) (w 0xa42b084bb026a 0x61c2c540298366 0x1540be866a80ab 0x1f430c4055830e)))))))))) (q (q (q (w 0x274097816100ca 0x16342a182c3012e 0x4dc09a818700aa 0x28a02ac0290276) (w 0x6ac018407d83e6 0x16340c3807d0416 0x1f62a182ad0156 0x5541b783d3017d)) (q (w 0x23e1618015005e 0xbc07d802b0015 0x34404783f909f2 0x1f425d82c301ae) (w 0xa409b813b00aa 0xae2c98029826a 0xd4049836702c1 0x1dac07984cb023a))) (q (w 0x2ac30c804b014e 0x150c2c682ad00c2 0xb0c09a81370276 0x20c2b180290056) (w 0x17c1b30052 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1876181),(1,2064408),(2,1376296),(3,16980287575),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(11,1581239),(12,9335007334242862948377),(14,8191291221915823628433),(15,76773504844972258383896600),(17,950360136958001300),(18,123709958037664),(19,17181941973),(20,1148544361098125345),(21,1148541612319055905),(22,824242854582845526),(23,1148518520427388961),(24,846774598091571333),(28,102266460979345),(29,990895282853126277),(30,139104060448988),(31,1824005133320118278),(32,15101239429),(33,3837386660635610390535),(34,137454054760658),(36,1013431976379072662),(39,1040435979809603719),(40,968361891083747463),(41,127008962699471),(44,1745045),(45,6789122479188201341073),(46,15034138720),(47,1581209),(52,8560118003803140194344),(57,10201260056),(58,113260906021007),(60,7674566190327542120583),(61,125906699345960),(63,1139536614907363414),(64,7181353014),(65,15504023735),(66,1107989974622855337),(67,139103590424738),(68,1013411083510292628),(69,8560118009300698333224),(70,123709353992340),(75,1148518522240155798),(76,1220755),(77,139103590695076),(78,1148538314254712982),(79,972865490711134341),(80,828757999954968729),(82,10268876933),(84,15369674848),(85,1220741),(86,15369281576),(87,101166076862611),(88,882795696851394693),(90,968389382498730167),(91,855785096552194183),(93,936836693155217543),(94,1335320),(96,1013423728363749521),(97,7932955736241568268438),(101,1157564209300963476),(103,1108003718115483801),(106,1548461),(108,139103053709518),(110,140204712960188),(113,105016045478050),(114,14228299910),(116,77380661420849021664755887),(120,140204712845519),(130,7674638250120938897544),(137,14295695523),(140,8191322743263783567505),(141,9335043388883439091857),(143,1144052860663316669),(151,9408771827179080302737),(160,11611185285),(161,11611218085),(164,103366442500260),(166,135802035404948),(167,12349448325),(169,1107989974287310998),(171,103366442500244),(173,8117526774615312072845),(174,1013431976714739857),(176,1008926177124515936),(177,4685909894469454929945),(180,103366039732372),(183,103364831633548),(184,1013430326977396884),(185,12416491669),(187,12416524441),(188,15369347237),(190,12416639145),(191,12416639129),(192,1013431976244936864),(195,1499315),(196,12550701204),(199,1153061708313092311),(202,981902929958592674),(204,2072765),(205,139100570443924),(208,103366442541220),(213,12685000866),(215,103366442164357),(217,17114259609),(220,101167016550548),(223,1761427),(225,102266259734690),(226,7084396493404397306004),(228,112710680453255),(230,959367887646474402),(231,68010194880083210926358676),(233,8301823051074750234764),(234,4685909879624235933721),(236,125906430869637),(237,17114833125),(239,8301732974134400450693),(240,1107986125392388246),(242,14430150789),(244,139103656788055),(245,7674638256168252833927),(246,101167352021140),(250,16980418785),(253,125906363555973),(256,16980041881),(258,16980590817),(260,83572884029464),(261,140199410892962),(268,120960776315090),(269,77077138351540448433176721),(292,855785096552431766),(323,139100905914530),(327,609126650177158998776142250116),(336,69826370871355),(348,105015642783906),(368,887298196832829572),(370,950348591616016516),(371,124809201172684),(390,999917878962151559),(401,1044953874766020741),(403,1139532215585275928),(404,932334193106534532),(405,119860593524899),(411,9445881522749269713084),(420,292768063391211537),(427,1139534415548506272),(446,15369609380),(461,999917878962077846),(480,70126220505421030774784055),(500,69825901371471),(506,119860996194508),(523,1040432131183337622),(524,67102135280663800927486102),(562,981897982155816976),(570,14295687315),(590,1107986675685154966),(637,14905446628855839596585),(654,125354124558468),(656,116558031536260),(675,572004985794387993),(678,572013781887410217),(685,684627416702812184),(691,981897982155882520),(694,1013430876867526816),(716,1008886589873487968),(768,9335115471767049961634),(817,1941716),(832,4361173682034490242070852326752391),(836,1253525),(841,945856537129287827),(858,16980336855),(883,7674638263316085088398),(907,74355727132375417770549383),(912,139104060399804),(942,968378385771675814),(947,108312969494662),(950,118761685901447),(962,7674638256168252850309),(974,936844940499099788),(985,7010591510958125006983),(996,15101255815),(1010,1139538264443338916),(1019,1013431976446263501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2644774,get4 s2644774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2644774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x86c2b383dd0ab9 0x82409e852d025e 0xd609a809d0ac2 0xec0a083310161) (w 0x5840b785990156 0x4ec2a1812f00c6 0x82c0d58035026e 0x105c04b809d02ce)) (q (w 0x61c01582c3009e 0x6cc014802f026a 0x5fc34480888053 0x2dc0dc82b88057) (w 0x784050402f830e 0x294075801b029a 0x37c05e817f026a 0x1a4c2cc401b818e))) (q (q (w 0x1a240758023005e 0x4d406f80bd02fe 0xae00d80c70056 0x5201ac17f00b5) (w 0x8c01a802f0d26 0xac09e868901d6 0x37c05e817f026a 0x1eca00dc01b018e)) (q (w 0x53415f876701ae 0x44c0e684750716 0x12940c383d300b2 0x8c0cd86228047) (w 0xbe06b80e48057 0x1e201ac0730abd 0x4ac00780fd06ca 0x11412280330182)))) (q (q (q (w 0x11603584a50942 0xae4031836b0175 0x4dc29f80450492 0xbc0728035001a) (w 0x4d426080230056 0x1c5c03c40238036 0x18c0b7852101ae 0xae0c3814f01aa)) (q (w 0x1840d781df0215 0x1143ce81aa808b 0x344072852100c2 0xac15c815301ae) (w 0x4d429f836b0b0a 0x6c01a81370046 0xafc04281ce8057 0x16408981cd02ae))) (q (q (w 0x8c0c3802b07a6 0x53c14780488057 0x6fc24e81530572 0x8c01580db07e6) (w 0x4ec2a14023830e 0x4f42b0402b8a5a 0x83c3404045826e 0x12e0c3855b0093)) (q (w 0x12c09d80490b31 0x54c15c814f00c6 0x130406d81bf093a 0x1140158135030e) (w 0x172024c01b0046 0x8c02480350276 0xdac3c240238036 0xc420c404980da))))) (q (q (q (q (w 0x78c104855b0356 0x6fc1f98133006e 0xc606d81870186 0x159c01d81c90ab5) (w 0x6640df8403064e 0x83c0eb40378d6a 0x2f408d817308de 0x12e03181bb0332)) (q (w 0x1b9c03b83190619 0x7140a081c70ab6 0xc9c037812d01fe 0xdc08c80630096) (w 0x5f409a80450056 0xd40df80db017a 0x6c16380030332 0x11bc01e402b8046))) (q (q (w 0xac01882b907b2 0x4d405e80350006 0x9c1fa401b8036 0x13f41ab84c508da) (w 0xf6409a8205007a 0x3d404c810e804f 0xbc035812a8057 0xbe087805901ca)) (q (w 0x16407280fd03d5 0x35c060800e8063 0xb941c58520806b 0x454032803505c2) (w 0x3e407b80390062 0xac01d836f005e 0x45401881108057 0xac15c8063041e)))) (q (q (q (w 0x90425a402b86de 0x47c095801305ca 0x404032800f05ce 0x74c02483f707da) (w 0xae4101801d00da 0xdbc0c380d50356 0xac1e98622803b 0x4d40118027003a)) (q (w 0xfdc012401d8052 0x840b884648047 0x47400a810d00ce 0x11d402c83d301ae) (w 0x434252815a8043 0x4a4092846504a6 0x1d4010802507da 0x8602c83d3030e))) (q (q (w 0x43c09582bf0355 0x3e40468464804b 0x1641e98135004a 0x52012c01b026e) (w 0x8401280d70082 0x7429f84750046 0x7600d8137026a 0x2340c083ed0655)) (q (w 0x572010c58500b2 0x16141e9802107ee 0x24006801506de 0x4dc09a801d0022) (w 0x2a430c40158036 0x4ec00a8635003b 0x130c19b40158036 0x861ef80d88037)))))) (q (q (q (q (q (w 0x12011c05901c9 0x115c00240258286 0xa60fe8004804f 0x12015c0570009) (w 0x634002402f82fa 0xd60c880048063 0x1201bc1770009 0x67c1324005835a)) (q (w 0x147400085208077 0xe8c188839c807b 0x11605681ec8083 0x134c143832f01d1) (w 0x6e261846d0036 0xcc0e180250115 0x2b421640258062 0x940024031804e))) (q (q (w 0x3c005803c804b 0xac01e400b8026 0x62401480250116 0x2bc01386890142) (w 0x15b2007c0ad006e 0x63c005401386d2 0x6e07884f30036 0x37400d8483050d)) (q (w 0x76c30d401b8972 0x17c2f540258c46 0xae069803c8053 0x44004800d0079) (w 0x3625684d88013 0xae40e1821f0499 0x27c01e40118012 0xf2c005403380a2)))) (q (q (q (w 0x24143403787ba 0x12e00483288093 0x1802027c0090329 0x2415c40518012) (w 0x15e00480e280ab 0x21a01cc0090071 0x2400740598012 0x26004801a801f)) (q (w 0x1d7200dc76d0095 0x13c05a404b80aa 0x1f941be84af0016 0x15601286248017) (w 0x13c1cd83230055 0x5143fb8013078e 0xda41d483f30f92 0x15c05b401388aa))) (q (q (w 0xd4017800500d2 0x6fc00d8036800b 0xca00dc3710432 0xeb4344813f037e) (w 0x430b402b8192 0x1572015c02b0067 0xae01580358002 0xa942a683c103d1)) (q (w 0x175c000862308aa 0x9400786250002 0x9400f802b0002 0xa2007c02b0002) (w 0x3e00780350002 0x94312827903a9 0x3840598040803f 0x2441df840d07c6))))) (q (q (q (q (w 0x12bc00f816909b2 0xc425184a90962 0x185c31186630fca 0x9c056813b0002) (w 0x7e00780010bae 0x175c01285470c49 0xe402681048053 0x14429f807106da)) (q (w 0x52401181790692 0x136400684c70196 0xa94000819909b6 0x9431286630c46) (w 0x153430e400d8002 0xa400f861700a6 0x3c00080250c4a 0xec311800d0042))) (q (q (w 0xb1c0008029003e 0x42eb800f01be 0x17ac02c8622801b 0xa006c00d0002) (w 0x4006861903ea 0x36006801c8007 0x6403f400f8026 0x188c00080250c4a)) (q (w 0x3c001800d0002 0xc00085d68007 0x76404c803c8007 0xc0178045030e) (w 0x2b403d8027000a 0x5e400840058006 0xb406780490342 0x13041c781fb02fe)))) (q (q (q (w 0x1c84005400d8006 0x13ea005c00308aa 0xa8421b83e9007e 0xdb422a849908e6) (w 0x68c0f781f70a7e 0x5e4021804b0306 0xe3c040818702da 0x187400284490466)) (q (w 0x3e00180830002 0x157400781990015 0x243128619001a 0x188c33181f50002) (w 0xa004c0330002 0x42ae86230402 0x69c023853e8017 0x12640b681ef0072))) (q (q (w 0x12a426384730136 0x1400084d909be 0xefc1a7819908aa 0x541f38163081e) (w 0x20c000861d0892 0x1862002c0050006 0x188c331800503ea 0x2c004800100aa)) (q (w 0x1400085ea800b 0x6a000c003002e 0x186a001c1e5074a 0x18a2001c0030002) (w 0x1902001c0030002 0x186c00180070002 0x2 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h60 h64 h78 h79 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2644774 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z1217 120),Z2425,Z4085⟩,⟨Z405,Z1530,(R u120 Z2840 120),Z405⟩,⟨(R u78 Z705 78),(R u100 Z1796 100),Z3306,(R u78 Z705 78)⟩,⟨Z934,Z2150,Z3992,Z934⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1277 121),Z2537,(R Z4119 u42 42)⟩,⟨(R u78 Z497 78),Z1557,(R u121 Z2935 121),(R u78 Z497 78)⟩,⟨(R u79 Z763 79),(R u100 Z1868 100),Z3756,(R u79 Z763 79)⟩,⟨Z995,Z2221,Z4016,Z995⟩⟩,⟨⟨Z141,Z1377,Z2644,(R (R Z4146 u50 50) u62 62)⟩,⟨Z541,Z1597,(R u121 Z3041 121),Z541⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1985 101),Z3908,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1069 85),(R (R (R Z2354 u14 14) u42 42) u62 62),(R Z4040 u26 26),(R u85 Z1069 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1434,(R u101 (R u85 Z2742 85) 101),(R u78 Z284 78)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z2050 100),Z3931,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1166 85),(R u78 Z2375 78),Z4059,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z1221 120),Z2435,Z4089⟩,⟨(R u65 Z443 65),Z1537,Z2852,(R u65 Z443 65)⟩,⟨(R u78 Z714 78),(R u100 Z1800 100),Z3325,(R u78 Z714 78)⟩,⟨Z959,(R Z2167 u122 122),Z3998,Z959⟩⟩,⟨⟨Z87,(R Z1336 u122 122),(R Z2589 u122 122),(R Z4125 u50 50)⟩,⟨Z501,(R u79 Z1582 79),(R u121 Z2939 121),Z501⟩,⟨(R u79 Z770 79),(R u101 Z1894 101),Z3854,(R u79 Z770 79)⟩,⟨Z1026,(R u100 Z2254 100),Z4021,Z1026⟩⟩,⟨⟨(R Z163 u36 36),Z1388,(R u60 Z2656 60),(R Z4159 u62 62)⟩,⟨(R u79 Z545 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3143 121),(R u79 Z545 79)⟩,⟨(R u79 Z810 79),(R u101 Z1999 101),(R Z3916 u62 62),(R u79 Z810 79)⟩,⟨(R u85 Z1104 85),Z2361,(R Z4044 u26 26),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1449 21),(R u120 Z2791 120),(R Z296 u69 69)⟩,⟨Z599,(R u100 Z1749 100),Z3259,Z599⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 (R u100 Z2054 100) 120),(R Z3938 u62 62),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1170 85),Z2390,Z4066,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1225,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4100 u62 62)⟩,⟨Z459,Z1541,(R u120 Z2900 120),Z459⟩,⟨(R u78 Z721 78),(R u100 Z1846 100),Z3517,(R u78 Z721 78)⟩,⟨Z970,Z2188,(R Z4002 u50 50),Z970⟩⟩,⟨⟨(R u65 Z116 65),(R Z1340 u122 122),Z2613,(R Z4131 u62 62)⟩,⟨Z505,Z1586,(R u121 Z2943 121),Z505⟩,⟨(R u79 Z774 79),(R u101 Z1936 101),Z3899,(R u79 Z774 79)⟩,⟨Z1039,(R u100 Z2264 100),(R Z4026 u50 50),Z1039⟩⟩,⟨⟨(R u100 Z176 100),Z1392,(R u120 Z2680 120),(R u100 Z176 100)⟩,⟨(R u79 Z550 79),Z1653,Z3188,(R u79 Z550 79)⟩,⟨(R u78 Z816 78),(R u100 Z2042 100),Z3922,(R u78 Z816 78)⟩,⟨(R u85 Z1109 85),Z2367,Z4050,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1488 85),Z2797,(R u79 Z343 79)⟩,⟨Z616,(R u100 Z1754 100),Z3263,Z616⟩,⟨Z922,(R u121 Z2093 121),(R Z3983 u26 26),Z922⟩,⟨Z1187,Z2414,Z4073,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1265 121),Z2485,(R Z4115 u42 42)⟩,⟨(R u78 Z491 78),(R u78 Z1545 78),(R u120 Z2908 120),(R u78 Z491 78)⟩,⟨(R u79 Z753 79),(R u100 Z1862 100),Z3613,(R u79 Z753 79)⟩,⟨Z982,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4008,Z982⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2627,(R Z4139 u62 62)⟩,⟨Z522,(R u79 Z1591 79),(R u121 Z3037 121),Z522⟩,⟨Z795,(R u101 Z1940 101),Z3903,Z795⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2311 101),(R Z4035 u26 26),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u100 Z182 100),Z1423,(R u100 Z2689 100),(R u100 Z182 100)⟩,⟨(R u79 Z556 79),Z1657,(R Z3209 u122 122),(R u79 Z556 79)⟩,⟨Z821,Z2046,Z3926,Z821⟩,⟨(R u21 Z1142 21),(R u78 Z2371 78),Z4055,(R u21 Z1142 21)⟩⟩,⟨⟨Z401,Z1500,(R Z2830 u56 56),Z401⟩,⟨(R u79 (R u78 Z648 78) 79),Z1765,(R u120 Z3298 120),(R u79 (R u78 Z648 78) 79)⟩,⟨Z927,(R u121 Z2106 121),Z3987,Z927⟩,⟨Z1213,(R u79 Z2418 79),(R Z4081 u42 42),Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z1218 120),(R u79 Z2426 79),Z4086⟩,⟨(R u65 Z434 65),(R u78 Z1532 78),(R u120 Z2841 120),(R u65 Z434 65)⟩,⟨(R u78 Z707 78),(R u100 Z1797 100),(R Z3313 u124 124),(R u78 Z707 78)⟩,⟨Z936,Z2156,(R Z3995 u42 42),Z936⟩⟩,⟨⟨(R u65 Z69 65),Z1325,Z2574,(R (R Z4122 u42 42) u62 62)⟩,⟨(R u78 Z498 78),Z1558,(R u121 Z2936 121),(R u78 Z498 78)⟩,⟨(R u79 Z764 79),(R u100 Z1869 100),Z3823,(R u79 Z764 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2222,(R Z4017 u26 26),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z149,Z1384,Z2645,(R Z4147 u50 50)⟩,⟨Z542,(R u79 Z1598 79),(R u121 Z3132 121),Z542⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1987 101),Z3909,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2356,(R Z4041 u26 26),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1444 u124 124),(R u101 (R u85 Z2745 85) 101),(R u78 Z287 78)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2051 120),(R Z3932 u50 50),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1167 85),Z2382,(R Z4063 u62 62),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1222,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4092⟩,⟨(R u65 Z447 65),(R u78 Z1538 78),(R u120 Z2887 120),(R u65 Z447 65)⟩,⟨(R u78 Z718 78),(R u100 Z1801 100),Z3359,(R u78 Z718 78)⟩,⟨Z967,(R Z2168 u122 122),Z3999,Z967⟩⟩,⟨⟨(R u1 Z91 1),(R Z1337 u122 122),(R Z2591 u122 122),Z4126⟩,⟨(R u78 Z502 78),Z1583,(R u121 Z2940 121),(R u78 Z502 78)⟩,⟨(R u79 Z771 79),(R u101 (R Z1904 u69 69) 101),Z3866,(R u79 Z771 79)⟩,⟨Z1030,Z2256,(R Z4023 u42 42),Z1030⟩⟩,⟨⟨Z173,Z1389,(R u120 Z2674 120),Z4160⟩,⟨Z546,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3144 121),Z546⟩,⟨(R u79 Z811 79),(R u101 Z2000 101),Z3917,(R u79 Z811 79)⟩,⟨(R u85 Z1106 85),(R u78 Z2362 78),(R Z4045 u26 26),(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1475 85),(R u120 Z2792 120),(R u79 Z331 79)⟩,⟨Z612,(R u100 Z1750 100),Z3260,Z612⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2055 100),Z3939,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1171 85),Z2394,(R Z4068 u42 42),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1226 120),Z2482,Z4101⟩,⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R u78 Z1542 78),(R u120 Z2903 120),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨(R u78 Z722 78),(R u100 Z1855 100),Z3521,(R u78 Z722 78)⟩,⟨Z971,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4003,Z971⟩⟩,⟨⟨(R u65 Z117 65),Z1341,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4132⟩,⟨Z512,(R u79 Z1587 79),(R u121 Z2944 121),Z512⟩,⟨(R u79 Z775 79),(R u101 Z1937 101),Z3900,(R u79 Z775 79)⟩,⟨Z1040,(R u100 Z2267 100),(R Z4032 u62 62),Z1040⟩⟩,⟨⟨Z179,Z1393,(R u100 Z2683 100),Z179⟩,⟨(R u79 Z551 79),Z1654,(R Z3205 u122 122),(R u79 Z551 79)⟩,⟨(R u78 Z817 78),(R u120 (R u100 Z2043 100) 120),(R Z3923 u26 26),(R u78 Z817 78)⟩,⟨(R u85 Z1111 85),(R u78 Z2368 78),Z4051,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u85 Z1490 85),Z2806,(R u79 Z346 79)⟩,⟨Z617,Z1755,(R u120 Z3292 120),Z617⟩,⟨Z923,(R u121 Z2096 121),(R Z3984 u26 26),Z923⟩,⟨Z1193,(R u79 Z2415 79),Z4074,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1268 121),Z2486,(R (R Z4116 u42 42) u50 50)⟩,⟨(R u78 Z492 78),(R u78 Z1546 78),(R u120 Z2909 120),(R u78 Z492 78)⟩,⟨(R u79 Z757 79),(R u100 Z1865 100),Z3649,(R u79 Z757 79)⟩,⟨Z983,Z2218,(R Z4013 u62 62),Z983⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2641,(R Z4141 u50 50)⟩,⟨Z528,Z1592,(R u121 Z3038 121),Z528⟩,⟨Z796,(R u37 Z1959 37),Z3904,Z796⟩,⟨(R u85 Z1060 85),(R u101 Z2320 101),(R Z4036 u26 26),(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1425,(R u120 (R u100 Z2692 100) 120),(R u100 Z185 100)⟩,⟨(R u79 Z557 79),Z1658,(R Z3210 u122 122),(R u79 Z557 79)⟩,⟨Z822,(R u120 Z2047 120),Z3927,Z822⟩,⟨(R u21 Z1144 21),Z2372,Z4056,(R u21 Z1144 21)⟩⟩,⟨⟨Z402,(R (R (R Z1525 u14 14) u26 26) u62 62),(R u120 Z2837 120),Z402⟩,⟨(R u79 Z660 79),Z1782,(R u120 Z3299 120),(R u79 Z660 79)⟩,⟨Z929,(R u121 Z2109 121),Z3988,Z929⟩,⟨Z1214,Z2420,(R Z4082 u42 42),Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1219,(R u79 Z2427 79),(R Z4087 u50 50)⟩,⟨(R u65 Z437 65),Z1533,(R u120 Z2842 120),(R u65 Z437 65)⟩,⟨(R u78 Z708 78),(R u100 Z1798 100),Z3317,(R u78 Z708 78)⟩,⟨Z945,(R Z2164 u122 122),(R Z3996 u42 42),Z945⟩⟩,⟨⟨(R u65 Z70 65),Z1328,Z2586,(R Z4123 u42 42)⟩,⟨Z499,Z1560,(R u121 Z2937 121),Z499⟩,⟨(R u79 Z765 79),(R u100 Z1870 100),Z3824,(R u79 Z765 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2251 100),Z4018,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z155,Z1385,Z2646,(R Z4152 u62 62)⟩,⟨(R u79 Z543 79),(R u79 Z1599 79),(R u121 Z3137 121),(R u79 Z543 79)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1996 101),(R Z3910 u50 50),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1076,Z2358,(R (R Z4042 u26 26) u50 50),Z1076⟩⟩,⟨⟨(R u78 Z288 78),(R Z1445 u124 124),(R u101 (R u85 Z2746 85) 101),(R u78 Z288 78)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2052,Z3933,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1168 85),Z2385,Z4064,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1223 120),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4093⟩,⟨(R u65 Z450 65),Z1539,(R u120 Z2896 120),(R u65 Z450 65)⟩,⟨(R u78 Z719 78),Z1809,Z3412,(R u78 Z719 78)⟩,⟨Z968,(R Z2169 u122 122),Z4000,Z968⟩⟩,⟨⟨(R u1 Z104 1),(R Z1338 u122 122),(R Z2593 u122 122),Z4127⟩,⟨(R u78 Z503 78),Z1584,(R u121 Z2941 121),(R u78 Z503 78)⟩,⟨(R u79 Z772 79),(R u37 Z1907 37),Z3895,(R u79 Z772 79)⟩,⟨Z1037,(R u100 Z2258 100),Z4024,Z1037⟩⟩,⟨⟨(R u100 Z174 100),Z1390,(R u100 Z2676 100),Z4161⟩,⟨Z547,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z3150 121),Z547⟩,⟨(R u79 Z812 79),Z2009,Z3920,(R u79 Z812 79)⟩,⟨(R u85 Z1107 85),(R u78 Z2365 78),(R (R Z4048 u26 26) u62 62),(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1478 85),(R u120 Z2793 120),(R u79 Z334 79)⟩,⟨Z613,(R u100 Z1752 100),Z3261,Z613⟩,⟨Z883,(R u120 (R u100 Z2056 100) 120),Z3981,Z883⟩,⟨Z1180,(R u79 Z2412 79),(R Z4071 u50 50),Z1180⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1227 120),Z2483,Z4102⟩,⟨Z488,(R u78 Z1543 78),(R u120 Z2906 120),Z488⟩,⟨(R u78 Z723 78),(R u100 Z1858 100),Z3524,(R u78 Z723 78)⟩,⟨Z979,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4006,Z979⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z4133 u50 50)⟩,⟨Z520,Z1588,(R (R u121 Z2945 121) u122 122),Z520⟩,⟨Z777,(R u101 Z1938 101),(R Z3901 u26 26),Z777⟩,⟨Z1041,(R u101 Z2304 101),Z4033,Z1041⟩⟩,⟨⟨(R u100 Z180 100),Z1421,(R u120 (R u100 Z2685 100) 120),(R u100 Z180 100)⟩,⟨Z554,Z1655,(R Z3206 u122 122),Z554⟩,⟨(R u78 Z818 78),(R u100 Z2044 100),Z3924,(R u78 Z818 78)⟩,⟨(R u85 Z1112 85),Z2369,Z4052,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1493 85),Z2823,(R Z349 u69 69)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1756,Z3293,(R u79 (R u78 Z645 78) 79)⟩,⟨Z924,(R u121 Z2100 121),Z3985,Z924⟩,⟨Z1196,Z2416,(R Z4077 u62 62),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1271 121),Z2487,(R Z4117 u42 42)⟩,⟨Z495,Z1553,(R u120 Z2910 120),Z495⟩,⟨(R u79 Z761 79),(R u100 Z1866 100),Z3666,(R u79 Z761 79)⟩,⟨Z985,Z2219,(R Z4014 u62 62),Z985⟩⟩,⟨⟨(R u65 Z130 65),Z1372,Z2642,(R Z4142 u50 50)⟩,⟨Z532,(R u79 Z1595 79),(R u121 Z3039 121),Z532⟩,⟨Z797,(R u37 Z1961 37),Z3905,Z797⟩,⟨(R u85 Z1062 85),Z2325,(R Z4037 u26 26),(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1431,(R u37 (R u21 Z2716 21) 37),(R u100 Z186 100)⟩,⟨Z558,Z1659,Z3211,Z558⟩,⟨Z823,(R u100 Z2048 100),(R Z3929 u42 42),Z823⟩,⟨(R u85 Z1156 85),(R u78 Z2373 78),(R Z4057 u50 50),(R u85 Z1156 85)⟩⟩,⟨⟨Z403,Z1527,(R u120 Z2838 120),Z403⟩,⟨(R u78 Z702 78),(R Z1787 u36 36),(R u120 Z3304 120),(R u78 Z702 78)⟩,⟨Z930,Z2112,Z3990,Z930⟩,⟨(R u120 Z1215 120),(R u79 Z2421 79),Z4083,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1220,(R u79 Z2428 79),(R Z4088 u50 50)⟩,⟨(R u65 Z441 65),(R u78 Z1536 78),Z2850,(R u65 Z441 65)⟩,⟨(R u78 Z713 78),(R u100 Z1799 100),Z3318,(R u78 Z713 78)⟩,⟨Z946,(R Z2166 u122 122),Z3997,Z946⟩⟩,⟨⟨(R u65 Z71 65),Z1331,(R Z2588 u122 122),Z4124⟩,⟨Z500,Z1580,(R u121 Z2938 121),Z500⟩,⟨(R u79 Z766 79),(R u37 (R Z1888 u5 5) 37),Z3825,(R u79 Z766 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2253,Z4019,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z158,Z1387,Z2647,(R Z4158 u62 62)⟩,⟨(R u79 Z544 79),Z1606,(R u121 Z3138 121),(R u79 Z544 79)⟩,⟨(R u79 Z809 79),(R u101 Z1998 101),Z3913,(R u79 Z809 79)⟩,⟨(R u85 Z1103 85),(R u78 Z2359 78),(R Z4043 u26 26),(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z291 78),(R Z1446 u124 124),(R u120 Z2790 120),(R u78 Z291 78)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z3258,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2053 120),Z3935,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1169 85),Z2388,Z4065,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1224 120),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4099 u62 62)⟩,⟨Z455,(R u78 Z1540 78),(R u120 Z2899 120),Z455⟩,⟨(R u78 Z720 78),Z1817,Z3501,(R u78 Z720 78)⟩,⟨Z969,Z2170,(R Z4001 u50 50),Z969⟩⟩,⟨⟨(R u65 Z115 65),(R Z1339 u122 122),Z2594,Z4128⟩,⟨(R u78 Z504 78),(R u79 Z1585 79),(R u121 Z2942 121),(R u78 Z504 78)⟩,⟨(R u79 Z773 79),(R u101 Z1933 101),Z3898,(R u79 Z773 79)⟩,⟨Z1038,(R u100 Z2260 100),Z4025,Z1038⟩⟩,⟨⟨Z175,Z1391,(R u120 (R u100 Z2679 100) 120),(R Z4167 u62 62)⟩,⟨Z548,Z1637,Z3155,Z548⟩,⟨(R u79 Z813 79),Z2011,Z3921,(R u79 Z813 79)⟩,⟨(R u85 Z1108 85),Z2366,(R Z4049 u26 26),(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1482 85),(R u120 Z2794 120),(R u79 Z335 79)⟩,⟨Z614,(R u100 Z1753 100),Z3262,Z614⟩,⟨Z920,(R u120 Z2057 120),Z3982,Z920⟩,⟨Z1182,Z2413,Z4072,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1228 120),Z2484,(R Z4114 u42 42)⟩,⟨Z489,Z1544,(R u120 Z2907 120),Z489⟩,⟨(R u79 Z751 79),(R u100 Z1859 100),Z3598,(R u79 Z751 79)⟩,⟨Z980,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z4007,Z980⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R Z2619 u59 59) u179 179),Z4136⟩,⟨Z521,(R u79 Z1589 79),(R u121 Z3036 121),Z521⟩,⟨Z794,(R u101 Z1939 101),Z3902,Z794⟩,⟨(R u21 Z1049 21),(R u101 Z2310 101),(R Z4034 u26 26),(R u21 Z1049 21)⟩⟩,⟨⟨Z181,Z1422,(R u120 Z2686 120),Z181⟩,⟨(R u79 Z555 79),Z1656,(R Z3207 u122 122),(R u79 Z555 79)⟩,⟨(R u78 Z819 78),(R u120 Z2045 120),Z3925,(R u78 Z819 78)⟩,⟨Z1128,(R u78 Z2370 78),(R Z4054 u42 42),Z1128⟩⟩,⟨⟨Z400,Z1496,(R Z2829 u56 56),Z400⟩,⟨(R u79 (R u78 Z647 78) 79),Z1758,Z3294,(R u79 (R u78 Z647 78) 79)⟩,⟨Z926,(R u121 Z2102 121),Z3986,Z926⟩,⟨Z1199,(R u79 Z2417 79),Z4078,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1274 121),(R u121 Z2516 121),(R Z4118 u42 42)⟩,⟨(R u78 Z496 78),Z1554,(R u120 Z2911 120),(R u78 Z496 78)⟩,⟨(R u79 Z762 79),(R u100 Z1867 100),Z3746,(R u79 Z762 79)⟩,⟨Z989,Z2220,Z4015,Z989⟩⟩,⟨⟨Z139,Z1375,Z2643,(R Z4143 u50 50)⟩,⟨(R u79 Z539 79),(R u79 Z1596 79),(R u121 Z3040 121),(R u79 Z539 79)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1970 37),(R Z3907 u42 42),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1066 85),Z2329,(R (R Z4039 u26 26) u42 42),(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1432,(R u101 (R u85 Z2736 85) 101),(R u100 Z187 100)⟩,⟨Z565,(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z565⟩,⟨Z830,(R u120 (R u100 Z2049 100) 120),Z3930,Z830⟩,⟨(R u85 Z1157 85),(R u78 Z2374 78),Z4058,(R u85 Z1157 85)⟩⟩,⟨⟨Z404,(R u78 Z1529 78),(R u120 Z2839 120),Z404⟩,⟨(R u78 Z704 78),(R Z1788 u36 36),(R u120 Z3305 120),(R u78 Z704 78)⟩,⟨Z932,Z2144,Z3991,Z932⟩,⟨Z1216,(R u79 Z2424 79),Z4084,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
