import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2520250 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532079) (lf 7315628109) (lf 1007699)) (node (lf 112709673787525) (lf 434227) (lf 120960776290452) (lf 3178773)) (node (lf 10134659209) (lf 106115557138605) (lf 9298167940976811278492) (lf 13087506460)) (node (lf 1368227) (lf 1459208065340948484) (lf 8781695141208057757862) (lf 15772155968))) (node (node (lf 1409359877) (lf 12684992677) (lf 7449862223) (lf 1126035161941164210)) (node (lf 7674566190327676371080) (lf 846777897163571364) (lf 9076798002144061472918) (lf 3178813)) (node (lf 3959660571) (lf 4362592303) (lf 8523604047) (lf 1597475)) (node (lf 6641602578041397330052) (lf 118211393167559) (lf 15638012073) (lf 16913031292))) (node (node (lf 4764803079) (lf 11879702695) (lf 53331750363153) (lf 16846119099)) (node (lf 1220629) (lf 4228358203) (lf 16846135515) (lf 3178861)) (node (lf 8117414155484147122316) (lf 1581121) (lf 53332488618016) (lf 17046683683)) (node (lf 1384489) (lf 468418346611146760) (lf 16980484301) (lf 126458870415456))) (node (node (lf 40133315338245) (lf 106114751783081) (lf 15101206673) (lf 69826371108926)) (node (lf 1220741) (lf 35738221977629) (lf 12839366271999406604316) (lf 105562780467216)) (node (lf 53330676293661) (lf 869299194305118384) (lf 15906414757) (lf 13087703092)) (node (lf 128104984289445) (lf 1695949) (lf 140203773452495) (lf 128104984289445)))) (node (node (node (lf 9518817198302440767492) (lf 1053944579064430754) (lf 15906513101) (lf 679987)) (node (lf 918828892453707908) (lf 417811) (lf 1761367) (lf 3227941)) (node (lf 14563942551) (lf 139101174472877) (lf 6510338139) (lf 126454307012636)) (node (lf 29140078370853) (lf 13490495621) (lf 1908841) (lf 13423370312))) (node (node (lf 9463472261) (lf 8707709976289488437388) (lf 14027448463) (lf 2056315)) (node (lf 7674638256168252833928) (lf 846777897163456660) (lf 1777879) (lf 3293511)) (node (lf 119859250954395) (lf 69823350956079) (lf 140202833862871) (lf 13423108168)) (node (lf 2751782919) (lf 118210990497927) (lf 909419) (lf 123158724870216))) (node (node (lf 9597689991) (lf 12819226791) (lf 14027448521) (lf 68727664771132)) (node (lf 1243022086335799314) (lf 12819341499) (lf 14967070875) (lf 3285391)) (node (lf 6375858209) (lf 35738289143840) (lf 8302034753247350751392) (lf 11274838056)) (node (lf 216195324652584968) (lf 128106595147913) (lf 16980484269) (lf 139653010145376))) (node (node (lf 11342520455) (lf 11879702673) (lf 5839151123) (lf 1148555359906676926)) (node (lf 1237015) (lf 68723839311901) (lf 16980353243) (lf 117657408552976)) (node (lf 15100813469) (lf 869298094524989600) (lf 129757540286628) (lf 126455917625396)) (node (lf 6789194545579406164104) (lf 1695939) (lf 16040960209) (lf 6789194545579406164104)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 13758931085) (lf 2023635)) (node (lf 96216999387271) (lf 1482805) (lf 47834259308566) (lf 3309863)) (node (lf 14564139145) (lf 139100905971869) (lf 69825498701903) (lf 139648446742556)) (node (lf 10773096719422698307588) (lf 1630279) (lf 7047028777) (lf 15033983072))) (node (node (lf 11074117765) (lf 3288719375) (lf 16040845519) (lf 8523833435)) (node (lf 10134659219) (lf 3355754518) (lf 15101272265) (lf 3293515)) (node (lf 33537319477275) (lf 8523341883) (lf 1008928926708973774) (lf 15033720928)) (node (lf 6912532487) (lf 127008023044231) (lf 1958123) (lf 138551887888456))) (node (node (lf 10134610055) (lf 8781505959783715618958) (lf 123709085556937) (lf 139105000063164)) (node (lf 1220755) (lf 1548349) (lf 1810525) (lf 3187075)) (node (lf 2214830097) (lf 106115691421873) (lf 1013430876934635680) (lf 123156577386536)) (node (lf 468400752277356552) (lf 7969930299079227113608) (lf 13503516619794991923246) (lf 139653412798566))) (node (node (lf 13490004101) (lf 12953460909) (lf 1728659) (lf 3187075)) (node (lf 188423) (lf 68723570745373) (lf 15101304989) (lf 138548129792016)) (node (lf 15100813457) (lf 680003) (lf 61029808136231) (lf 139650057355316)) (node (lf 8560118009301034123400) (lf 1925339) (lf 15638077617) (lf 8560118009301034123400)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 6376005711) (lf 2056371)) (node (lf 44533509398543) (lf 29140413874196) (lf 9076798002144061571270) (lf 3260715)) (node (lf 972878684649324680) (lf 1564735) (lf 8523604059) (lf 12080930868)) (node (lf 12148088997) (lf 56629748359175) (lf 15638257865) (lf 1925187))) (node (node (lf 13221798021) (lf 7449468967) (lf 44535523123217) (lf 16980599003)) (node (lf 12013723795) (lf 12416622761) (lf 6376104027) (lf 3227987)) (node (lf 88521223397517) (lf 140200686117051) (lf 53332622934096) (lf 1335403)) (node (lf 127004935774343) (lf 468418346611163204) (lf 1639370194860736556) (lf 14362173526))) (node (node (lf 13356032135) (lf 35737416605737) (lf 123709085556881) (lf 2089087)) (node (lf 10537312389) (lf 33539064504349) (lf 68725987057741) (lf 9663963152)) (node (lf 6509830161) (lf 106115557171377) (lf 15235326117) (lf 138549740404776)) (node (lf 97318121824393) (lf 630851) (lf 16040911023) (lf 17047576702))) (node (node (lf 7379454313395251101828) (lf 11879653521) (lf 14832787605) (lf 3326211)) (node (lf 14429642899) (lf 106115557187741) (lf 16980353229) (lf 92369446043676)) (node (lf 319523) (lf 1728707) (lf 495453140528185382) (lf 117660629778496)) (node (lf 1433773) (lf 6241787981) (lf 130857723101360) (lf 1433773))))) (node (node (node (node (lf 548869) (lf 1925295) (lf 7315496973) (lf 1007667)) (node (lf 112710479126669) (lf 3959857203) (lf 118761350267028) (lf 3293461)) (node (lf 14563860629) (lf 106115557138589) (lf 1826911) (lf 109961632350236)) (node (lf 1466531) (lf 13758963909) (lf 9076843046387410583718) (lf 138551351017536))) (node (node (lf 4630585349) (lf 11611185293) (lf 14027448519) (lf 17114783975)) (node (lf 7674638247921714299016) (lf 846777897163571348) (lf 9076798001593970114710) (lf 3277117)) (node (lf 6107144219) (lf 532543) (lf 123710025195735) (lf 1335363)) (node (lf 1368103) (lf 127007486189767) (lf 15638012073) (lf 17046683715))) (node (node (lf 2617434119) (lf 12819243183) (lf 12396576851988690042896) (lf 2072701)) (node (lf 29139004465171) (lf 4094124083) (lf 14832853147) (lf 3309933)) (node (lf 8117414157133615890572) (lf 35738356260913) (lf 123710025212113) (lf 17046986878)) (node (lf 26940786663461) (lf 114912455614661) (lf 16980484269) (lf 15033262176))) (node (node (lf 40134925950981) (lf 11879702697) (lf 8265082710607389065360) (lf 1148555360443678942)) (node (lf 1482901) (lf 68723839311925) (lf 15101305051) (lf 9664225296)) (node (lf 53330676293649) (lf 869299194305118368) (lf 129757943185604) (lf 109963242962996)) (node (lf 101716168319113) (lf 1679555) (lf 140203773452463) (lf 101716168319113)))) (node (node (node (lf 1106053) (lf 1417261) (lf 14027432077) (lf 67076786634802)) (node (lf 1171471) (lf 12550840499) (lf 52232641372183) (lf 3309861)) (node (lf 12416376969) (lf 139101174472861) (lf 53332690001999) (lf 10469859356)) (node (lf 24741763391493) (lf 13490495621) (lf 7047274569) (lf 14362001475))) (node (node (lf 10000343173) (lf 1433647) (lf 14966972615) (lf 8523849851)) (node (lf 1204243) (lf 4228177943) (lf 123709622509769) (lf 3162443)) (node (lf 981886983818403986) (lf 8523358271) (lf 140202833862863) (lf 14362001443)) (node (lf 6912548903) (lf 127007083520135) (lf 876643) (lf 126457259802696))) (node (node (lf 10134560903) (lf 16040452263) (lf 15101206735) (lf 68726725247036)) (node (lf 1243022085866012676) (lf 12685107355) (lf 14698569883) (lf 3309935)) (node (lf 6375858199) (lf 35738289045536) (lf 1013431976714764448) (lf 13087604776)) (node (lf 468400752277372964) (lf 119311039013061) (lf 1957999) (lf 15435915366))) (node (node (lf 13490004103) (lf 106114751766697) (lf 12470404365078690807826) (lf 1148553160883421374)) (node (lf 188435) (lf 33538661785629) (lf 14832853149) (lf 123154966773776)) (node (lf 123705863938193) (lf 1597507) (lf 129757942939812) (lf 12080472116)) (node (lf 8560118009301034123428) (lf 1794255) (lf 16040960177) (lf 8560118009301034123428)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 15906611405) (lf 2023603)) (node (lf 113811198713999) (lf 33538661834773) (lf 51682885550102) (lf 3162411)) (node (lf 828750302433935496) (lf 9298023808194401697964) (lf 6510338127) (lf 11274616867)) (node (lf 99517413531813) (lf 47834058006599) (lf 1908967) (lf 15435874371))) (node (node (lf 13221601413) (lf 7449485359) (lf 14966972559) (lf 8523833403)) (node (lf 10403094675) (lf 4161060886) (lf 1843417) (lf 3342667)) (node (lf 51129505521685) (lf 516143) (lf 1144037465621479630) (lf 15435874339)) (node (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 1925347) (lf 139651399532616))) (node (node (lf 13355835527) (lf 1450033) (lf 14027432137) (lf 139104999932092)) (node (lf 99516339626131) (lf 35738222026805) (lf 68725987057755) (lf 3219847)) (node (lf 4362346525) (lf 106115691421857) (lf 1859683) (lf 126455112319016)) (node (lf 97318121824421) (lf 8560262138234951729288) (lf 13503584176538449985582) (lf 16912449643))) (node (node (lf 11342585993) (lf 11879686289) (lf 14698602707) (lf 3227907)) (node (lf 5838659591) (lf 95507501207548606221221916) (lf 139103322218701) (lf 139647641436176)) (node (lf 15101075617) (lf 811075) (lf 495453140528414790) (lf 12885450816)) (node (lf 8560118009301034107016) (lf 1053962173398220994) (lf 130857723298000) (lf 8560118009301034107016)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 7449747535) (lf 1859795)) (node (lf 2951623176328392572936) (lf 32988905898004) (lf 8191327264458147414166) (lf 3309867)) (node (lf 972878685320429704) (lf 4362592315) (lf 69825364418639) (lf 12885426211)) (node (lf 11342749829) (lf 56630687883271) (lf 15638257833) (lf 1597547))) (node (node (lf 1105927) (lf 4228243471) (lf 53331750412305) (lf 16980598971)) (node (lf 12013756563) (lf 12953526441) (lf 4501428942933745877018) (lf 3178845)) (node (lf 103914386186381) (lf 140200686117039) (lf 436900847076114464) (lf 1925283)) (node (lf 783718705347707014) (lf 360328107062231048) (lf 2072813) (lf 15772336214))) (node (node (lf 1122313) (lf 35737416605713) (lf 14027432081) (lf 69827176546398)) (node (lf 12147990677) (lf 68723570860085) (lf 53332555702301) (lf 10939924496)) (node (lf 6510092321) (lf 106115557171361) (lf 15906709701) (lf 139649252048936)) (node (lf 128104984289447) (lf 647235) (lf 17114718415) (lf 139654889193596))) (node (node (lf 15944059559941) (lf 12953460881) (lf 14832836805) (lf 3350935)) (node (lf 14429642887) (lf 139101174472891) (lf 14832738461) (lf 98966515908636)) (node (lf 417827) (lf 1859779) (lf 131407277777063) (lf 123158187999296)) (node (lf 1417379) (lf 7315529805) (lf 130857454665904) (lf 1417379))))) (node (node (node (node (lf 548871) (lf 1532067) (lf 14027432133) (lf 811091)) (node (lf 112711552966797) (lf 3557187603) (lf 120960373522580) (lf 3178789)) (node (lf 10805764233) (lf 139101174472885) (lf 53332690034775) (lf 117658213859356)) (node (lf 1859747) (lf 13758963909) (lf 9076870068535266164902) (lf 139650862661696))) (node (node (lf 2483200005) (lf 15906218149) (lf 14966989007) (lf 17114783959)) (node (lf 7674638256168252850316) (lf 828761849185206420) (lf 15101272279) (lf 3178821)) (node (lf 102265051635858) (lf 8523358271) (lf 140202833862875) (lf 1597603)) (node (lf 3154452519) (lf 113812943986823) (lf 1925227) (lf 17047249022))) (node (node (lf 4764917767) (lf 11879702671) (lf 12396644407632502292496) (lf 68727664902236)) (node (lf 29139004465157) (lf 8254890043) (lf 14967070931) (lf 3211631)) (node (lf 4228128791) (lf 35738221944865) (lf 123709890896033) (lf 98967321215016)) (node (lf 22542605918217) (lf 110514274869385) (lf 15906480301) (lf 15772418144))) (node (node (lf 40134926016521) (lf 106114751783057) (lf 1728595) (lf 1148555360443678910)) (node (lf 12147990677) (lf 35738221912093) (lf 139103322218715) (lf 13087408144)) (node (lf 10805813393) (lf 869299194305052832) (lf 129757943185572) (lf 117659824472116)) (node (lf 128105521225897) (lf 1794253) (lf 140203773255855) (lf 128105521225897)))) (node (node (node (lf 1204357) (lf 3288703013) (lf 14832738501) (lf 2056439)) (node (lf 5301739535) (lf 12148170899) (lf 51682885648454) (lf 3211559)) (node (lf 14563860617) (lf 103915996946589) (lf 69825498701911) (lf 15771861020)) (node (lf 29139809902597) (lf 1679557) (lf 7047274537) (lf 14362894422))) (node (node (lf 11074084997) (lf 3288719399) (lf 16040714439) (lf 8389615707)) (node (lf 1543675923) (lf 4161159206) (lf 15101272279) (lf 3195211)) (node (lf 119859250946194) (lf 516155) (lf 140202699612375) (lf 14362632278)) (node (lf 56627600613383) (lf 127008023109831) (lf 1007723) (lf 13422649416))) (node (node (lf 11208302727) (lf 12819226767) (lf 123709085573265) (lf 139104127525053)) (node (lf 10537312403) (lf 12819325083) (lf 16846119067) (lf 3342703)) (node (lf 423372451980984334) (lf 35738154827808) (lf 1013431976714698912) (lf 109962437656616)) (node (lf 468396903785332744) (lf 128107668971721) (lf 69826438291535) (lf 15772467302))) (node (node (lf 9731907717) (lf 11879686313) (lf 1761491) (lf 9408965512754617893054)) (node (lf 5838659603) (lf 68723570810925) (lf 15101305037) (lf 126453501706256)) (node (lf 123708011454621) (lf 565315) (lf 1892455) (lf 15772057652)) (node (lf 8560081976655523119240) (lf 1925327) (lf 15906709681) (lf 8560081976655523119240)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 1695823) (lf 2056419)) (node (lf 113259362508934) (lf 32988906012708) (lf 423386199232135190) (lf 3195179)) (node (lf 972865490509791368) (lf 9298023808194401632412) (lf 8523620447) (lf 11275624488)) (node (lf 11611218085) (lf 56630687899719) (lf 15638257865) (lf 15436636262))) (node (node (lf 11074183301) (lf 4228243495) (lf 1712209) (lf 114248139091603012690067514)) (node (lf 12013707411) (lf 106115288703145) (lf 1777865) (lf 3178833)) (node (lf 3394345040695296950284) (lf 8523341871) (lf 1843297) (lf 15436374118)) (node (lf 96218610196615) (lf 8486430125394151096454) (lf 2056427) (lf 123159664394326))) (node (node (lf 11208417415) (lf 35737416622121) (lf 114912724066449) (lf 1139548160517701820)) (node (lf 10537312403) (lf 35738222026781) (lf 53332555816989) (lf 3277179)) (node (lf 6509830173) (lf 106115691389105) (lf 13060772241828601151522) (lf 11275165736)) (node (lf 101716168335525) (lf 8560262142083443769480) (lf 17114718439) (lf 16913358972))) (node (node (lf 13490069641) (lf 106114751733905) (lf 14430134419) (lf 3252619)) (node (lf 712727) (lf 95509714830349899919622172) (lf 123709890863261) (lf 10469269532)) (node (lf 1335331) (lf 1614019) (lf 495453140528414758) (lf 13087801408)) (node (lf 483373) (lf 1679437) (lf 130857723297968) (lf 483373)))) (node (node (node (lf 873787397950718084) (lf 11879686285) (lf 6375989319) (lf 1859763)) (node (lf 114908697043081) (lf 103916265447589) (lf 9076798002144061571222) (lf 3326251)) (node (lf 972878685320413320) (lf 4362592315) (lf 6376054863) (lf 12886237248)) (node (lf 12148121765) (lf 98531217785703672605851654) (lf 1908937) (lf 1925315))) (node (node (lf 1543577607) (lf 7449600047) (lf 53331750395977) (lf 17114816731)) (node (lf 14161240211) (lf 105565532881064) (lf 14967087323) (lf 3318163)) (node (lf 6936696433977169445004) (lf 105565935583406) (lf 53332622934048) (lf 16912449571)) (node (lf 8486285992611741450374) (lf 468414498119122952) (lf 1941709) (lf 138552827412566))) (node (node (lf 40134925950983) (lf 35737416572945) (lf 15101206729) (lf 69827176546366)) (node (lf 1286293) (lf 68723570860061) (lf 68725987057693) (lf 92368640737296)) (node (lf 35736342732817) (lf 106115557105825) (lf 15906709669) (lf 105565196386356)) (node (lf 101716705222821) (lf 745539) (lf 17114718383) (lf 101716705222821))) (node (node (lf 9887797121270329483268) (lf 7084346957107568115856) (lf 14832672917) (lf 3293453)) (node (lf 117657878806662) (lf 103916399665309) (lf 16980353181) (lf 105563585773596)) (node (lf 811043) (lf 1613893) (lf 9076870068535266394310) (lf 126456722931776)) (node (lf 1532077) (lf 6241755205) (lf 129757943038128) (lf 1532077))))) (node (node (node (node (lf 548883) (lf 1925307) (lf 14832771277) (lf 811059)) (node (lf 918828891648401540) (lf 483379) (lf 120960776175764) (lf 3195173)) (node (lf 12416458903) (lf 106115557073053) (lf 69825498701915) (lf 123155772080156)) (node (lf 1351717) (lf 1646789) (lf 9076870067985174806694) (lf 13422362691))) (node (node (lf 2508919334607006007301) (lf 15906349229) (lf 16040730831) (lf 16577781975)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 14564384969) (lf 3227975)) (node (lf 119857237680274) (lf 4362592303) (lf 123710025162959) (lf 13422362659)) (node (lf 56628003282983) (lf 127008023060679) (lf 893035) (lf 117661166649416))) (node (node (lf 4765048839) (lf 16040468655) (lf 123709085573321) (lf 68727664902204)) (node (lf 1243008891726479364) (lf 4501284810151336230938) (lf 16846151899) (lf 3244399)) (node (lf 6375612439) (lf 35738289143856) (lf 1013431976714764496) (lf 105564391079976)) (node (lf 26940786663433) (lf 119311039013063) (lf 16980484301) (lf 138553498501216))) (node (node (lf 9731907719) (lf 12953460911) (lf 6107619411) (lf 1148555360443547838)) (node (lf 12147925125) (lf 68723839311917) (lf 123709890977949) (lf 109960827043856)) (node (lf 12953329821) (lf 869299194036617376) (lf 127558517031076) (lf 123157382692916)) (node (lf 128104984289417) (lf 1925325) (lf 9372022478413690945710) (lf 128104984289417)))) (node (node (node (lf 1335429) (lf 4094042157) (lf 15906480325) (lf 2023651)) (node (lf 9961593105863934074886) (lf 12550824083) (lf 51682885648406) (lf 3227943)) (node (lf 14564139169) (lf 139100905971885) (lf 6510338135) (lf 138548935098396)) (node (lf 29140078338053) (lf 1613957) (lf 57731273269289) (lf 15033172035))) (node (node (lf 13221568645) (lf 4228259887) (lf 13893165199) (lf 8389615675)) (node (lf 5570207763) (lf 4161159190) (lf 14564384969) (lf 3244363)) (node (lf 1286173) (lf 8523341883) (lf 140202699579599) (lf 15033172003)) (node (lf 6912598055) (lf 118211393151111) (lf 1941739) (lf 15772221512))) (node (node (lf 13355786375) (lf 16040583343) (lf 14027448465) (lf 139105000063196)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3252619)) (node (lf 1318945) (lf 106115691421881) (lf 1013431976446263456) (lf 117659019165736)) (node (lf 468400752277372936) (lf 8560262142083443769540) (lf 69826438291503) (lf 138553901154406))) (node (node (lf 11342520453) (lf 106114751766673) (lf 1794259) (lf 3162371)) (node (lf 5838659603) (lf 68723570810909) (lf 16980386013) (lf 15771762704)) (node (lf 12953329809) (lf 581699) (lf 61029808365607) (lf 138550545711156)) (node (lf 8560118005452542083208) (lf 1794243) (lf 15906513073) (lf 8560118005452542083208)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 5436465223) (lf 2056403)) (node (lf 113261375774854) (lf 32988906012692) (lf 122609976533143) (lf 3244331)) (node (lf 972878685320429716) (lf 9298010295745849426076) (lf 69825364451415) (lf 12080021539)) (node (lf 99517145063557) (lf 47833655336967) (lf 15638257833) (lf 876611))) (node (node (lf 13221666949) (lf 3154436111) (lf 53331750412361) (lf 17114833147)) (node (lf 10403111059) (lf 12953526453) (lf 15101272265) (lf 3293521)) (node (lf 88521223397525) (lf 1040447) (lf 53332690051153) (lf 1925155)) (node (lf 127005338443943) (lf 1646665) (lf 1941613) (lf 126458199326806))) (node (node (lf 13355901063) (lf 35737416622097) (lf 15101206733) (lf 139104060407996)) (node (lf 12147925139) (lf 68723839311931) (lf 68725718605853) (lf 85771570872336)) (node (lf 4362346513) (lf 106115691323553) (lf 1892579) (lf 15771959336)) (node (lf 101716705222823) (lf 8560262142083443753096) (lf 16040911055) (lf 17046683755))) (node (node (lf 13490266249) (lf 12953460905) (lf 14698569875) (lf 3293443)) (node (lf 5838659591) (lf 106115557187765) (lf 139103322218653) (lf 10940022812)) (node (lf 303139) (lf 1630403) (lf 468430992672604198) (lf 109964048269376)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 1071986469257216176) (lf 10994736881380318609442)))) (node (node (node (lf 1089541) (lf 15906250925) (lf 7449731143) (lf 1728691)) (node (lf 6493974569610265067656) (lf 103915996881045) (lf 9076770979996205891734) (lf 3178801)) (node (lf 1269787) (lf 69823350956091) (lf 8523604055) (lf 548899)) (node (lf 12148056197) (lf 98531217821735768159698950) (lf 1908905) (lf 16912449603))) (node (node (lf 2617319431) (lf 4058562945784431820814) (lf 44535388905489) (lf 17114816699)) (node (lf 7748434236364146507923) (lf 1531963) (lf 14832853203) (lf 3228003)) (node (lf 8117288054694580748428) (lf 139650796044462) (lf 53332622835744) (lf 16912769148)) (node (lf 1035923583015338118) (lf 468418346611163144) (lf 1941677) (lf 139652339056726))) (node (node (lf 22541129293829) (lf 11215908654132681342992) (lf 14027399313) (lf 69827176415294)) (node (lf 12147925125) (lf 35738221977645) (lf 68725718491165) (lf 98965710602256)) (node (lf 53328528777233) (lf 7121298999747529801888) (lf 15637979301) (lf 12080144436)) (node (lf 97318121808009) (lf 12175328519692063703106) (lf 16040714415) (lf 97318121808009))) (node (node (lf 86321394720901) (lf 1466419) (lf 120960776290500) (lf 3211535)) (node (lf 10805764245) (lf 139100906021045) (lf 139103053652125) (lf 10469531676)) (node (lf 1351843) (lf 42336097181701) (lf 9076870068535266394278) (lf 12885778496)) (node (lf 1925293) (lf 7315497029) (lf 1007715) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd2231ac5ad0c69 0x1f7e0a987dd8646 0x197a3f0c3950919 0x1f9619b87e38c56) (w 0xce619c833b0411 0x21a3f3c6010cbd 0xadc15147e98822 0x12623f6c3030fd7)) (q (w 0xac23f7c6250a5e 0x124a3f8c5770c0e 0x14543f247f3872a 0xcd40d282ac8feb) (w 0x1a1434b819103ee 0x19bc33986710cea 0x185c33146858012 0x16ec32747f78c22))) (q (q (w 0x4923fdc6390ff3 0x4b209bc1370166 0x1ff609f81430596 0x197c3ffc603055d) (w 0x200e304848e9003 0x201632786170901 0x3d4403c281055d 0x202e31b864e9013)) (q (w 0x1922406c6250939 0x3d4248480f8c56 0x126c30884a09023 0x128629383a10937) (w 0x204e07383890905 0x193a40ac5bb0edd 0xadc3a348178c1a 0x12d43b148198572)))) (q (q (q (w 0x207631b86529037 0x202a40fc0e30901 0x1e0c3c288218b76 0x1d6c41087589047) (w 0x209e36986ac904b 0x1ed2414c4b30ea1 0x1e9a415c7a9095e 0x20ae41584ad096e)) (q (w 0x1dda416c38707a5 0x16842b1482f896a 0x20ce1d3849e9063 0x194241ac38308fd) (w 0xea424d48378c6e 0x20ee192865e9073 0x1bea41ec1b50411 0x184c151483f81c6))) (q (q (w 0x210e13582089083 0x8de11d82370559 0xda211dc383090d 0xa0414c484584ee) (w 0x21260718744908f 0x1d12425c5bb0cad 0x213640c875d0576 0x1ac2427c0e30ee1)) (q (w 0x7dc1ef869b0d7a 0x16c42ee820890a3 0x215614682a290a7 0xc14329485781ae) (w 0x7dc33d869c90b3 0x216e06e81148d3b 0x123242ec46d0901 0x37441f485f8fce))))) (q (q (q (q (w 0x218627e8480907f 0x218e1e9840507a9 0x1212432c5c10cad 0x5cc3ae48678c3e) (w 0x5cc3bc48698ece 0x9dc0f9486b8f6a 0x59c3bd486d8332 0x148c41c486f82d2)) (q (w 0x21ce0b4811490e3 0x151a43ac6310cbd 0x1a6c0fb487789e6 0x21e6261854a8d37) (w 0x10ac25e840d07e5 0x123a43dc54f0aa2 0x36c08e487d8fce 0x9dc0f8487f82ce))) (q (q (w 0xc2c1b448818b46 0xe8c3d3488382ce 0x13743244885875a 0x22262608620910f) (w 0x120a445c4fb0475 0x1d408a488d870e 0x22461c78482911f 0xab2449c38d08fd)) (q (w 0x36408e4895864a 0x22661c38566912f 0xf5a320c6410c41 0x224a44dc38308a6) (w 0x56c29e489389f2 0xf7c41386c4913b 0x20ea44fc5d1104f 0x228e44a88a18c06)))) (q (q (q (w 0x56c452c32b0695 0x22a631b8662914f 0x19ca455c0f50561 0x22b600486970d9e) (w 0x22be0c081c10375 0xbfe17f830f0411 0xa52458c32b0fc5 0xb4432348b38502)) (q (w 0x22de286848c916b 0x159245cc2810559 0x19ec33c48bb8332 0x19ee14680be8cf3) (w 0x1640ddc1810375 0x22fe0ad834a917b 0x22c2069c0d310a9 0x18ac32248558a06))) (q (q (w 0x230e19288b89183 0x231614083370559 0x87e2fd821f0be5 0x17ea31fc63f0411) (w 0x16dc32248c78846 0x19d433980089193 0x19d60c3856a8ce7 0xaca465c5150a79)) (q (w 0x6dc10448cd81d2 0x22b645681f6919f 0xab234bc69703ed 0x1abc1ef48d18c0e) (w 0x234e17b82088d5f 0xc3618682fd0411 0x159246ac6010c91 0x17242b248d78b76)))))) (q (q (q (q (q (w 0x236e301865e91b3 0x19be338866f0011 0xaca31fc5b50c7d 0x18dc33246718646) (w 0x237e14082b091bb 0x238606084d10901 0x1efa471c32b0691 0x182415848e58a1e)) (q (w 0xe3c2b348e78922 0x23ae191834a91d3 0x1922476c50f0a7d 0x23c614b88ef8c06) (w 0xf5a479c0e90561 0xe1c23f48f5870e 0x1d3c286875a91ef 0x23ee03680a091f3))) (q (q (w 0x127247ec3231171 0x1fc47d48ff88da 0x23ee17786fc80ff 0xa92469c30111a5) (w 0x13c43884901833e 0x241623684829207 0x17d2483c51f1075 0x15ca484c5fb0812)) (q (w 0x234a485c4910c0a 0x24361b3836304ca 0xd8c1b4826f0671 0x484091885084df) (w 0x243e2f182088247 0x1262488c5270931 0xaa2489c4730a46 0x17f248ac3690432)))) (q (q (q (w 0x234a2bdc5f90af6 0x82248bc3050faa 0x15a248cc2f9060e 0x173c428491b86fa) (w 0x18142bb491d8b9a 0x2486261812a923f 0xa92491c04d0235 0x249606f811d005a)) (q (w 0xd9a493c51f0fc9 0x11442a8492984ce 0x140c2a7492b89e6 0x24be225854e925b) (w 0x24c622585270a9d 0x161a499c55f0905 0xac08b49358722 0x134424349378236))) (q (q (w 0x24ee48f84909273 0x15f247fc4a511fd 0x16343d5493d8b96 0x16dc2b4493f8b22) (w 0x250e2dd86509283 0xf024a2c0e30905 0x1874152494786fa 0x252e31385869293)) (q (w 0x19924a6c46d1289 0x10242a8494f848e 0x19e633c800892a3 0x126a4a9c6230afd) (w 0x93c2fc49558a46 0x160a4abc26706ce 0x25662ab85930c4e 0xd8a4adc0650781))))) (q (q (q (q (w 0xaa24aec2d10632 0x14a4406495f833e 0x3400580fc92c3 0x259631f866492c7) (w 0x8224b3c4ef0901 0x24f24b4c30905f6 0x80418b493d8722 0x155c2be496b83f2)) (q (w 0x25be017848292db 0x241a4b8c62b0cb9 0x177431f49738c56 0x1c224bac66b0cce) (w 0xda24bbc7cf05d2 0x15a24bcc30104e2 0x19aa4bdc64f0c2a 0x3f2334c6690c1a))) (q (q (w 0xcc3f4466b851a 0x179e2d885e68fd3 0xeca1dac3770769 0x12ac25043b386ee) (w 0x6fe0c081be8943 0x6820dec1810379 0x12a44a641a182fe 0x1fb606d87ec929b)) (q (w 0x6ca2dcc5a70b71 0xdc423541b382f2 0xe061b6838088d7 0xe721cfc36f073d) (w 0x16a42e9439d86de 0x17462d485d08ba7 0x6422aac5ab0aa9 0xadc43f419182ee)))) (q (q (q (w 0x1fe0b2807e90ff 0x21ea338c0f50ce1 0x16a448e487b86ea 0x1a160bb8684923b) (w 0x7da004c6770011 0x1a540fb46778d26 0x7de34c81f68d27 0xf7a34ac6ab07bd)) (q (w 0x1ac41ef46998d5a 0xf7e35983de8d57 0x1552235c6b908d5 0x1b5431a45558d7e) (w 0x19de36886768c6b 0x1a1a34ac6d10d29 0x1b4c34946878da6 0x1a6636986988d27))) (q (q (w 0x1a3a344c6cf0d11 0x1b3c353468f8d9e 0x11ae367846a8d4f 0x7da2aac6cf0aa9) (w 0x1af433e41f78d92 0x1a0e35e86828cfb 0x1ada354c6bd0d51 0x1af400446ad8d7a)) (q (w 0x1aae35e86aa8013 0x72358c79d0039 0xde400e43e987d2 0xdd61ba801c86f3) (w 0x72359c7210039 0xdac00e46b78f36 0xdde1bb801c86d7 0x721bdc37b0039))))))) (q (q (q (q (q (q (w 0xfbc00e43e387c6 0x1ae63a5801c87df 0x7235ec7890039 0x1e8400e46bf8eea) (w 0x1b3e3d2801c8d93 0x72368c78d0039 0x1e4400e46d38f2a 0x1c863b0801c8dab)) (q (w 0x72372c6e50039 0x6c1f9401d8e02 0x1c0639283f28037 0xfca008c01107e5) (w 0x1cec3804017802e 0x1ac639d86b087e7 0x1ada359c1750d65 0x1c8c1b546b78e72))) (q (q (w 0xdee0c2837a86d7 0x1ae20bec17d0aa9 0x1ca435e45558e2a 0x1af638e86be8d73) (w 0x1b3a35fc73f0d91 0x1cb436846c98e86 0x1b4639a86d28d9f 0x1c82369c7310da9)) (q (w 0x1b6c37246d58e32 0x7637b801c8db7 0x1b9600b801106f1 0x1c0623887f70bb6) (w 0x134430d89410c95 0x2022390c4870906 0x14ac37247258646 0x11bc2d785c10e02)))) (q (q (q (w 0x13bc240880508e2 0xb84171870e8dcb 0xa1414188ac8e03 0x1d2e14d8297031a) (w 0x11743b0c59d11e9 0x11741c583d68eeb 0x3d415747898b3a 0x16fc18a478d8646)) (q (w 0xaa415285650516 0x1e462cf81991292 0x1e562de84570be5 0x1e6e292852b002d) (w 0xa5a3cec3371011 0xa3415247a18502 0x3842aa47a58332 0xb84471480581a2))) (q (q (w 0x1d8c1ca876891eb 0x166c2ea85f49283 0x199c127833c92fb 0x19ca4bfc6371152) (w 0x123c2498469072e 0xb8c17486fa9303 0x261622585469307 0x11c41ba49878a56)) (q (w 0x262e243881f1313 0x1f7a4c6c2e90fbd 0x6dc31f498f85c2 0x25f4332857f0b7e) (w 0x167c2ab86230baa 0x264e19d83669323 0x27a4cac0e9093d 0x22b24cbc243049a))))) (q (q (q (q (w 0x199a0d3c1a7035a 0x141c43a41ad8c6e 0x5e40bb81ca90eb 0x2666283853c915b) (w 0xa9a0d6c6250359 0x18ec329499b830e 0x266626a8998933b 0x15da208c4110111)) (q (w 0x1454330499f8356 0xe843f749a1866e 0x5c00d86bc9347 0x180c15649a58022) (w 0x26a60d482b0934f 0x1f6400880170d91 0xcc6198865e9357 0x169c2d686470fa5))) (q (q (w 0xbce35082f2935b 0x1202350c5ad0c89 0xa1c30549af894e 0x26c63178648850f) (w 0x8cc32e42dd85ba 0x8cc33049b3845e 0x269c4d949b5845e 0x1a7a4d3c22f045a)) (q (w 0x1ad212fc25f0cee 0x110e221869f8d2a 0x1ad631383a70931 0x15da4dbc4410eed) (w 0x8bc15649b98c0e 0x1a862d386a09377 0x26f60bc81770399 0x26c24dfc20f0c95)))) (q (q (q (w 0x1142bb49c185ae 0x17542fd40458086 0x26be23689ae9387 0x271615386190ca5) (w 0x271e2d685a90cb5 0x15f24e4c6330cbd 0x10dc1df49cb874e 0x273e01c8374939b)) (q (w 0xb5e16b831d0691 0x7324e8c4410781 0x8444df49d3804a 0xc1439f8916937f) (w 0x11b40728484922f 0x273e0bf89ce93ab 0xd2a4d2c7811349 0x103428049d7864e))) (q (q (w 0x170c41b49d98906 0x6c1bb49db861e 0x277e36685d093bb 0x278612a82590d35) (w 0x6c00880170d9d 0x35c44649e38f76 0x228645082ae93cb 0x25924bac33912e9)) (q (w 0x259613882670672 0x1ad6253846d0d69 0x1f6a4f3c63b0ca1 0xdf41de49e98a2a) (w 0x27b600b89ce93d7 0x141e28885070d55 0x26ae3ec801b1355 0x19824cac3911329)))))) (q (q (q (q (q (w 0x134429e49ef8b96 0x27ce216866c93e3 0x8224fac4dd0a79 0x1f624fbc27104ce) (w 0x27e62d885b50cc6 0xa924edc9db0671 0x186c2c149fb8c32 0xec424f49fd8946)) (q (w 0x394073801c93ff 0xe841d489dc9403 0x280e236881293bb 0x2282500c0d71401) (w 0x92c0dd48a1864a 0xf3a502c5830afa 0x120a503c3d5005e 0x233424d4a0981ae))) (q (q (w 0x282e23a8378919b 0x50a506c62b0cb5 0x13e44054a0f8106 0x11f41534a118b82) (w 0xee420e853e9427 0x95c4eb4a15886e 0x275e19182ae84af 0x15ca50bc3910931)) (q (w 0x174a50cc41b082e 0x144c29f4a1b8d8a 0x287e2db864a943b 0x191a510c52d0931) (w 0x2dc0964a2385c6 0x29c0148088944b 0x2240544029814a 0x10cc0288096814b)))) (q (q (q (w 0xce41808914944f 0x28a6281848c922b 0x2592515c4ef090d 0x4724b2c6230baa) (w 0x1ac1bc4a2d80da 0x127421583b4945f 0x28ce03685549463 0xd8a51ac7e30eb1)) (q (w 0x287a51bc9790672 0x162c3a94a1f85a2 0x12c08e4a398e9a 0x183c2b34a3b822e) (w 0x28fe2378484947b 0x1f82520c50f0a71 0xb44407491f923e 0x16fc0ce85649487))) (q (q (w 0x291e2b08484948b 0xa8c30c861f0caa 0x23b60ad88ec9493 0x2402525c5570ac9) (w 0x11b424f4a4d81ce 0x29461c38486949f 0x294e07380d70aa9 0x207252ac4350bf1)) (q (w 0x23da52bc30b09fa 0x129442e4a598962 0x2976277865694b7 0xd3252fc45d0bf9) (w 0xab24dfc2e7137e 0x2112530c17902f6 0x5cc2a54845856a 0xa8c14689ce94c7))))) (q (q (q (q (w 0x2cc1b54a658552 0x299e0b0853c8167 0x1e2a534c5dd0cd1 0x29ae24084a91022) (w 0x1e8a059c0e10165 0x2cc5354a6d8c56 0x132c261837106de 0x29be0aa853c94d7)) (q (w 0x2cc2404a718a1e 0x16c436874894e7 0xee41dd85890b22 0x207a436c36d06de) (w 0x7dc31a4a758966 0xc84192831b041a 0x5841a48295069a 0xf743cb871f05c2))) (q (q (w 0xdbc40843dd8502 0x20463c5863586e2 0x188c2f083a30af9 0x1f406581348747) (w 0x278412e867d0d06 0x1c00187970e3e 0xa34095400387b2 0x1d2415c82a30516)) (q (w 0xb8416a875f0006 0x208426884fd0dfe 0xd241a582d1041e 0xaa2001c0b3023e) (w 0x198a003c2b90332 0x1bfa03ec6230baa 0x29c349813905aa 0x23c039867f0146)))) (q (q (q (w 0x14fc21a80990dc6 0x143cb871f07b6 0x22c1a4820f04a6 0xd2c08f814d0462) (w 0xa1a045c15b0646 0x23c33f8693058a 0x8c4045874904ba 0xd241a5814d041e)) (q (w 0x1e5c38f837107b6 0xc8c08f8373000a 0xe3c4a6400582b6 0x2dc171836b0ebe) (w 0x12a4001880d0f3e 0x56c191834908da 0x14543d187730f1e 0x1dcc3c780050a06))) (q (q (w 0xe53586350f16 0x22e256846d14e5 0x1522047c169024d 0x189c4e540998896) (w 0x9740ab88a48147 0xdc41b784908197 0xef42c88748823f 0xc0458810826b)) (q (w 0x5360e9857e8117 0x176c118c52b0cd1 0x2f405b849c850f 0x14a4312854f011e) (w 0xdaa162c6350f16 0x112c1ecc01b0022 0x19f63cc840707b7 0x1e7c37f82e9101d)))))))) (q (q (q (q (q (q (q (w 0x1e8c26884ef09e2 0x22c259867d058a 0xe3b98a6b0006 0x44c02d80730269) (w 0x21b422086e302de 0x22e15b836d06de 0x257c16583030255 0x4d615b80b306d6)) (q (w 0xa8c3f682cb0251 0x2cc15b81350176 0x1e3c538878a826b 0xb1626884b30952) (w 0x140c28a880d0f45 0x143c29e467d8a7a 0x1e3c33e878b0cff 0xb1408b814f02e6))) (q (q (w 0x104c2b542c589a2 0x127c00d83c50792 0x19f63cc86251346 0x2dc05e82c50dfd) (w 0xb162548810817b 0x2dc05e8167022e 0x1c7e0b38126817b 0x164427889d10f1d)) (q (w 0x1b8c3c38749024e 0x16c036807100de 0x18d43c584a9023a 0xdb405e836b0e3e) (w 0x2f653580030166 0xdb41b785910779 0x1e7c4d18a6c8f2f 0x1e6427d84fd0036)))) (q (q (q (w 0x189c24f486d88da 0x13e43c989dd1347 0x18ac45c879f0356 0x68433e87a3066e) (w 0x1e64391812903fa 0x21b4006846d0e92 0x1d7c14083730c16 0x16c3cb878706e2)) (q (w 0x1943cb467d8e92 0xe1c536c78710db 0x4540b786e30906 0x19f623687490cfa) (w 0x189c1d385571409 0xdac05b867c94e7 0x4d40598483071e 0x2f415d8a6b08da))) (q (q (w 0x8940d040038006 0x2f61c38720816f 0xe16280031021 0x16ec09ac30b0cad) (w 0x18d442e878a8cfb 0x1dc08c40b38166 0x2ce16280b28e43 0x267a419c6271065)) (q (w 0x152a535c37306de 0xc0594a778a52 0x101421283d88007 0x12cc2a8854b090e) (w 0xf6a059c79902e6 0xad415443db88ae 0xe9c1e94a798332 0x29f627e865494f7))))) (q (q (q (q (w 0x172431b83090ca1 0xdc4314860a94ff 0x1a240c84a8186e6 0x2a1617782969507) (w 0x127a096c2cd0259 0x45a166c49d0856 0x10ac2994a8782e6 0x1cc0894a89893e)) (q (w 0x120420684829517 0x27664ec8480951b 0x1fba547c0fd0229 0x163c5354a91875a) (w 0x182c140875e8b1f 0x2a4e171834894d7 0xf6a54ac25d0695 0x3d424a43db8f32))) (q (q (w 0xdbc29484958f16 0x1e8a54bc50306e2 0x2a5e2818a971162 0x121a54cc2810c15) (w 0x15c24e4a9b89da 0xebc24d4a9d8932 0x2a7e19188be875f 0x158a550c425002d)) (q (w 0x14344584aa3870e 0x1a415d81f0954b 0x18ec266812a954f 0x133628a80048257) (w 0x12a4554c0dd10c1 0xdc454c4aab88da 0x130c38f4a9986e6 0x12a4071881f022e)))) (q (q (q (w 0x12556c2b708da 0x216c09340058a06 0x203402784c90e3e 0x189423684a9093e) (w 0x248238fc0fb0026 0x16ec328864f0596 0x18a4315879f1556 0x4c556875f1532)) (q (w 0x1c7e38f87a301f6 0x13343d180051019 0x1dcc254846d01f6 0x2a9a002c0030e3e) (w 0x130c24044cd84ee 0x53c29e471f8996 0x2042490c4d110b7 0xb2c0924005800a))) (q (q (w 0x143c784ef0ca6 0x49600180130256 0xdbc1628a290a95 0x103c550412b86e2) (w 0x2a8632785510a96 0x1c7c2408a2b0c2e 0x1e640b484b301ba 0x1e3c09284f70006)) (q (w 0x185c54e4125800a 0x254432b4a2b8c1a 0x2ab617087a092a3 0x1e8c315881f14d5) (w 0xdc425680fb101a 0x132c3cf881106e6 0x126a265c4c30992 0x12dc07d83a9152e)))))) (q (q (q (q (q (w 0x1e3c092879f1022 0x1e2a535c003000a 0x2a5e07480fb023e 0x3743af89830f41) (w 0x2abe08a80c101c6 0x16c03487970e91 0x2abe54b8aaf0f2f 0x1e1c2598013011e)) (q (w 0x4943cf84cb14d6 0x23e002878f0006 0xa5c06e82ef0dfd 0x29ae3af84cb8502) (w 0x45408d80c1056e 0x2ac60b98a970966 0x2ac2559c2811509 0x38c53547978f2e))) (q (q (w 0x132443c4a6b8182 0x152c228879a8993 0x132409384f10aa2 0x3ec3c589270f46) (w 0x4c3cc8a6b022a 0x1e1c25b806b02e6 0x140c3f240138f2e 0x11441c283d0824f)) (q (w 0x1e5e1818a788993 0x1e7c04780130ee5 0xc002878f024a 0x1613b85fc8007) (w 0x15942dd80e30f21 0x5cc0b482b90332 0x23e4c686fe8027 0x4960b9877302d2)))) (q (q (q (w 0xbfc52f82470be5 0x4943cf884b0b76 0x29b43cc872308ba 0x4c3a481710dc6) (w 0x49616883488027 0x112c123c01707b5 0x193c2a8863908ae 0x1e8a1edc7990b76)) (q (w 0x148c292878b124e 0x152c22b844b048e 0xf6c3cf87990aa2 0x21e60718a5087b7) (w 0x4e259801307b5 0x4e009861b14e9 0x1e4c3c3858f0e91 0xf6e2c9859d0b3e))) (q (q (w 0x11d405f40138026 0x163e07c80cf051a 0x21c62508871002d 0x5cc535c98d0ee5) (w 0x1e7c278808e94db 0x2ac6009808f89de 0x1dca55ac63b13ed 0x1e7a558cab102e6)) (q (w 0x140c31d8ab78fca 0x2ae44a18ab69573 0x27dc13388d30a06 0xb3a55bc7230f32) (w 0x2adc3d1863f0672 0x9c44fb88d30516 0xc3cc872304ce 0xf6600b83d8859f))))) (q (q (q (q (w 0x17f42fd84130862 0x150c16784bd0f32 0xd9a167c01307b6 0x104e13181eb0492) (w 0x66415a884511a6 0x1e1c371886d0e92 0xb3c2a7845d08c2 0x2ac425987990e46)) (q (w 0x5741a642cf87b6 0x21b62dd89e68a87 0x91e2258799048d 0x23c3b949e7880e) (w 0xf62009c013059e 0x90c2fc408f8f32 0xebe07d83ae859f 0x1c43c443d98a4e))) (q (q (w 0xea426488708f13 0x2232264c06b01f6 0xdbc1de487188e2 0x13d42a84ab186da) (w 0xc941a34ab788ae 0x140c29184949573 0xdbc54c8629099e 0x91c237800306e2)) (q (w 0x5a455b84f10aa2 0x91e25980130ebe 0x125621284270cd1 0x5cc0958a770f15) (w 0x5cc55080b28257 0x304243896708de 0x1e7c32982d1052e 0x1e6409587a30c56)))) (q (q (q (w 0x1dca059c6290502 0x12cc54c80b3131e 0x4c3af82470dfe 0x29b44f3854e8167) (w 0x23c31587a30a56 0x13bc27184ed0f3e 0x91c37f8a990166 0x4e009875f0966)) (q (w 0x193a059c387079d 0x1014204847f0c2e 0x91e19b82ae8257 0xaba202c1730a9d) (w 0x23124f3c281064a 0x11cc54e48c58356 0x29de068836a94db 0x20ca550c2e30529))) (q (q (w 0x18dc4a14ab788ea 0x116c04180a89577 0x18dc18889428107 0x2af6168894288b7) (w 0x1e8255fc4490bf5 0x16740594ac18182 0x19d2059c3a10892 0x1d7c060884707b6)) (q (w 0x11b4254894d0906 0x2b0e2ef85f48ceb 0x1dcc4a1896904ce 0xa0454c8a8107ba) (w 0x4c3c787990e46 0x1dca1eec5bb0c86 0x126c045850314ce 0x1d7c2c783e9152e))))))) (q (q (q (q (q (q (w 0x1e3c001872307ba 0x108c2f94a678026 0x11f41ed8a67085a 0x2cc3c38675071e) (w 0x13f437f84d10b76 0x13e4274808f0952 0x10d42ed85f28ceb 0xdbc45b83b90f46)) (q (w 0x4c3c7836d06e2 0xf743af4a678b76 0x1e4c2ab85650332 0x299c2c8858b0e92) (w 0x22321eec3db0b76 0x186c1d2802d14ee 0x158c2b583cf07ae 0x11242dd84b5070e))) (q (q (w 0xe961ed83dd0f0e 0x1e2a1eec1610691 0x13a40478675074a 0xe9627e86ff09f2) (w 0x19d607d80f906d5 0x9ec04785db0bf5 0x1bfc37184eb09f6 0x22740aa81590ee6)) (q (w 0x1e3c29e8539086a 0x2242047c4d10026 0x127433a8a6781c2 0x2044254846d0c4a) (w 0x1e8c1ed808f0a06 0xe943cf8a990c56 0x22c5578772811f 0xe3c3c3867506d6)))) (q (q (q (w 0x38c009878f111a 0xc2c7846d0952 0x1e2c0a7808b929a 0xdc41b7848d0a7a) (w 0x1bfa1edc0130f1e 0x1bfe0b2816f14d6 0x204c33a883906d5 0x1bfc37184410f0e)) (q (w 0x163c045814f0a82 0x4c3c7800308da 0xb1440883db0a06 0x1e7c268808f0ebe) (w 0x1bc1b54003874a 0x12542fc408f80d2 0x7cc3d2808e874b 0xdaa1edc2b90332))) (q (q (w 0x23a414581ef107a 0x2524152821b011e 0x66400383db0f4a 0x1e6439182b901c6) (w 0x12d443c408f8b12 0x1d242c8878707b7 0x2042047c003011e 0x110437186ff0116)) (q (w 0x1e1c1b7836d0772 0x4c3c7800307b6 0x132a045c79f011e 0x1e7c045875f0182) (w 0x23c0018a50811f 0x2a413d87728997 0x1e2c33a80330646 0x45407482af023e))))) (q (q (q (q (w 0x10d422086e30dfe 0x1e1c55883b900b6 0xdb41b784870996 0x4c3c782810006) (w 0x23c3cf808b0ebe 0xc643324013858a 0x17542bf81a31172 0x18ac2ab87a30c46)) (q (w 0x162c54c87930c52 0x16243cf808b0ebe 0x11b447b40138026 0x1e1c16280030117) (w 0xd22009c8110026 0x12a442e408f82b6 0xc162c0e3023f 0x193a1b6c6350f16))) (q (q (w 0xdb43af82811502 0xe00985bb0006 0x158a009c4730939 0x2dc2b1436d8c36) (w 0xf5a05bc61b0ace 0x34443844cb88ba 0x19d6277847e8c6b 0xa92371c4ef1015)) (q (w 0xdc08c46ff81c6 0x54c47a4037805e 0x66406782a48ee7 0x1e4e29486628f0f) (w 0xac2408c2230341 0xec450548139006 0x20e6313849b093a 0x20f60cc828b0541)))) (q (q (q (w 0x15f2421c2611085 0x12e41ef485d8c46 0xcd442848718802 0xe40d04879865e) (w 0x282e18886fc91ef 0x19ee23880d70cf5 0x822528c803055d 0x194c32782270592)) (q (w 0x9433c8870844f 0xa5432482970c8e 0x18942398a2090e3 0x221e17788869443) (w 0x12d408e4a6b8c56 0x14fa540c07714ef 0x20d254bc44102b2 0x26a40c8483589da))) (q (q (w 0x1a5c004868901ee 0x85432546898d36 0x124254cc2ed052a 0x2abe07b82b1008e) (w 0x1a403787a50d65 0x2b1636285d09563 0x203a563c3910925 0x12bc3934ac989a2)) (q (w 0x2b360a983489597 0x238a501c4a71405 0x37c3594acf85a2 0x5c40534ad1819e) (w 0x170441b4ad388c2 0x5ec0bc889495ab 0x1c9c539873295af 0x162438985910b1a)))))) (q (q (q (q (q (w 0x2b6627782c494e7 0xac256dc61f0549 0x1aca56ec17b02f2 0x2b7e00880170036) (w 0x2232570c19d11b1 0x250a571c46d094e 0xe1c4a64ae5860a 0x2ba631188dc95cf)) (q (w 0xc8c5304aeb8baa 0x2bbe15b871b15db 0x18dc57283230e35 0x2982578ca610e82) (w 0x2ad41b04af38632 0x2bbc39b817515ca 0x38c53c4ab5860a 0x2ad65798ab495cb))) (q (q (w 0x2bc455a8ad70e35 0x272e2ab89ca956b 0x19a256bc58d0e65 0xd9a577c5cb0a06) (w 0x5e44554af182e6 0x143432d4af582f6 0x6dc4694af78c56 0x1c0cc8ab103de)) (q (w 0xadc39b81750b2e 0xec45688aed0e36 0x44c0b786d895f3 0x26f4074805b00ca) (w 0xadc0bd81790562 0x29cc36ccaed0e36 0x1c9c5688af90e26 0x1b62539c3a70762)))) (q (q (q (w 0x140257cc59101c6 0xb1454684bd0f2e 0x1c6c55a80e30952 0x14d457c871315da) (w 0x1e5c25484988f2f 0x1d023cbc62714e6 0x126428185290fca 0x2ad655a873d095a)) (q (w 0x189c55a87970e5d 0x2b44558479794e6 0x3e450186b294e7 0x1c9c257883301f6) (w 0x1502359c46d0f2e 0x2bd439547278882 0x11c44f246b38d66 0xad417b883c8f2f))) (q (q (w 0xad40348a729067 0x167c0f98aed0e36 0xad40cc88331086 0x2bb438d873702ea) (w 0x46436c8aca907b 0x1ccc2c689bd00b6 0x3d439580e30d66 0x20f43898add01d2)) (q (w 0x1ace576871b056e 0x25e446983391251 0x12d444646d9946e 0x15fc21683b28e67) (w 0x24a62ed8abe907b 0x1acc38b8177108d 0x26f62ee896892f3 0xd924f2c4250aa1))))) (q (q (q (q (w 0x1bc08e4a3795e6 0x2b7a558c2bb14e7 0x3e455b4ab58e6e 0x5ec0bc88f2956f) (w 0x25a456a8ab491e7 0x6b42ee85db0a5a 0x1cac39b817511ba 0xcdc3a0862515ea)) (q (w 0x22e457a872b0632 0x2afe359871702f2 0x170441b82d10529 0x5ec297852d156a) (w 0x1c5c57a872b02ee 0xcac3a04ab58d66 0x1c6c5308ab51597 0x6b45654ab5957e))) (q (q (w 0x298455f871b0632 0x2ad657a872b156a 0xd0c38d816706c9 0xd0e18c82d104a6) (w 0x153a4a8c4f312a1 0x259a55fc17108c2 0x1cf2565c46d094a 0xd0c530473d956a)) (q (w 0x16c15d87130392 0x23cc2568115022e 0x2bd4395817702f2 0x1cf417786f502da) (w 0x2bb438d86b30e2e 0x1c5c0bd8177052a 0x9dc51b41798d66 0x1cba0e4caed0e36)))) (q (q (q (w 0x25e406081790fea 0x2b5c45641798e7a 0x72412989650e26 0xa5418c82d106ca) (w 0x1cdc0ba817b14c2 0x1c6c359871702ee 0x5d60bc874115da 0x59c37a82ef0529)) (q (w 0x1c5c0bb817b02ea 0x2bb438d873d0d66 0x5de278848082eb 0x22a0bcc37302f9) (w 0x12d431a408b894e 0x5f62578ab682f7 0x4aa0e4c4b10ee9 0x12dc3c4412b880e))) (q (q (w 0x2ce25380b28687 0x1fea1b9c2b90f0d 0x55c12b463589d2 0x132625784c884af) (w 0x1612359c0e31315 0xdca2c0c5810c1e 0x185c5234373851a 0x13f43298657138a)) (q (w 0x27b22c2c0e50622 0x24fc51c46f58036 0x1c5e0d582b08e27 0x1e9238dc40f0cad) (w 0x23442ba472b81ae 0x1cde119822f0e5f 0x195a2b9c3950ae5 0x151a187c5c3061e))))))))) (q (q (q (q (q (q (q (q (w 0x1b2239ec45d0962 0x12423a0c0fb01f2 0x37c5164775872a 0x3e406781168f0f) (w 0x12cc0b9811c8f13 0x210c12581e88ff7 0x23a2125c5b111a6 0x38c0cb89490b3e)) (q (w 0x140424248ad856e 0x23461f183ef06ea 0x1fcc472c51511c9 0x19943d787bb0f9a) (w 0x7a42c383511086 0x92c468805500ae 0x184c30c81830c3e 0xdcc0cc82a51292))) (q (q (w 0xadc07180e9021a 0xc1425484b5115a 0x1c32479c30305ee 0x6d4469891713ea) (w 0xd7433281e911ca 0x44c125814f06a6 0x60c30f88d100d2 0x66415286130c32)) (q (w 0x22b415b80e306e6 0xc0c17b83050952 0x1374378424b91e6 0x92c53c48f38dae) (w 0xcdc43e424b81c6 0x7a24bcc0f50a3e 0x6640f4498b836a 0x27b61b986d2938b)))) (q (q (q (w 0xadc4e24a2d80d2 0x27140da89ec938b 0x210c46988ad145a 0x2b9439887c505ee) (w 0x262c104424b8496 0x23441f880691086 0x60c30f828d13b2 0xbdc1818199054a)) (q (w 0x38c5728301060a 0x22b612588ad056e 0x23460aa81590dad 0x188c2c385b1121d) (w 0x4400d86da921f 0x152a4c5c6ef002e 0x13dc32a49c593ca 0x115c27a854c93cb))) (q (q (w 0x15402c849a93db 0x12c027849a945b 0x189c1d389128097 0x28de30d84849227) (w 0x28e629f83f90a79 0x2472091c1750245 0x5d43a5491d82ea 0x69e0ba81a68e97)) (q (w 0x19e2337c1750cdd 0x5d4339467982ea 0x260ba80088ce7 0x1a7234dc1750d35) (w 0x5d434b469d82ea 0x19de0ba86768d2f 0x7da349c1750d25 0x5d44c041f782ea))))) (q (q (q (q (w 0x21460ba88509303 0x97a4f0c17513c1 0x5d443c425f82ea 0x21c60ba887090f3) (w 0x14c20bac1750d11 0x10dc4284689897a 0x2434881b2948f 0x298625e85328d23)) (q (w 0x1a6a4e5c5951395 0x19cc3634a798012 0xcac04746c78ba2 0x2ade03981e8956b) (w 0x2b463d884410de1 0x2b5e11282190bed 0x1a2e0c880090d15 0x1b4a56ec50d0cc1))) (q (q (w 0x1f1400d8011002e 0x2b960b089f495bf 0x1c6a576c3191011 0x26f446e471b881a) (w 0x233e0c088ce91bb 0x26f607d804b0229 0x138634a86bb09c1 0x1aee41c83b50935)) (q (w 0xa5414b80250d15 0x18ac14b87708d17 0x160a579c6490c06 0x6e631381b90762) (w 0x1742447c4af111d 0x18944fc4af58466 0x121a4fcc0111356 0x9dc3ab4af9896a)))) (q (q (q (w 0x16bc2da865095f7 0x118c2c985f295fb 0x2c062c88afa95ff 0x16cc2d785951545) (w 0x2c16177870c9607 0x1e82583c04f0765 0x45c06080dd160a 0xc6414082af01d2)) (q (w 0x2bf43ea835706aa 0xf2c2b14b0586a2 0x162458087af0be6 0xf2e2d985af0b62) (w 0x16c40518aed0f75 0x211a051c5950b66 0x164c2bf4b018182 0x9ec2598afe9613))) (q (q (w 0xf9c2d88b050146 0xaa2051c5af07da 0x2bfe0e8818701c6 0x2bfc03284b50f5d) (w 0x9ec13b898b0eae 0xfc41f683e704a6 0xd44051876d06aa 0x165c2b243cb8796)) (q (w 0x299430f894495ff 0x2c160718a3b0546 0x16cc2d881e10299 0x15fc02c857c829b) (w 0x120c4e7855f1617 0xa8c309861f051a 0x2c362d985b10552 0x2c2e2d985b11615)))))) (q (q (q (q (q (w 0xd441e583571609 0x28e051876d06aa 0x257a0bcc1790d5d 0x1940e843cb81be) (w 0x2c460d582ac961f 0x9fc259824b0eae 0xd4418c80e30546 0x92e1aa80a30f9a)) (q (w 0x45c15180b90d61 0x92c1e580e31476 0x92e1aa835706a2 0x2c421aac1ab039d) (w 0x2c4618c83cb8502 0x2bea589c0e9100d 0x1db405187cd1622 0x2c408e40a38496))) (q (q (w 0x5642a0424b8236 0x2bee2c68afa962b 0x2a8e2d985af1545 0x262c1298b0f0f5d) (w 0xf9c1f883ed04f6 0x16bc2d98565030e 0x246a551c7571546 0x1941aa4b17830e)) (q (w 0x94c551859d0f5e 0xfb413d898b0eae 0x262e57d83e707e2 0x92c08d80fb0d61) (w 0x2bee06886b09547 0x2c6608e80e11545 0x6ac58dc3370565 0x3843fd4b1d81d2)))) (q (q (q (w 0x1f5448b8afc963f 0x9dc4c54b218406 0x2c8e31186649317 0x2c964c585930f99) (w 0x1c3258bcb170779 0x6ea53ec7d514fa 0x23dc2b14b0b9616 0x16bc0ff8b278aca)) (q (w 0x2c2c2bf4b298b66 0xa4413b8b289617 0x3a41234b25964a 0x2ca6077848e848f) (w 0x25e4595cb230fb1 0x1ac2596c5b10b6a 0x1eea597c0cf01be 0x262c3e680a3165a))) (q (q (w 0x245c4078b2a965b 0xb1458684d105a2 0x1db415b80e30952 0x80c2d885b5164a) (w 0x262c3e68b2d0146 0x262e02a81ba8147 0x2292491c0551245 0x34408c4b0d82a6)) (q (w 0x11842f94b2581f2 0x9f4595c5af0b62 0x2cb6051820303fe 0x1f1412988a70fb1) (w 0x28c3c08b2d1663 0x2cb43118b0a965b 0x164c10185b30b62 0x193a596c5971617))))) (q (q (q (q (w 0x22ea599c5af0b6a 0x1e0245dc5b30b5e 0xab2598c0a31662 0x36c38648db91b6) (w 0xb440b0876d0552 0x75c1a3834b1172 0x5342bf83190346 0x2cb459886230cda)) (q (w 0x16cc2d885b50f8a 0x2c2c051878104a6 0x2cc645d8b0a829b 0xb843ea89e50e19) (w 0x16d41a382d105c6 0x28c3c082530b5e 0x1f64311866c966b 0x16c42da8319064a))) (q (q (w 0x2cc459a876c966f 0x28c3c08b37029a 0x217a0a6cb0b0b2e 0x15fc31187d9064a) (w 0xec43dd8b2d10bf 0x1e042d985b100b2 0xe440a685030146 0x14a454f87c49663)) (q (w 0x28c3c0814d04a6 0x228e45187d8966b 0x140c0518781166a 0x16cc2bf81a3029a) (w 0xecc59686270b62 0x1602598c3ed1662 0x228a596c5b1165a 0x2cb40d181db10ba)))) (q (q (q (w 0x28c3c085b30b62 0x76e0a685031616 0x12d408c80e115f5 0x1eec281881301d2) (w 0xeac0d181d703b2 0x76c598814d074e 0xe9c3dd885f1616 0x76c1c88b310b32)) (q (w 0x16cc2d8814d0a06 0x29f20a6c0a30f02 0x16d416882e105c6 0x61c45941d78b5e) (w 0x16cc2d781d70aca 0x21420ecc0a30f02 0x122c15941db8642 0x76445d876c8917))) (q (q (w 0x1a43c486b083b3 0x16d4312879290bf 0x1f9c3f047938b62 0x6ac4dc88949147) (w 0x94c18c88be9177 0x247a45fc0a30f02 0x94c54f491f872a 0x76413e8b2b0f8a)) (q (w 0x28c3c0820303fe 0xe6c07b893a83b3 0x24ee0d5891e8737 0x19a431285030f76) (w 0x22fc2d885b50cca 0x7642c4814d0f9a 0x22fc2ce87ae917f 0x16843ab48bf83b2))))))) (q (q (q (q (q (q (w 0x1db253ec1d9117e 0xaac1a381d70dfe 0x1eec1ca891f0926 0x19a430986250a06) (w 0x94c2d885b50cca 0x28c3c0814d0f9a 0x58c13c86ee95f7 0x1ebc57d83190696)) (q (w 0x28c3c0825314fa 0x1d5c0f281e10b12 0x1c320f2c1d9117e 0x11f432a48bf85d2) (w 0x29f62598a3a88fb 0xab257dc59f03b1 0x1f344dcc1ab1372 0x28c3c08323029a))) (q (q (w 0x1f343c987bb072a 0x1d5c2ce87af029a 0x1f140ec858915f6 0x140c46d41e583ca) (w 0x2cae0d588da9617 0x12b42a787570a06 0x1f1437785f104f2 0xd2c453814f02ae)) (q (w 0x5343e681d904a6 0x1e040f287d9064a 0x122c46d45f18146 0x1d5c0d583251176) (w 0x1f340ec858915f6 0x1f640518781029a 0x28e2f887bb03ca 0x17d20a6c38707a1)))) (q (q (q (w 0x7662d785b10146 0x19820f2c62b0c8d 0xb8c459448b864a 0x229e0c3829a8be3) (w 0x1e1c35880671545 0x1c323c3c16f0f12 0x265415847898606 0x14e24cac1ab0af2)) (q (w 0x37408b4aa38a1a 0x2cb628a87d895f7 0x24e2598c0670235 0x61c2b4493986fa) (w 0x2cde01a81a0966b 0x196a59cc2830529 0x1b0259dc5110b9a 0x69c2bb4b3d8cee))) (q (q (w 0x1a7e34f8444967f 0x16bc2da831113c9 0x1a5c0d4867293cb 0x272e31389ca9683) (w 0x2d0e31782db0c8d 0x1a32599c4ef1665 0x1a6a346c1b30d26 0x2bf25a2c329063e)) (q (w 0x279438687df05a2 0x279659087810faa 0x2d1e4f289730f01 0x189c1d881bb1611) (w 0x16c40e088bb0f9a 0x126c1c885b30406 0x12b43c088b10a06 0x6ee4f28b470f76))))) (q (q (q (q (w 0xae408d893710bd 0x1eec25681bb0eae 0x6a436341bb968e 0xabc1448799163a) (w 0xc9407482b30472 0x3ec07c86b1003e 0x1d5c15c8a728513 0x3e459786b10512)) (q (w 0x22c421081bb01f6 0x18ac3c083250cba 0x2d1c3dd84ad13ca 0x5a445f88e28377) (w 0x27943c081bb029e 0x1ac413f89008377 0x24dc02586b08513 0xcfc1b342b38236))) (q (q (w 0x80c0dd8173056e 0x6ee32c80a3040e 0x1f52363c2d11581 0x121a42fc7c51666) (w 0x4cc27048bf805e 0x19741a484210972 0x100419288b10f42 0x18ac1718647101e)) (q (w 0x1e642d2878110be 0x4ce3e281bb0eda 0x138659989270fa9 0x5cc32484d10a95) (w 0x23143e64799895a 0x91c39d80d91072 0xf142b5485f8502 0xbc2b443c58792)))) (q (q (q (w 0x1cec0c383c50d76 0x126c2d985af07da 0x1f3431388fe878b 0x16c1e281cd0356) (w 0x12b442f89bd022a 0x6ec3b68281048e 0x45c06682b2878b 0x1c341e287570576)) (q (w 0x49c123879905de 0xa0427087bb095a 0x5cc59987d50c56 0x1f140dd876d0266) (w 0x1bbc230857a8267 0x1340e781bd04ba 0x28c2d7820300b6 0x1ac20ddc7570346))) (q (q (w 0x6f6034806f06e6 0x1f3448783c90afd 0x1d4377825d06aa 0x81c39d85b103fe) (w 0x732159c05b0b66 0x1f340d58395162e 0xacc3d78b070b0e 0x16cc2d783ed0b62)) (q (w 0x732159c05b0912 0x13c40d583151336 0x184c31184810f9a 0x16c0dd82b30c22) (w 0x2ccc071820703fe 0x1c320ddc7570f02 0x452159c169131a 0x1f5415980e30376)))))) (q (q (q (q (q (w 0xeca0ddc7811666 0x16c42c380571606 0x19c21e2c5b307da 0x12241e287cd0356) (w 0xac417488ee878b 0x134427881ab0e1a 0x184431184810f9a 0x6ec074898b078a)) (q (w 0x1f5407182030eae 0x1f6425987811666 0x4720ddc7c50266 0xacc0dd82b9037a) (w 0x12cc59987d501c6 0x19220ddc7810f8a 0x1acc26881bd8ffe 0xb441b383190e76))) (q (q (w 0x5cc05182b706d2 0x38c51d811712c6 0x5cc15b80f50966 0x12243e281bb1642) (w 0x1db439287808377 0x6ac45542b38376 0x2bb459187cd078b 0xf2614085b10b6a)) (q (w 0x1d5c15d8aed06cd 0x1db415981730792 0x1f643e280a30376 0x1e4c3dd41bb8266) (w 0x1f1409987d90376 0x6ee2c481d88267 0x25e43ec41338266 0xace2ff857483b3)))) (q (q (q (w 0x243a1e4c41b10a1 0x7fc0d182ab158e 0x81e2d982070e76 0x143c07a88030f19) (w 0x138609987810837 0xabc0d582070f99 0x143c07a88131006 0x1d5a103c1d90266)) (q (w 0x1db42708207115a 0x204a103c1330a6a 0x14c433444e181ea 0x14d41f883ed0b62) (w 0x7642448aed0266 0x6c41cd41d9840e 0xe6e0478132840f 0x4522bac0e10231))) (q (q (w 0x15ee060805b0952 0xe6e3c083230735 0xd1c45c81c30529 0x1e4e25481168e77) (w 0x53c0af878906bd 0x1e2615b81330146 0x16c43c48a550a7d 0x1e2609980a30b5e)) (q (w 0x1e2437784a90f0d 0x1e1e15b81d90f76 0x4cc44781590ddd 0x16c4f54789829e) (w 0x127c08a85690722 0x16cc2d7846d0952 0x3043c487af029e 0xd523ccc1d90f76))))) (q (q (q (q (w 0xcbc19a825f0af6 0x189431387d90f9a 0x53c3ab85a50f32 0xf022bdc1d90f76) (w 0x15ec22080651236 0x16cc2d787890f5e 0x1d5c0ec87bb0266 0x16c42fc457b8182)) (q (w 0x14fc21a80a30b5e 0x15ee1a081330af6 0x19b43e684970b0d 0xac43ec81ab0c4a) (w 0x16d4074898b048e 0x1d5c2d982030b62 0x61c0c4857a8407 0xa043d08203052a))) (q (q (w 0xe6c18c87870eda 0x80e3ab81d90f76 0x80c09985351159 0x2a5c377457b8736) (w 0x44c2d2c7af00e6 0x304099814f0f12 0x1e2625787208f0f 0x1104377816f1515)) (q (w 0x1e1c29f87890f5e 0x1bbe06082bb0266 0x1ac40d1806f03d1 0x3a407d80f90562) (w 0xa540c386ef0146 0x7643dd82810f42 0x1db41cd82030576 0x189c58442038af6)))) (q (q (q (w 0x24843c9457b8f9a 0x1eec09980e3058a 0xe6c377c2b703b2 0xabc59782888f0f) (w 0x1e1c07480fb01f2 0xadc10181d90f76 0x68c2bd42898736 0x16cc2d888b90796)) (q (w 0x1d5c10181d90f76 0x7a22bdc2890eda 0x68c0c387890b4a 0x1e8445c82950182) (w 0x1eec09980a30502 0xa243b6820303b2 0x2c4c1cd857b0576 0x80e144876d0406))) (q (q (w 0x1eec16284d11139 0xa263b6813303b2 0x1e0414481d70405 0xa2621d885083af) (w 0x1ac21cdc6ef03ad 0x3ec07c8b2f12be 0x7643dd82b70736 0xe6e0eb820305a2)) (q (w 0x15a22bdc59d1131 0x1c3417787d508fa 0x7fc07080dd0342 0xb442d985af0b6a) (w 0x295429c41ff8eda 0x16c40ff848109a2 0x80c09980a30b5e 0x1eec254846d0736)))))))) (q (q (q (q (q (q (q (w 0x59c57d40a383b2 0xbbc57e87d483ff 0x12a40ff847d8e1a 0x80c16881d90f76) (w 0x28c15d839b0eda 0x59c23e45a583ae 0x1ac403784a91632 0xaec2d280fb01f2)) (q (w 0x75c1cd876d0146 0x7643dd820305a2 0x58e0b18a948147 0x11b4254880d1659) (w 0x80e268854083af 0x75c099439b8882 0x28c28181d90f76 0x1ac428189f883af))) (q (q (w 0xf9c1f680fb01f2 0x4cc051851507e2 0x6ec0ec87bb03ae 0x4ce0c388468147) (w 0xe740208047039d 0x75e20f8a0c8377 0x282a0ecc51b091a 0x11c0e6439d860a)) (q (w 0xfb6192865c87cf 0x1fe418886370e21 0x288c3bf43f19096 0x1a8a23ec5a70b5a) (w 0x83c0fbc2f503ee 0x166422e83ce85eb 0x169603586be8a37 0xda22d7c9ef0b01)))) (q (q (q (w 0x844e945b1860a 0x8401281d08b67 0x16b42d5860a8b6b 0xadc0b985b08d47) (w 0x62416f829a8b63 0xcc631983308d63 0x1a1614081890d09 0x1bbe31982c10cbd)) (q (w 0x164c2ea855710b9 0x1d5e16d8b388e1b 0x1db618e83270d2d 0xaa23c0c8210f05) (w 0x229c4bd4787856e 0x1e262dd884b05a2 0x3cc248804107cd 0x1e4e018881087cf))) (q (q (w 0xa6a3ccc05b039d 0x2c223d7c18905d6 0x1eee31185570baa 0x158a3e2c1ab0af1) (w 0x164c2b147cd8c2a 0x1f662e481a08fab 0x20543eac5570fa9 0x28c19c47ff8ed2)) (q (w 0x82605182088673 0xc32408c0a310f5 0x28c469430d8146 0x21ee051891890bf) (w 0xbfa453c0a312d1 0x28c48642ff8146 0x4605180109157 0x5a137c0a304dd))))) (q (q (q (q (w 0x28c00d40178146 0x1e6e051879a8037 0x2452469c0a312e9 0x28c4fb48ef8146) (w 0x1b6605186d8921b 0x2592487c0a313b5 0x28c4ee49158146 0x132605184c89233)) (q (w 0x210a113c0a3044d 0x28c37a48438146 0x233e05188ce8deb 0x1cd2051c0a311b9) (w 0x23760c087430f76 0x1c1a48dc7bb0f81 0x1b52490c16702e6 0xc8434d495f8022))) (q (q (w 0xbce33b82f292cb 0x1b424b4c01b0d7d 0x25d6008801b002e 0xda44c5c3010671) (w 0xce41b1499b86ce 0x266c130826b10be 0x26f600b895e9337 0x9ac19c49d38036)) (q (w 0x15524edc36306d2 0xd9a4eec0110036 0xbec4f2c3391086 0x19b24f5c9db0612) (w 0x214e30c828b10a6 0xa524f7c2e30c95 0x5c4b449f78c06 0xb7c34d49698022)))) (q (q (q (w 0xba437c49f985a6 0x27de4fb86489417 0x19a2539c2d10fbd 0xc8c0924a8b8b96) (w 0xbe418389e4958f 0xc7442842f993b6 0x98c1368208863b 0x6c00b801c93cb)) (q (w 0x88432b4afb8022 0x5a40b886d695fb 0x277600b89dc8daf 0x2c0e0da806903d1) (w 0xd1a583c2150529 0x153257ac65d15ea 0x26cc1a34b098896 0x167c2dd87cc9367))) (q (q (w 0x1a3c35747cd8ff2 0xfe61fc83b88d1f 0xbca41ec83d0b05 0x236210bc23d042e) (w 0x17642bf42f3832a 0x2c662308550962f 0x159258ec5df0bf1 0x822590c5bb0b3e)) (q (w 0x216c08e4b2d8b92 0x1bc03486be965f 0x36c18682a89667 0x139c27a801a81b7) (w 0x2ce611c865c861b 0x89e454824f044d 0xda127c60d0ff1 0xc344de403792c6)))))) (q (q (q (q (q (w 0x13cc4e9430d89ce 0xca44d944e789ca 0x26f62e585809367 0x76a44ec50f1139) (w 0x68c15841db8636 0x2cf659e85b8968f 0x17e23b6ca830ed9 0x115c2a84a838b7e)) (q (w 0x2d2e22985fc9693 0x2d360b3887b06d1 0x2d3e0bf818103d5 0x29e217cc16705f1) (w 0xe444de4a798362 0x2d4621a83b8937b 0x7da4b2c31b12c9 0x5fc59041f78426))) (q (q (w 0x1a160c686849643 0x27725a9ca7f0671 0x12f44e94b5589ca 0x2d662e1833896af) (w 0x16025adcaeb106e 0x1f642b34b5d8482 0x1542c147d98ac6 0x1bd422485fc80ab)) (q (w 0x158c31c890d070a 0x21b44864b5f8aca 0x5fc0c288d696c3 0x18545af4b638b12) (w 0x2d7e2dd894310da 0x2d4c45385e315d1 0x2ba62ce8b5e8bc7 0x6c00880170d71)))) (q (q (q (w 0x2d9657487b296bf 0x17d431c85d71349 0x88410c871b1286 0x155c2b28b270ac6) (w 0x7042c6877d0b76 0x11242f9471b8b12 0x18e410489a50bb2 0x16ec38e894310da)) (q (w 0x17d41e18b5c96cf 0x2d9c17f85d90be6 0x155c5708563070a 0x16442c687770efa) (w 0xf0e2dd85890e3a 0x86659382190ac9 0x2d524dec1a31379 0xa0c59f492b9256))) (q (q (w 0x292a142c607050a 0x10ec29f46078b26 0x27e600489f88877 0x193a525c63b1659) (w 0x2d1227fc5c709fe 0x185459345c78d56 0x1a1414a4b2d8c9e 0x2d162ab8b26967f)) (q (w 0x195e3298a4b0cad 0x17262e48afd11b1 0x104246cc1890529 0x12ac48944118066) (w 0x292e2548b249227 0xd5257ec1851641 0x189c4fe43558b1a 0x1ffe32187fe93fb))))) (q (q (q (q (w 0xbe24cdc2b51335 0x184c42942f98576 0x1cde0d7873690a7 0x29221e1c3c30e35) (w 0xc4407282a909fa 0x1c6e0c188528623 0x114622884470021 0x214e57582490f75)) (q (w 0x14943cd801b12bd 0x16343e8479b8a56 0x26f4330495f8eb6 0x236e28688b711b6) (w 0x2c9a4dec1a30ce1 0x29262ab86070442 0x181c3dd81d312f9 0xb444594b218b76))) (q (q (w 0xbfc4ce8208964b 0x1d0c2ea8952933b 0x212a4a9c181030a 0x2d562c985bb1492) (w 0x2d7627484f913b9 0x35606a847110c1 0x207209ac4fd0269 0xd424348618bc6)) (q (w 0xdbc1b888b696cf 0x155c2ca889896d3 0x2db6121820896d7 0x23a257fc55715fd) (w 0x11fa5b7c5570336 0xb9434d4b71881e 0x18c425d4b7385aa 0x1a6a28bc51708ce)))) (q (q (q (w 0x2d6a175c2d905d6 0x1f9c46d45e38bc6 0x11c24946318a1a 0xdd2023c0f70562) (w 0xe341f980170036 0xdc424648db871e 0x236c243436f86de 0x5d60c4817486e3)) (q (w 0x2d1a5adc0030502 0xf942984b478502 0x13e44e94b7587c2 0x119c2474b7789d2) (w 0x19bc34080c696f3 0x3cc4c040c78006 0x8406340f38ce6 0x11a62348b288d03))) (q (q (w 0x22e2304c6090529 0x1b4a594c335034a 0x22825bdc0d101c2 0x26a228fc51f01ea) (w 0xdd433a48a181ee 0x4400d83f306f2 0x271431a8457002e 0x19d625984ef0aa2)) (q (w 0x224d4c69d13bd 0xbae17580c3018a 0xd9c1b48249114d 0x19341ae8b1c93bf) (w 0xdb44464b7d914e 0xdb62dd83870b3a 0x143c5bfc0f50925 0x2e0e0d588129703))))))) (q (q (q (q (q (q (w 0x1c325c2c4250bf1 0x18dc55e4b878722 0x2e2e199868c9713 0x2525c6c2810e2d) (w 0x61c33484331606 0x229c14a85dd04a2 0x68c18c836105a2 0x3d414088131012)) (q (w 0xaec4f5816f04ee 0x20dc5ac8360812b 0xe541b6874c8867 0x3d440984930356) (w 0x2545c487a10182 0x3140ba436d8a1e 0xcb455e87a1052a 0x204c4048469034a))) (q (q (w 0x3d428780950ea6 0xa0431b836d0f96 0x2e0c37c41758006 0x1c2428780f5012a) (w 0x1c5204aca5702ea 0x143c07a8afd1706 0x20b204ac0950e6a 0xe543bb80770b46)) (q (w 0x3d428784930722 0x5d45c1874682eb 0x2543be850f01ea 0x193452a853a812b) (w 0xe94298417589a2 0xdb633484e90c9a 0xeca1d2c5dd1042 0x254c2c385990856)))) (q (q (q (w 0x161e00a8181030a 0x193615d80771101 0x20b613b82bb06c1 0x16ec4f5c5931491) (w 0x26ac2ef817494ab 0xde255ec4e909f2 0x12042438471006e 0x3040c38b03157a)) (q (w 0x1d0c1408297052a 0xaec168848911ca 0xc2c453871102aa 0x20b201bc2770e86) (w 0x2e0a01bc03715da 0xdc3ad8abd81ea 0xde24488e50fa2 0x17e2581c6050919))) (q (q (w 0xe925acc6f3089e 0xce445385350912 0x2bf418482fb1086 0xe92421c6371286) (w 0xe964538339121a 0x14d4244830905f6 0x10cc08783649707 0x43e41b85c30672)) (q (w 0x124c55e83950e99 0x11043d5443381ea 0x140c29d84330dda 0x9ec2f588d10cd2) (w 0x13442e18339021e 0x295c5c1881d106e 0x143c219410f896a 0x12d408787350b87))))) (q (q (q (q (w 0x161c03e410f9086 0x18dc32c85e30baa 0x122408785878c46 0x178e1ca8b7e821f) (w 0x122447284b50f66 0x170c52a877c9087 0x1df22e1c291096a 0x170c4178b210bc6)) (q (w 0x170e31b89430a1e 0xc2417d87190749 0x250c2448535060a 0x1fcc5b243a58c6e) (w 0x178e18280f50e86 0x17d457085d90411 0x155c2c98b6110da 0x1d0c2f187d10b76))) (q (q (w 0x1dda2f1c771060a 0x17cc2ce882f8fe6 0x16ec2ee80f5092a 0x2af650884e9134a) (w 0x1e0455e824302e9 0x1bf40aa850f0c86 0x1d7417f85dd0b0a 0x214c3be41758e3a)) (q (w 0x1d7438e82ff02ea 0x15a20bac6371286 0x7f419f47819426 0xce4051433f83f2) (w 0x7f419e40a38612 0x18e446d433d83f2 0xdb23e6c7f90f9a 0xd3c1ac8adf0bb6)))) (q (q (q (w 0x208441b86e309d2 0x19d21a7c5bb1422 0xd3c3e48a5d06b6 0x255a1a7c5bb0912) (w 0x8245a9849516fa 0x13a417d873115be 0x29fc41088370dc6 0x19d21acc5bb1422)) (q (w 0x1e743b3435b82e6 0x1214060878886db 0x2c2421885f88dc7 0x2cdc24247898896) (w 0x243458e48538ad2 0x1f24abc2fb114e 0x5c433a4a138a4a 0xdf41de80650de6))) (q (q (w 0x1f443d983950dc6 0x1c4c41087710eb6 0x1fe430b8a5916aa 0x38c3f54a5989de) (w 0x1fae18289430c32 0x2b7a32bc8a70cad 0x1f3452ec4e909f2 0x27945618208957b)) (q (w 0x16ec30a863b05e6 0x2b0c45342f38b3e 0xcec11849e584ee 0x1fe417987cc9587) (w 0x242a179c4ef15fa 0x5cc2a84ae195de 0x17945614b098966 0x1e6612987988bcb)))))) (q (q (q (q (q (w 0x2672561c3f306f1 0x99c453430f861e 0x2c760878094933b 0x12242c383410ea2) (w 0x31c17a85b49643 0x122447285e285eb 0x10f426d85408bc7 0x2d9612a834a96ab)) (q (w 0x5d614883a502e9 0x21f619b80f510f9 0xe925b2c32916c9 0x2c863a3875b1642) (w 0x2df64ab839516a1 0xe1c46d85890e9a 0x214c596875306fa 0x18e4184830514aa))) (q (q (w 0x1fe442586150c2e 0x29ba5c1c7150b76 0x14345c18b8989a2 0x1d1c09a86f91642) (w 0x2df43d941358b76 0x257c1be838711b6 0xc1452a88530fa2 0x185430b86390612)) (q (w 0x20843fc884b0e86 0x2c862dd86431046 0x2c8433fc4d10cfd 0x25408785c296fb) (w 0x2562dd883714aa 0x13f404a81550e21 0x1dc204acb7d1642 0x25604a875d074a)))) (q (q (q (w 0xa440ba85e30f09 0xcbc59f4095812a 0x43e14088a108d2 0x212c16889c716d2) (w 0x14343fc86290cbe 0x25045a84175812a 0x16741be85f90ec6 0x1c645968853121a)) (q (w 0x16ec182830914aa 0x18ec30b86151096 0x113c46d45c38ff2 0x38c13484850bf2) (w 0x1b82429c15f0dc2 0x17cc134859d136e 0x214c29f84350bf2 0x1c743ae830f073a))) (q (q (w 0x196c2e581750b86 0x212c30b86290c72 0x25428685bb0ff2 0x22844e4868482eb) (w 0xa04234810f052a 0x2da428682d1138e 0x1bdc0af86da821f 0x2d8400c800f002a)) (q (w 0x196c2e585f904f6 0x16ec08789430c52 0x1bf2087c4fd0a1a 0x13f4087839d82aa) (w 0x1c644ab89d2821f 0x1e0438c45c3860a 0x172c2fc8b6102fe 0x185430c86290cb6))))) (q (q (q (q (w 0x13a42dd85c31286 0x10d4087839d09f2 0x134427e853d0a72 0x5d604a850d02ea) (w 0x18541848305164d 0xc262dd87f91096 0x14f429c8435021d 0x1da2087c4d10a1a)) (q (w 0x170e2dd83051492 0x1c4c5af85d70be9 0x43c2e18ae916c2 0x2d8c18484e909f2) (w 0x16242c685910786 0x16ec09a809502ea 0x209447c883a812b 0x1822087c6290912))) (q (q (w 0x239448f87e1038a 0x1f443d98395077a 0x1c4c0878ab50912 0x2954371837d070e) (w 0x185c41086430522 0x43e42582d10ff2 0x4d64bd829f0909 0xd34129825d16b1)) (q (w 0x58409a88db0bbe 0x1dc43a1830f07e2 0x20842dd8643104a 0xb443fc86390c2e) (w 0x18a448341359096 0x43c09a87f902eb 0x43c268889c821f 0xd3c1ac4095812a)))) (q (q (q (w 0x2543f5836d0f92 0x4d658887c0821f 0x13f414fca730e0d 0x1dec2dd8821106e) (w 0x822187c095021e 0x241c3bd434f84d2 0x25418787c9021e 0x2b3a1acc7f90c52)) (q (w 0x13f4383877b02a6 0xc3c3e4810f06b2 0x5d44a14359812a 0x1dec18787c906b2) (w 0x29ba04ac095021e 0x24c014410f8a06 0x24e314883a8053 0x31a0bac2810789))) (q (q (w 0x12d423f430f88d2 0x3145ad4359870e 0x38c242436d8186 0x260407680f28787) (w 0x3ce15b8b0481db 0xd321e2c0670225 0x17421f8c2e504b2 0x2522e1c65b047a)) (q (w 0x19bc35245d18a6a 0x141426a853c8bbf 0x19be1c38af88c13 0x1a961a08b1d0fa1) (w 0x13442fd85d90cad 0x1b8e29f853d086a 0xda37bc3411639 0x178a01bc6f71086)))))))))) (q (q (q (q (w 0xdc35243a5874a 0x1c440aa86e2806f 0xdc2cd858712a6 0x9dc4418489074a) (w 0x1ca201bc5d10576 0x208a1d2c1810c9a 0x190c20d887d006e 0x5542c3c53d09a2)) (q (w 0x1bf427e88228ba3 0x190c0ad887d006e 0xf5a01bc5870ba2 0xe1c25a80770b42) (w 0x60455b86da8b0f 0x64007801502fe 0x12d439045d184ee 0x1a6411c8a1a8bc7))) (q (q (w 0xee401183808c9b 0x143c01b4023877e 0x1a9606e866e806f 0x11a20c8c0250321) (w 0x162c3bb46e38a1e 0xdec2b146f78efa 0x6c46d8011002e 0x17d431a812b084e)) (q (w 0x162dd8277000a 0x4ae3e8858b0f65 0x1c763b4858b0ec5 0x29d404a897914b1) (w 0x13bc2dd864f0c2e 0x5243f94095812a 0x5261a68347028a 0x1202390c0e1016d)))) (q (q (w 0xb84566478181ba 0x1f344f288228fd7 0x167c32184ef1096 0x20da3e6cafd0b76) (w 0x1dec3e48abd13ca 0x2bf42dd859f0f9a 0x140c5bf47cd8e4a 0x20862e585710cd2)) (q (w 0x1f3604a80370f99 0x208e48582ab0af1 0xa7a3e6c9790f99 0xae4154877b0622) (w 0x1d9c0cc88ad01c6 0xbcc01b80950f9a 0x37812a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1139538263570653353),(3,103366241099924),(4,1823994134176776196),(8,119860593524869),(9,9076798003793396162710),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,11953958578110601961542),(20,4219253766397522438099373705625745),(27,2072663),(34,468430992672219143),(35,51682885386247),(37,999917878961578119),(42,74357498236005667501695111),(62,140204511650014),(63,936835043887792261),(65,7563957791726800871560),(69,14765711561),(71,53330676531260),(73,137997232881729),(76,8302034753247350743200),(81,9408979023550479835298),(82,4219246330294658346999938901147780),(89,14430101705),(91,8560239617486827618436),(94,7969898753537514381372),(99,126112335646474244),(101,69823350775825),(105,846777897163399315),(106,139102717714579),(109,6789217066326187851933),(118,14647138180724012105732),(121,972883635002056864),(135,122602056810525),(143,14765711508),(145,262466865186185465618499870747),(146,103908211408928),(147,14966317181),(149,1144040762612105321),(150,119859586490514),(153,11073396756),(154,8486511185232728072233),(155,102265387180181),(164,3800421132488285847600),(166,972891882211819656),(177,436884902143926289),(186,56630687735849),(187,1013428677508309140),(188,32040297801484556246286402),(189,1646739),(190,127008023060627),(200,1315075283132653589),(208,810742502202318980),(211,2150190453584585897409895756611588),(214,1148557008100319422),(217,10847144907794660253702),(220,8560329705974398263431),(221,807168341448865030987638505513),(222,563000535117430806),(223,126455515504774),(228,15101141128),(235,572025878461669447),(236,572025877991931983),(237,262470492037476332793661743148),(242,69827377856572),(251,307041168638452088749129244700),(255,972883634733424790),(257,121502545084448),(259,57181517570055),(260,102266259734690),(267,2251617368972795316747496375877660),(268,8707908162161353302184),(271,130857454665901),(275,631425893818114609917518667938),(280,1148548761964372158),(283,3355828239),(285,990910679036272788),(291,10134478898),(293,972878685320405128),(295,16980566236),(299,4362461201),(303,32038895664264827462058000),(311,77076142290422957662797969),(322,17614380569785721819540063253036343300),(323,140202833731774),(324,17614238560735380151424580822902341649),(345,554003234286264358),(354,14765711541),(358,9076770979996205965462),(359,1071986467646464175),(363,68723839295520),(366,68725651234845),(373,262463237855265752723526688774),(377,16980385961),(378,1382790499313735283148478972880297312118784006),(380,1148524019194282141),(383,1139514621721690274),(388,1139538263839088808),(390,68010231742057156204273716),(391,3468379714419549061124),(398,2150158270771006118245676999884844),(408,8523595835),(412,1148524020670759074),(414,12886466733),(415,17047216301),(417,15101141125),(423,837766849014022289),(426,56628070391816),(428,14765670601),(429,16980385985),(437,80273342496835),(438,2150150837085292667578302660321301),(439,6308945987),(440,990911779286139028),(441,12148088979),(442,887298196832829572),(443,896305396087570564),(444,950348591616016516),(445,124804368744580),(448,178125984538628),(461,995348848862035985),(462,864776896872185889),(463,12027736550504854511622),(465,9408884439714182586569),(466,106114214813768),(471,999917878962151559),(473,963883583378350214),(474,1035941177416278150),(481,120960373522613),(482,6789122477538799657095),(484,2251609936497483573855380341899308),(485,56629010014249),(492,1013428677844263047),(493,14765596853),(494,436884902144081949),(495,15053020595190753755202),(497,923326993851793540),(499,3837314625581896466439),(500,932334193106534532),(502,69827176546369),(503,986377388634980484),(504,292758717542432797),(505,119860593524899),(508,3837341644433029382212),(514,1013431976446263489),(520,108313439338637),(521,70124818809619494066225312),(525,6510272577),(537,900812291363815511),(541,436900846203306001),(545,262470492148165809933201719312),(552,1013429776953188485),(557,140204712566941),(564,6308945939),(565,1787978535861379090),(574,105561505751093),(581,69826371108929),(586,140201759989950),(589,999917878962077846),(592,1013428127551529110),(612,123709488177287),(613,8560302678878136598664),(614,1044941227764793479),(624,6308945958),(627,9335065932723052249140),(639,139104999809181),(643,122408425186410819356295234),(651,572007736318550042),(653,8523409190730717511876),(655,8523538497),(673,292766964349378577),(682,756685010740740136),(697,4058752127208774099017),(698,972878684649226373),(701,15168250020),(704,1071984270166769830),(706,16980025501),(707,13960290473),(711,118209647952019),(722,9298064316948259307644),(727,70126220825214540153864254),(728,1139534413736353968),(729,468396903785209861),(730,468400752277233669),(732,200118431744044),(737,110621398517228527652814911),(739,2576128490155799620174094575067180),(740,1139538264241963181),(744,869295894494994448),(745,1648386740299874350),(751,1463706163987136516),(753,905324691513852052),(754,1148541613930717359),(755,1144045712428351662),(760,68723839246372),(771,15839584420),(772,436899197472735261),(792,8560329651540653170750),(794,2072795),(799,1148555905367113890),(800,9076816018191502762162),(806,311994441502525245713119985703),(811,1139531664957227170),(820,140203706269886),(821,963869838073323654),(823,14765596820),(824,5839003686),(825,1787965337157812228),(826,16980385952),(827,1751958533056086060),(828,1842008532686258180),(829,99516138307731),(830,139102986444957),(831,121502545141792),(832,126112335646498822),(833,3318037),(834,2576128482901506729126833940480006),(835,3219749),(836,1008928926910300366),(837,163426221028544491710826299398),(838,262474118076930293647676858374),(839,10884056434532395089986),(840,252559716987521837668862312452),(841,1769972931565568044),(842,14352044320389790793794),(843,1783483730447679532),(844,14499618272979467206722),(845,1819512527466643500),(846,1842030525603495980),(847,262472305868950137102397882384),(848,8389484636),(849,7181320242),(850,14765596829),(851,3252551),(852,3318087),(853,14942340130748496445506),(854,3318097),(855,14610298737421724516418),(856,292763115857453076),(857,8117540269468389785732),(858,127008492937417),(859,80273342496875),(860,900800198816596040),(861,4503229787095005882048728666259588),(862,864771401797632064),(863,1134987379439861884),(867,12684795957),(868,1143994578694602878),(871,963850593599782998),(872,1035908187637710950),(873,1008886589873487968),(874,810728206269186100),(875,123705862881296),(876,9408708773487171616928),(877,657604719426961424),(881,6510272531),(882,9408979012007151026324),(887,69825297096763),(890,981897982156251301),(891,1035937878343753792),(895,101167217918116),(896,1134992872366907445),(902,17114652870),(905,126457260343401),(907,56628204609558),(909,9408839381174900383916),(910,1035937877538447412),(911,120411020026004),(912,8560239617486827618453),(914,5839003701),(915,436899746289025041),(917,101167217844371),(919,495453140528119846),(921,14094508180),(923,57181517258799),(925,2398355985748044693545),(926,123709958095049),(928,1144032512986611838),(933,2150098844208105591415721020260358),(939,68723436593188),(944,118761216090248),(950,32038932580268223836233732),(953,69823350874141),(954,463918595878494230),(960,120960776290461),(963,869298094323564692),(964,8707876633667238756512),(966,5839003698),(968,76169411014207791055470740),(969,98967322140813),(970,130857454805197),(971,118760746164371),(972,797212457570738214),(973,9408852910117267865652),(974,8523538485),(976,4026966036),(978,828761848581095571),(983,238715522013962260),(989,17114652838),(994,495453140528185385),(1002,15839584452),(1004,76473118397796776538341508),(1006,4362567712),(1007,4362567709),(1008,463922444504809545),(1009,69827377741886),(1010,8523849822),(1011,69825297276990),(1012,108313439240333),(1013,35738289086493),(1014,106115020243101),(1015,9408812373322977894598),(1016,468430990793293846),(1017,463922444504735766),(1018,8523849825),(1019,140203706269907),(1020,16980590812),(1021,1013416031379685512),(1022,66498963579883003948712076),(1023,1139518469944688692),(1024,69825297104918),(1025,51682885394454),(1026,92368977051688),(1027,4161183766),(1028,5838979125),(1029,140204713017564),(1030,9408839395470833500310),(1031,69827377725500),(1032,8302007725051375820960),(1033,51682885287958),(1034,130304208502836),(1035,139104798736604),(1036,101716972797992),(1037,119309091799092),(1038,140204712886460),(1039,120960776290485),(1040,9408695222550879985703),(1041,4058752127208035762239),(1043,13540387581146570522690),(1044,119308286689320),(1045,119303454769224),(1046,106115624304809),(1047,60453374994378207707791382),(1048,1062973770363863209),(1049,106115422920873),(1050,1013428677508702409),(1052,69823657410009289765077124),(1053,69827176415297),(1054,609136625549358436973267959942),(1055,9999646748),(1056,1112492474403037332),(1058,869298094323605664),(1059,3557064724),(1060,92368976379944),(1061,16980345020),(1062,101709120962600),(1063,139647976980532),(1064,262470492037476332793191841836),(1066,122604070346817),(1067,103366442524819),(1068,1139548159443738805),(1069,88517196365916),(1070,9408911461862038323398),(1071,869298644079460514),(1072,9408979015305954599074),(1073,8560262140434176327816),(1074,139102986543292),(1075,120959433859220),(1076,810736450055700532),(1077,963858837386477632),(1078,16980082875),(1079,88521222914112),(1080,170161456337575601869779096912309474443270),(1081,8302007697010540576904),(1082,69825498669118),(1083,9335065933273479381197),(1084,314468809833471633322033012780),(1085,869298643609600157),(1087,972883634532098184),(1088,7416460413525734768776),(1089,1139516820946288797),(1090,1040445326731427912),(1091,563017030140600349),(1092,9076816019291618558130),(1093,972890232944042132),(1094,118761350307988),(1095,7933005263191206428817),(1096,118761349873797),(1097,139102718148813),(1098,69823350849574),(1099,7969822190145429897349),(1100,127558517072036),(1101,1044953874564718728),(1102,53332488675393),(1103,274854729019115366590001463342),(1104,47832111587335),(1105,4685936917166730846270),(1106,69823350833184),(1107,1139516821281816738),(1108,1148557009711120606),(1109,58337681387915715420618897),(1110,123158255804585),(1111,95668719894569),(1112,69827377741889),(1113,4026966052),(1114,103912238432364),(1115,572010484829143110),(1116,4161183782),(1117,4685941425713019625513),(1118,109413085282471),(1119,990910675210543237),(1120,69827377856604),(1121,69823350874150),(1122,69825901010985),(1123,1071984268556165296),(1124,130300517498972),(1125,69825498677280),(1126,8191327264457340993574),(1127,1040433780048076967),(1128,85771571437601),(1129,9408947485158948569250),(1130,68725651431484),(1131,139103792021668),(1132,270245118056177705),(1133,14631420101),(1134,10939777126),(1135,3557081110),(1136,118761349423125),(1137,69823350931488),(1138,139652338819167),(1139,47833453740054),(1140,127558516768901),(1141,4362469408),(1142,53332153073729),(1143,631407757753825344061393076372),(1144,563000534983155732),(1145,9297861653862831333392),(1146,571992890360987677),(1147,887308094182588581),(1149,7084252354570109820981),(1150,4362510374),(1151,1108009218291196054),(1152,828761849185075333),(1153,1144038015242321948),(1154,118761685811348),(1155,69827176357953),(1156,130857454641328),(1157,4058752127208035762198),(1158,106115355779234),(1159,9408978994413287415970),(1160,74357239914028594649227462),(1161,1040455223679312073),(1162,1148544911525945506),(1163,869298644079460476),(1164,65894390187793823386845316),(1165,1148541061422694496),(1166,314470321470415540720478142508),(1167,3837386689776091471910),(1168,106113677393948),(1169,972878685790273671),(1170,7969822201691711471749),(1171,8523849815),(1172,1148545462221480112),(1173,5132006769542672493382499042590760),(1174,1013428677374115935),(1175,1013431976446255264),(1176,1013428677844263072),(1177,1049457474527338644),(1178,9076870067985174544455),(1179,972878685320429701),(1180,118757188673605),(1181,3837386689776091471913),(1182,9076843046387409870919),(1183,126457259827241),(1184,8486403092793753395252),(1185,16980590780),(1186,118761350267061),(1187,887266306565939208),(1188,1022418282630906004),(1189,8781690634858913120422),(1190,14430011573),(1191,9408965512751396298927),(1192,9335065929974206136480),(1193,127558852305022),(1194,8302021240249378193558),(1195,76473265890690621108625570),(1196,127008023036070),(1197,3837283095438514528273),(1198,869295893890195517),(1199,1144040760464621673),(1200,9408852906269715611798),(1201,14362534021),(1202,1819512527936544812),(1203,1139534415280095380),(1204,1135026966690889852),(1205,1135011022027219100),(1206,1108016365787996358),(1207,972892978166177925),(1208,69827377872958),(1209,69827377684545),(1210,1035947774888738918),(1211,9298194926832661831741),(1212,1040471),(1214,1148547662855143593),(1215,9408979023552426016954),(1216,119989355976491107170304004),(1217,810733703222796349),(1218,1013431976714764495),(1219,1148541614803321039),(1220,950367834143244420),(1221,9408708777335999340706),(1222,8389140509),(1223,4362510365),(1224,9408879913571211092130),(1225,9408708773486836179104),(1226,4990007617582793140820196918181929),(1227,7047444454062500708488),(1228,572010485097168925),(1229,9408708771837098868896),(1230,1139516821281841314),(1231,468430992672604201),(1232,8523726945),(1233,8523368657784919343254),(1234,981897982156210240),(1235,8523227183),(1236,33551602663459632861003820),(1237,1144034165945630846),(1238,16912310332),(1239,120960709107860),(1240,68725651243067),(1241,572024227247915055),(1242,69825296998447),(1244,468430990793490473),(1245,27491079413798),(1246,11207893057),(1247,563000535318634528),(1248,68725651284027),(1249,1148545463832150192),(1250,1013430876934627488),(1253,130857387614409),(1254,3837359659931050491912),(1255,108312969494662),(1256,3837359656632179630088),(1257,981897982156111924),(1258,990910128676315293),(1259,4362485782),(1260,76170591758970140002320532),(1261,77076142290422958132576416),(1262,981897982156013608),(1263,76471679362596846855012512),(1264,14905446628855839596585),(1265,981902380337037398),(1267,69823350874134),(1268,1144052852139499615),(1269,1062976518337495208),(1270,1013431975707672733),(1271,563009333223759925),(1272,121502545199136),(1273,77078245480477032680317118),(1274,563003286043754525),(1275,563000534983155748),(1276,2150098845719558045365482201071620),(1277,1130504673687797908),(1278,70126220933327874010955926),(1279,74357461274957479163379847),(1280,99515802632220),(1281,118210990350469),(1282,74357498236005667501834374),(1283,8560262142083443769477),(1284,972892981387763859),(1285,6198808639032118452264),(1286,69827377872990),(1287,66498484090639526938181777),(1288,17114833101),(1289,1148555359436939483),(1290,3837359659931050475552),(1291,9076798002144061571143),(1292,468430992672694351),(1294,53331683303456),(1295,130304812490844),(1296,1148538315999994054),(1297,563017030878896181),(1298,119859250946199),(1299,122607224676495),(1300,122601385640006),(1301,1130525566757953671),(1302,999917878961823879),(1303,7785431311700773118084),(1304,4990042280206309504225034221305990),(1305,6198763614035793461288),(1306,9297915687712309362728),(1307,124809335308436),(1308,53332622811168),(1309,972878685320413319),(1310,135805256892580),(1311,120960977502356),(1312,53332488675408),(1313,103912372674652),(1314,127558516908205),(1315,17614238560735380151456110419145769004),(1317,118209849221256),(1318,101167217918085),(1319,1108004270018969750),(1320,51682885484566),(1321,815243901531111464),(1323,140204712665245),(1325,123709823836308),(1326,1139533865859792992),(1327,1062977070509400240),(1328,1144037465621504206),(1329,1013431976714764481),(1330,7268863942938726662278),(1331,14497235077),(1332,140202632265903),(1333,572025878662783005),(1334,9076798003793396162695),(1335,53332622934045),(1336,53332488675357),(1337,12684107805),(1338,123709823795381),(1339,905324690909855880),(1340,2150190453584585906418744278794244),(1341,70126220906306276448305288),(1342,1013411081966747783),(1343,140204712665261),(1344,905324691513933972),(1345,130855843791021),(1346,562979093835128852),(1347,8302007716804031594644),(1348,5152341173534926822957440892027030),(1349,140202632265839),(1350,118761350340756),(1351,65289890186310837160968326),(1352,9408879927867479834831),(1353,562985691710398496),(1354,292768063391268881),(1355,53332622778385),(1356,563000534513369133),(1357,1013428677173084308),(1358,9076798002144061571207),(1359,6510092336),(1360,562985691106394148),(1361,572010485164728400),(1362,572025878663061569),(1363,8560158541697680457863),(1364,139102718148765),(1365,16980304029),(1366,35737684910100),(1367,47834259144711),(1368,7969862727490079981701),(1369,68723033743380),(1370,69825498456124),(1372,69823350931504),(1373,17114833084),(1375,123709958062225),(1376,9999712309),(1377,65894242622850078675615876),(1378,1765472083670319150),(1379,12684107808),(1380,121504558719036),(1381,139103322169492),(1383,103912372183072),(1384,9298059812248247607377),(1385,1013406682913554568),(1386,140204712763580),(1387,1071984268623061157),(1388,139103322169525),(1389,950360688592978068),(1390,572017632325853246),(1391,1008926177124515936),(1392,631406847849362325410199158806),(1393,14430052500),(1394,563003286044024861),(1395,14430052533),(1397,140204712976574),(1398,12818505781),(1399,140200484135007),(1400,1013416031782633648),(1401,9371756706103030153236),(1402,906210496653136089734894305340),(1403,572025879535558743),(1405,981897982155915292),(1407,129757875609764),(1408,9999654948),(1409,54432134520902),(1410,972880885954551968),(1411,490925348289396781),(1412,123709823779009),(1413,122604069830694),(1414,69823350833181),(1415,3837251556495415607313),(1417,10133946421),(1418,53332488618001),(1419,9076843046387410395302),(1420,1013430876934242449),(1421,8523137046),(1423,1013416031379587205),(1425,1148555359906750654),(1426,12684009508),(1427,8707908162161353261224),(1428,69822545518633),(1429,572013783833624617),(1431,65288783327616618700980316),(1432,7969822190144960209031),(1433,1135000024628928636),(1434,129757540286501),(1435,810742502202318997),(1436,572024227046481959),(1437,572024229798355023),(1438,4021867631414518071340),(1440,2150098843603384418182525842767876),(1441,68726724976693),(1442,8707908164910132330664),(1443,11207614486),(1444,1013430876934611104),(1445,1062977069167222960),(1446,7121271971552024608925),(1447,1044936280432255139),(1449,1148557006153965730),(1450,436891499951816733),(1451,8228243265655498244148),(1453,2150150837085292667578302660231172),(1454,1139532215585407016),(1456,1139516821214732450),(1458,571992889958408224),(1459,990910678431998085),(1461,15503794340),(1462,860289795288826018),(1463,127558852354181),(1464,1067474072463098061),(1465,14905446628856040898589),(1466,123160269340877),(1467,1139532215585505332),(1468,51683154124822),(1469,123155302629472),(1471,6308945990),(1472,6510272582),(1474,1071986468653228208),(1475,17114652743),(1476,121502545199133),(1477,262474118261451777580300820486),(1478,56628405936150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520250,get4 s2520250 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520250 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a04ac329068d 0x219c48040ad815a 0xc7c428429f871e 0x14a425584988623) (w 0xca62528498863f 0x175c4b647cd88da 0x209646d847e8baf 0x11bc2b185bd0a01)) (q (w 0xe1c44684870c36 0x210e0ad87dc906f 0x31a429c1a51681 0xc33986af09ae) (w 0x21f609082c690cf 0x1c86243872108fd 0x23e63e381c90f61 0x2c0a480c3ff0b71))) (q (q (w 0x15f24b6ca190832 0x1fe22bec57f117a 0x1de245ec63909ca 0x614310497b806e) (w 0x1f743c249b78306 0x15941118b26938f 0xdd448c851a9393 0x5c00d801112ea)) (q (w 0x189445449e58956 0x108c00b83b49437 0x295622b89d29493 0xc7a52cc1731261) (w 0x16842b5431f8c4a 0xeb442e4ab7870e 0x12fc280485d8bc2 0x1eea25fc4870906)))) (q (q (q (w 0x11fa02cc70d00b2 0x2b3646d8abd89da 0x23a246cc2ed11b1 0x287a574c19f1292) (w 0x2524154856909a2 0xa7e0cf838f053e 0x296a50fc4d307bd 0xde424c4a5b81ca)) (q (w 0x275400e449986ee 0x210a4eac4d109ba 0x2ad257cc6bd05a2 0x9745874ab585c2) (w 0x5b443d836295fb 0x186c59a829a9607 0x16dc33783590182 0xe1c324864709a2))) (q (q (w 0x6040c285828cdf 0x160e3968627074e 0x2c3e297852d13a5 0x2cba588c0370ec9) (w 0x2d3a23cc4d108f2 0x6044a54b1d84ee 0x16ec303494b830a 0x2cb623689b69643)) (q (w 0x2cbe39f817f1641 0x15fc2e5897112a5 0xc8c0c081850c4e 0x2cfe4b888dc966b) (w 0x2cd639a8b35165d 0x6140c080151079 0x188c28f8742907b 0x1af459a872d107a))))) (q (q (q (q (w 0x6400a800f0e6a 0x1c6441f82a6907b 0x60c16882e305d2 0x12e42464b3582fe) (w 0xff41fc4b4188ce 0xff631b8b2c87f3 0x20f641e85930e69 0x6435e8323167d)) (q (w 0x160a596c015001e 0x1cfc01b85838b2a 0x20f439a85cb165a 0x252e1d3894a965b) (w 0x1cb401b89270e7d 0x15fa4a5c7351296 0x252c36486230b2a 0x60439a883d165a))) (q (q (w 0x540078019030a 0xa5c301866e8b2b 0x6406080e30daa 0x12d405e8015001e) (w 0xdc39f817f166a 0x5400780190d7a 0x20f627881428cdf 0x252e0c2817f0ac9)) (q (w 0x2cd431586470b6e 0x1fca596c0370e7e 0x19342bb4b3f8556 0x18b41fc8a190ae6) (w 0x191c32583b90bfe 0x252c2b385b706fa 0x1c8c0c2817f165a 0x162c59a83950e72)))) (q (q (q (w 0x174a326c0370e7e 0x8e421086ab0d96 0xfe42b98577091a 0x17fc300862b0c5a) (w 0x1ce439186470c96 0xdc39f858b072a 0x15540e381488d97 0xdf41de864d0b3e)) (q (w 0x2cd436585b70ad2 0x162c1ca818502fe 0x1af401b873f0b2a 0x54007866f0d72) (w 0x14dc34f41498032 0x192424680651682 0x167c2ff86050aaa 0xfec4b681490aee))) (q (q (w 0x15a41be83b9077a 0x6140bf86cb0b6e 0x2cd41ca87390e46 0x193401b873f0b16) (w 0x1af42ca866f0d72 0x52600a800f0032 0x5fc0c182b90dfd 0x162c44c8728838f)) (q (w 0x16560c2817f0b12 0x1b243148625136d 0x1204268880f0c92 0x11b459a87a10182) (w 0x5400c800f0952 0x2aac4c7801c8c0b 0x6400786050e7e 0x6435e86cf002a)))))) (q (q (q (q (q (w 0xc52302c015001e 0x2be439884ef09e2 0x1c6407182c5054e 0x5fc0c181fb0c0a) (w 0x3c00c86cf040a 0xefa0a4c149002a 0x5fc2bd41fb8b16 0x2a1400e4185830a)) (q (w 0x15ee177801c840b 0x6406080dd0409 0x1552102c015001e 0x3c00c82bb0e2e) (w 0x1ca2302c149002a 0x1c5448583950bc6 0x1cfc0d58821040a 0x1b2430282b10632))) (q (q (w 0x25e407a8809006e 0x1654140872d01fa 0x178e00a8019001e 0x7a2326cae30e51) (w 0x5240c0817f04ee 0x24c41da87cc8cdf 0x189425481730a52 0x7ec2818a168d3f)) (q (w 0x1a7c3988441152e 0x19bc02d80730db6 0x52400a800f0032 0x1894254846d0ada) (w 0x131c4ec466f876e 0x19a433281ff12c2 0xac418c85cb01d2 0x15540d583cb132a)))) (q (q (q (w 0x5400780190cde 0x12a423682810292 0x165431283fd0c9a 0x127c29783b48cdf) (w 0x19bc30280e9101a 0x1cfc102864d076e 0xa042b6862507fa 0x542f184a908da)) (q (w 0x1cc454b85d0840b 0xaec3f2873f06b6 0x108c20243fd8292 0x145424d8731076a) (w 0x541db83fd0a06 0x1c5407483a50292 0x1d0c19b83cb055e 0x5242f184a9040a))) (q (q (w 0x1bfa102c2810ada 0x1c640a483a5856e 0x8160c1817f040a 0x23fa1fec4f1090d) (w 0x138c2a545d18a52 0x60c1d245e38a46 0x13c452d418382fe 0x13b427183f2874b)) (q (w 0x137450084848c0b 0x1a3c0d9464d89a2 0x12cc1fe41b38726 0x19be300849087fb) (w 0xb240fc833b0629 0x1a7e07084828d1f 0x2a7407c8a6706f5 0x186c30784a9093a))))) (q (q (q (q (w 0x1b403386ce8d97 0x1a403786ce8db7 0x9740ab834c8e47 0x113422c89aa8e53) (w 0x4ac022877488b3 0x1e8c55b868b0f66 0x181a022c7d10382 0x12d405e47398b6e)) (q (w 0x69c2bb83950f66 0x1d6c39c87d112be 0x19242ff87a30fae 0x2f63258215030e) (w 0x18042ff86030089 0x16dc10a81870c92 0x31406180bd0c96 0x27dc1488af30182))) (q (q (w 0x2bfc26e82ef05ba 0x30406280c3017a 0x192c57981870b6e 0x137417782dd13ee) (w 0x6643b840458522 0x10f426c8540817b 0x69e1d685d6818b 0x27a2bbc03916cd)) (q (w 0x27da214c0a90852 0x12cc0c3857709a2 0x236c55e89aa8baf 0x1ce623685270a46) (w 0x61c3bac847109d 0x208657187cd8182 0x1dd247fc59f0009 0x263438847758182)))) (q (q (q (w 0x12044b387db09e2 0x25b623687cd0952 0x29244b684050f09 0x1ce4271849b1072) (w 0x208454684810e86 0x12a424180390e82 0x1f4239cc7cd08da 0x68c0d5839112b2)) (q (w 0x1d6c2c881cd077a 0x45c08a82bb00b6 0x1ecc39386f292db 0x61c4b6814f02de) (w 0x1d0424084d106fa 0x11b425484830072 0x1cdc428496d8f66 0xb5417285090696))) (q (q (w 0x1f4409587110646 0x1bcc41c8165138e 0x1064220843d0a06 0x4540a785410a7a) (w 0x13443d187d70e86 0x120c01c87410902 0x1e143d9846d0952 0x1f2441087cd12da)) (q (w 0x12f437a42d58e72 0xe442fb849b0862 0xf041de8253086a 0x12040c3875b03a2) (w 0x15841be8933151a 0x12a424180390e82 0x20843e687b308da 0x1bca172c2d500b6))))))) (q (q (q (q (q (q (w 0xdf4172807313a2 0x1ecc23684a90906 0x1ce43e488210f9a 0x236a16ac2d500b6) (w 0x20e424f84bd0856 0xb54095862705cb 0x120c24080390e82 0x208423687430952)) (q (w 0x11b417242d58f9a 0x10c424d42e58c4e 0x15450246f5885a 0x189c1d6891080ab) (w 0x1f362768b488e73 0x214a410c4711411 0x17c405e491185b6 0x1ecc1c387d4817b))) (q (q (w 0x1d6c0e0895f0b22 0x25b626e872692bf 0xdc3ed81870179 0x213a05ec2d50f7e) (w 0x26560c380c10536 0x7244dbc06b0d91 0x110a0e4c17b0686 0x2b942a0850b07f6)) (q (w 0x192412e862d0c96 0x7243e484dd069a 0x1d6c3d187d7076e 0x72601b87db05d2) (w 0x2b944e0841910a1 0x13742a08b550c12 0x105c20c848c8887 0x29220bc3fb088a)))) (q (q (q (w 0xf040cf819d00b6 0x105c59e83f507fe 0x192c3b889e10d5a 0x1f5c4fb88d51382) (w 0x9541298591030e 0x1d6c12e86f304b2 0x10461118410814b 0x1acc20bc5f10ee1)) (q (w 0x121c20880a900ce 0x118405284d10aee 0x110c3e484b302e2 0x95412c86f3132a) (w 0x1ecc1a6825304ba 0xba405e875b0392 0x1e8c3eb8743025e 0x1efc01b87db030e))) (q (q (w 0x239429e40a585aa 0x2f626884f10f92 0x2f40a182d1138d 0x7260b280dd0682) (w 0x434069813b017d 0x17f2069c28d0222 0x28244998561013a 0x94c0e4879301a6)) (q (w 0x1b242c8847103a2 0x1d4033875b0f66 0x16c06e818700e6 0x5ec4db409d805a) (w 0x9740e885910f66 0x105a069c05b0eb6 0x78c03486c90e56 0xb404e86f301a6))))) (q (q (q (q (w 0x1efc01b87db030e 0x47415c8416813b 0x43606e84b302d2 0x4343e488e5152d) (w 0x61c05e86a50f66 0x2743df80370fb6 0x2f6052871105aa 0x474259841b0f91)) (q (w 0x1f6c2f887710572 0x1bcc0b2810d806e 0x3743df8187017a 0xb540528711013a) (w 0x1f442af8054817b 0x15c308861b0356 0xaf4359881f0ce2 0x13c408e8115090e))) (q (q (w 0x3741a087430966 0x106c3df40558eb6 0x15e3df80550f92 0x95c17384d30511) (w 0xb5c44e88ed1472 0x1f2447286f30e52 0x1e8c3eb816902ca 0x28fc3fe41118f7e)) (q (w 0xe4006889d09a2 0x13c42bb413b8062 0x15c09d87c90966 0x27405e875b0222) (w 0x1f6c052871101ba 0x15e16a87bf006e 0x884189829d053d 0x1f6c09f81430596)))) (q (q (q (w 0xc406e814f0682 0x2760ad87c88063 0xc601b803109e2 0xc40a780550139) (w 0x100c01340558f7e 0x1aac00480c907fe 0x18b41f384150d06 0x192446a89ab13c2)) (q (w 0x13ac4e089f70c96 0x1e8c3eb84d109f6 0x1f6c0e88345025e 0x61c16a87bf006e) (w 0x12cc04e402780ae 0x2ac23880270902 0x19c3d986c90b22 0x16c06986f300ea))) (q (q (w 0x61c06e803100aa 0x1d6c02b82d50f7e 0xc60a98710804f 0x432013c057004e) (w 0xc406e814f030e 0x1cc0ab86f28063 0x1efc02b80270062 0xbbc459402785aa)) (q (w 0x1dc424084f10e22 0x28ec07e84710e56 0x1efc01b87db030e 0x45c25981730576) (w 0x1dd40b984b30576 0x9c3c282d5030e 0x239454b86f28063 0xb6c5c5405580e6)))))) (q (q (q (q (q (w 0x1fcc409804705da 0x239414088b31012 0x3a43df81c10fae 0x37454087b3030e) (w 0x11438881670576 0xdc3ed88ad0ee2 0x15e3c287c90f7e 0x1ecc02b80550225)) (q (w 0x1c4406e81671502 0x1f244568771008a 0xdc3ed82bb0062 0x9c3c282d50f7e) (w 0xb6c0ac825e8063 0x134411689f70a7a 0x257c0a181d1039a 0x1c4410582250442))) (q (q (w 0xa4402287930342 0x1f6c3ad81870fae 0x13745374055806e 0x1fb404ec71100af) (w 0x19c364867b0176 0x12d43d98a970de6 0x1543b882b7022e 0x16c01b87db0f0a)) (q (w 0x228403180c6814b 0x154423828108d2 0xadc3d98771008a 0x29408a8113096a) (w 0x9c3c2818711ca 0xdc3ed80310eb6 0x25b2052c2d50f7e 0x2943e440bb82be)))) (q (q (q (w 0x228437180c6814b 0x1dc402288470502 0x7c0168113056e 0x9c3c28187014a) (w 0xdc3ed80310eb6 0x29616a87bf0f92 0x213c06e80450e21 0xb543df80370fb6)) (q (w 0x11a44508680817b 0x2394423828100aa 0xc43ad8027030e 0xdc3ed8045017a) (w 0xb544b182d50f7e 0xd7c145890c808b 0x15615b83030fda 0x200c1578319013a))) (q (q (w 0x1d0c022877111ca 0xdc3ed80270f0a 0x29407482d50f7e 0x27d2022c7c9017a) (w 0x53c0b3871111ca 0xdc3ed87c9008a 0x9c3c282d50f7e 0x11641328028808b)) (q (w 0x13b427180791356 0xb436486b302f6 0x28ec110885f0606 0x213c15b80f30ff6) (w 0x12cc01887430ee2 0x9c3c2804502e6 0xbbc41e87108053 0x61c0d082211166))))) (q (q (q (q (w 0x1e4c0b980370fb6 0xbbc2eb40a58522 0x2942bb84f10e22 0x12cc3df80370fb6) (w 0x1c441778994814b 0x11401480a501ba 0x1f6c01387850062 0x9e16a87bf006e)) (q (w 0x150a014c3f70701 0x3740bb403185d2 0x2962918012808b 0x2f615a827703d5) (w 0x1a7a064c3a70a35 0x13ac24040d38712 0x1c4455487da821b 0xff2088c2e305c2))) (q (q (w 0x35c240413b81ba 0x3a44eb40d788e2 0x12040178988827f 0x13c409d8a3b023a) (w 0x55c54a417782d2 0x78e2e28b4a8393 0xac068806b0da9 0x95e07c849e8057)) (q (w 0xa261f083eb0a01 0x4214ec5030d75 0x274a14fc9190742 0xad625e8425080e) (w 0x120216ac0b115c5 0xc4e26884dd107e 0x274a1a2c38d1535 0x3e436a438189c6)))) (q (q (q (w 0x1741cf438981f6 0x139c5a489d280bb 0x29521cfc8bd1262 0x13d44e943a18896) (w 0x27b4186854a87cf 0x148c1d0430d9262 0xf9a1fbc54b0aa2 0x24c418683f70a46)) (q (w 0x1940fd430d82da 0x11843b189410dbe 0xf9e3b4843508ba 0x153c25885730ec5) (w 0x2c443b78a0d0a06 0x8642a985cb0912 0x1d142c685fd0be6 0x1344259855087fb))) (q (q (w 0xf9c1fe85b71182 0x1dbc3b4874502e6 0xd921fec4891622 0x172c4b88319116a) (w 0x18ac2fe85fb0b6e 0x9dc2448b110ede 0x248c36a440387fa 0x12cc12581f101c2)) (q (w 0x7ec02d884d0ff6 0x10d422e87631282 0x7043b483410806 0x7ee0b983fd04ee) (w 0xfdc49887cd0701 0xff60b9824b894a 0x1b0436f890112b5 0x17cc33b843508c2)))))))) (q (q (q (q (q (q (q (w 0x16dc3b585cb0b9e 0x1b7c03283548807 0x140c1b28abf04a6 0x100c4b88a0d0632) (w 0x14d443487450b1a 0x99c2f344038682 0x1d8c22e8a5f0be6 0xb4417885b70806)) (q (w 0x1bec324864505ba 0xfdc498830d09a2 0xd043158869095a 0x7ec3b285350cb2) (w 0x2d842fe41fb8ed2 0xc24273844b12ae 0x1c640fd876f102a 0xb7624a854e83f7))) (q (q (w 0xbc60b389931699 0x1f8a184c1550df5 0x24f4246430d8a1a 0x229c5b043f7941a) (w 0x54437d440384ce 0x105e0a7855109e2 0x105c1f385ef1689 0x159a1f3c7450966)) (q (w 0x1d9a20bc7930fd2 0x9dc13883e702b2 0x20da1f3c27b0dbe 0x1d8c40d8899166e) (w 0x14d43b786fb0176 0x111633f81428887 0x105c221887b01ba 0x111220bc6df0e32)))) (q (q (q (w 0x110e06e871910f6 0x120c51b839b1035 0x1b7c06e84430fd2 0xac1eb439b8c36) (w 0x15041c38837086a 0x2ec26e87631036 0xae3b785350df6 0xac0b3839b082d)) (q (w 0x17ac303402b8dbe 0x68c1c889410b02 0x1d8c03281cf077a 0x94c1be838711ee) (w 0x1b7c13b874504e2 0x2a3a0e7c76504f6 0x2dc2b3800b005a 0x12cc241861b08e2))) (q (q (w 0x155c0fd87708737 0x274c2b3854f0a56 0x38427181a10742 0x1f340e7839b0e42) (w 0xac3b388690966 0x99c1a0876507ce 0x100c13b827b04e2 0x16f45ab402b8e32)) (q (w 0x28f42b58a9d059a 0x3441c481a10daa 0x12a4241872101c2 0x21a412541cf88da) (w 0x1944e881fb8ece 0x73c1be83870ec6 0xac36f87450682 0xae138827704f6))))) (q (q (q (q (w 0x23aa1cdc83f0225 0xac3ae825302ae 0x2cc41a83808057 0xe06252846d0116) (w 0x12021f3cacd13a5 0xf9c27180a50162 0x1d140dc8b6f0daa 0x164431385570e72)) (q (w 0x12941c087630e3a 0x18821c0c58908da 0x2c405a849d098e 0xb9405c86208163) (w 0x2c424084830982 0x2c62ab862708da 0x1f5205ac627034d 0x69e46d80b98b7a))) (q (q (w 0x1b5405880b513a6 0x155c3a281b916de 0x1c643b1871d0b22 0xad41e742e58b12) (w 0x22a15ac6b5074e 0x13ac37d815f0406 0x117c22986df13a6 0x161c04580b3086a)) (q (w 0xad43b4858d0e8a 0x162417283870116 0x148c1f3415f8952 0x57c1c087668407) (w 0x3600680b082bf 0x34405888db0905 0x1b54058c46d0952 0x155c38c81b916de)))) (q (q (q (w 0x12120dcc593016a 0x23040d084d1006a 0x159c3b785b70b7e 0x155c2b687ff0faa) (w 0x27fc1f742b58b26 0xe3c46d83890162 0x2c6313846d0e32 0x164c3ea85bf039d)) (q (w 0x73c25480b0839f 0x2c62c980b50372 0x20fc1fe82e90eb9 0x134418984810ece) (w 0x12a423686471182 0x6e640a862b0b6e 0x1d720e7cb0f1019 0x1b7c04f816f1176))) (q (q (w 0x6ac0c381cd00ca 0x14c4e485650432 0x126c365804b0722 0x1da40af87190d76) (w 0x1dc40dc87450162 0x12a41c78389039e 0xe1c3b1846d071a 0xc4c31a876e80a7)) (q (w 0x120441f81550a7a 0x140c29184bd0ece 0x236c23684a900a6 0x288453683b480a7) (w 0x11b41c481ce813f 0xe341c787710952 0x1094524849a839b 0x183c2b28b2715ae)))))) (q (q (q (q (q (w 0xe240dc82cd0dea 0x14c1f581cd0952 0xe341c780b108da 0x7745254053870e) (w 0x6e62b285f703be 0x6e42db88c11029 0x1b54068848109a2 0x1dc437a83af0846)) (q (w 0x14c236838d039e 0xe24254849b0d96 0xac36f41b9871e 0xae2b081ed04f2) (w 0x1d7408c8b0d107d 0x736129827703ba 0x1d9c32a81610249 0xbcc5bb86390df6))) (q (q (w 0x7342fa41259556 0x1dbc4b885cb00d2 0x159435d84a90ee2 0xc9445885030d96) (w 0x1dc432183870e32 0x12a41c78389039e 0x736029846d071a 0xc940e681250edd)) (q (w 0xe3425481cf0ee2 0x14c1c488db08da 0x28b45534125871e 0x1dbc09381cd8d76) (w 0x4943ae8277000a 0x12a40e787710e32 0x14c1c4846d071a 0x1b7a092c38f070e)))) (q (q (q (w 0x148c03987670176 0x7fc0e681f30df6 0x1c643ae884d04ee 0xe2425481c10ec6) (w 0x28b4034802a839b 0x15840e688550d76 0x1c6446d8125102a 0x73c3b8838702be)) (q (w 0xe34254838f0712 0xd2a015c05308da 0x1bec3ae825302c2 0x205455580050bee) (w 0x1d9c19b87e30ede 0x6e42818527084a 0x73c3b8802b0dea 0xe3c23684a90712))) (q (q (w 0x122a002c053071a 0x1fd43b7402b8a2a 0x1c3402c83b280a7 0x6e627183a0824b) (w 0x1f7a0e6ca410ecd 0x13ac4e941dd9306 0x15041848407089e 0x1b7a0efc4d1086a)) (q (w 0x10d42a081df02b2 0x151412541df89a2 0x1fba0efc1df0ece 0x6e40e642198fee) (w 0x77c3b284d1086a 0x109c21182188373 0x77e2df87d4839b 0x1d12125c1b90115))))) (q (q (q (q (w 0x1f7c3ae42e59656 0x139c16889570df6 0x1fe44a181b909ee 0x1c6419b865f0c52) (w 0x2dda179c76f0b76 0xe06588808b0166 0x1dc41dac51514dd 0x105e0388a2e87fb)) (q (w 0x286a184c3090a79 0x2d2213c5db0a5e 0x170c32f40b58b26 0x196c20f83b88887) (w 0x151a20fc511086e 0x139c29488bd0742 0x28321d0cb110966 0x203c1608645042e))) (q (q (w 0x29c210bc62b0fc6 0x6e42a5444589ba 0x1894469444f8a9e 0x11661d889a288a7) (w 0xea4035824b0299 0x113a125c763094e 0x13c437d81dd10d2 0x3444b384810ede)) (q (w 0x25ba245c5350daa 0x11b4245848d81c2 0x40445f448b8952 0x80a080c4a90712) (w 0x12a4236848b0a4e 0x255429383e68407 0x80c07d804f0096 0x2c52101c4a908da)))) (q (q (q (w 0x1b7c3b183e78882 0x404036807109a2 0x13ec18441018712 0x1dc440681cf0a06) (w 0xc26268846d0fea 0x13e437d81cf07f9 0x11b4184876f1556 0x4040e7c4d10952)) (q (w 0x1b5406889af0203 0x92e3b1824b00e2 0x1b5406881010901 0x2a5a080c4a908da) (w 0x19c02586df0a06 0x402125c24b0952 0x12a4236824b091a 0x40410187668203))) (q (q (w 0x80e0ee86fa8203 0x2242125c50910a1 0x384254830988da 0x2e2441f43898712) (w 0xb3446d848308fe 0x140c4b087670c4a 0x11b4254880d0a5a 0x167c17243fd8712)) (q (w 0x11fc05880050ed2 0xe24254846d039e 0x161fe8771066e 0x1f8c00282f30ecd) (w 0x161fe8771066e 0x37443940b18a06 0xb442778652839f 0x1bec10187df0ede))))))) (q (q (q (q (q (q (w 0x14543b381fb039e 0x2c424e860d000a 0xe2408084a908da 0x1272002c3fd0ee2) (w 0x83c1a540b18c4e 0xefc01483bc8203 0x18dc11386668053 0x89e0b5854883f7)) (q (w 0x2db2172c4371439 0x27ca10dc2c90436 0x2222179c3b30856 0x11dc320438988ee) (w 0xefe0ab86ea8767 0x227a1fec8db0ac5 0x197411984210972 0x190c4d683470cbe))) (q (q (w 0x203c3158a230802 0x13b44ee434785c6 0xe1c0ef447789c6 0xdd42cc83d283bf) (w 0xfec428448b86ee 0xd341a4864b045e 0x239a253c9bf1382 0x209a01fc041007e)) (q (w 0x203c3238af50802 0x18ac32484b90c56 0x131e4b887e30842 0xce432c820511b9) (w 0x13d631285d089cf 0x14f429f84d3148d 0x8f450645119472 0x13bc52e451b8fc6)))) (q (q (q (w 0x39e0738ae88a87 0x32212bc47504ad 0x14bc0e640c98956 0x73e25981ce839b) (w 0x86223ac18113bd 0x16a44d442198a5e 0x16061f989e48a8b 0x3b22c3c36f1301)) (q (w 0x1a8425340ed86de 0x284122809686df 0x233c05e40978152 0x155c52281991066) (w 0x2e61c280b88143 0x79205ec63d1425 0x9042bf42458b6e 0x90631186150c7e))) (q (q (w 0x5e635181790c15 0x129e3d885910eb1 0x72c108820f03c9 0x854459418b8316) (w 0x1602108c2ed03ca 0x32405a8913070a 0x12e432440c98ada 0x26ec0e544b98c5a)) (q (w 0x37e06f8ab08397 0x160607c80fb0da5 0xb0616182c1055d 0x2c62161c15d1529) (w 0x5ae25284f702d6 0x5ac2ccc0370f6d 0x170e293898482d7 0x13dc43245d192ea))))) (q (q (q (q (w 0x1df40ab88e28baf 0x1f442eb82d10616 0x13fc0b586ed0c6e 0x166427b88bd0ba2) (w 0x75a0b5c599095a 0x38c53b41d7883a 0x1d62185c2b700ea 0x8f42bc441d806e)) (q (w 0x257414b44ff846a 0xa22bcc281055e 0x204426540298bbe 0x16340d587f08997) (w 0x175e3958b328ba3 0x179e13b82bb06cd 0x139a2f5c9790fb5 0x9dc4be89910b7e))) (q (q (w 0x169603885a48be7 0x1fea2fec2b90f21 0x17f415c88ad0bae 0x18262598a868bfb) (w 0x3d43f985d90f9d 0x1ac02487b104a2 0x1e2024c50f009a 0xd4c02486bf02f6)) (q (w 0xa8c526891706ba 0x5bc08c86090f8e 0x2b4429d4049822e 0x207c35f84d100d6) (w 0x12430f828d091a 0x4640a7816f0a1e 0x12630487c7022e 0x5bc568814f0a7d)))) (q (q (q (w 0x1f1c2878049096a 0x17aa024c5fd0c12 0x124128c73f0db2 0xe1c23c84868093) (w 0x4242878105111a 0xd4e0b987c70092 0x119440f84d10a75 0x143c1a98ad1091e)) (q (w 0x5cc084816f0f8e 0x42602480e9029e 0xd4e246861f1249 0x2c12084c10904a1) (w 0xfa128c70f14e6 0xbac423403d807a 0x19c35f403f9166 0xd4446406d80da))) (q (q (w 0xeac4b486bf08de 0x16941eb83d30892 0xe1c5b584b502f6 0x1d642c687cf0172) (w 0x268205cc589094e 0x1afa1aec9cb0b96 0x9421d5c0fb01f2 0x1f1c16186f102e2)) (q (w 0x17f43ac83230836 0x11e609783ab0f7a 0x19ac4108411054d 0x2b4c05480510d7e) (w 0xb44378825308c2 0x1f1c3ef82c30696 0x11e4083810b0836 0xeac3de85fd0eb2)))))) (q (q (q (q (q (w 0x146097832302a6 0x157c3ed85db0bed 0xa9c2b0897912d2 0xa34410834509c6) (w 0x454033806d0d66 0x1bc4129817108c2 0x1f7c161834b05a2 0x1d6439f832302a6)) (q (w 0x29d2054c2b70f06 0xd12085c46f09c6 0x1bc2161c4b301c6 0x9443d8817115fa) (w 0x61c1c387590172 0x42437f85fd0f06 0x38c243873f02ee 0x1ef453a861f0966))) (q (q (w 0x1440544411858a 0x1ef425980e300a3 0xae415b8783058a 0x5a44e240a98822) (w 0xb0c4b480a90e1e 0xe3c3e384b30216 0x1f1c25980e3090e 0x90e121827c8153)) (q (w 0x14ac2ed87f71121 0x17ea13ec4b30bd6 0x90c208c5f90ab6 0x19a43fb833d0906) (w 0x12cc29585db157e 0x9f402842438896 0xb0c4b484b301c6 0xadc3c182b90216)))) (q (q (q (w 0x1f1c05484f10e1e 0x22ec1c888cc80a3 0x90c0d587db04fb 0x11b439c85270f9e) (w 0x2e419180510f7a 0xadc15c87830eb2 0xb0c4b484b301c6 0x90a028c7c70216)) (q (w 0x42c161896901c6 0x23bc16e42438f8e 0x1cfc295824302e6 0xb0c4b484b301c6) (w 0x90e02887c70216 0x1ef408482510f05 0x45c08e83530756 0x2a427884b301c6))) (q (q (w 0x1bc2128c0510f8e 0x5cc0b887830196 0x1d6412187db04a2 0x5cc3c840cb8f8e) (w 0x9462eb811c8487 0x13c402880cb0486 0x38c3e384b30152 0x38c15c825080a3)) (q (w 0x1e0c3f681088153 0xeac3de866b1086 0x474582835305a2 0x14407181171476) (w 0x203407482c08197 0x140c28489e910a2 0x150429e8a15087a 0x253423684d106fa))))) (q (q (q (q (w 0x1ef412c8255058a 0x56c421841b0696 0x2e43cf87d30646 0xadc3c180a90eb2) (w 0x2e63d880cb00a2 0xeac0b1888f0de1 0xc8c20d87bd1406 0x32c15b87830172)) (q (w 0x14407180a90eb2 0x4643cb85a48153 0x2b9c3de40b981c6 0xadc3c180510836) (w 0x20344f440b98172 0x11b4268853d0a06 0x1e0c20d87bd058a 0x2a40a78051056e))) (q (q (w 0x1b40b186f08197 0x14442182d110ae 0x32c08c83230eb2 0x12f4025406d81c6) (w 0x11b401789d900f2 0x1243de82c5129a 0x14429a816f02ce 0xbe07181190152)) (q (w 0x32c017806d0f05 0x2ccc08c402f8172 0xbc07182b90e56 0x3ec1688a64805f) (w 0x106c3de8349129a 0x1e0c191805101c6 0x2a40178107029e 0x25341c783aa8093)))) (q (q (q (w 0x12443f81090f7a 0xbc082810701c6 0xb456d402f8152 0x15f2024c0e3091a) (w 0x106c3c1406d8b26 0x12a43de8051056e 0x106c02840a9805e 0x2e601784a90f7a)) (q (w 0x4240b3873f0db1 0x2a407184a90f7a 0x32e01780b90f06 0x172c45b89350f9d) (w 0x2b743f388a30346 0x1542868319055a 0x9fc30e80cb0fb6 0x4243f681670c26))) (q (q (w 0x38c39f80b90f06 0x1ef425a87b100a2 0xbe054802f0952 0x1b62028c3371001) (w 0xc8c0e44055856e 0x85a05cc6f10153 0x145c29e880f0262 0x146a065c50d09a6)) (q (w 0x1e6c22741058a1a 0xe4c4e641078f9a 0x4c6139834e8213 0x22620b1c15b1195) (w 0xb630d80b7005a 0x185c2328a290cd9 0x85e21b853e816f 0x8b411982b30c89))))))))) (q (q (q (q (q (q (q (q (w 0x2144193834b0b72 0x1aac36182d7137e 0x2c444b9876e8467 0x1502121c0050eca) (w 0xfec322425186de 0x2caa139c4d90a72 0x11a42ef42ad8a2a 0x142c011803d00c6)) (q (w 0x1d92011c3930212 0x1c344a0403d8a1e 0xedc01e8b7f0722 0xf600287650ee2) (w 0x6840dc83c70aed 0x2dac38689151386 0x18e2ce871903be 0x11fa0efc0f50ba1))) (q (q (w 0xf3c1e981b9005a 0x77c1c8881b070e 0x1d142ce80630ed2 0x1d943b8803d0ec6) (w 0x1d92016c767000a 0x1d743b380050836 0xad43b4402d805a 0x18ac0ec8b3b08ca)) (q (w 0x19e201ec0050eca 0xf7c0d582070316 0x1d7c01e8879113e 0x1f8c2348af7020a) (w 0xe1c315850d04e6 0x143b28aa50196 0x8a01ec7450ed6 0x1d8c49d889f086e)))) (q (q (q (w 0x2bdc0658273007a 0x1d94552850d020a 0x1dac01680050c56 0x8e3a287670ebe) (w 0xfda01ec0051621 0xad4286861108ca 0xe1c2ab8765005a 0x16440af87690ec6)) (q (w 0x1dbc01185890b1a 0x8e3b38745007a 0xb63b3838100a5 0xe6a01ecb3f123d) (w 0x14fc551814f09ba 0x704426810900b6 0xe4c24980e90046 0x2a94065803d113e))) (q (q (w 0xcd457b862b04e6 0x1d8c3b5875f0fc6 0x1434588876f005a 0x10dc3b380050eca) (w 0x9cc57b803d113e 0x1dac3f180cb066a 0x18ac28687630ebe 0x1d94588876f154a)) (q (w 0xf63b3802d000a 0xf438e85890c61 0x1d9c01680050eca 0x106c3ae402d866e) (w 0x8c38c82f9007b 0x137437d802d0ee2 0x1224588876f0ece 0xbe453886fa80a7))))) (q (q (q (q (w 0xb43b880230e32 0x1d9c01e80530ece 0x8c00287648047 0x142598106800b) (w 0x2c4421383a08047 0x8c0b482030ede 0x12b41cf402d800a 0x1201ec0051622)) (q (w 0x90c3b840538966 0x9f2016c75d005a 0x18e19281ab0b1a 0x7ac0f9804d037d) (w 0x9b42cf81950197 0x14c093844e820f 0x8c3b8803d0ede 0x14d4016834110d2))) (q (q (w 0x13c41134005800a 0x29c20580888047 0xb60fc8265132e 0x216a01ec4030b61) (w 0xf43da836911ca 0xc142018361121e 0x212c268872d056e 0x1c8c0f9403d860a)) (q (w 0x9dc1b981990b3e 0x83c1e44053856e 0x21d41988a390a7e 0xd2c471802b136a) (w 0x72a015c32b02b6 0x14ac4974089834a 0x16ec4ab86508213 0x19a410d85f882bf)))) (q (q (q (w 0x278c29585db0896 0x16ec4a184e509e6 0x62e31b872d0ff2 0x1b20dcc0550009) (w 0x1b631185d50aae 0x138c0e5c52514c5 0x77e42f800483b3 0x278a0fcc4ef1095)) (q (w 0x12101c4e509e6 0x14ac4f1420f860a 0xa24344421b8a4a 0x155c2c98a44844f) (w 0x9b625285e28487 0x21e213ec0fb08b1 0x18ac10887e304e6 0x6bc39b823e8567))) (q (q (w 0xad619a82370b9e 0x173c0d789a7047d 0x1e82160c335046e 0x8d453c42c385b6) (w 0x8d614088070562 0xb760748337100d 0x4e312852d0025 0x78a11dc4ed0475)) (q (w 0x12c411d41e384e2 0x79410a829a8477 0xdc3da421585da 0xcf61d9801a860b) (w 0xa5c1a5c6031445 0xd4e22e84ca869f 0x2de21b7c2e30f41 0x137432543818a0a)))))) (q (q (q (q (q (w 0xe5c249439385de 0xb8c421439781ee 0x3a40d189fc8737 0x8c21cfc9e71186) (w 0xa0439d42318bc2 0x24421d9c2e30743 0x22aa1e3c00305da 0x432137c26f1316)) (q (w 0xc941d9410d88de 0xfde27e87048793 0x2b0a205c451140d 0x282c3ac444f8022) (w 0xba438244518e8e 0x5c22744798ef2 0x129e169868c889f 0x191a147c28f0679))) (q (q (w 0x1219ec2ed160e 0x14b44ee43038606 0x3e424685548963 0x3740ff811d1476) (w 0x22a2246c46d02ce 0x189429787ef085a 0x11fc29688da885b 0x11b42168b5d03f6)) (q (w 0x1c5401b874f0c4a 0x1d6426e810e885b 0x2a744028904821f 0x6f2265c62508da) (w 0x120426086670632 0x14d4177880513b2 0x12740748a9d025e 0x1d6426e862508da)))) (q (q (q (w 0xc0440c8a64837b 0x120426086670672 0x6f40028a5313b2 0x14d41a087150996) (w 0x189454e842d025e 0x1d6c216810f08da 0x30c557868a821f 0x2a6432487a10c02)) (q (w 0x199a061c28105de 0x30a0dec88d0c22 0x18f44ec40c389ba 0x11143a744c18c2e) (w 0x1d6c2168759021e 0x1d3c222841c821f 0x114a087c10f0952 0x152222c7150b7e))) (q (q (w 0x1c540ce82290272 0x114c0028271060e 0x18f423984cf0e2a 0x127202ac6f9088a) (w 0x15440380e90952 0x11cc31e86670632 0x2c040a140558c4a 0xd041788167109a)) (q (w 0xc1c0428229030e 0x1c5422982710b8a 0x28940818140810b 0x4e62118a828207) (w 0x50611188190541 0x140a081030431 0x4e425180e9100e 0x198c33486190632))))) (q (q (q (q (w 0x2144ee85db0fee 0x7f4312834100aa 0x114c13886f9060e 0x12a40e640558e2a) (w 0x2322042c40713ba 0x40e33185f90c52 0x40c2ed84fb13b9 0x13443128759010a)) (q (w 0x1c54229827114ae 0x15637c805509d6 0x21625480dd06e1 0x222a081c9dd09f6) (w 0x14b4081413981ba 0x15637c80550a5e 0x1202081c64d0009 0x1520a0c0dd09f6))) (q (q (w 0x6ca02ac75b021e 0x1d543a4874d0866 0x73606e87328367 0x119419982730366) (w 0x124c40982af0c02 0x200c023848f0702 0x295c3ac850f01ea 0x43c37c80550e9e)) (q (w 0x14ac23b40558eb6 0x20a2087c54f0aa2 0x14942a541b380aa 0x43c225847713ba) (w 0x6cc0b9810f8f9a 0x15602a87510eb6 0x6ce02a89790e9d 0x154449585031469)))) (q (q (q (w 0x117425583370a9e 0x29640b980550366 0x120fec1b30956 0x216432989af0d8e) (w 0x1d6420e86290e9e 0xcdc02a87e30cbe 0x7f43a8851509a2 0xb7408a421980aa)) (q (w 0x3741858075000a 0x5540ac86f90dba 0x12d410c853d029e 0x1540fe87510a2a) (w 0xd9c4ce836283fb 0x88e489840a8433 0x14dc34c86c50885 0x14540154229886e))) (q (q (w 0x7ec50884b08057 0xa863128715084e 0xc2e25a83870e41 0x1be43a384510fbd) (w 0x47c2788a5906e3 0x47e254846d12ce 0x12b408f84770901 0xe3c2aa411f88da)) (q (w 0x2a1437c440b81f2 0x30442480dd0502 0x1208fc11f0867 0x39400243a5874a) (w 0x28ec07c8a3281cb 0x110e0b78117023a 0x1f52222c45710ed 0x1992232c5bb11b6))))))) (q (q (q (q (q (q (w 0x121a167c5dd059e 0x11ce06e84fb071a 0x27e1f5852d013d 0x1f4a146c28d0009) (w 0xadc0024487806e 0x3ce0798004856f 0x2bec4b482e91349 0x64e0c980048947)) (q (w 0x12152c2a50009 0xbdc00242a38546 0xc06180800485ef 0x12071c0e30009) (w 0xaa400242a7854e 0x33e06780048553 0x1215cc2b90009 0xa4418b4197832e))) (q (q (w 0xa2e1458004862f 0x1217ec2fd0009 0x67400241998332 0x67e0cf8004833b) (w 0x68215ec2910579 0x207c00241a18522 0x12c64a280048957 0x12265c94d0009)) (q (w 0x22ac00242ff85fe 0x13ee4a4800489d7 0x12282c29112d5 0x1e9400245178cd6) (w 0x14de3cb80048a37 0x1229cc6d90009 0x1c00243db87b6 0x14ee4228004800f)))) (q (q (q (w 0x122a8ca650009 0x163c002455594ea 0x15f656c80048aef 0x1222dc45b0009) (w 0xb14002458f8dfe 0xdce1b98004858b 0x122c2c5850009 0x266c00245a58e36)) (q (w 0x171642080048b63 0x2c9a06dc0db0009 0xa443ec45cf8522 0x175e14889ea8ba3) (w 0x12073c0e70009 0x71c00245d993aa 0x60e0c18004838f 0x122efc7870009))) (q (q (w 0xf0c00240d781ae 0x178641080048787 0x122f1c8570009 0x291400240a18142) (w 0x17f652680048bd7 0x120eec29103b9 0x37c002410b8216 0xbe017800481bf)) (q (w 0x12304c9fb0009 0x124002460f95b6 0xf601e80048093 0x12029c0530009) (w 0x9bc00242438486 0x9be148830a800b 0x1eda0a6c45d0299 0x1e64089429180da))))) (q (q (q (q (w 0xccc34d430b86ce 0x1efa004c009065a 0xc06146179576 0xa2c17e82a68187) (w 0x1876261812885fb 0x1886252846d1049 0x23c20bbc4b302ed 0xb54250463185de)) (q (w 0x22c27684e30036 0x192417784ca85ab 0xdd418f89ab0c56 0x444b48afb06ee) (w 0xb5405980170c0a 0x13bc27184ed09e2 0x22e236808b09a2 0x198a059c16f0371))) (q (q (w 0xb56312863d0a5a 0x2332134c2690bf1 0xa9218fc3910ae2 0x2a2c3e244a18c26) (w 0x122b8c9b90632 0x3c41584005856e 0x16742b141a98352 0x1f8a1c2c3850b7a)) (q (w 0xd543db463f91ca 0x1efc1b38253122a 0x1943968319066e 0x9143de46418e9e) (w 0xd8c10c82d10bae 0x9163dd87bf0e5a 0x25c45a185210a89 0x16ec3de88d90fca)))) (q (q (q (w 0x1efc19f85cf0b6e 0xa042ab87bb0b26 0x1edc45c81a50346 0x68c122874f0796) (w 0x19041e587b71172 0x16143de42458e9e 0x161617083488a8b 0xb8c17083f70f79)) (q (w 0x100620085b887ef 0x12cc1a285e513c5 0x199a2dcc0e30216 0x157c24084a1097a) (w 0xadc4f184bf08de 0xc0c10784c10d1e 0x38c39681df0b72 0x184429886668b9f))) (q (q (w 0x1a3c2e783e5151a 0x16e4181820f0982 0xf96071872d03be 0x12fc4ec855f0c1d) (w 0x38c1f283e107d6 0x16e41078303056e 0x1c5a1f2c72d03be 0x19243db80e90c06)) (q (w 0xe2438f8623017e 0xa242c788db0ab2 0x35c14685e108e2 0xb44029874f01c6) (w 0x77c2dc87b509ba 0xadc18187050e5a 0x6f206bc20f0f7a 0x38c26083db044e)))))) (q (q (q (q (q (w 0x6f405d87a6837b 0x1b3c51d816f0dd2 0x38c06b83e501ce 0xc0c382868f056e) (w 0x16e43da820f0f7a 0x1ba206bc72d03be 0x12d43d380bb0166 0x1c143de87b501ae)) (q (w 0x77c181820f0b72 0x5bc1af40d78e5a 0x99c1b040e784ca 0xa2c19c8209037b) (w 0x35c15482a3033a 0x35e15b80e30e5a 0x59c43580bb0e09 0x12cc3da42278ef2))) (q (q (w 0x89c3f180f30a2a 0x1de401e87bd066e 0x18fc2a2403d8f4e 0x1fec18c802d0f6a) (w 0x5bc36d809101ce 0x824399803d0dd2 0x67430f828b0d9e 0xaa415185e3033e)) (q (w 0x1efc15b80e30e5a 0x1ed201ec77901ae 0x24626884dd0aaa 0x244073c80f0f7d) (w 0xc0c38282d101ae 0x29f2048c20f0f7a 0x39c26e87b510d6 0x187c23885fd0d9e)))) (q (q (q (w 0x35c15b80e30122 0x1ef4181870505a2 0xf63bc803d041e 0x14f421e85090d55) (w 0x110437440918a82 0x35e0a7816f0a82 0xf745b283f10621 0x6742ef40e782c2)) (q (w 0x97c0e840f389ce 0x843d38591048a 0x3ac0638117096a 0x211c3ab81a501d2) (w 0x1ee445c88070352 0x7463a782810682 0x3ac42983c71361 0x7440c688b9100e))) (q (q (w 0xbe43c587b90e9e 0x139c10583190e5a 0x18bc16341d1825e 0x8741b4422785b6) (w 0x139c0e884d10286 0x29fc3de414381e6 0x50e273814303a3 0x214c3de8121044d)) (q (w 0x3ac01f818d16a6 0x22e440381a9034a 0x1e2c39687b90e9e 0xa04273820b0632) (w 0x50c38289db0243 0xa42079c72d01e6 0x7420a1c74f0b1a 0x37438287a105de))))) (q (q (q (q (w 0x3cc06084e701c6 0xc1c090870481e7 0x1cb419d80f303be 0x2ec3da412189ce) (w 0x45c03984b30dd2 0x201c0d180e903d2 0x2b0454087a71172 0x88438287bd0242)) (q (w 0x77c1838351114e 0x139c19d80f305a2 0x22e2079c72d0632 0x179a090c239047a) (w 0xc2a0e8c7bf01e6 0x6ac06088df01d2 0xb440a187b70f42 0xd9c1b18267122a))) (q (q (w 0x1efc3a780f30e5a 0x1efc396853903a2 0x1ed40ad803c81e7 0x50e39680e302ee) (w 0x474259808f0f69 0xdcc16887230646 0x23e01e80e3000e 0xf40a981430e09)) (q (w 0x50c3ee803c8287 0x1ba407483c48287 0x1b3c19181c9055e 0xa8c2f1819f04fe) (w 0x1d3c0a182d10552 0x23e01e80e3011e 0xf40718ac7000d 0x50a003c08f029e)))) (q (q (q (w 0x1054048419f85a2 0x259c27487b511b6 0x1c1423c8b730f7a 0x13441a0878b0f72) (w 0x59405486e88123 0x12c4048848083a3 0x38c39987a7007a 0x1ed401586168123)) (q (w 0x11e43de80910966 0x824115814303a2 0xa8c0ce861f0516 0x1c3a7819f0552) (w 0xf41a0808f029e 0x1e2c39687b901c6 0xf60a98704800f 0x1ef2047c1570dd1))) (q (q (w 0x24616884791576 0x50e0fa84011685 0xa542d981890011 0x220abc2810f42) (w 0xd5437488d900be 0x2aec129827b0f7a 0x3ac0ab82d106ca 0x16341e588df0352)) (q (w 0xa043c587b90356 0x191c2db85d680bf 0xd943de862905a2 0x24542ea8aeb1646) (w 0x1d3c396805f0f6e 0xcec1e5829080bf 0xaec3a7805f0632 0x196439681b901e6)))))))) (q (q (q (q (q (q (w 0x55e19d806c80bf 0x2c8c3de8629110d 0x55e2ea815715d6 0x55c0cfc2b7000d) (w 0x17c0b3870510d6 0x63400441578ef2 0xccc075803f0312 0xa041e588df0352)) (q (w 0x55c3db81ab033e 0x59c382878b0f72 0x55e3a7877900be 0x1ef20dcc72d0be5) (w 0x17d42db85bb0726 0x59c382886b0b3e 0x7463bc805304ee 0x139c0c38b251059))) (q (q (w 0xaec2cf81070196 0x17740dc805304ee 0x1de402f815703a2 0x1c0427887c680a7) (w 0x12d43b0405f85c6 0x32e0bd8185082e 0x113a083c4070a01 0x32c0abc4070892)) (q (w 0x9ba0dcc17b08de 0x113a0dcc1b90b3a 0x20c41e984090846 0x186c25a83870b42) (w 0x5ec0c2841708de 0xf6a0dcc1b90196 0x11bc06581b902ae 0x1ac1bb40cb82f6)))) (q (q (q (w 0x15020abc3d7079e 0x18c438341b991a2 0x5c27481b911f2 0x3040e683b700d6) (w 0x101c21a84d1111a 0x112422f845d06b2 0x5ec069859d02ae 0x12d406584b1030a)) (q (w 0x1dc2e8406b870e 0xfbc1bd83d30a02 0x101c22e806b06ee 0xd64069859d02ae) (w 0x12d406584b1039a 0x1ae1c3818502f6 0x32e238846f089d 0x185431e838515bd))) (q (q (w 0x55e035871281a7 0x10743a3892700a9 0x23421c809a82f7 0xf0405e8712811b) (w 0xfd41bf843f13ba 0x12ea04dc74d00c2 0x48c233862d09ae 0x1ec046809b10a2)) (q (w 0x1a5c14380ed00c2 0x8bc12d831905ae 0x5c41a683490dba 0x147c3ad810f029e) (w 0xba457287511052 0x1d243aa841d02f6 0xdc2030c6f90e9a 0x43c27a80ff0dca))))) (q (q (q (q (w 0x1ee38a875b00aa 0xd6c0a788f50e8d 0x1d62046c57d0cea 0x1be403d808d023e) (w 0x1ec236804480f7 0x1541b84045894a 0x1d3c01b841d124e 0x249c3ad407b808a)) (q (w 0x107403d80230a56 0x1ee22680450e9e 0x203c26f84d70b8d 0x96c18c82870eb6) (w 0x11440ae80310692 0x10543a487550e8e 0x24b403040318df2 0x7f4022874f0896))) (q (q (w 0x107401b803102e6 0x1ec36e80450e9e 0x13c40b689c48063 0x25cc3a3407b8062) (w 0x2344c3875a811b 0x107401884f100f6 0x6ca018c0450e9e 0x241c3a3407b808a)) (q (w 0x1d3c20e862b00f6 0xdf423f407b808a 0x1d4c0ab83950772 0x115c4ee80cb017a) (w 0x1d6c0188477086a 0x236022874f00f6 0x151c281816900c1 0x1143a7874d011a)))) (q (q (q (w 0x1d6c087803108ee 0x10cc11d406180f6 0x18439e852513ba 0x1d3c20e807b0eb6) (w 0x12cc0188477008a 0x10602086788063 0xc43a8841b02f5 0xc44218750808b)) (q (w 0x18602a874705c6 0x18203dc5150661 0x18601887510fea 0x23631287f50eb5) (w 0x1d3c26580fb0815 0x234166409b808a 0x1d4408689dd0136 0x38c2548a8d0062))) (q (q (w 0x184022874f08da 0x1d6c09f880c811b 0x192440784bd0c06 0x1d1c046845113b2) (w 0xc4c07182c50c86 0xc43a880610952 0x236022874f08da 0x110c36e88d10e4d)) (q (w 0x7f415b874d091a 0x12a40718313011a 0x1d3c23680310ea2 0x236a030c061008a) (w 0x13f4150408d8a5e 0x1143a780610eb2 0x1d243aa802a8137 0x1d4404d875b0197)))))) (q (q (q (q (q (w 0x19f43a3409b8062 0x1843ac84fd0136 0xa842138b5c8137 0x32c3a840ed8eb6) (w 0x1143a780ed0062 0x2a72065c0610eb2 0x201412780fb1512 0x18d4216846d0902)) (q (w 0x1143a780310952 0xed2022c0610eb2 0x154022806189a2 0x26c37c80cb0e8e) (w 0x22ca018c0310ea2 0x4041a44045841a 0x26e0ad823280ab 0x10e45c8043100d))) (q (q (w 0x26e28485130135 0x32e05f82fb0251 0x15c2076c2bb0061 0xcb440440ff872a) (w 0xcd459c88b88203 0x47e4708648821f 0x48e28882e50495 0xf041dc80210081)) (q (w 0x10619283468043 0xc2094c38b14f5 0x24c3fc413f8332 0xd6c3bc818b0f7e) (w 0xf627b803c8127 0x140c1ad87790126 0x57612988a48127 0x1efc1ad88e30ef1)))) (q (q (q (w 0x15320bdc2d10316 0x24e0bd84570126 0x278c3c48131011d 0x1fe431c863b0126) (w 0x16ec1ad87790e5a 0x1de40bd803d02f6 0x53c567403d86b6 0x1efc1ad8779007a)) (q (w 0x172c32e403d8316 0x54c195815d0bf2 0x80c31487050896 0xf4425894309ee) (w 0x1de40c585bb0f7e 0x18742bb403d86b6 0x15441ba830305ee 0xadc26582c50306))) (q (q (w 0x83c280408f81c6 0x12c52784bd0b8a 0x4640ff8173009e 0x38c15b80fb1476) (w 0xb14265840d0952 0x13c1c7808e809f 0xc2027c19f0996 0x290c29d408f83e6)) (q (w 0x2afc2a5807909a2 0x24e0b987e30a06 0x164436880a10061 0xc2050c5890b16) (w 0x5762c881318a36 0x1c420bdc6090cc9 0x2ee3d986f30176 0xa920c5c2050e69))))) (q (q (w 0x122a067c0cf051a 0x5bc598419f8b06 0x6e630c82a28367 0xd820e6c2b70545) (w 0x67419c8209129e 0x5fc15b81b90b8a 0x6760e6828b0bbe 0x1f220dcc979009d)) (q (w 0x9a0e6c04f12f2 0x6760ce85df0372 0x13c244853701f9 0x5cc51d8117096e) (w 0xe8c4b7056e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,9408708761391134285876),(3,117660092907572),(4,32038969473756369778688004),(6,8523382169133892518035),(8,119860593524869),(9,1148538315999994006),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1012666387158558897180176982034),(17,8302034751047790207121),(19,17047003262),(20,257513593650408481952341475332),(21,572015433302425665),(22,3914977999496187675971710406951044),(23,16912449588),(24,1376296),(27,2072663),(30,139103322161238),(31,32038969428721474224758790),(32,4686036000755170156597),(33,4161183751),(34,32988906004525),(35,51682885386247),(36,972878683776786484),(37,999917878961578119),(39,12952715316),(40,8523595798),(41,140202094542912),(42,35738289020960),(43,68725987065885),(44,17114652807),(46,807167736395659413864101257225),(47,9298154361448183603253),(48,121504558489629),(49,67103352950395507508256809),(53,201),(54,140203236114600),(61,8523620411),(62,140204511650014),(63,936835043887792261),(65,7563957791726800871560),(66,990911779219030173),(68,468401852191678500),(69,15101255881),(70,1148540515157467333),(71,8560118009300698333224),(72,9408803353475714564157),(73,306290023441690616841757434812561862672436),(74,571992890830880815),(75,62871743399174749788635270),(76,8302034753247350743200),(77,20771337627079959181497340452672127041),(78,9371648620263943970910),(79,77078097834465200302645448),(80,58336057849230305750753332),(81,9408979023550479835298),(82,9076811514592278274198),(84,4362412049),(86,126113435359428612),(88,8523395679932775022742),(89,1148524018724380724),(90,15503909071),(91,77078097870489597529219142),(92,1134986279256596521),(93,76774168945799151578226785),(94,140203236532443),(97,4612122915423555747869),(98,563003284903239712),(99,126112335646474244),(100,127008694264009),(101,42041257451984714689062426465314963603),(103,101166076813364),(105,9408970004257469702240),(106,139102717714579),(107,64684652517727985229021257),(109,6789185535631103860788),(111,7969862727490079858740),(113,1220660),(114,10537312308),(115,172881056634397473912851360449038502928413),(118,12953526312),(121,7896075759441578803286),(127,77077211823232328862867497),(128,5838954549),(129,63475837256996001871011892),(130,572025878663061551),(131,9298167940976811319452),(132,1148541614534811808),(133,15101288500),(134,120411020042388),(135,69827176079407),(136,76774759484793990463070261),(143,7969939264491938611221),(144,7449518127),(145,20771337609740637496645279236191780896),(146,1148544912935469256),(147,14966317181),(148,70126220906306276447813765),(149,1144040762612105321),(150,119859586490514),(152,828743705162055720),(153,11073396756),(154,8486511185232728072233),(155,102265387180181),(156,118761014763677),(157,15101100189),(159,11073388584),(160,118761350340765),(161,1639378990081204277),(164,1573027),(166,1013428676904665224),(171,15436415081),(174,6789068432691117498420),(175,9335178515566978146466),(177,69825498677313),(181,1139537164662710374),(186,56630687735849),(187,1013411082101039252),(188,302088200514816231442559287346),(189,631423777754956204073821569076),(190,127008023060627),(193,12953346100),(194,1646755),(197,1884323),(200,1315075283132653589),(201,95119098552372),(203,92919806599220),(204,11342749748),(206,106115489759284),(207,571993587560353594931449725014),(208,774711505958502453),(211,127008224428237),(212,3355779079),(214,1148557008100319422),(217,7969862735735746076807),(220,12953051188),(221,807168341448865030987638505513),(222,869299194305118383),(223,126455515504774),(227,11342733364),(228,35738288988177),(229,9408852908469007352001),(230,1144037463607214132),(231,123705595445384),(232,1013420430030176308),(235,69827377619015),(236,1148541614736212161),(237,262470492037476332793661743148),(238,702630265709043741),(239,869298643609600052),(241,1044947826982265005),(242,69827377856572),(251,307041168638452088749129244700),(252,16980385980),(253,9408979023552426246306),(255,972883634733424790),(258,1335399),(259,57181517570055),(260,102266259734690),(263,139101174472756),(264,69827377405997),(266,572025875709927444),(267,436900846203641888),(268,9334921800491069620384),(269,9408852910117939150934),(271,130857454665901),(273,574474001996506921287833665669),(276,172883715272960446481429991568464832700482),(280,1148544913673674942),(282,2150190453584585937943940529537028),(283,3355828239),(288,631425288912419899384035377314),(289,15503564852),(291,10134478898),(296,2535541388632694783153534759567392),(299,1108004270018969747),(303,32038895664264827462058000),(308,1071986467646333073),(310,123709756727456),(313,563017030140936269),(318,1040450275608510599),(322,17614380569785721819540063253036343300),(323,140202833731774),(325,12550823988),(327,9076816011044274528403),(334,4381532850872712662539311218983007),(335,8043748802220925706402),(339,846774597487591476),(340,846777896022474804),(342,572013784034951209),(345,2576175536713696800435846708215861),(346,572014334193319983),(347,12953526324),(348,12416524340),(350,105565532782645),(352,69825900986415),(353,68723436593172),(354,14765711412),(358,9076770979996205965462),(359,9408965512754483560623),(362,140203706245335),(363,68723839295520),(366,10134478901),(370,53331616145440),(373,262463237855265752723526688774),(376,9408708773486836072605),(377,631424986976031819071848169606),(378,1382790499313735283148478972880297312118784006),(379,106115557187636),(382,842263300809064500),(383,1139514621251829812),(384,106115557072948),(385,106115556941876),(386,139103255052384),(388,118761685418117),(390,572025878663061566),(391,3468379714419549061124),(395,9298010295745312423989),(398,2150158270771006118245676999884844),(399,67103352950386711415283774),(404,9076811516241478566086),(412,1148524020670759074),(414,563017027187785773),(415,17047216301),(417,15101141125),(418,123709555318932),(421,563009331411722291),(423,4612172442925298786324),(425,70125999545369695217778824),(426,56628070391816),(429,16980385985),(430,1040449724912492641),(437,80273342496835),(438,2150150837085292667578302660321301),(439,68723839246356),(442,887298196832829572),(443,896305396087570564),(444,950348591616016516),(445,124804368744580),(448,53332421566486),(457,563009333559205917),(459,51682885574663),(461,68725986828341),(462,864776896872185889),(463,574474001885821943895133003829),(464,292768064666509353),(465,9408884439714182586569),(466,123709487816756),(469,1135025313731870844),(471,999917878962151559),(473,562985691710398505),(474,69825498677277),(479,1008885487811174433),(481,120960373522484),(484,572025876515299369),(485,56629010014249),(492,1013428677844263047),(494,436884902144081949),(495,15053020595190753755202),(497,923326993851793540),(499,53332488560657),(500,932334193106534532),(502,69827176546369),(503,986377388634980484),(504,292758717542432797),(505,119860593524899),(507,8154424698183241670709),(508,468425493705203782),(510,1062977070576648398),(513,139101174374562),(514,1013431976446263489),(520,130855843963056),(521,70124818809619494066225312),(525,6510272577),(527,38387896246746154290192452),(531,140204712845519),(532,7637744768020833730696),(541,436900846203306001),(546,1139534415682797773),(553,9408839394919600980130),(556,8523368657784918950023),(557,140204712370228),(562,139103724847310),(564,6308945939),(565,1787978535861379090),(569,14497194141),(570,9334921797191997907104),(572,7896071240446439505981),(574,105561505751093),(579,8322375767),(586,140201759989950),(588,609133602681357510002217107588),(589,999917878962077846),(592,1112490274037334068),(593,76170370343991461681528893),(595,17614339910880350967769306588158156806),(597,120960776290356),(604,68725852823612),(611,314474552821518694062750154812),(612,123709488177287),(613,14430011444),(614,1044941227764793479),(624,6308945958),(627,140200686117036),(629,58337681387905269925814324),(637,1022418281489924148),(639,468430990793498671),(642,1135011021691519029),(643,122408425186410819356295234),(648,20771337609746077662833545067477958688),(651,963868736682508340),(673,139103053660256),(697,4058752127208774099017),(698,972878684649226373),(700,7121271962747810267156),(701,47153494017794987226800181),(702,139103322169396),(704,1008924524165496928),(706,292768064196575261),(707,14647138180724011745284),(711,101167016476724),(714,10939605095),(716,139103657705574),(722,9408839381174766108724),(727,70126220825214540153864254),(728,9408708765239559323700),(729,468396903785209861),(730,468400752277233669),(737,1013430876934693071),(740,1139538264241963181),(745,1648386740299874350),(748,4361203381411245748106015319760948),(757,127558516842548),(760,68723839246372),(761,1148544911525879970),(770,123709890871459),(771,15839584420),(782,121508518396059),(784,1013430877068910798),(794,2072795),(811,1139531664957227170),(820,140203706269886),(823,67625804152854),(824,5839003686),(825,1787965337157812228),(834,2576128482901506729126833940480006),(835,3219749),(836,1008928926910300366),(838,262474118076930293647676858374),(840,252559716987521837668862312452),(841,1769972931565568044),(842,14352044320389790793794),(843,1783483730447679532),(846,1842030525603495980),(851,3252551),(852,3318087),(853,14942340130748496445506),(855,14610298737421724516418),(856,292763115857453076),(859,80273342496875),(860,900800198816596040),(862,864771401797632064),(863,1134987379439861884),(868,1143994578694602878),(871,963850593599782998),(872,1035908187637710950),(873,1008886589873487968),(875,123705862881296),(887,69825297096763),(890,1076479072627450006),(891,1035937878343753792),(896,1134992872366907445),(902,17114652870),(914,5839003701),(919,495453140528119846),(923,57181517258799),(928,1144032512986611838),(933,2150098844208105591415721020260358),(939,68723436593188),(950,32038932580268223836233732),(953,69823350874141),(960,120960776290461),(966,5839003698),(970,130857454805197),(974,8523538485),(976,4026966036),(983,238715522013962260),(989,17114652838),(994,495453140528185385),(998,123709555318944),(1002,15839584452),(1008,463922444504809545),(1009,69827377741886),(1010,8523849822),(1013,35738289086493),(1015,9408812373322977894598),(1016,468430990793293846),(1017,463922444504735766),(1018,8523849825),(1020,16980590812),(1021,1013416031379685512),(1027,4161183766),(1028,5838979125),(1029,140204713017564),(1030,9408839395470833500310),(1031,69827377725500),(1032,8302007725051375820960),(1035,139104798736604),(1038,140204712886460),(1041,4058752127208035762239),(1045,119303454769224),(1047,60453374994378207707791382),(1052,69823657410009289765077124),(1053,69827176415297),(1057,6510092348),(1059,3557064724),(1064,262470492037476332793191841836),(1065,262463237744544753136515039236),(1070,9408884439714182652111),(1072,9408979015305954599074),(1073,8560262140434176327816),(1075,2535563671855190644012429787316228),(1077,963858837386477632),(1078,16980082875),(1079,88521222914112),(1080,170161456337575601869779096912309474443270),(1082,69825498669118),(1086,4501284810151336230941),(1088,7416460413525734768776),(1089,1139516820946288797),(1090,1040445326731427912),(1097,139102718148813),(1098,69823350849574),(1099,7969822190145429897349),(1101,1044953874564718728),(1102,53332488675393),(1103,274854729019115366590001463342),(1104,47832111587335),(1107,1139516821281816738),(1111,95668719894569),(1113,4026966052),(1116,4161183782),(1118,16980386011),(1120,69827377856604),(1121,69823350874150),(1122,69825901010985),(1123,1071984268556165296),(1128,85771571437601),(1130,68725651431484),(1131,139103792021668),(1132,562979093835259945),(1133,14631420101),(1134,10939777126),(1135,3557081110),(1138,139652338819167),(1140,127558516768901),(1141,4362469408),(1145,9297861653862831333392),(1149,7084252354570109820981),(1150,4362510374),(1151,139102718009513),(1153,1144038015242321948),(1154,118761685811348),(1156,130857454641328),(1157,4058752127208035762198),(1158,106115355779234),(1162,1148544911525945506),(1165,1148541061422694496),(1166,314470321470415540720478142508),(1168,106113677393948),(1171,8523849815),(1172,1148545462221480112),(1176,1013428677844263072),(1179,972878685320429701),(1180,118757188673605),(1183,126457259827241),(1185,16980590780),(1187,887266306565939208),(1189,15839592611),(1192,9335065929974206136480),(1193,127558852305022),(1196,127008023036070),(1202,1819512527936544812),(1204,1135026966690889852),(1208,69827377872958),(1211,9298194926832661831741),(1212,1040471),(1213,139102583783488),(1215,9408979023552426016954),(1222,8389140509),(1223,4362510365),(1228,572010485097168925),(1231,468430992672604201),(1232,8523726945),(1238,16912310332),(1241,572024227247915055),(1244,468430990793490473),(1246,11207893057),(1249,1148545463832150192),(1250,1013430876934627488),(1255,108312969494662),(1260,76170591758970140002320532),(1267,69823350874134),(1268,1144052852139499615),(1271,563009333223759925),(1272,121502545199136),(1274,563003286043754525),(1275,563000534983155748),(1276,2150098845719558045365482201071620),(1287,66498484090639526938181777),(1288,17114833101),(1295,1010196854899879905402200621122),(1299,122607224676495),(1301,1130525566757953671),(1302,999917878961823879),(1304,4990042280206309504225034221305990),(1308,53332622811168),(1309,972878685320413319),(1317,118209849221256),(1319,1108004270018969750),(1320,51682885484566),(1328,1144037465621504206),(1332,140202632265903),(1333,572025878662783005),(1334,9076798003793396162695),(1350,118761350340756),(1352,9408879927867479834831),(1353,562985691710398496),(1355,53332622778385),(1356,563000534513369133),(1358,9076798002144061571207),(1359,6510092336),(1360,562985691106394148),(1364,139102718148765),(1365,16980304029),(1366,35737684910100),(1369,68723033743380),(1370,572010483352510493),(1372,69823350931504),(1378,1765472083670319150),(1380,121504558719036),(1381,139103322169492),(1384,9298059812248247607377),(1386,140204712763580),(1391,1008926177124515936),(1392,631406847849362325410199158806),(1393,14430052500),(1394,563003286044024861),(1398,12818505781),(1399,140200484135007),(1400,1013416031782633648),(1403,572025879535558743),(1408,9999654948),(1409,68009198652320438912565405),(1412,123709823779009),(1413,122604069830694),(1417,10133946421),(1419,9076843046387410395302),(1421,8523137046),(1422,1044941228771451043),(1423,1013416031379587205),(1424,16980435108),(1426,12684009508),(1428,69822545518633),(1431,15503483004),(1434,89618586804285),(1438,4021867631414518071340),(1441,68726724976693),(1443,11207614486),(1450,436891499951816733),(1453,2150150837085292667578302660231172),(1458,571992889958408224),(1464,1067474072463098061),(1465,14905446628856040898589),(1466,123160269340877),(1469,123155302629472),(1471,6308945990),(1472,6510272582),(1474,1071986468653228208),(1475,17114652743),(1477,262474118261451777580300820486),(1478,56628405936150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520250 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ce15b80270b1d 0x64002804f12f2 0x13c24480fd0a2e 0x5cc15b81171476) (w 0x28ec03c40058966 0xadc3fd84b30092 0x160e8800502e6 0x12658e841303bd)) (q (w 0x122428b809303e5 0x37c107802f009e 0x79c1b3831902e6 0x47408b81990092) (w 0x140b982b71476 0x126259819d03a2 0x1402481c70b61 0x1ac231400582e6))) (q (q (w 0x177448485fb092a 0xc040ef83390166 0x1cd2024c005033a 0x12203cc20512a6) (w 0x67417b8079121a 0xf3425540498cb2 0x1a242988463098a 0x5ea049cb75092a)) (q (w 0x24c2fc855d0942 0xce405985dd14d2 0xc04027848903be 0xadc0248005033a) (w 0x60c0ce82f7121a 0x1c1c0a886ea8093 0x1f8c04e409391a2 0x13ac0e6831911ca)))) (q (q (q (w 0x13c24482b70306 0x674107802f0606 0x2760b78049000a 0x23940dc89f50e21) (w 0xbc181804f0912 0x24c02481cd041e 0x6741818005013a 0x1a4018400581c6)) (q (w 0x13e08f87a08093 0x2ea034c0dd02ed 0x2b4429f40938fca 0x80432b80938126) (w 0x103c00b84cf026e 0x55a04ec14f002a 0x193a059c589099a 0x2760a78093013a))) (q (q (w 0x6ac4dc814b0fe1 0x156c2b081ef0062 0x145405d40df8c9e 0x27406f80fd93d2) (w 0x2acc3e3409d8166 0x27449087f90167 0x27600280c102e6 0x1eac3e88515152d)) (q (w 0xe4404e86ed0f82 0x28ac51683af0936 0x6cc0ff827d101a 0x3ec08d81730232) (w 0x2a5c3d5409d88fe 0x23fc01840df8dda 0x47e00283370796 0x47c3798a970f65))))) (q (q (q (q (w 0x140c13e809301be 0x37c009808c81bf 0x46c0a781b303fe 0x23604e847f01f6) (w 0x1408c80c10165 0x3ec08d81731242 0x150c5b8880a81bf 0x47e009852f15be)) (q (w 0xb34212860d02bd 0x37c08f86350a66 0x3ec08d8173002a 0x37c4f8808c81bf) (w 0x3ec08d814f0a06 0x24e07e8092811b 0x37e27c84e9002d 0x37c04980b31241))) (q (q (w 0x23440683af013a 0x53c0d981ff000a 0x464060811b02e6 0x2204018408d81f6) (w 0x236035808c8127 0x12bc244817d033d 0x49448a88c6813b 0x2ce2c9870d0baa)) (q (w 0x2d42c9890915bd 0x217430a807c81fb 0xb5407e411f8a5e 0x3f639889150baa) (w 0x1cc419d85f300d9 0x2cc1d180d280db 0x185407e87310b26 0x1754311806d0cca)))) (q (q (q (w 0x2b601280ac80db 0x3f640380d38086 0xcfa09bc15b077d 0x54627184b30396) (w 0x15fc40885e90c0d 0x12b40b9862712b2 0x273c1bd81490316 0x62a0abc3750302)) (q (w 0xdd40ab815f8b26 0x153c1ab841082af 0x181429582870bb6 0x5de1ba8b0908f6) (w 0x112c1f980bd0315 0x5de1c6837502ee 0x1b3c1ad89270d7d 0x5240bb86c902ae))) (q (q (w 0xaec58e415786ea 0x5de0c581490b36 0x43c1dd81d710a1 0x2d0c17681ed00b6) (w 0x2cd435e80a104ee 0x136426981e50452 0x16542c880311182 0x6041be836b0d6e)) (q (w 0x1afc31581570da6 0x1ae41bd89cf11ae 0xdd44a585b7030a 0x5dc01840a18b12) (w 0x1624050807882f7 0x2cbc0c5407986ea 0x5e405780208143 0x134c114829307be)))))) (q (q (q (q (q (w 0x16dc46081e509b2 0x2374303862b083e 0x8140a4818b0306 0x273c1be836b0d6e) (w 0x55c36981850d72 0x172010c07906ea 0xf041dc81050d4e 0x134c11488510d5e)) (q (w 0x16dc4608b4309b2 0xc43158215083e 0x5dc0c188dd0c0e 0x8410281490316) (w 0x273c1be836b0d6e 0xdd40c286b900f2 0xdd405081570da6 0x16ec09985688043))) (q (q (w 0x2414060802106f6 0x17635f80210952 0x17403cc0370d9d 0x132c03c405d8d7e) (w 0x17635f802100ba 0x86a03cc5a30061 0xf840d340a18a52 0x27e312809e820b)) (q (w 0x2cf2099c33b0379 0x842ec41578b4e 0x5e62d4889e82ef 0x772016c24d0059) (w 0xb8c1a74181825e 0x2de30880b68307 0x2d6a0c2c62b1365 0xc0044199831a)))) (q (q (q (w 0x67613580308013 0xc20c9c1930061 0x9d4018419f84c2 0x6ce13b8030834f) (w 0xc20dcc59f0061 0x9e401841bd8b2e 0x7360e98030838f 0xc20e8c2630061)) (q (w 0x1cc01841d383c2 0x1de03b803080e7 0xc2037c06f0061 0x6d40184197832e) (w 0x6de0db8030836b 0xc20cac1950061 0x754018419b8336 0x77615c803083ab))) (q (q (w 0xc20efc1eb0061 0x7c401841e183d2 0xc60f6803083cf 0xaf20d0c1c10341) (w 0x2c6c36441c18382 0x127c24c80e90142 0x12241f1837906ee 0x1f94074829c83d3)) (q (w 0xccc28841eb9636 0x23640a2832d0296 0x6ac14083cb11be 0x52e1b586b7028b) (w 0x189436441ed80ba 0x1b4c25281e903d6 0x1ae41f4805d03da 0x164c36881ab0b3a))))) (q (q (q (q (w 0x7a601084cb0372 0x150421e809b0a79 0x58c364870d0da2 0x56c1bb836b0d6e) (w 0xca204dc05d02ee 0x28624486250142 0x1b240f283a50945 0xd0404d86d30142)) (q (w 0xde41bb805d0c86 0x16dc1f483ef07c6 0x7a41bd80210ac6 0x26c00286bc8137) (w 0x158c11281a08137 0xdec04d80a18ace 0xbc204dc1e90042 0x1ac3bb416381da))) (q (q (w 0x7960dc856682ef 0xd7c45981670af5 0x2c9402e88b90632 0x4fc02e85f10d7a) (w 0x7340ea81a3030e 0x7561a58aa0839b 0x31a0b1c1b302c5 0x2be05788d509ba)) (q (w 0xd9c063c2c9062d 0x7a609d817306d2 0x4f20f5c64b00b9 0x7ac168835f025a) (w 0x3740b3848509a2 0x7a43698393003a 0x6cc0f38073010e 0xfbc0ea86bd01da)))) (q (q (q (w 0x6542db85bd06f2 0x158c0bf8187039a 0xdec01081b903ca 0x282043c05d0c86) (w 0xdec010809b02be 0x1ae204dc6cf010e 0x26e04d812d80d6 0x26c096c5910259)) (q (w 0x52c368409b810e 0xdec01080a10b26 0x174043806b0d72 0x1ebc0c68284827b) (w 0xbbc060829b052e 0x4ec259801d0906 0xde41ca813d0da6 0x2842c9818b0da2))) (q (q (w 0x1adc1b5806b0d72 0x4b402e837b0042 0x22ba00ec09b010e 0x227435e405d8492) (w 0x1b4c26884cb0d9e 0xde424184b30786 0x7407180050292 0x17b42b4401d8042)) (q (w 0x6cc13880a10342 0x106425c8250810f 0x1ac3d8409b8a82 0x4f60828968825b) (w 0xa5a0a4c06f163d 0xb6c14187570322 0x2320a5c6870d26 0x1240e7408d8092))))))) (q (q (q (q (q (q (w 0x57e40381c101d2 0x4720bfc0d10039 0x62e3bd886f01da 0x1fc2086c0dd0219) (w 0xe4407487c10b16 0x2b7c3f782cd1522 0x11b43d481a3021a 0xb44154410d8c4a)) (q (w 0x2a4c1a481dd032e 0x26e4037818b026e 0x1fc2c586690632 0x108c21785810f82) (w 0xb342ed8a910722 0x11b43d4852f0fde 0x2aac3e380dd0c4a 0x1eec04f407f8f6a))) (q (q (w 0x1ed4086807f15be 0x1ed406e846d151a 0x2b7c297849a80ff 0x4360098731053e) (w 0x132a0c5c06f0ae9 0x2a3456f4191871e 0x432009c013059a 0xcec0df81e301f6)) (q (w 0x6fa086c06d09ce 0x14b456f88630752 0x28c110850508a6 0x79c047810d06c2) (w 0x1cc403b80791252 0x6cc0368625000a 0x28c452740a381da 0x155c0cd88e8821b)))) (q (q (q (w 0x1ac3d44197837a 0x6fe53084808337 0x2a741d780df102d 0x10c45c240df88da) (w 0x16ec20180df0a66 0x11b4076808c81bf 0x73607589f8811b 0x4320e7cb0b00c5)) (q (w 0x774098410d88da 0x75619284c68263 0x211c3d082db0331 0x25e403687c883c7) (w 0x208c577849283cb 0x25e43e482af0632 0x1f041ca80050502 0x66c2c580f503ca))) (q (q (w 0x5720f2c1e50f82 0x1ea400e85f101c6 0x12403b806f030e 0xc143e381e703be) (w 0x16240f2877b0912 0x1ea42c5891a82bb 0x17c40c3803100ee 0x1f1c2c4815d03ba)) (q (w 0x25e43e48489060a 0xa20aec1e50ef6 0x1eec3e08207072a 0x1bc3d4801d0156) (w 0xc402d804900ee 0x5744bc87c90f1e 0x17c41b78025030e 0x122418287c703ba))))) (q (q (q (q (w 0xa60dc81e50ef6 0x2dec00e85f10261 0x77c024806f030e 0x1f1c01481b903ce) (w 0x7943bd8489060a 0xa60f2877b137a 0xc60f286710ef5 0x7943bd813711d5)) (q (w 0xa601481c704a6 0x246a09bc1470691 0x1f2401881a30356 0x66a014c02912f2) (w 0x2b7a018c7c10b16 0x3b444141478a5a 0x3b40f0415d8366 0x2e3403781a30366))) (q (q (w 0xa0407485810562 0x23408641e5800a 0x12a400940a38146 0x61c0f2862508da) (w 0xa043d082950182 0x14168806d0f82 0x6342d988468027 0xf2c46c80098012)) (q (w 0x3ac07882810356 0x1cc43e1816303cb 0x28a0f3c06d0f82 0x3a40f384a903ca) (w 0x189403687c10f86 0x6cc07683608147 0x28c4038b8d0632 0x4c002806d0f82)))) (q (q (q (w 0x101c16740138f8e 0x170456a864f05fe 0xb24436406d8c6e 0x2b7c296897f035a) (w 0x1894213873100da 0x4d2036c7c7060a 0xc1429681ad00fa 0x284456f40a38c6e)) (q (w 0x1b418284270146 0x51c0fd406d8f8e 0x109c3988a110a86 0x28e3e383050c4a) (w 0x1341048193011d 0xe545c0404d836a 0x17e20a3c053026b 0x172c06e8107010e))) (q (q (w 0x16f4546847f0aa6 0x236c1c8899f0f8a 0x27c166849f002e 0x11b400284a901f6) (w 0x1ac3d881470c4a 0x1643e7858d0016 0x4340748b8c8017 0x1f3c1db80050952)) (q (w 0x41400840878c4a 0x11b425483ab1522 0x12a4166813c813f 0x175416a809f08da) (w 0x21e312812d010e 0x77a04fc5050265 0x2c82083c1870372 0x3a446f4133804e)))))) (q (q (q (q (q (w 0x78400e81a30316 0x241209ec4a91496 0x1bcc0688441128e 0x16c0378073003a) (w 0x1ac09587b3027a 0x4cc01384a9011a 0x4ce00281b301da 0x2c5a09ec06b0f65)) (q (w 0x1cba0a3c1bd036e 0x6c00e41938356 0x1394008c011002e 0x9741aa401b89e6) (w 0xc7c0c9406580ca 0x6820c9c3371372 0x15aa01cc5c90072 0x720d0c1b9027e))) (q (q (w 0x6820d6c3430992 0x1e520d0c8db0b7a 0x87c12041b58b26 0xda20dbc5d51386) (w 0x2bc20f2c0ed02e6 0x42400841e781da 0x1f34164831702a2 0x5ec17881e503ce)) (q (w 0x12cc00280ed02e6 0x1340ef41518366 0x1f340ec8010809b 0x15320bdc4b302e6) (w 0x2c220ecc4e30a4a 0x8c400884ed08ae 0x12cc20241df817a 0x3c00a801c83d3)))) (q (q (q (w 0x23143e7400f8032 0x1f3400840158fb6 0x112c27180108033 0x5cc0f487cd0a96) (w 0x9b400c41e98966 0x181a00cc4a51262 0x5ea0cac1950b7e 0x1bc00e41eb8a56)) (q (w 0x1ed2024c04900df 0x11f43e941ed8052 0x134037808e83df 0x39406d82fd03a2) (w 0x4fc0ee80cf0372 0x1be4c68706809b 0x1fc2003c1dd000d 0x23e1cc80f10362))) (q (q (w 0x1db206dc167112d 0x55c0c140e5841a 0x3c02641578586 0xd9c0cf8b02809b) (w 0xd4c0a6416d82da 0x1e403b84b702e6 0x10c02a84a6829b 0xc8c54f8843045a)) (q (w 0x4202ac8fd02b6 0x24242ea82d5023e 0x47e0d985d5037a 0xccc1cb84690d21) (w 0x60e404850f09c2 0xe820cfc165141d 0xc8c0d28807039a 0x6c614081a911fa))))) (q (q (q (q (w 0x48a0e6c3331171 0x22401f40c5818a 0x3ac00440898502 0x6a41e58b8d0356) (w 0x16d40f140098502 0xd940e18b248247 0x202407a831911be 0x5841a641d184a6)) (q (w 0x172051c2e10146 0x236202ec7bb00b2 0xb9c1a641f18502 0x95406241f384b2) (w 0x56c54f82d703e6 0x2f40da8010818b 0x13a400841b58baa 0x6860d0801083e7))) (q (q (w 0xba457284dd0135 0x3c0b1409b82c2 0x7d6070830882c7 0x2a740fdc0f9003a) (w 0x11b431284a9093a 0x2e005808683fb 0x67a043c3230765 0x1c0437884d101ba)) (q (w 0xd2454b853d05a2 0x1f1c3c1832302b6 0x14a4281846d1126 0x7f4297852d0022) (w 0x386070801c833f 0x5bc100ca4b023a 0x3b454b86f100e6 0x67c50887c7011a)))) (q (q (q (w 0x4429485030952 0x67e0fe852f0a5a 0x7f4297852d0341 0x1ba0cfc19f0343) (w 0x14a41db839b00fe 0x1be254848903fa 0x1bf2041c1650105 0x71c039808300ae)) (q (w 0x1bc3bd8a970dc2 0x14bc008819f0a06 0x15e0fe85290a5a 0x53c46880730401) (w 0x289c053406f8952 0x1cc0b7810d013e 0x23cc254808d01da 0x189429f853d086a))) (q (q (w 0x47c0d986430a06 0x234076806e8107 0xedc54b80830952 0x67c0fe850302c6) (w 0xc4009408380ae 0x47c04181fd0a52 0x15e0cf864300ae 0x11b425480e31519)) (q (w 0x15e02b81a08107 0x1fac1f882550639 0x2c3c1409f8146 0x14b40088a110a52) (w 0x27a005c1fd0a5e 0x1344042870f09aa 0x2c0ad853d05ca 0xfd429485030fa6)))))))) (q (q (q (q (q (q (q (w 0x14bc29680111422 0x2e02b800303fa 0x7c428881a50399 0x1c2c34a86c10286) (w 0xfd423684a90f02 0x27d4297852d0022 0x134c268853f086e 0x7f428180570a7a)) (q (w 0x1c2204fc00b0006 0x5543858145020a 0x4423684a90282 0x15c0fe852f0a5a) (w 0x20c001800b013e 0x7f4297852d0022 0x1f1c55587068017 0x28e17182e1013f))) (q (q (w 0x1b40ab80c11519 0xd241a6832704b2 0xfd4236877b0146 0x14b400880830952) (w 0x14a400580570a5e 0x2844009406d83fa 0x1644297852d0022 0x7f4294800b00ae)) (q (w 0x54c03f87068027 0x12a4009877b00da 0x14a400583b70912 0x1dc44d400b83fa) (w 0x224c3d8401380f2 0x14b4008846d00d6 0x12a400581fd0a5e 0x11cc4fa870280af)))) (q (q (q (w 0x14bc29680110a06 0x15c254800b03fa 0x1b617188fa80af 0xe7202bc06b00ad) (w 0x504381407982b6 0x12a4005846d02aa 0x7f4297852d0022 0x454040817e80ff)) (q (w 0xf441d48497012e 0x4e4468807508aa 0x44254807f0706 0x53c0fe852f0a5a) (w 0x2c0cd405780ae 0x15e0fe852900ae 0x1d642381f70f41 0x1fe2d685a907d9))) (q (q (w 0xc01540818056 0x29e3eb81b0812f 0x1f02082c1bd0ac9 0x170c008411582d6) (w 0x188208fc445117a 0x5fa09cc5230a4e 0x506256808d0292 0x50e16d82ed0d2d)) (q (w 0x229a0a2c00f0411 0x3c17f4153801e 0x56e00783e882af 0x20e20b2c00f1229) (w 0x3c430416b801e 0x66e007865682ff 0x902006c00f0019 0x3c10c419f801e))))) (q (q (q (q (w 0x1a600780688343 0x5b2059c00f0165 0x3c0db416d801e 0x3e00780de834b) (w 0x12942778139023d 0x47e1d3822281bf 0xb20dbc0d10091 0x44c0f08153006a)) (q (w 0x1cc23a81a106d2 0x122016c1b302de 0xd608d8117019a 0x3c607880eb0ce5) (w 0x1c0a0a9c4ad07b1 0x13b400841a18b0a 0xb3209cc5270272 0x1f3a0adc15b01f6))) (q (q (w 0x155c08241c78792 0x382082c1870b6e 0x74c1fe40d181a2 0x236c23f861b0ad2) (w 0x2c240e589c50bde 0xbac14c40e182e6 0x6143a54187852a 0xabc1c081da830b)) (q (w 0x71e0e387d08397 0x1f3a0e6c0430d19 0xdc38241d38b32 0x2b843f941db8e1e) (w 0xd6c3bf41f7872a 0x16a43eb87d307da 0xd6c3bc41fd8b5a 0xdc3ed42018f7a)))) (q (q (q (w 0x81601e87bc8407 0x1eda029c0530f7d 0x1ef2104c7d100ae 0x1f0a105c7db00ae) (w 0x1de2106c5a915ee 0x1f22107c78500ae 0x20210ac7b500ae 0x15c3eb42198006)) (q (w 0x25ec3c1421b8f72 0x141c10b86aa843b 0x211a10bcb551332 0x85a109c7a10426) (w 0x13a40cd421782c2 0x155c2dd814707fa 0x66e31381bd016a 0xc944f381371075))) (q (q (w 0xb7c0228ab8826f 0x1d5c06982ae808b 0x4da069c281065e 0x1f8209bc2e30c56) (w 0x180443385730842 0xcf40c783f90bfe 0x84c45980ef1532 0x162c1ca8281040e)) (q (w 0x19bc19e40ef85da 0x3be1ca828101de 0xe2103c0b508c9 0x2c842dd87d50036) (w 0x6e05a85570b26 0x8c201cc4f903e5 0x1c220f9c12500ba 0x1ed2109c7cf022a)))))) (q (q (q (q (q (w 0xd6c3e442018402 0x87e105820100ae 0x8863d58ae303a5 0x73619281cd1185) (w 0xe7c0d185030b5d 0x1ee2111c3251186 0x87c1074225890e 0x89e01b87a6843f)) (q (w 0x15c3d9808b0f91 0x1e9c02b87b28453 0x1c4402b87048457 0x8be26c8a1e845b) (w 0x3262c680c90ef9 0x7b20c2c2e30309 0x31c0f24205840a 0x3b40d9806903ce))) (q (q (w 0x1f60d2807c818f 0x34400e8345051d 0x654236814504fa 0x51c05a84ad032e) (w 0x2b120a2c6270aae 0x1f944b8814b0a42 0x660b98018828f 0x52e442844707a9)) (q (w 0x3ec02480db0039 0x4201ac03501f2 0x1043df80bd0026 0x53425b814b0ef2) (w 0x6f400183b700ee 0x1dcc10940138f6e 0xd205ec209026e 0x1d0408b403581da)))) (q (q (q (w 0x5cc25681410292 0x65406340db81da 0x14ac03e41418ef2 0x1efc092807d8896) (w 0x6f400981410082 0xc3db803d040a 0x18ac08781468027 0x1df201ec3370422)) (q (w 0x51400980bd0032 0x1dcc04f40138026 0x4c0f68215026e 0x66c01e87c68083) (w 0x7b43e087c3042a 0x4e00980410ef6 0x30406e87010f41 0x1064bc8012807b))) (q (q (w 0x4a03ec07d0369 0x31c3c2409f8e4a 0x1f60de819500fa 0x2f608b81b70235) (w 0x30406e8ab30df9 0x10404f807c818f 0x1060098029006e 0x1df449381510fa1)) (q (w 0x1042cc81d3013e 0x10600984890052 0x27e2b6807d8836 0x27c10d80550081) (w 0x2b414b40558ada 0x11b4058409f852a 0x140c47280b18952 0xb4c0e682390cc2))))) (q (q (q (q (w 0x2254021807f013e 0x201c0748ab5008a 0x1964140856d0082 0x35a02ac055064a) (w 0x1efc079817f09a2 0x69c019842881af 0x1bcc3a0807302de 0x134401c83e7059a)) (q (w 0x189c06889050902 0x12a4236808d0016 0x15410780ed01ae 0x27da005c56d0082) (w 0x13741778393020a 0x2c105856d0082 0x12a401a400b8456 0x3b40b380f30067))) (q (q (w 0x8b4035800a81af 0x2e02a820f01ae 0x44c0f080e9168d 0x1ce0768073034e) (w 0xa5414b80250305 0x15b402082810006 0x2bb41b040dd8f62 0x1f6c06e82d102ca)) (q (w 0xdc02a878301da 0x3dc04f40dd8016 0x11c18740f38502 0xa0414b8295004a) (w 0x104061850f01ef 0x1040018182820b 0x1542b6800b0eee 0x20245c588de821f)))) (q (q (q (w 0x43c000811381ea 0x41416d82ed0efe 0x3742b680550016 0x143c02381128003) (w 0xb6c17680410502 0x3742b6800b020a 0x1f5c0b1870a808f 0x3740618001008e)) (q (w 0x1ac2b680410016 0x102005c9790003 0x11e000856d0fea 0x120201ac1670069) (w 0x1bf413e80d100c2 0x1de455584a908da 0x1542b680410f06 0x156023800b0002))) (q (q (w 0x5740b380330f79 0x1c3c0cd81da8067 0x154023800b0066 0x18611c81788067) (w 0x22e443a84db05ca 0xcdc4d083b502aa 0x37602080030f4e 0x400580330336)) (q (w 0x22e2082c0550ada 0x2d5419b89a100c2 0x266408287b105ca 0x104046806f0006) (w 0x37409780ed0952 0x2c02380550066 0x6035856d0002 0x2e000807d0ef9))))))) (q (q (q (q (q (q (w 0x1e3428780f5105d 0x8fa005c2810016 0x8dc39b812109fe 0x174a019c281035e) (w 0x147434e890b0d9a 0x7bc077810101ea 0x2dfc1ca8033006e 0x1c9437b8777072a)) (q (w 0x1e0a019c0410002 0x2c01b80330e4a 0x30c0b187088017 0xce00087cf0fa2) (w 0x1c0a023c037026a 0x30c02387b302c6 0x11c09a87b0808f 0xce00580370066))) (q (q (w 0x3bc26880e10f65 0x2ac01282351532 0x1244d688b3057e 0x1fec0ce82d1062e) (w 0x3040b681e706c6 0xc40385790632 0x2f407480370502 0x11e07681730966)) (q (w 0x12600081510255 0x1ec4403831903ed 0x3a402480470fb6 0x7b40b984b3017a) (w 0x2c07680330082 0xfdc40e400b806e 0x3f2019c7bf05a2 0x22cc01287b90eda)))) (q (q (q (w 0x1ef40198281052e 0xf72020c00b0736 0x22cc01280410eda 0x1ee41408033052e) (w 0xce005839b0f7a 0xce01982df1085 0xc8c047809f055d 0xb8c2c582810302)) (q (w 0x1de401982050083 0x400582090456 0xcc1a080528067 0x25e4005c06b0016) (w 0x11e03587a68067 0xcc00087b70082 0x1563fa800a8093 0x21ac25982470179))) (q (q (w 0x3b400580550f6a 0xa0401980490ef2 0x3540af80208093 0x1ed425980690276) (w 0x1a5c078801f012e 0x10c0ed809f05a6 0xc943b9804513ce 0x1ef43dc80030ef2)) (q (w 0x2c14082c10092 0x8600080330f6e 0x14437480e90059 0x8040ae88e5152e) (w 0x1e9c010834101da 0x1243de800b0cb2 0x83a005c06b0066 0x8600584890736))))) (q (q (q (q (w 0x5841ee80e50699 0x841058aab045a 0x22cc3d080250fae 0x11b4254820f0222) (w 0x86005848900ae 0x8a456580410415 0x3043e88021042a 0x12a410781110f42)) (q (w 0x2c02b848908da 0x963fa80218002 0xfc357818f0ce5 0x10c2e6891d01d6) (w 0x1ec02889991472 0x1e419b85151342 0x943c18aab0dfa 0x1df43bf82810582))) (q (q (w 0x84000800b0006 0x9601080030102 0x120402784f100d9 0x11b4254862b018e) (w 0x1e8416881f8805b 0xb43c18acb0182 0x17c240402d8ef6 0x27c05180df007a)) (q (w 0xc943b989e70086 0x2c23684a90502 0x840058025005a 0x22e40d180928043) (w 0x9603b80ed066e 0x130c165894313b1 0x184c24080bf0c3a 0x62c0ff810d003a)))) (q (q (q (w 0xabc32f80e90c52 0xa0400083370a2a 0x344076846d0a6a 0x9400584a9011a) (w 0xd400540258042 0x2c02b8132805b 0x2ec0b780728067 0x9c06880330416)) (q (w 0x1ac254808d01ae 0x8400580570912 0xd6c3874025804a 0x6cc08340338e0e) (w 0x2f40b987c3007e 0x68c07480ed0006 0xcdc45c82af0086 0x12240098281056a))) (q (q (w 0x12a4005802d0066 0x11ac0a1402d8016 0x15bc075860b10e2 0x10c29085190b52) (w 0x1f944b888b9055e 0xad42448003066e 0xb4005862b0502 0xb600584890026)) (q (w 0x6000814d0061 0xb42c580190f51 0x400584890026 0x36c10a4001805a) (w 0x15c24480250002 0x1df2000c0210016 0x1df2005c001171a 0x4e0008219118a)))))) (q (q (q (q (q (w 0x53c29e89390779 0x45c281839100b6 0x189c0588a4f0232 0xb74236827d01a2) (w 0x40e082190eee 0x210a009c06b0026 0x4c107846d0222 0xe82009c0570912)) (q (w 0x8543bd83250146 0x4a010c0010912 0x252009c0210952 0xc3a5800104aa) (w 0x29a010c0010d62 0x3e400e801f13ce 0x70408b8a3b01d2 0x12b402b80010006))) (q (q (w 0x200fc01302d2 0x148c00b89510172 0x70408d80670096 0x3ec0a98169095a) (w 0x1fc0c2802105a2 0x1ac400e803b0006 0x30406680d90002 0x1bca00bc013003e)) (q (w 0x70408d80a900ce 0x5a425680570002 0x36400e80fb0026 0x5e00b801f019a) (w 0x1b5c0c68b01022d 0x1dcc19581c90362 0xcac58980010006 0x12b4000807f0382)))) (q (q (q (w 0x263c116401f8026 0x5e00b8489003e 0x211c28186ef0d09 0x24dc060816b0f42) (w 0x3a4075877d022e 0xcdc0d482af0796 0x12b400181c10502 0x5c3c2877f0026)) (q (w 0x14d4437800100ae 0x21f2009c0170026 0x3ac342863305b2 0xcdc0d482af0112) (w 0x7e00080030502 0x1bf402b87850efe 0x88a009c0170026 0x12bc49f822b0762))) (q (q (w 0x42c885890912 0x1f443e5802a802f 0x1ac49f40218f82 0x3ec000846d08b2) (w 0x71a00bc017004b 0x82016c0010b1a 0x15c09480218006 0x4c000858d0b12)) (q (w 0x8ac3d6802a8063 0xc401dc7a9006b 0x4c2c884890006 0xc8c0d040318002) (w 0x740188169035a 0x47408c814f01f2 0x40e080170b22 0x5f4010403d8026))))) (q (q (q (q (w 0x163402b8071003a 0x1224001803b0002 0x22c020c0010b22 0xf243d84043802e) (w 0x24fc00dc22b0036 0x122401e80410086 0x4c00080170b22 0x1c40be801c807b)) (q (w 0xc404e803a8087 0x122400180410042 0x5c2c6859100ae 0x272010c0130002) (w 0x2ab43844031823e 0x42c6802d022a 0x6c0218030805b 0x12240108535005a))) (q (q (w 0x5c2c8858900ae 0xf406080130002 0x12bc01a882a802f 0x16442448003002e) (w 0x1e1200bc0010026 0x16343be805706ba 0x16443bb80c90ef6 0x4e00b80010026)) (q (w 0x410a88c50f81 0x6e00f8708802f 0x183430980cb1285 0x7d4068810d003a) (w 0x45c680e9001e 0x11b4554835b00ae 0x3e03580130c6a 0x2aa400787cb0035)))) (q (q (q (w 0x15c00a84a908da 0x62401f400f8002 0x8b40d480090666 0x1f4410583cb1556) (w 0x1224001800f0fae 0x3e140800100ae 0x12243fa8019002d 0x1f4200ac00f0026)) (q (w 0x7c400a87d70012 0x260008057001e 0x189c16681bf0161 0x12a4236827d01a2) (w 0x5625481fa801f 0x3e0048057001d 0x24236827d002a 0x1d0200ac5350952))) (q (q (w 0x214019401783ea 0x7f400884ed003e 0xb34058800f0a46 0x24236862700ae) (w 0x4c1a0821f0952 0x87c16e80150912 0x5400983410912 0x4e0528138801f)) (q (w 0x3c00481270161 0x24236827d03f6 0x4c058400f8952 0x85400b84a90c4e) (w 0x2402b8489001e 0x27a004c0150952 0x1d440380eb05ea 0xcdc0d487f500f6))))))))) (q (q (q (q (q (q (w 0x45948281003e 0x28400688da801f 0x12a401281f5003a 0x24fc05a85570b12) (w 0x2603580010012 0x3e001802b001d 0x1efa009c0090439 0x56004881d012e)) (q (w 0x76c00a80690609 0x1fac16883f70f7a 0x419183a10f1a 0x4c1408009044a) (w 0x3a009c0010382 0xbd2007c009044a 0x6644598847030e 0x404287833308d2))) (q (q (w 0x89400080031012 0x3c02982810012 0xa0400080090352 0x802007c0130682) (w 0x5600483410f3a 0x5d418c81df03a5 0x80c00480011012 0x3c0f68201002a)) (q (w 0x3e00480130682 0x21c3bc40138fea 0xf0200ac0010012 0x27bc1fd81bb07fe) (w 0x72c0e181c50922 0x2e3446f80af045e 0x63434e86a90a16 0xc6c4b280f7015a)))) (q (q (q (w 0xdbc550809b0642 0x7c400183b305c6 0x5e00082811142 0x3d45c08b870015) (w 0x11f400a80170f0a 0x1bf2005c013001e 0x7b400081c100d2 0xdb404440138012)) (q (w 0x40419980131566 0xa0445080031012 0x11f400580150e4a 0x14a005c00f0002) (w 0xb0a009c0090fea 0xd04009401581a6 0x124c0eb82b28027 0x19cc2d982ab0702))) (q (q (w 0x54234869703c6 0x29ac186850d041a 0x14d40f880031652 0x5600082811142) (w 0x97c42881590875 0x18040f185b504e6 0xe04247846910a6 0x404287833311be)) (q (w 0x7c4001880901ea 0x5e1a080130002 0x1eb42b980b30f95 0x16a42d587d700d6) (w 0x240098015002e 0x7b409381e88027 0x14c00ac0090026 0x4f200bc0090682))))) (q (q (q (q (w 0x161a00cc1e903d6 0x1a5c07a84690246 0x7c440483330202 0x140c0f4401b8002) (w 0x7b40b981d10036 0x3c00580170026 0x7b400c80090002 0x3c00580150026)) (q (w 0x4240bd40178012 0x12cc0b980170fae 0x2c00a801303da 0x42005c009001e) (w 0x3e08487cd03b2 0x4e259817108c2 0x1644004806b044d 0x11a00ac0010016))) (q (q (w 0x400585910012 0x543fa812c802f 0x66000800b0b22 0xb8c04d80f311bd) (w 0x2cc3dd81770346 0x1ac49f8019027a 0x4b400b80090006 0x40058591002a)) (q (w 0x7cc493813c8033 0x54096806b127e 0x5c000800b0b22 0x6004801903da) (w 0x6e40ee84fb11ad 0x73a004c001027e 0x1c24005c3250356 0x88419282ac802b)))) (q (q (q (w 0x39a00bc00101c6 0x1fc4cc821716e6 0x5c2a0843d16ca 0x12a4001801502c2) (w 0xe420a84d11556 0x56000802f058a 0x1bcc153826902ad 0x1bd421a84410c26)) (q (w 0x1d040b08541059a 0x54116813d004e 0x11b4254848901c6 0xb1401c84d11556) (w 0x560008057005e 0x543c283b50df9 0x38c2dd82070012 0x13445558191000a))) (q (q (w 0x15c01782c509d2 0x12840ad40098002 0x38c09f81dd0262 0x40c8846d0952) (w 0x1f2400587c0802b 0x12a410380090ef6 0x5402b84e90afa 0x1401782c50072)) (q (w 0x95c00e40098002 0x2e313827d075a 0x25ec1028225012d 0x240178037000a) (w 0x24442140178002 0x81400b87bf08b6 0xbc01b800512f6 0x29b2004c0010012)))))) (q (q (q (q (q (w 0x33c008801d097a 0x12a416281910942 0x5607181dd002a 0x52003c001000d) (w 0x40418001027e 0x17ac18a4007800e 0x5600081b9009a 0x22003c979000d)) (q (w 0xe944bb40178fea 0x203c28180630f82 0x419286430fc6 0x3400588da8033) (w 0x12a4236827d003a 0x2e00081910996 0x12a416284d10032 0x2b22006c0010012))) (q (q (w 0x5c4011854908f2 0x12cc03286e90896 0x6619287e30a06 0x11e40b484f10131) (w 0x1f8c281801903aa 0x12cc08583450022 0x343dc87b50f4e 0x1c0018009064a)) (q (w 0x400b806b01c6 0x4e40c9877c801b 0x1644254800b0216 0x340bb87790ef6) (w 0x25e40008007002e 0x1c0008004800f 0xaa41458014800f 0x4fc0ee858f09f6)))) (q (q (q (w 0x1407180090c86 0xc062400b8002 0x8ac002820f0436 0xe000800900d6) (w 0x1b5c1d2800f0f7d 0x263400084b3045a 0x442258005041e 0xd1405480010216)) (q (w 0x38c00182150966 0x40048005041e 0x1420d87768007 0x1c005800300d6) (w 0x106c001400d8002 0x40c2b082a6802b 0x16dc323864505a2 0x1694314819f0bee))) (q (q (w 0x10ac21182f3016e 0x17431185d50722 0x164c092870d00b2 0x1e1409a877d0486) (w 0x1ac00280e3002a 0x400480030912 0x36003800b001a 0x1ddc00980a90dcd)) (q (w 0x4f4000800500d6 0x3c48185488027 0x2a452886d70a06 0x12cc07a898d0646) (w 0xd14008844b0012 0x408580e30966 0x7cc07f877c8013 0x1400487850a56))))) (q (w 0xd14008848900d6 0x164408580e30966 0x3401480130002 0x580070006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h60 h64 h76 h91 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2520250 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1066 85),(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨Z286,(R u57 (R u27 Z1239 27) 57),(R (R u106 Z2166 106) u122 122),Z3412⟩,⟨(R u76 Z593 76),Z1537,Z2379,Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1737 u42 42) u50 50),Z2643,Z4074⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1107 85),(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z401,(R Z1336 u122 122),Z2221,Z3598⟩,⟨(R u15 Z621 15),(R u27 Z1558 27),(R u15 Z2402 15),Z3990⟩,⟨Z930,Z1796,(R u114 Z2689 114),Z4100⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),Z2029,(R u121 Z3150 121)⟩,⟨Z459,(R u21 Z1449 21),(R u101 Z2310 101),Z3810⟩,⟨Z722,Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4015⟩,⟨Z989,(R (R Z1844 u44 44) u164 164),(R u120 Z2793 120),Z4134⟩⟩,⟨⟨Z154,Z1213,(R u120 Z2057 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u106 (R u76 Z500 76) 106),Z1512,(R Z2351 u42 42),Z3903⟩,⟨Z793,(R Z1654 u128 128),(R u114 Z2586 114),Z4037⟩,⟨Z1028,(R u101 Z1889 101),Z2849,Z1028⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨(R Z298 u69 69),(R u57 (R u27 Z1251 27) 57),Z2170,Z3491⟩,⟨(R u76 Z598 76),Z1541,(R u15 Z2386 15),Z3954⟩,⟨Z894,(R u106 Z1753 106),Z2647,Z4080⟩⟩,⟨⟨(R u65 Z62 65),Z1128,(R u101 Z1988 101),Z3105⟩,⟨Z405,(R Z1340 u122 122),(R u106 (R u76 Z2253 76) 106),Z3649⟩,⟨(R (R Z668 u69 69) u79 79),Z1562,Z2414,Z3994⟩,⟨(R u27 Z944 27),Z1800,(R u37 (R u21 Z2716 21) 37),Z4105⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1166 85),(R u120 Z2043 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z482 u12 12) u42 42),(R u85 Z1475 85),(R u101 Z2317 101),Z3823⟩,⟨(R u15 Z734 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2483,Z4020⟩,⟨(R (R Z1010 u28 28) u148 148),Z1854,(R u114 Z2797 114),Z4140⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1218 120),(R u57 Z2080 57),(R Z3261 u128 128)⟩,⟨Z512,Z1516,(R u106 Z2361 106),Z3908⟩,⟨(R u76 Z816 76),(R Z1658 u128 128),(R (R u114 Z2592 114) u122 122),Z4043⟩,⟨Z1036,(R u101 Z1894 101),(R u120 Z2888 120),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨Z332,Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u76 Z611 76),Z1545,Z2390,Z3960⟩,⟨(R Z906 u50 50),Z1765,(R u60 Z2667 60),Z4086⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1132 21),(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨(R u65 Z434 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u106 Z2260 106),Z3668⟩,⟨Z674,(R u15 Z1569 15),(R Z2430 u79 79),Z4000⟩,⟨(R u27 Z956 27),Z1811,(R u101 (R u85 Z2742 85) 101),Z4112⟩⟩,⟨⟨(R u65 Z125 65),Z1180,Z2048,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u106 (R u76 Z489 76) 106),Z1500,Z2329,Z3866⟩,⟨(R u15 Z779 15),Z1634,(R Z2487 u128 128),Z4025⟩,⟨(R (R Z1015 u28 28) u148 148),Z1866,(R Z2829 u56 56),Z4153⟩⟩,⟨⟨(R u76 Z182 76),(R u120 Z1223 120),(R u121 (R u106 Z2100 106) 121),Z3318⟩,⟨(R u27 (R u15 Z529 15) 27),Z1520,(R u106 Z2368 106),Z3916⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1677 1) 37),Z2613,Z4049⟩,⟨Z1040,(R u101 Z1901 101),(R u120 Z2904 120),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨Z363,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2217,Z3522⟩,⟨(R u76 Z615 76),Z1553,(R u15 Z2398 15),Z3984⟩,⟨(R u114 Z924 114),Z1775,(R u120 Z2679 120),Z4092⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),Z2018,(R u121 Z3137 121)⟩,⟨(R u65 Z446 65),(R u76 Z1434 76),(R u37 Z2278 37),Z3701⟩,⟨Z699,Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4007⟩,⟨Z972,(R (R Z1839 u44 44) u164 164),(R (R Z2776 u50 50) u56 56),Z4127⟩⟩,⟨⟨(R u65 Z130 65),Z1193,Z2052,Z3211⟩,⟨(R u76 Z496 76),Z1506,Z2343,Z3898⟩,⟨(R u15 Z786 15),Z1643,(R u114 Z2577 114),Z4032⟩,⟨Z1021,(R u37 Z1874 37),(R u120 Z2839 120),Z4161⟩⟩,⟨⟨Z190,(R u120 Z1227 120),(R u106 Z2150 106),Z3327⟩,⟨(R u76 Z542 76),Z1529,(R u106 Z2372 106),Z3943⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u59 59) u179 179),Z4069⟩,⟨(R u85 Z1060 85),(R u37 Z1907 37),(R (R u120 Z2909 120) u128 128),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1068 85),(R u37 Z1915 37),(R u57 Z2925 57)⟩,⟨Z288,(R u57 Z1242 57),(R (R u106 Z2167 106) u122 122),Z3418⟩,⟨(R u76 Z595 76),Z1538,Z2382,Z3949⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1749 106),Z2644,Z4077⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1108 85),(R u101 Z1985 101),(R u121 Z3036 121)⟩,⟨Z402,(R Z1337 u122 122),Z2222,Z3602⟩,⟨(R u15 Z622 15),(R u27 (R u15 Z1559 15) 27),Z2409,Z3991⟩,⟨Z936,Z1797,(R u120 Z2692 120),Z4101⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),(R Z2034 u56 56),Z3158⟩,⟨Z465,(R u21 Z1452 21),(R u101 Z2311 101),Z3816⟩,⟨Z723,Z1608,Z2463,Z4016⟩,⟨Z990,Z1845,(R u120 Z2794 120),Z4135⟩⟩,⟨⟨Z157,(R u120 Z1215 120),Z2059,(R Z3258 u128 128)⟩,⟨(R u106 (R u76 Z501 76) 106),Z1513,(R u106 Z2356 106),Z3904⟩,⟨Z797,(R Z1655 u128 128),(R (R u114 Z2588 114) u122 122),Z4038⟩,⟨Z1029,(R u101 Z1890 101),Z2850,Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1076,(R u101 Z1935 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z300,(R u121 Z1268 121),Z2188,Z3495⟩,⟨(R u76 Z599 76),Z1542,Z2387,Z3955⟩,⟨Z895,(R u114 Z1754 114),(R u60 Z2655 60),Z4083⟩⟩,⟨⟨(R u65 Z63 65),Z1129,(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨Z406,(R u27 Z1358 27),Z2254,Z3661⟩,⟨(R Z669 u69 69),(R u15 Z1563 15),Z2416,Z3997⟩,⟨(R u27 Z945 27),Z1801,(R u37 (R u21 Z2719 21) 37),Z4107⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R u120 Z2045 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z483 u12 12) u42 42),(R u85 Z1481 85),(R u101 Z2320 101),Z3824⟩,⟨(R u15 Z743 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2484 u128 128),Z4021⟩,⟨(R (R Z1011 u28 28) u148 148),Z1855,Z2806,Z4148⟩⟩,⟨⟨(R u76 Z176 76),Z1219,(R Z2086 u42 42),(R Z3262 u128 128)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1517,(R u106 Z2362 106),Z3909⟩,⟨Z818,Z1659,(R (R u114 Z2593 114) u122 122),Z4044⟩,⟨Z1037,(R u101 Z1895 101),(R u120 Z2889 120),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨Z336,Z1294,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3517⟩,⟨(R u76 Z612 76),Z1548,(R u15 Z2391 15),Z3981⟩,⟨Z920,Z1770,(R u120 (R u114 Z2674 114) 120),Z4089⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),(R u101 Z1999 101),(R u57 Z3118 57)⟩,⟨(R u65 Z437 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u106 (R u76 Z2262 76) 106),Z3670⟩,⟨Z684,(R u27 (R u15 Z1570 15) 27),(R Z2432 u79 79),Z4003⟩,⟨Z959,Z1813,(R u101 (R u85 Z2745 85) 101),Z4113⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R u120 Z2049 120),(R (R Z3207 u122 122) u128 128)⟩,⟨Z491,Z1501,Z2332,Z3868⟩,⟨(R u15 Z780 15),Z1635,Z2488,Z4027⟩,⟨Z1016,Z1868,(R Z2830 u56 56),Z4158⟩⟩,⟨⟨(R u76 Z184 76),(R u120 Z1224 120),(R u121 Z2102 121),Z3321⟩,⟨(R u15 Z530 15),Z1521,Z2369,Z3917⟩,⟨(R u76 Z822 76),(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u59 59) u179 179),Z4065⟩,⟨Z1041,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2906 120) u128 128),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1104 85),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨(R Z375 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2218,Z3524⟩,⟨(R u76 Z616 76),(R u27 Z1554 27),Z2399,Z3987⟩,⟨(R u114 Z925 114),Z1785,(R u120 Z2680 120),Z4093⟩⟩,⟨⟨Z88,(R u21 Z1143 21),Z2020,(R u121 Z3138 121)⟩,⟨(R u65 Z449 65),(R u76 Z1437 76),(R Z2299 u173 173),Z3742⟩,⟨Z705,Z1588,(R (R Z2457 u44 44) u176 176),Z4008⟩,⟨(R Z983 u91 91),(R (R Z1840 u44 44) u164 164),(R u120 (R u114 Z2790 114) 120),Z4128⟩⟩,⟨⟨Z141,Z1196,(R u120 Z2053 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z497 76),Z1507,Z2344,Z3899⟩,⟨(R u15 Z787 15),Z1644,(R u114 Z2579 114),Z4033⟩,⟨Z1022,(R u37 Z1878 37),(R u120 Z2840 120),Z4167⟩⟩,⟨⟨Z258,(R u120 Z1228 120),(R u106 Z2154 106),Z3328⟩,⟨(R u76 Z547 76),Z1530,(R u106 Z2373 106),Z3944⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),Z2627,Z4070⟩,⟨(R u85 Z1061 85),(R u37 Z1908 37),(R (R u120 Z2910 120) u128 128),(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1069 85),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨Z293,(R u57 Z1245 57),(R (R u106 Z2168 106) u122 122),Z3488⟩,⟨(R u76 Z596 76),Z1539,Z2383,Z3951⟩,⟨(R u85 (R u65 Z875 65) 85),(R u114 Z1750 114),Z2645,Z4078⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1109 85),(R u101 Z1986 101),(R u121 Z3037 121)⟩,⟨Z403,(R Z1338 u122 122),(R u106 Z2250 106),Z3632⟩,⟨(R (R Z665 u69 69) u79 79),(R u27 Z1560 27),Z2411,Z3992⟩,⟨(R u27 Z941 27),Z1798,Z2700,Z4102⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1158 85),(R Z2035 u56 56),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z476,(R u21 Z1456 21),(R u101 Z2313 101),Z3820⟩,⟨(R u15 Z730 15),Z1620,Z2476,Z4017⟩,⟨Z992,Z1848,(R u120 Z2795 120),Z4136⟩⟩,⟨⟨Z160,Z1216,Z2064,(R Z3259 u128 128)⟩,⟨(R u106 Z504 106),Z1514,Z2358,Z3905⟩,⟨(R u76 Z814 76),(R Z1656 u128 128),(R (R u114 Z2589 114) u122 122),Z4040⟩,⟨Z1033,(R u101 Z1891 101),Z2852,Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨(R u15 Z309 15),(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u76 Z600 76),Z1543,Z2388,Z3956⟩,⟨Z897,(R u114 (R u106 Z1755 106) 114),(R u60 Z2656 60),Z4084⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1130 21),(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨(R u1 Z408 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u76 Z2256 76),Z3663⟩,⟨(R (R Z670 u69 69) u79 79),(R u27 (R u15 Z1565 15) 27),Z2420,Z3998⟩,⟨Z946,Z1808,(R u37 (R u21 Z2720 21) 37),Z4108⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),Z2046,Z3204⟩,⟨(R u76 Z486 76),(R u85 Z1487 85),(R u101 Z2322 101),Z3825⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2485 u128 128),Z4022⟩,⟨(R (R Z1013 u28 28) u148 148),Z1861,Z2823,Z4149⟩⟩,⟨⟨(R u76 Z178 76),(R u120 Z1221 120),(R u121 (R u106 Z2093 106) 121),Z3263⟩,⟨(R u15 Z525 15),Z1518,(R u106 Z2366 106),Z3911⟩,⟨Z819,(R u37 (R u1 Z1666 1) 37),Z2594,Z4045⟩,⟨Z1038,(R u101 Z1896 101),(R u120 Z2898 120),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1083 21),Z1958,(R u121 Z2939 121)⟩,⟨(R (R Z348 u69 69) u79 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2196 u59 59) u171 171),Z3519⟩,⟨(R u76 Z613 76),Z1550,(R u15 Z2392 15),Z3982⟩,⟨(R u114 Z922 114),Z1773,(R u114 Z2676 114),Z4090⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),Z2011,Z3129⟩,⟨(R u65 Z440 65),Z1431,(R u106 (R u76 Z2264 76) 106),Z3689⟩,⟨(R Z693 u142 142),(R u27 Z1571 27),Z2435,Z4004⟩,⟨Z968,Z1814,(R u101 (R u85 Z2746 85) 101),Z4124⟩⟩,⟨⟨(R u65 Z128 65),Z1187,Z2050,(R Z3209 u122 122)⟩,⟨(R u106 Z492 106),Z1503,Z2333,Z3870⟩,⟨(R u15 Z781 15),Z1637,(R Z2511 u50 50),Z4028⟩,⟨Z1017,Z1869,(R u120 Z2837 120),Z4159⟩⟩,⟨⟨(R u76 Z185 76),Z1225,(R u121 Z2106 121),Z3322⟩,⟨(R u27 (R u15 Z531 15) 27),Z1524,Z2370,Z3941⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u59 59) u179 179),Z4066⟩,⟨(R u21 Z1046 21),Z1905,(R (R u120 Z2907 120) u128 128),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1105 85),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨Z392,Z1325,Z2219,Z3525⟩,⟨(R u76 Z617 76),(R u15 Z1556 15),(R u15 Z2400 15),Z3988⟩,⟨(R u114 Z927 114),Z1788,(R u120 (R u114 Z2685 114) 120),Z4094⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1144 21),Z2022,(R u121 Z3143 121)⟩,⟨(R u65 Z450 65),(R (R Z1442 u91 91) u124 124),(R u101 Z2304 101),Z3756⟩,⟨Z718,(R (R Z1600 u79 79) u91 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4013⟩,⟨Z985,(R (R Z1842 u44 44) u164 164),(R u120 (R u114 Z2791 114) 120),Z4131⟩⟩,⟨⟨Z151,Z1199,(R u120 Z2054 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u106 (R u76 Z498 76) 106),Z1510,Z2345,Z3900⟩,⟨Z791,Z1646,(R u114 Z2580 114),Z4035⟩,⟨Z1026,(R u37 Z1882 37),(R u120 Z2841 120),Z1026⟩⟩,⟨⟨(R Z270 u5 5),Z1229,(R u106 Z2161 106),Z3378⟩,⟨(R (R Z564 u79 79) u91 91),Z1532,(R u106 Z2374 106),Z3946⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,Z2641,Z4072⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),(R (R u120 Z2911 120) u128 128),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1073 85),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨(R Z296 u69 69),(R u57 (R u27 Z1248 27) 57),(R (R u106 Z2169 106) u122 122),Z3489⟩,⟨(R u76 Z597 76),Z1540,Z2385,Z3952⟩,⟨Z883,(R u114 (R u106 Z1752 106) 114),Z2646,Z4079⟩⟩,⟨⟨(R Z61 u130 130),(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z3039 121)⟩,⟨Z404,(R Z1339 u122 122),(R u106 Z2251 106),Z3645⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1561 15),Z2413,Z3993⟩,⟨Z943,Z1799,(R u37 (R u21 Z2710 21) 37),Z4104⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),Z2042,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z481 u12 12) u42 42),(R Z1470 u157 157),(R u101 Z2316 101),Z3821⟩,⟨(R u15 Z731 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2482 u128 128),Z4019⟩,⟨Z995,Z1849,(R u114 Z2796 114),Z4139⟩⟩,⟨⟨(R u76 Z172 76),(R u120 Z1217 120),(R u57 Z2076 57),(R Z3260 u128 128)⟩,⟨(R u106 Z505 106),Z1515,Z2359,Z3906⟩,⟨(R u76 Z815 76),(R Z1657 u128 128),(R (R u114 Z2591 114) u122 122),Z4041⟩,⟨Z1034,(R u101 Z1892 101),Z2858,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1078 21),(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨(R Z323 u5 5),(R u121 Z1280 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u76 Z610 76),Z1544,(R u15 Z2389 15),Z3959⟩,⟨Z900,(R u114 (R u106 Z1758 106) 114),Z2657,Z4085⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1131 21),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨(R u1 Z415 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u76 Z2258 76),Z3665⟩,⟨Z671,(R u27 Z1566 27),Z2425,Z3999⟩,⟨(R u27 Z954 27),Z1809,(R u101 (R u85 Z2736 85) 101),Z4109⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),(R u120 Z2047 120),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u76 Z488 76),Z1496,Z2325,Z3854⟩,⟨Z777,Z1633,(R Z2486 u128 128),Z4024⟩,⟨(R (R Z1014 u28 28) u148 148),Z1865,Z2824,Z4152⟩⟩,⟨⟨(R u76 Z181 76),Z1222,(R u121 (R u106 Z2096 106) 121),Z3317⟩,⟨(R u27 Z528 27),Z1519,(R u106 Z2367 106),Z3913⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1672 1) 37),Z2607,Z4048⟩,⟨Z1039,(R u101 Z1898 101),(R u120 Z2901 120),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2214,Z3521⟩,⟨(R u76 Z614 76),Z1551,Z2394,Z3983⟩,⟨Z923,Z1774,(R u114 Z2677 114),Z4091⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1141 21),Z2016,(R u121 Z3132 121)⟩,⟨(R u65 Z443 65),(R u76 Z1432 76),(R u76 Z2267 76),Z3694⟩,⟨Z698,(R u27 (R u15 Z1572 15) 27),Z2437,Z4006⟩,⟨Z969,Z1818,Z2753,Z4126⟩⟩,⟨⟨(R u65 Z129 65),Z1190,(R u120 Z2051 120),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u106 Z495 106),Z1504,Z2339,Z3896⟩,⟨(R u15 Z785 15),Z1640,(R u121 (R u114 Z2516 114) 121),Z4029⟩,⟨Z1020,Z1870,(R u120 Z2838 120),Z4160⟩⟩,⟨⟨(R u76 Z187 76),(R u120 Z1226 120),(R u121 Z2109 121),Z3325⟩,⟨(R u27 Z532 27),Z1527,Z2371,Z3942⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u59 59) u179 179),Z4067⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R u120 Z2908 120),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨Z400,Z1331,Z2220,Z3545⟩,⟨Z618,Z1557,(R u15 Z2401 15),Z3989⟩,⟨(R u114 Z929 114),Z1791,(R u120 (R u114 Z2686 114) 120),Z4099⟩⟩,⟨⟨(R u1 Z91 1),(R Z1154 u151 151),Z2024,(R u121 Z3144 121)⟩,⟨Z455,Z1447,(R u101 Z2307 101),Z3769⟩,⟨Z719,(R (R Z1605 u79 79) u91 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4014⟩,⟨(R Z988 u91 91),(R (R Z1843 u44 44) u164 164),(R u120 (R u114 Z2792 114) 120),Z4132⟩⟩,⟨⟨Z153,(R Z1206 u56 56),(R u120 Z2056 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z499 76),Z1511,Z2349,Z3901⟩,⟨Z792,Z1653,(R u114 Z2583 114),Z4036⟩,⟨Z1027,(R u37 (R Z1888 u5 5) 37),(R u120 Z2842 120),Z1027⟩⟩,⟨⟨Z284,Z1235,(R (R u106 Z2164 106) u122 122),Z3384⟩,⟨(R u76 Z592 76),Z1533,Z2375,Z3947⟩,⟨(R u85 (R u65 Z862 65) 85),Z1725,Z2642,Z4073⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),(R u57 Z2923 57),(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
