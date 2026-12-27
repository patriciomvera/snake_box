import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1925283) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719375) (lf 122609976533143) (lf 9408965512754617893054)) (node (node (lf 7674638247921714299016) (lf 117661971955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819341499) (lf 140202833862863) (lf 3326265)) (node (lf 963857191877664902) (lf 55531042021381) (lf 8121032807) (lf 3285391)) (node (lf 55528894341157) (lf 14027448519) (lf 2023635) (lf 117657945423896))) (node (node (node (lf 4630814725) (lf 1376363) (lf 4630814725) (lf 4630814725)) (lf 3288702993) (lf 136904298930329) (lf 3293443)) (node (node (lf 15944596496389) (lf 139652339056726) (lf 15944596496389) (lf 15944596496389)) (lf 139100906021045) (lf 193520556818512) (lf 3162443)) (node (lf 32437673631771) (lf 127008023109831) (lf 1941739) (lf 3424633)) (node (lf 56628540137479) (lf 6510223437) (lf 25233924200) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (lf 33538661834789) (lf 139103322218701) (lf 3473689)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 11732412989545260630046) (lf 125909316706469) (lf 3424599)) (node (lf 10551960982613777367054) (lf 12175328519692063703106) (lf 139104127393965) (lf 3408255)) (node (lf 1044931881915957384) (lf 14430150867) (lf 17114816699) (lf 13087522846))) (node (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (lf 3691307031) (lf 69825498701903) (lf 3162411)) (node (lf 47830836387863) (lf 1597507) (lf 131407277777063) (lf 3228003)) (node (lf 1843357) (lf 12249124497688531337228) (lf 1144045712696787118) (lf 125353990062096)) (node (lf 7315267629) (lf 990910679573217476) (lf 1139548160517701820) (lf 1335350)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 9076770979996205891734) (lf 141304358969569)) (node (node (lf 10134659219) (lf 14227955796) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 122609976598687) (lf 3309887)) (node (lf 1677910037) (lf 125908377182341) (lf 991337) (lf 3441009)) (node (lf 99517413531813) (lf 13893165199) (lf 2056371) (lf 10201423896))) (node (node (node (lf 11074183301) (lf 17047027838) (lf 11074183301) (lf 11074183301)) (lf 11879686313) (lf 12765696389844703002650) (lf 3449251)) (node (node (lf 46732801155093) (lf 15772418144) (lf 46732801155093) (lf 46732801155093)) (lf 16980091053) (lf 15101305049) (lf 3293515)) (node (lf 102815008792731) (lf 1035945575865442498) (lf 1941613) (lf 3539321)) (node (lf 127005338443943) (lf 663569) (lf 140754200477912) (lf 125354795368476))) (node (node (node (lf 11208417415) (lf 14227767350) (lf 11208417415) (lf 11208417415)) (lf 11363464594523139899412) (lf 139103053652125) (lf 3293467)) (node (node (lf 117110136316053) (lf 16644923512) (lf 117110136316053) (lf 117110136316053)) (lf 17114325167) (lf 130307497435301) (lf 3391835)) (node (lf 8191210140077751713934) (lf 1925325) (lf 8523735143) (lf 3539327)) (node (lf 1433773) (lf 14430134419) (lf 208915598884972) (lf 125354929586206))) (node (node (node (lf 24740957921293) (lf 15301640259) (lf 24740957921293) (lf 24740957921293)) (lf 11437260579116744491030) (lf 52232909938719) (lf 3326251)) (node (lf 47832446984211) (lf 811075) (lf 9076870068535266394310) (lf 3391845)) (node (lf 1843345) (lf 15906480325) (lf 1657385143260479536) (lf 138548129792016)) (node (lf 7315365933) (lf 990910679573102740) (lf 1720444884832075870) (lf 14227767331)))) (node (node (node (node (lf 1335443) (lf 1376310) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 136903762043093) (lf 17249050873)) (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (lf 33538661785629) (lf 9371954918371161194654) (lf 3227973)) (node (lf 10268893333) (lf 5839118407) (lf 136904835899561) (lf 3539313)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 1126035161941164210) (lf 139648178307096))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 14967070931) (lf 3383707)) (node (node (lf 83417800140907063963435012) (lf 126459138850916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 33537051025429) (lf 7047012421) (lf 8389501005) (lf 3391869)) (node (lf 1035923583015338118) (lf 123159329751184) (lf 8523849851) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 15435874358) (lf 1122313) (lf 1122313)) (lf 103366241173668) (lf 9298167940976408625308) (lf 3522847)) (node (node (lf 6641530511650192507012) (lf 17047576702) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1144019321196232862) (lf 1062975421309026468) (lf 3318163)) (node (lf 10671562897) (lf 1794243) (lf 8523735087) (lf 10939924496)) (node (lf 1532079) (lf 1531270608053633044) (lf 1711436586065690684) (lf 136350046027806))) (node (node (node (lf 918828892453732493) (lf 1925187) (lf 918828892453732493) (lf 918828892453732493)) (lf 8120606745) (lf 69825364418591) (lf 3506485)) (node (lf 118207768879251) (lf 1859779) (lf 9076870068535266164902) (lf 3539301)) (node (lf 319523) (lf 8707854109071898083468) (lf 1007699) (lf 10200834072)) (node (lf 15906250925) (lf 47834326425623) (lf 14093884496544365527102) (lf 15033172003)))) (node (node (node (node (lf 1409359877) (lf 14362673238) (lf 1409359877) (lf 1409359877)) (lf 16040452239) (lf 136903762043033) (lf 3187075)) (node (node (lf 15944596496403) (lf 14362173526) (lf 15944596496403) (lf 15944596496403)) (lf 11658617006051033448476) (lf 193520556818512) (lf 3424585)) (node (lf 14563877013) (lf 6912794631) (lf 893035) (lf 3506547)) (node (lf 8412490009117514285188) (lf 6510223439) (lf 17114783975) (lf 11275567132))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 12550840499) (lf 139103053766813) (lf 3178773)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 69823216705567) (lf 13134568226422340206660) (lf 3490133)) (node (lf 14832345237) (lf 1477224662940811272) (lf 110016824868412175078228012) (lf 3506557)) (node (lf 128104447385737) (lf 6107603027) (lf 8523833403) (lf 10940039198))) (node (node (node (lf 9739988966106397196292) (lf 16912449590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 103366241058964) (lf 53332690034719) (lf 3211559)) (node (lf 30238247673875) (lf 17248526513) (lf 13208364209916567371814) (lf 3473761)) (node (lf 1843359) (lf 7315529805) (lf 140203773452495) (lf 13087408144)) (node (lf 1053944579064430754) (lf 119311307530389) (lf 139104127525053) (lf 1376419))) (node (node (node (lf 927837190414786694) (lf 16912449603) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228358203) (lf 123710025195735) (lf 3522871)) (node (lf 118208171532435) (lf 6778691653) (lf 66527500755045) (lf 3457383)) (node (lf 1368227) (lf 7449747535) (lf 679987) (lf 10200989720)) (node (lf 15906218125) (lf 1540282755446259734) (lf 9445881521099734106302) (lf 15435874339))))) (node (node (node (node (node (lf 1106053) (lf 16643981347) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 9076798002144061571270) (lf 141304359002361)) (node (node (lf 1543675923) (lf 123159530176596) (lf 1543675923) (lf 1543675923)) (lf 16845873339) (lf 140202833862815) (lf 3178813)) (node (lf 963857191810515078) (lf 97926681115943859833552900) (lf 8121032805) (lf 3342703)) (node (lf 55528894275589) (lf 16040730831) (lf 2023603) (lf 123155503644696))) (node (node (node (lf 10000343173) (lf 1925288) (lf 10000343173) (lf 10000343173)) (lf 1369121227842879504) (lf 1008925627905638552) (lf 3326211)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 12685058221) (lf 23623114832) (lf 3195211)) (node (lf 50029859676187) (lf 118211393151111) (lf 1958123) (lf 3449251)) (node (lf 10846928735012479320070) (lf 5436448785) (lf 141303956185305) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (lf 33538661834773) (lf 139103322218653) (lf 3490073)) (node (node (lf 117108525703317) (lf 138553901154406) (lf 117108525703317) (lf 117108525703317)) (lf 12819325087) (lf 130307766132933) (lf 3473751)) (node (lf 12819095703) (lf 1695949) (lf 1067481769849749676) (lf 3441023)) (node (lf 1044931881915941000) (lf 14698586323) (lf 9372081034554964132026) (lf 116558836432926))) (node (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 34638307680295) (lf 53332689936415) (lf 3195179)) (node (lf 30238247673863) (lf 565315) (lf 128108608413863) (lf 3309923)) (node (lf 1253521) (lf 14832771277) (lf 7449976913) (lf 126453501706256)) (node (lf 4094009381) (lf 990910679573217428) (lf 1153060608667254972) (lf 1597475)))) (node (node (node (node (lf 1204359) (lf 17046683683) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 9076798002144061472918) (lf 17249067257)) (node (node (lf 10403094675) (lf 15772319828) (lf 10403094675) (lf 10403094675)) (lf 33539064504349) (lf 140202699579551) (lf 3350935)) (node (lf 1677910025) (lf 954875284410613892) (lf 136904835916005) (lf 3457393)) (node (lf 125905692598437) (lf 16040845519) (lf 1859795) (lf 15771828248))) (node (node (node (lf 13221666949) (lf 12080037940) (lf 13221666949) (lf 13221666949)) (lf 11879686289) (lf 14967087323) (lf 3482023)) (node (node (lf 46731190509573) (lf 136354475212896) (lf 46731190509573) (lf 46731190509573)) (lf 16980091037) (lf 9445746397716005191888) (lf 3342667)) (node (lf 102815008776339) (lf 963883583311200390) (lf 8389501029) (lf 3187075)) (node (lf 127004935774343) (lf 6510223377) (lf 136905708339416) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 14362001462) (lf 13355901063) (lf 13355901063)) (lf 103915996995749) (lf 8265136760400524181660) (lf 3375389)) (node (node (lf 99516339626117) (lf 16912449643) (lf 99516339626117) (lf 99516339626117)) (lf 17114325151) (lf 1062977070778040516) (lf 3440987)) (node (lf 10671595673) (lf 1695939) (lf 7449927759) (lf 83572547584016)) (node (lf 1417379) (lf 1744981) (lf 1711436586065690684) (lf 126454441230366))) (node (node (node (lf 42333143965709) (lf 15302418532) (lf 42333143965709) (lf 42333143965709)) (lf 3691421721) (lf 69825364451359) (lf 3211569)) (node (lf 47832447049751) (lf 1614019) (lf 9076870068535266394278) (lf 3424613)) (node (lf 1008893188419813520) (lf 15906611405) (lf 1657385142991847472) (lf 139647641436176)) (node (lf 7315234829) (lf 1761367) (lf 1720444884832075838) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 1376323) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 119311441764505) (lf 17249050849)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 68723570810925) (lf 9371954918371161129118) (lf 3162439)) (node (lf 14563877015) (lf 6912860231) (lf 136355080093924) (lf 3359091)) (node (lf 99517413499013) (lf 1712209) (lf 17114800375) (lf 86871887822876))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (lf 3691421747) (lf 123709890978005) (lf 3178761)) (node (node (lf 83418980732527781374738436) (lf 15301697636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1564735) (lf 15504023779) (lf 3391829)) (node (lf 1279055281468424212) (lf 4765294601) (lf 8389500973) (lf 3416479)) (node (lf 92919941079177) (lf 123159329734800) (lf 8389615707) (lf 138548935098396))) (node (node (node (lf 1677795335) (lf 876598) (lf 1677795335) (lf 1677795335)) (lf 103366241173652) (lf 1826911) (lf 3178789)) (node (node (lf 7822122132367603810436) (lf 138555109113976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1564861) (lf 1062977070777794724) (lf 3375457)) (node (lf 1302681) (lf 1925339) (lf 69826438291535) (lf 11275468816)) (node (lf 1925295) (lf 1531270608053633044) (lf 208915598770236) (lf 138549069316126))) (node (node (node (lf 17043571204103) (lf 1597547) (lf 17043571204103) (lf 17043571204103)) (lf 171531867439156) (lf 69825364353055) (lf 3522869)) (node (lf 87421443301511) (lf 1613893) (lf 9076870067985174806694) (lf 3359079)) (node (lf 417827) (lf 1695823) (lf 1007667) (lf 10939990040)) (node (lf 12684992677) (lf 1540282755446358086) (lf 140204310388927) (lf 15033720928)))) (node (node (node (node (lf 4630585349) (lf 15033761888) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 136904298930389) (lf 3195139)) (node (node (lf 46730922074131) (lf 15772336214) (lf 46730922074131) (lf 46730922074131)) (lf 12685107381) (lf 193520556818512) (lf 3457353)) (node (lf 14563877001) (lf 56630687948871) (lf 909419) (lf 3252619)) (node (lf 8412526040113556504708) (lf 6510223437) (lf 17114783959) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 12148170899) (lf 123709890928845) (lf 3227925)) (node (node (lf 99516339626131) (lf 139653278580836) (lf 99516339626131) (lf 99516339626131)) (lf 69823216672815) (lf 13134568226422340206628) (lf 3539285)) (node (lf 1302559) (lf 1477237857080344584) (lf 139104127590605) (lf 3539325)) (node (lf 792726454291169416) (lf 5704933395) (lf 17114833147) (lf 11275583518))) (node (node (node (lf 84122371432583) (lf 17046683702) (lf 84122371432583) (lf 84122371432583)) (lf 3691405335) (lf 53332690001999) (lf 3227943)) (node (lf 47830433718291) (lf 2105533) (lf 13208337187768711561254) (lf 3490145)) (node (lf 1286297) (lf 7315497029) (lf 140203773452463) (lf 116557896908816)) (node (lf 1417261) (lf 121510599237829) (lf 1153060609606910172) (lf 12080021539))) (node (node (node (lf 927837191354318991) (lf 16913031292) (lf 927837191354318991) (lf 927837191354318991)) (lf 4094124083) (lf 123710025162959) (lf 3211577)) (node (lf 118208171532423) (lf 5704818693) (lf 7047274597) (lf 3506535)) (node (lf 1466531) (lf 6375989319) (lf 1666398938913718322) (lf 10201096216)) (node (lf 1433647) (lf 119311441748167) (lf 9445881521099733975230) (lf 15436374118))))) (node (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 8191327264458147414166) (lf 141304359002337)) (node (node (lf 1812111379) (lf 125358553464916) (lf 1812111379) (lf 1812111379)) (lf 16845856923) (lf 140202699612375) (lf 3309885)) (node (lf 1253401) (lf 125908377247941) (lf 860261) (lf 3375473)) (node (lf 10773132750418740527108) (lf 14966972615) (lf 2056419) (lf 125354526933016))) (node (node (node (lf 11074084997) (lf 16644374648) (lf 11074084997) (lf 11074084997)) (lf 11879702697) (lf 1117015867454570648) (lf 3350935)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 12685058205) (lf 141302345490653) (lf 3244363)) (node (lf 10404224882845128286226) (lf 127007486173319) (lf 1925347) (lf 3473785)) (node (lf 10847144907794593103878) (lf 794705) (lf 1153058410315186392) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 548918) (lf 10134610055) (lf 10134610055)) (lf 4094074901) (lf 139103053717709) (lf 3522841)) (node (node (lf 99516071190661) (lf 139653412798566) (lf 99516071190661) (lf 99516071190661)) (lf 17114325179) (lf 130307766132901) (lf 3490135)) (node (lf 14966841503) (lf 1679555) (lf 1135037413930401964) (lf 3473791)) (node (lf 483373) (lf 14295916691) (lf 2072701) (lf 117658348077086))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 34638307680279) (lf 69825498701855) (lf 3244331)) (node (lf 47830433718279) (lf 581699) (lf 127008828350631) (lf 3342691)) (node (lf 15100747921) (lf 15906513101) (lf 7449944145) (lf 15771762704)) (node (lf 3020201997) (lf 972894631594852500) (lf 2089087) (lf 1335363)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 9076798001593970114710) (lf 17249067233)) (node (node (lf 12013707411) (lf 136353669906516) (lf 12013707411) (lf 12013707411)) (lf 68723570860085) (lf 140202699514015) (lf 3547567)) (node (lf 1677893641) (lf 1026932878448541828) (lf 128108608659625) (lf 3482023)) (node (lf 99517145063557) (lf 14966972559) (lf 1859763) (lf 136349643374616))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 11879653521) (lf 16846135515) (lf 3514795)) (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 103915996946589) (lf 1859683) (lf 3391821)) (node (lf 981886983952629915) (lf 1035941177349128326) (lf 7315693645) (lf 3219847)) (node (lf 127005338427527) (lf 123159329751244) (lf 140754200363224) (lf 10469859356))) (node (node (node (lf 13356032135) (lf 15033172022) (lf 13356032135) (lf 13356032135)) (lf 99517816152213) (lf 9298167940976811344028) (lf 3440925)) (node (node (lf 117110136348821) (lf 16913358972) (lf 117110136348821) (lf 117110136348821)) (lf 140200551866527) (lf 1062977070778040484) (lf 3490139)) (node (lf 1302685) (lf 1794255) (lf 7449927727) (lf 86871082516496)) (node (lf 1532077) (lf 186922681647172) (lf 208915598884924) (lf 10604077086))) (node (node (node (lf 9887797121270329483268) (lf 15435874371) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8120623157) (lf 69825364418639) (lf 3309873)) (node (lf 47832446984199) (lf 1630403) (lf 8781695141208057757862) (lf 3457381)) (node (lf 1335331) (lf 14832738445) (lf 1657384043480219696) (lf 85772107743256)) (node (lf 11879686309) (lf 52232641470535) (lf 1720444884831944766) (lf 14362001443)))) (node (node (node (node (lf 873787397950718084) (lf 1597608) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226767) (lf 136904298930391) (lf 17249018081)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810909) (lf 9371954918370892693662) (lf 3375433)) (node (lf 119307280507017) (lf 6912925767) (lf 128108541542568) (lf 3391859)) (node (lf 125906229502117) (lf 6510223439) (lf 16712130791) (lf 10469269532))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 3959873587) (lf 139103322218715) (lf 3178765)) (node (node (lf 86321931657363) (lf 15772450916) (lf 86321931657363) (lf 86321931657363)) (lf 34638576148511) (lf 8634112179769926238370) (lf 3424597)) (node (lf 1279055281468375052) (lf 5436399625) (lf 68726792429645) (lf 3441021)) (node (lf 128104447402149) (lf 1728595) (lf 8389615675) (lf 139648446742556))) (node (node (node (lf 1677795333) (lf 1925174) (lf 1677795333) (lf 1677795333)) (lf 99517749035156) (lf 53332690034775) (lf 3227941)) (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (lf 2105535) (lf 1892455) (lf 3408225)) (node (lf 15100797081) (lf 1053962173398220994) (lf 69826438291503) (lf 98965710602256)) (node (lf 1532067) (lf 186922681532436) (lf 141304224653501) (lf 139648580960286))) (node (node (node (lf 25840603766799) (lf 16643981379) (lf 25840603766799) (lf 25840603766799)) (lf 171531867422744) (lf 105785658228184424664121374) (lf 3473719)) (node (lf 118208171548823) (lf 5704884293) (lf 1908841) (lf 3408231)) (node (lf 811043) (lf 5436465223) (lf 811091) (lf 11275534360)) (node (lf 15906218149) (lf 1540282755446358038) (lf 140203773386943) (lf 15301640227)))) (node (node (node (node (lf 2483134469) (lf 15302197348) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 123709622493337) (lf 3227907)) (node (node (lf 46731190509587) (lf 136353804124246) (lf 46731190509587) (lf 46731190509587)) (lf 16980091067) (lf 23623114846) (lf 3490121)) (node (lf 972861642219094152) (lf 56630687883271) (lf 876643) (lf 3375481)) (node (lf 1368103) (lf 663629) (lf 16577781975) (lf 10469425180))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 12550824083) (lf 139103322218709) (lf 3375385)) (node (node (lf 117110136283283) (lf 15435915366) (lf 117110136283283) (lf 117110136283283)) (lf 69823216672799) (lf 13134550210374361710628) (lf 3359063)) (node (lf 52228882915351) (lf 1477237857751449608) (lf 139104127590573) (lf 3359103)) (node (lf 1044931881915957412) (lf 6107619411) (lf 16980598971) (lf 98966650126366))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 4228309031) (lf 69825498701911) (lf 3309863)) (node (lf 17044108140551) (lf 2105521) (lf 13208364209916567142438) (lf 3514795)) (node (lf 15100780697) (lf 5167947789) (lf 140203773255855) (lf 117657408552976)) (node (lf 3288703013) (lf 121510599237781) (lf 1153060609606910140) (lf 12080930868))) (node (node (node (lf 927837191354310790) (lf 17046683715) (lf 927837191354310790) (lf 927837191354310790)) (lf 8254890043) (lf 140202833862871) (lf 3227961)) (node (lf 711652314142883974) (lf 6778560517) (lf 8121032807) (lf 3539303)) (node (lf 1859747) (lf 7449731143) (lf 2056439) (lf 13087473688)) (node (lf 3288719399) (lf 122610110881991) (lf 9445881521099197104318) (lf 1925155))))) (node (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 3154436111) (lf 9076798002144061571222) (lf 17249067261)) (node (node (lf 82814444134824463330082835) (lf 126458065109076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9224227824150620029082) (lf 140202699579599) (lf 3244351)) (node (lf 13745439023113) (lf 125907840311429) (lf 8121032805) (lf 3408241)) (node (lf 10773348923200854310916) (lf 16040714439) (lf 2056403) (lf 126454038577176))) (node (node (node (lf 13221568645) (lf 16912810108) (lf 13221568645) (lf 13221568645)) (lf 11879702673) (lf 1117015867454554264) (lf 3416479)) (node (node (lf 46730922074117) (lf 15033262176) (lf 46730922074117) (lf 46730922074117)) (lf 16980091061) (lf 15101321433) (lf 3260747)) (node (lf 10404369013426501148690) (lf 127008023044231) (lf 2056427) (lf 3506553)) (node (lf 96218610196615) (lf 6510223377) (lf 140754200477928) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 1597494) (lf 13355835527) (lf 13355835527)) (lf 33538661720085) (lf 139103053717661) (lf 3277083)) (node (node (lf 117108257235077) (lf 16643981419) (lf 117108257235077) (lf 117108257235077)) (lf 12819226783) (lf 128108474179749) (lf 3359067)) (node (lf 122608365592719) (lf 1794253) (lf 1957999) (lf 3506559)) (node (lf 10994736881380318609442) (lf 14698602707) (lf 68727732019261) (lf 123155906297886))) (node (node (node (lf 684626317392527492) (lf 15033983072) (lf 684626317392527492) (lf 684626317392527492)) (lf 34638307581975) (lf 69825364451415) (lf 3309867)) (node (lf 47832447000599) (lf 680003) (lf 131407143297191) (lf 3375461)) (node (lf 1843353) (lf 14832738501) (lf 1657385143260479568) (lf 136349106503696)) (node (lf 7315234853) (lf 990909030104334484) (lf 69827243663455) (lf 1597603)))) (node (node (node (node (lf 1597575) (lf 12080971828) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 123709622509781) (lf 141304224751841)) (node (node (lf 14161191059) (lf 138552693194836) (lf 14161191059) (lf 14161191059)) (lf 68723570860061) (lf 8265145767599913156766) (lf 3178821)) (node (lf 1261021641035644936) (lf 1630279) (lf 136904835915945) (lf 3506545)) (node (lf 125906229469349) (lf 16040714383) (lf 1728691) (lf 138548666662936))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 797232803100295312) (lf 14832853147) (lf 3547567)) (node (node (lf 46732801122309) (lf 139653010145376) (lf 46732801122309) (lf 46732801122309)) (lf 139100905971885) (lf 6913040483) (lf 3457357)) (node (lf 1286173) (lf 5436399685) (lf 7315693613) (lf 3375485)) (node (lf 783718705347707014) (lf 114912791199888) (lf 2056315) (lf 15771861020))) (node (node (node (lf 7305658333200028598407) (lf 15301640246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 103915996881045) (lf 9298167940976811278492) (lf 3522845)) (node (node (lf 117110136283269) (lf 17046683755) (lf 117110136283269) (lf 117110136283269)) (lf 140200551768223) (lf 1044961022799544484) (lf 3211615)) (node (lf 15100797085) (lf 1925327) (lf 8523735119) (lf 9663963152)) (node (lf 1433763) (lf 186922681647124) (lf 1711436586065690684) (lf 15771877406))) (node (node (node (lf 774704907479523460) (lf 15436636262) (lf 774704907479523460) (lf 774704907479523460)) (lf 8120623129) (lf 52232641437727) (lf 3326257)) (node (lf 87421443301523) (lf 1728707) (lf 9076843046387410583718) (lf 3506533)) (node (lf 303139) (lf 15906480269) (lf 1007715) (lf 86871619387416)) (node (lf 12685025453) (lf 52232641470487) (lf 1720444884026638398) (lf 14362632278)))) (node (node (node (node (lf 1089541) (lf 14228455508) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 123709622509721) (lf 3162371)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 68723570745373) (lf 1843297) (lf 3408201)) (node (lf 10268876937) (lf 5839052807) (lf 136355080093864) (lf 3424627)) (node (lf 125906229436549) (lf 663631) (lf 16712130775) (lf 10940022812))) (node (node (node (lf 2617368583) (lf 125356405981236) (lf 2617368583) (lf 2617368583)) (lf 3691405331) (lf 139103053766869) (lf 3358995)) (node (node (lf 99516071190675) (lf 136354743648356) (lf 99516071190675) (lf 99516071190675)) (lf 69823216705591) (lf 1876069) (lf 3473749)) (node (lf 12684861589) (lf 1477237857751449668) (lf 68726792429613) (lf 3473789)) (node (lf 128104984289445) (lf 5839167571) (lf 8523833435) (lf 10603487262))) (node (node (node (lf 1677860873) (lf 16643981366) (lf 1677860873) (lf 1677860873)) (lf 846776247694688404) (lf 69825498701915) (lf 3326245)) (node (node (lf 17044108140563) (lf 139654889193596) (lf 17044108140563) (lf 17044108140563)) (lf 1548465) (lf 13208364209916567371846) (lf 3440993)) (node (lf 1302673) (lf 1679437) (lf 110621361574202983892762670) (lf 9664118800)) (node (lf 1925307) (lf 119311307530437) (lf 141304224522429) (lf 1376291))) (node (node (node (lf 87420906365063) (lf 16644595832) (lf 87420906365063) (lf 87420906365063)) (lf 1531963) (lf 105785658223678075989245982) (lf 3506487)) (node (lf 118207768879239) (lf 6778626117) (lf 7047274597) (lf 3424615)) (node (lf 1351843) (lf 6376005711) (lf 811059) (lf 98966247473176)) (node (lf 15906349229) (lf 1540278906820018198) (lf 9445881521099734106334) (lf 15302156388)))) (node (node (node (node (lf 4630683653) (lf 15436415078) (lf 4630683653) (lf 4630683653)) (lf 3288719377) (lf 136903762026649) (lf 3252619)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 103916399665309) (lf 193520556818512) (lf 3539273)) (node (lf 17044376608787) (lf 98531217821735768159698950) (lf 1007723) (lf 3408249)) (node (lf 56628540203047) (lf 5436448785) (lf 2039929) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 136351522422836) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 123709890928797) (lf 3408153)) (node (node (lf 86321931657349) (lf 15772467302) (lf 86321931657349) (lf 86321931657349)) (lf 69823216607263) (lf 13134568226422339960868) (lf 3408215)) (node (lf 10551960982613777399830) (lf 1477237857751433224) (lf 130307497500845) (lf 3383707)) (node (lf 1044928033423917192) (lf 5839151123) (lf 17114816731) (lf 10603642910))) (node (node (node (lf 92919001325703) (lf 14228676692) (lf 92919001325703) (lf 92919001325703)) (lf 4228309015) (lf 53332690001951) (lf 3326247)) (node (lf 30238650343447) (lf 140750240579760) (lf 131407277777095) (lf 3539297)) (node (lf 1286289) (lf 7315496973) (lf 1076488969238724782) (lf 123154966773776)) (node (lf 4094042157) (lf 119311307415701) (lf 1153060609606779068) (lf 442403))) (node (node (node (lf 44531361882121) (lf 17047249022) (lf 44531361882121) (lf 44531361882121)) (lf 4228341787) (lf 123710025162911) (lf 3309881)) (node (lf 963857191877664914) (lf 55531042086981) (lf 860263) (lf 3309933)) (node (lf 1351717) (lf 7449862223) (lf 2023651) (lf 116558433779736)) (node (lf 4228259887) (lf 119311441649815) (lf 9445881518900173848766) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfca46cc31507e5 0x214246dc31b08b6 0x63412c48dd89fa 0x16c42f648df8196) (w 0xfd2471c2bd11c3 0x15c41e648e5876e 0x1cd435b88e78b92 0x1bac37686290c56)) (q (w 0x14ac17c8505097e 0xb1416481d88c57 0x23a62b885ec858b 0x1c1c475c7330dd1) (w 0x23be22f83f891db 0x23c62cd84870805 0x1a54479c73f0d79 0x23de23288e291eb))) (q (q (w 0x1b5447cc7330e61 0x127447ec5c911f7 0x1e2480c53511ff 0x163427549038432) (w 0x15242f549058b06 0x24262bc83f4920f 0x242e2ed858707c5 0xf3a486c5bb0bb5)) (q (w 0x166c203490f876e 0x1cf2489c0f51223 0x245e39789158e7e 0x16c423885cd0bda) (w 0x3bc07980149233 0xedc07583f69237 0x10142c0840a923b 0x102e47c8706880b)))) (q (q (q (w 0x23ba48fc5670b92 0x180c48648ef81c2 0x184430a88ac9243 0x22b40ac87d29247) (w 0xb0c16381d8924b 0x24a625784d6924f 0x24ae39e873f0e39 0x24b62dd86070bbd)) (q (w 0x1ac2497c0c907c5 0x1f42498c6bd0e7e 0x15ea499c8ab02b2 0x235a389c6310e26) (w 0x1a8a49ac60b0c22 0x54c3e349378e5a 0x177a49dc1671273 0xa9c496493d8b76))) (q (q (w 0x25063c78791127f 0x1cf44a1c73f0da5 0x127a4a3c4a1128b 0x252e31389498daa) (w 0x18b631686db0941 0x23524a6c2cb0bf5 0x253e49a88d30c0e 0x254637c870d0d85)) (q (w 0x1aca4a9c5750979 0x255e36a89558e66 0x1af24acc6d30935 0x1b5425149439286) (w 0x1acc4aec62712b7 0x25864a183f292bf 0x1b4c318873d0bdd 0x1b7436d49638936))))) (q (q (q (q (w 0x252e4a586b28db7 0x1ad24b2c5b10bd1 0x11fc20349678e46 0x25ae2b885e892d3) (w 0x17724b6c94b07a9 0x22d40ec496f8b76 0x25c60bb8189031e 0x1e4a49ec6051279)) (q (w 0x1cfc397497382b6 0x25de0c481d892eb 0x7624bcc58304a5 0x165c450497b8452) (w 0x1cfc382497d8b26 0x22324c0c6f312ff 0x4724c1c83f0192 0x1b4435449858192))) (q (q (w 0x261e0e383410cce 0x94a4c4c5970b51 0x263605e898b8476 0x177a4c7c0bd0029) (w 0x18943344991854e 0x3ac3ce4669838e 0x26561e083e29327 0x6244cbc2c505bd)) (q (w 0xac42ef4999854e 0x26762de81d89337 0x17ba489c48b1225 0x21dc00a499f8a92) (w 0x1c3435b4877900a 0x12f41e889a18dda 0x269628187849347 0x1ae24afc95f07a9)))) (q (q (q (w 0x180c2d346b98dba 0x26a60b38834934f 0x224a4d5c1671105 0x52c3e349ad82ce) (w 0x5e40df415d82ba 0x1c8c39049af82ee 0x26ce4aa871e9363 0x1b9c4dac73f0de5)) (q (w 0x26e62db85ec936f 0x16a2333c667038d 0x10f449e49bb8b26 0x25fe4bf873c937b) (w 0x16824dfc4431335 0x6240e149c19366 0x23a41fa49c38452 0x18c435e873d138b))) (q (q (w 0x7024e4c6d3138f 0x40c0ec8049044a 0x270c4d780910472 0x1ee43e080148123) (w 0x3d407b80f10f83 0x218c48d87c49397 0x1cd248dc9cb0fde 0x33c4c749cb8e46)) (q (w 0x273629585d2931f 0x22424e7c5950b55 0x13343c249d18c16 0x15124e9c5290a56) (w 0x1c8c36049d586d2 0xfcc4ebc7430d83 0x273e27189ce93b3 0x1b5c4edc7230d31)))))) (q (q (q (q (q (w 0x12844efc33d13bb 0x278e2dd85f693c3 0x18724f2c0eb0edd 0x433289e78e36) (w 0xbcc265878493d3 0x172419b85290a56 0x189c31487310d32 0x117425086d50dae)) (q (w 0x15124f5c5b1074a 0x27b626584cf03ea 0x15140f881f50385 0x27c61d2895893df) (w 0x24c09585c30b21 0x354159876f0292 0x1cf41fc85ed11ee 0x544f886310d7a))) (q (q (w 0x1e144f683d70612 0x16c43bc89eb0a0a 0x1e2c0bc86110f1e 0xe142d3834d0686) (w 0x1394176832b0712 0x138c2ca830f009a 0x10443c0845d0bca 0xabc0ec4093939e)) (q (w 0x279c35242a18542 0x17221ebc3410002 0x23f424c473d8e5e 0x189c39885cc91fb) (w 0x279e47d85cc939f 0x25dc12a49eb8946 0x27ce2b784ba92ef 0x169c049860b0f21)))) (q (q (q (w 0xfca049c4e30b2a 0x1ccc34b49f588ba 0x27e619b89f78d66 0xfac4fdc4230b55) (w 0x24c27184970b2a 0x27fe03081c293fb 0x1332500c23903b1 0x25142f64a038a76)) (q (w 0x188e3128622940b 0x1a82312c23b0129 0x281e1a086350e56 0x70c26781f113a9) (w 0x257a4eac18f099a 0xa1404a8a09812e 0xfec1ff823d0b22 0x6442d58285802a))) (q (q (w 0x14fc1b481d9099e 0x1340bc82ed13de 0x16ac14281d89417 0x282c266818b0322) (w 0x1e2c026817905da 0x14143c242858efe 0x274c2e44a0b850a 0x1acc39883cd0ae2)) (q (w 0x6cc19c86970c4e 0x1e3c1878a0b00a2 0x25743984a0b8efe 0x16bc506c5c912bb) (w 0x541fd823d0b22 0x64429485ab03b2 0x1e1426784cb0316 0x282c507c2f305f2))))) (q (q (q (q (w 0x1e2c026817905da 0x283a505c77f0f1e 0x1e2c026817905da 0xa143c24a0f8f1e) (w 0x17244e9852b0366 0x1acc39883cd0ae2 0x283c19b86970c4e 0xa163bf878f061e)) (q (w 0xf344e9c5750971 0x1ba631386b30dd2 0x6a41d28a0b0509 0x1e0427284e30b2a) (w 0x11944a340938126 0xbcc265428591ee 0x24c3ba4a0b879a 0x1b12049c9fd0c22))) (q (q (w 0x19de33b86c58dba 0x544fec0bb1315 0x16c42e44a0f91be 0x284e05683ce9423) (w 0x138c50ac5950b4d 0x1732049c093142f 0x258424e4a198b62 0x286e4ab849c92c3)) (q (w 0x213a50ec26b1095 0xedc1f94a1f8a56 0x288e1d284a29443 0x12724f3c9e70939) (w 0x9ac4244a259286 0x28a62e081d8944f 0x191234ec6dd0d39 0xeac25046458c5e)))) (q (q (q (w 0x28b617c83d49457 0x1e6a517c2f90799 0x259c39a4a31814a 0xbcc2e483d51467) (w 0x28d626684cf0a52 0x251bca2d109d 0xce230ec61f0c3a 0xb7a30fc3d513ee)) (q (w 0x173251cc211041a 0xbe441b4a3b8512 0x28fe17c884e947b 0x2072520c35b0b91) (w 0x2a44154a4385f2 0x291e1d38754948b 0x52524c62f0cf1 0x94c46f8a4b8476))) (q (q (w 0x293e0d481d8949b 0x2072528c52b106d 0x1b545114a538a56 0x295e398862714ab) (w 0x16c426585290b92 0xf54086833894b3 0x189c31486b30d32 0xe9451186d50dae)) (q (w 0x296652c82f3061e 0x257a317c62f0ce5 0x296e0548673874a 0x287c31487350b91) (w 0x71a51bca370d6a 0x9ac51b49e993d2 0xcda52ec5b10152 0x14141d286270d2e))))))) (q (q (q (q (q (q (w 0x294451e85c90e62 0xc3c52c8a5d106e 0x24c2d884e509c6 0x9c1b4830a94b3) (w 0x63c4ea84cd099e 0x170c0e881ae94bb 0xf2411d83470b22 0x133401680150616)) (q (w 0x1340bc82ed0996 0x170c1a389ec94bf 0x17140bc81af03a2 0xf2411d85910bca) (w 0x16542678197002a 0x7242a24a6182f2 0x29745308369035e 0x1340bc82ed0a42))) (q (q (w 0x17141e584e509c6 0xd2452f4a6194b2 0x1334016818f0616 0x179452c8a610996) (w 0x1394271859505da 0x128a530c5c50796 0x182c52f4a6393ba 0xb40c7830b0692)) (q (w 0x297e17684cb099a 0x2974532c60b1051 0x17141768a5f0a42 0x299e135885a94bf) (w 0x298452f860b1086 0x24c27284e30b2a 0xf5252fca170796 0x14141d282f913f2)))) (q (q (q (w 0xe9419b4a619176 0x29863058a6094d3 0xc3c11f80a914b2 0x29ae52f8a170126) (w 0xf3a332c665038d 0x29be2e48a6d9466 0x12e2538c5710b91 0xc3c5304a738ade)) (q (w 0x1cd452985c894c3 0xd02314c6b50c52 0x290c1ea46a58d4a 0x283a314c5b10c52) (w 0x55c03c4a0f854a 0x25c404582c30292 0x1e611d825104a6 0x8e401189c303b1))) (q (q (w 0x540c6825104b2 0x1cc42e6828900f2 0x1f2425186d50c4e 0xbe445a83a5050a) (w 0x76203cc1790b62 0x1e43394a758536 0xffc31481a9146e 0x16c452c85ab07fa)) (q (w 0x1342ca82ed14c2 0x297c50b832109c6 0x172447c869680f3 0xe9429582f9066e) (w 0x1f221fec7a90a0a 0x18ac1d2884f050a 0xa9412c817f029a 0xff62d8830f07fa))))) (q (q (q (q (w 0xa7e156829f03b1 0xff452c42ad949a 0x1e4052809714be 0x63452543fd8126) (w 0x25da1ffc25904a6 0x18a629385890506 0xbb43058a0f0f69 0x6ba339c04d02f2)) (q (w 0x283e026897782f2 0x1cc41e685710b99 0x1c2a51bc6270d66 0x292e36c870b8e1a) (w 0xcda526c4a30ada 0x297e2518a5993ba 0x29861d282f90a0a 0x19ce052867314c9))) (q (q (w 0xff4339860b1085 0x24c50b8a6b00f2 0xbe4282833680f3 0x19ce475869687fb) (w 0x169a532c1f304a5 0x1c3434d4a6b8c22 0x28c253bc6410d37 0x15c3a94a318152)) (q (w 0x29ee2ca8a6a94f3 0x14f42664a7d89c6 0x2a064aa863e94ff 0x185e30c86170001) (w 0x22e230cc26b10b1 0x21044138a5d14c2 0xc3c176885904d6 0x23341e584e509c6)))) (q (q (q (w 0x1e6049807914fa 0x28a2541c45d0939 0x2a041e74a298a4e 0x5e415681ae950b) (w 0x125c2ca89fa835f 0x1e603c83cb09c6 0xab622e8a2513e9 0x1ac431886bd07ed)) (q (w 0x16ec2fc4631879e 0x2a1e1db89f493f7 0x1f0a544c0e10f7d 0x9c00a4a8b88ca) (w 0x70c2c7823b07ce 0xffc0c481ef04aa 0xf1400a41ef931e 0x263c12a8591031a))) (q (q (w 0x6bc22781ef1402 0xcac1a1834d069e 0xffc2d586290822 0x139427185950352) (w 0xbb40bc804d131e 0x7be51283f8835f 0x180441483ff88ba 0x39c16d82530b12)) (q (w 0xe1450782111022 0x16ac20888190656 0x139c2718595061e 0x5e4026898f0126) (w 0x125c0d78a1705da 0xc2426741af94fa 0x22142958a0c8c53 0xe94447888b14ba)))))) (q (q (q (q (q (w 0x189c39885c8931f 0xbb44c788168c4f 0x138c4e885b109ca 0x6bc53e888f142e) (w 0x289c04941af80f2 0x1e603c81af1062 0x1282398c3a50941 0x29761fc898f9286)) (q (w 0x11744144a8d88ba 0x39c4154a8f9032 0x182c42183ff1523 0x6bc049830f1066) (w 0x27b442741af8642 0xce419e82f30a0a 0x128436b87230d32 0x138c187810b074a))) (q (q (w 0x7bc1a1834f09ca 0x117442d43ff861e 0x182c190884b07fe 0x29f404981af04d6) (w 0x24e27185950b4e 0xcac0d7c4110b55 0x138c03c809305da 0x2a1a03cc595009a)) (q (w 0x223c49a845d131e 0x107c2d3830f074a 0x16ac20c8a7d113e 0x24e03c84e30b2a) (w 0x16aa1ffc41f0b55 0x1a662ca84e58832 0xf3a53ec07909c6 0x101c40c4a93812e)))) (q (q (q (w 0x2a5e14a89e6952b 0x1f1254cc52b0b91 0xf042034a9b82a6 0x14cc14985ca953b) (w 0x2a860a987d4953f 0x11dc1a089370d9d 0x9a433b83f688ef 0x1cfc35e8a208cef)) (q (w 0x2a8e0758a5c926f 0x2a8249bc93713e1 0x24dc552c45d08be 0xa1454d4937861e) (w 0x29d2553c84b1537 0xe945534a758546 0x29f403c89371142 0x1f0a049c60b0126))) (q (q (w 0x21240a98a8d01d6 0x22044e883a5061e 0x165427183ff0126 0x23f203cca7d00f2) (w 0x24e1d2852b0b62 0x221444884e388ba 0x1e450b49379102 0x17a44bf856880f3)) (q (w 0x2a3621085ac94fb 0x1332553c26b1099 0x2aae2678aa986d2 0x22ba556c4210b55) (w 0x182c50b80790c2a 0xf041f24a17942e 0x2ac639f86e6955f 0x2b44878a330b99))))) (q (q (q (q (w 0x3ac33b4ab3852a 0x11c41fc4677857a 0x15d426b4ab5862a 0x1e7255cc3f7156f) (w 0x2944874abb814a 0x16a42c083e0957b 0x94255fc41b087a 0x15f42c185dd098a)) (q (w 0x2622262c5ad0b52 0x7b41284ac1882a 0x7c42ee858903db 0x2b161d4833c9587) (w 0x17a2563c097021d 0x48c4c34ac98a92 0x25fc2b54acb8242 0x2a06540810e959b))) (q (q (w 0x17c2567c7230e85 0x16a2568c8e513ae 0x12cc2774ad38836 0xcfa56ac5950a16) (w 0x2a041e84ad793ee 0x18545604ad9814a 0x2b764e586ea95b7 0xf3a56fc47b0805)) (q (w 0x2b8e4728ae19262 0x2b9615388cd14e9 0x43a241c4830bf5 0xbcc2684ae78c8a) (w 0x2a16542810e95d3 0x13642e589750de5 0x1732379c4af0a56 0xfda4bac5b114da)))) (q (q (q (w 0x25d2536c4dd12a2 0x29dc0874aeb814a 0x1bd2576c33d14ef 0x5fc12c4aef8e66) (w 0x2bce1c3856095e3 0x261a57ac6730675 0x136a57bc5530aaa 0x23d419d4af98aea)) (q (w 0x1c26391870895f7 0x1bce2d885490de5 0x18c61db83150c61 0x9a257ec47111c5) (w 0x1d0c33a85f10ae6 0x1bdc37c87230e1a 0x26de4db84ba8ceb 0x9a257fc56f09ad))) (q (q (w 0x136434685770cf2 0x11c457e86750e92 0x10a233ac2bd01d6 0x28cc2e846798246) (w 0x1bae39186ea9603 0x12e2581c6dd0ddd 0x14a42ee4b059342 0x1b1c39f864a960f)) (q (w 0xef409186790266 0x19e656786f68c97 0x1aca37cc70d0df1 0x1d44f44acf95de) (w 0x504090811f00e6 0x14ac2e54073827e 0x2bbe18784f280eb 0x16aa376c70d0dd9)))))))) (q (q (q (q (q (q (q (w 0x94a584c5950a16 0x2c362ef8b0b8b12 0x5fc2c48b07097d 0x177a583c25904a6) (w 0x272c3904b0f8952 0x16c44e5c5a10b9a 0x2be657c83f69623 0xfe4589c8f30e39)) (q (w 0x168258ac3150b42 0x2c4c1fa492b9256 0x34a58bc3b70b42 0x184c2ef843d0886) (w 0xa1a58cc0030016 0x275c47241298252 0x2c6e49588e093af 0x96258ec2f30979))) (q (q (w 0xf3a011c023004a 0x225a4d9c5a11366 0x1af258fc887076e 0xbe41fb84bd1562) (w 0x962558c4af062a 0x275c57e4b21812e 0x13ba4ebc0eb08e2 0x2c4c2d04b238086)) (q (w 0x2c9e06483e4964b 0x102e2e4840b0ad9 0x17e2594c471162d 0x2cae2cc84f30b0a) (w 0x1334596c58d04a1 0x2cc61d4833e965f 0x2c9a599c58d04a9 0x83c2fc4b358782)))) (q (q (q (w 0x246615e8918966f 0x2b2a311c6230001 0x1a6099813500d2 0x19d2205c5b10815) (w 0xc5426e46758a92 0xfcc09e81329597 0x1ccc39186bf0c9a 0x95209ec6b30d6a)) (q (w 0x1ac41e6464d832e 0xbe41fa86bd0e7e 0x136235ac3b70d67 0xedc4d946bd895e) (w 0x299653282549673 0x1682384c7090e41 0xc08147218e3e 0xa245784b3b800a))) (q (q (w 0x2cf625784da95e3 0x16bc2ee4b3f862a 0xc545364b418a52 0xedc5754a6d8a92) (w 0x2a065408abc9687 0x15d43218b030979 0x3fa581cad9021e 0x34a07fc1010016)) (q (w 0x1bda080c00b0006 0xea43a546f78e46 0x2d1e21e83e2968b 0x2d26154829d03b1) (w 0xf92571c3b715c5 0x1a343284b4b804e 0x1f4c07588588ca3 0x17f42be85fe969b))))) (q (q (q (q (w 0x1f2c07588508bfb 0x2d3e17c88b88bff 0x240a081c23b0205 0x149c2e14903871e) (w 0x157e291855e8b87 0xcb2194c2ed0651 0xbc425a432d85da 0xcae176832a896b)) (q (w 0xc32185c2eb0615 0x5e40d8430d85d6 0x158629185608363 0x15122a1c5210a85) (w 0x5dc0cc45458a42 0x66e0bb819a8333 0x2cd20d7c597035d 0x148c5794b358826))) (q (q (w 0x14e628c853895e7 0x6920d1c1710345 0xb8c18141a582e2 0xc7e172831e8607) (w 0x155a0c2c16f0309 0x147425845578a36 0x61e0b781868963 0x2ad259fc4fb167d)) (q (w 0x183c55f4ab581c2 0xabe1578ac2957f 0x1bca4f7c52113dd 0x11a432546f389ee) (w 0x29b627f8a6c8c97 0x2662561c51b15ed 0x184c587499982ee 0x2c0e0528b0295ef)))) (q (q (q (w 0x2310c6210001 0x18dc04340018c36 0x186e33081c6810f 0xd020e3c663038d) (w 0x1a8c1a046378d42 0x198e35383408cc3 0xd02350c6a90681 0x1ab41b043418d56)) (q (w 0xd8635783608d47 0x10a2353c6c70851 0x1b3421446a98d92 0x10a636584288d57) (w 0x12c2356c6e10961 0x1b8c25846af8dca 0x1b1e38a857a8963 0x15ea364c7170af5))) (q (q (w 0x1cfc043457b8e32 0x1a9e39f86a6810f 0x1aa2351c7330d45 0x1ccc36346a98e66) (w 0xd8638683608d8f 0x190a364c7230d91 0x1b7435546438dba 0x193e346864e8d57)) (q (w 0x186a346c72b0d25 0x1cac31b461b8e56 0x639680008c6f 0x19820e3c72d038d) (w 0x1c6c31d46618e5a 0x195638d86548c77 0x19f232dc71b0cb5 0x1c6c348467d8e36)))))) (q (q (q (q (q (w 0x1a4e38d86ac8d23 0x1922331c7010cc5 0x1b4431046498da2 0x1a8636886a08c43) (w 0x197a32bc68b0cad 0x1a2c337465f8d16 0x1a0634586808cdf 0x521a5c34b0029)) (q (w 0xbac00a42ef85de 0x1a2e3f1801485d7 0x52356c8730029 0xbb400a42e185c2) (w 0xbc6178801485db 0x521a2c3450029 0x205400a435186a2 0x1b3643580148d97))) (q (q (w 0x52368c85f0029 0x21fc00a46dd90f6 0x1b8e43180148dc3 0x52372c8470029) (w 0x1df400a470190de 0x1c5643380148e1b 0x5238bc82f0029 0x1e8400a47198eb2)) (q (w 0x4e0098354802b 0xd5238dc7e706a9 0x3c1aa40098012 0xd56400871a801f) (w 0x1a2a25ac17d0969 0x1ffc356468b82da 0xb863f282e08d5b 0x1aba178c17d05e1)))) (q (q (q (w 0x5d425846af82ea 0x1a4e0ba86928963 0x1b32365c7d90d95 0x1fac36846cd8fee) (w 0x1b7640486dc8da3 0x1b8a370c80d0dc1 0x1f8437246e38fde 0x1c063fd87008dcb)) (q (w 0x1c52386c7730e19 0x1f7438b47158fe6 0x1c663a887188e2f 0x2c5200ac7970029) (w 0x14444ea471b8a02 0x1cae27d8ab08e47 0x1cb62e9852909a1 0x95453280250331))) (q (q (w 0x3c00988768e67 0x18c239fc8c90012 0x2b414a8a13027a 0x177a09ec315076e) (w 0x1d662a1875183ee 0xf8c1f483690b0e 0x1d023bec43d1216 0x14ac2d88afd0c4e)) (q (w 0x63c11d82548f43 0x1f9e18a88388fc7 0xfe41df83170c39 0xe7c351480187ea) (w 0xe7e29a82f700d6 0x22ea351c5491071 0x63412a481585f2 0x211e281884e905f))))) (q (q (q (q (w 0xda43acc7590bb5 0x47c043485f87c2 0x1684384856c810f 0x942384c5090752) (w 0x15bc2e440298052 0x218e47588f90976 0xf5e1dd83b907ad 0xcfa433c0a507a9)) (q (w 0x2944af486b874a 0x21ce531833e90df 0x15d412c817f0979 0x21ee1ea83cd012e) (w 0x21ea43fc1f50a85 0x21fa43dc95511d6 0x177c128887f86d6 0x27562be85830bba))) (q (q (w 0x178c2ef81f11339 0x165c20885a8933b 0x2ac62dd85fa94c7 0x89e115822703b1) (w 0x1f0a06cc0d90c39 0x115c4dc422b857a 0xe641d08340961f 0x2d462c485e0962b)) (q (w 0x4a25a9c5870811 0x114c2fb41298472 0x1bfc29c4b558a8e 0x2c5425145398d42) (w 0x2d5e4a2849c8dff 0x2ac25acc4570939 0xb2c3df4b5b8b36 0xdac2a14b5d90b6)))) (q (q (q (w 0x245447483ce96bf 0x127436a86d312aa 0x2d8e242873e96c3 0x166c4fd8b5b0716) (w 0x2d9e2de85de96cb 0x2d6a5b4cb590dfd 0x2dae303848b0596 0x2db615e84650bdd)) (q (w 0x2d945b7c36b0bbd 0x1cfa5b2c5bb12de 0x25bc2ef836b086e 0x152426b4b718b76) (w 0xcfa5bac4af16e7 0x181c5584b7785f2 0xe861d084a296f3 0x1fd25bdc2b90bd9))) (q (q (w 0x2df60b781750976 0x18f206cc0e301b1 0x12e25bfc5ed122a 0x21a443c8b818a56) (w 0x1d25c1c2e305d2 0x1a0c14c4b858b62 0x2e1e13e861b0d07 0x18725c4c52b10c5)) (q (w 0x147c5c34b8b8136 0x17225c3c5d30b92 0x9e42f54b8d8a3e 0x2e3e35084770cce) (w 0xa3c5c8c5b50b99 0x2e562cd86009727 0x17aa5cbc42b089d 0xf325ccc1ff0406))))))) (q (q (q (q (q (q (w 0x25ba5cdc2e705c6 0x147425d4b9d8c0e 0x2e3628c8b8c973f 0x136a5d0c1df0ba5) (w 0xa943d94ba38076 0xe45d14ba5854e 0x2e8e25784b88073 0x177a5d3c2a712dd)) (q (w 0x2ea615382570b12 0x2eae28f851b0bd1 0x8060ff82010281 0x2e7a5d6c3c107cd) (w 0x77c2e54b9f8a32 0x29cc2e54baf8a6e 0x2ece01682ea9763 0x2eba5dac3a7067d))) (q (q (w 0x3c36649f393e6 0x2e825d7c0090026 0x33c36e4ba183c2 0x2ee634e8726976f) (w 0x2b96153880915c9 0x17aa5d9c1771765 0xd9c2274bbb8b72 0x1be43924bbd87ca)) (q (w 0x2400786e2977f 0x2025e0c89b0026 0x277419f4bc380fa 0xa2450c49dd8942) (w 0x2f1e1e0840c978b 0xf324efc9df0945 0x15bc2e84bc98772 0x7744f94bcb8976)))) (q (q (q (w 0x23e447589f383c2 0x2f3e17e833a979b 0x17245e8cadd0971 0x2f5615d866697a7) (w 0xf8c1f283670619 0x2f6600280bd17af 0x235a5abcb5711c1 0x3f25edc7d308ca)) (q (w 0x101c5eec4030096 0x2f862d889e697bf 0x241864be388ca 0x2f961f183e506ce) (w 0x1a825f3ca490df9 0x1a925f4c46108ae 0x2d825f5c46108ae 0x10441f14b61814a))) (q (q (w 0x180c4b74bed8782 0x149c2fb88d097df 0x5ec0bb825097e3 0x2fc62918bf097e7) (w 0x34a5fac58904a9 0x156c2fe4bf78272 0x2fe61518a75058a 0x156c2c481ed03b1)) (q (w 0x2fe42fe85fb05be 0x21ec1448a3683db 0x2ff629586e897f7 0x12e25ffc2a504b1) (w 0x2f41764c0191d6 0x3016525849e9807 0x25da603c5b30b91 0x25de27784e90426))))) (q (q (q (q (w 0xf3a25ac5250969 0x94a604c49d12ae 0x24542f540298052 0x303610b855e9817) (w 0x2fba5adcb5b13c6 0x2f744884c0f96de 0x30461e482ee97bb 0x304e24e89450bd1)) (q (w 0x2ed260ac0df0f89 0x2941e74bb580ae 0xbdc29a84b8982f 0x306e1b4830c9833) (w 0x307637786b90799 0xdd61bc837509ad 0xde617282e3066d 0x100a60fc5290ba5))) (q (q (w 0x79c0c24c21890a 0x272e2b889ca9847 0x1b5c612c9b10b41 0x13aa614c49d184f) (w 0x164c2f284e9142e 0x30ae1c3832c942f 0x10642d44c2d89be 0xd1c2264c2f8b2e)) (q (w 0x117c3dd444d88a2 0x30c628085a088a3 0x119440c859b1051 0x1b6c3934c3388be) (w 0x30de6188c35893a 0x2b2261cc2a704a5 0x247a61dc3f50ae2 0x29f261ec5490b62)))) (q (q (q (w 0x16a253ec5490b62 0x23e403a4c3f8c1e 0x18244dd4c418e82 0x311613688109887) (w 0x311e2a384f50ad1 0x1d62624c43d07d1 0x1c2c2b34c4b8986 0x313e3a385ee989b)) (q (w 0x314617c8bfb0e41 0x14a429584d11039 0xf4c2b885d098a7 0x1bbc37686b90e6e) (w 0x18542d643d38972 0x1c8262bc42118ab 0x3114412472191d6 0x31662108c42988b))) (q (q (w 0x25a262dc0430659 0x2c8a4b4c41701ea 0x182c4dd4b238082 0x15d413084da9377) (w 0x23cc4da83f307f2 0x1b4c47983f498bb 0x31862d88a9698bf 0x1734631c8fb093d)) (q (w 0x16c414a83ab18cb 0x20a43cc8753104e 0x26ec0ad81630c22 0x31a64dd8a8e98cf) (w 0x1eec23289bb1051 0xf042cb840701ea 0x31a422981671036 0x127207ac1671036)))))) (q (q (q (q (q (w 0xc4452e4c5f98be 0x59c633881a98d3 0x31ae4a38b6c98cf 0x1eec636c5490756) (w 0x20a40b181530ea6 0x16542c98811103e 0x319c0b3881b0b52 0x31be1b4854298cf)) (q (w 0x12e207ac0f518cd 0x140c40e4c678a52 0x31ce2328c6098e3 0x23842d889cf0e81) (w 0x3d46224c75852a 0x311630389fa81eb 0x30a263bc5090b41 0xedc62f4c798a12))) (q (q (w 0x31f630885a898f7 0x17b263fc8f311c9 0x23cc48a83f504be 0x173412283ce9903) (w 0x16c4640872f0d62 0x56c3cc4c81876e 0x1afc4aa8a131907 0x1eec075845f07ea)) (q (w 0x206c40c83b702a6 0x204407a881702ce 0x23dc0a987ba81eb 0xa542e6872f122a) (w 0x262430588290b62 0x320c2cb8c7d104e 0x2044136882501ea 0x2a5207ac1671036)))) (q (q (q (w 0x29724c4c45308be 0xe9422f8a95862a 0x26241e488189907 0xcb2619c45f1866) (w 0x135a642c407070a 0x32262a58c878626 0x322e2b58a4b0945 0x8ba646c3ab0945)) (q (w 0x58c16f85fd041e 0x1f64411853d058a 0x323e30382a7173a 0x128c2a38c4d0db1) (w 0x275428183ab0bee 0x58c3a9881d0b76 0xdac225842b191e 0x2e74303893f0a52))) (q (q (w 0x30a2647c81b054e 0x117c4724c9189ea 0x32563dd88191927 0x3be06a80ef01e2) (w 0x94a64bc0eb11c9 0x101c242812d0536 0x20642cd83c9012a 0x54c3dd8c33192e)) (q (w 0x1b2c11d80ef1022 0x13341448c1e81df 0x19340cb858d04b2 0x168427a8c71183f) (w 0x3d44078c8f104e 0x1b5447c816702b6 0x3252619c6d71362 0x323e06a80f301ee))))) (q (q (q (q (w 0x207c2cc84b31645 0x168427a8c710a02 0x30cc0778c8f023a 0x1b5c4d886d311e6) (w 0x3d4407881702b6 0x207a077c1671036 0x168420483270a02 0x20641da8c8f0b36)) (q (w 0x2dc48783cf0d96 0x26c40778097018a 0x1b4c36b895511e6 0x203c40d88170daa) (w 0x1d4a077c16701ea 0x3bc25181630756 0x307a077c1671036 0x2dc4c54c1f818a))) (q (q (w 0x30ce2328c789317 0x207a638c1530f76 0x31c44144c8f8b3a 0x3be0b3881b01de) (w 0x19945f485511825 0x17342e482970a62 0x2da436a88f91726 0x208440987d70b62)) (q (w 0x27525b4c9bb1052 0x184463e82a7098a 0x19f45b48827098b 0x209413a867f0d02) (w 0x4140ad879901de 0x3d440781671036 0x19fe2c18c3881df 0x3d440780ef0192)))) (q (q (q (w 0x2da6016830c8d03 0x142461ccc270945 0x209464ac3a518e3 0x11145b484c707fe) (w 0x9642c78b27125e 0x3240b3881b04a6 0x1a0407a880f01de 0x1a0607a880f054e)) (q (w 0x2da601684c70331 0x59c40d831514bd 0x203c0778b2705e6 0x10c08e4c9981ea) (w 0x326440c80f70812 0x207c11d83a50d96 0xc242638b0904aa 0x13d406481671036))) (q (q (w 0x3d44078b2707fe 0xb6c1294c9b81de 0x327e064858f193b 0x29942c884c10331) (w 0x1c6c40f419984aa 0x20643dd84ef08be 0x3dc079804b0092 0xe9c64c40f381aa)) (q (w 0x206440f87530a02 0x4742038b2300b6 0x59c40d8b6901e6 0x3d44078b270192) (w 0x14ac47f405b81de 0x203c0ca805a81e7 0xb6c12c405b81ea 0x1b2c186805b0983))))))))) (q (q (q (q (q (q (q (q (w 0x3240cc858d0476 0xd9c227842d0856 0x59c340815b164e 0x203c0778c9f125e) (w 0xb4260419981ea 0x209464d830c8983 0x24bc1b384c10332 0x3bc0648c9f164e)) (q (w 0x317a0ccc0f5101e 0x3272260c9e70ae2 0x3bc06481990b06 0x2a3a0ccc0f5101e) (w 0x2c444f38501191e 0x1142647c8290b62 0x207c61b845182a6 0x323c2cd85991032))) (q (q (w 0xa245b485ad104a 0x2c9c129825514ca 0x59c40d85810b06 0x3d440780ef0192) (w 0x2da60cc8681104e 0xc5446c8b5509ad 0x100c07b8c2a986f 0x1eec22989890bee)) (q (w 0x20641e08c291226 0x17342d7856f186e 0x1c7447c88f3136a 0x14044e585a10e3e) (w 0x244e2d48825103e 0x1f64411845317f1 0x31e407a880f0332 0x209434088271226)))) (q (q (q (w 0x3bc0cc8b690b52 0x244e14481671036 0x1eec0a88c8d0ea5 0x173439c86db17c6) (w 0xa2448988290b62 0x59c40d8681104e 0xc345cb805a9227 0x1634340816706ce)) (q (w 0x163c5938bb3005a 0x94c0ad823b04b2 0x2da42d488250192 0x3d440780ef0332) (w 0x324129858f125e 0x244c07a880f01de 0x3be4ae85d280b7 0x1a9207ac53d0bc1))) (q (q (w 0x114440c41999002 0x128a228c1671036 0x31c441246818db6 0x206c1d284510832) (w 0x2b8a228c05b02ce 0x325c40b491381d6 0x209420c841f1032 0x126c36988f318f2)) (q (w 0x54c3a987bb074e 0x11440b3881b02c6 0x13aa02dc05b1022 0x313a03cc4e900f2) (w 0x114646c85490d8a 0x3142497c30f150d 0x12cc26549898a0e 0xf042044b698a16))))) (q (q (q (q (w 0x33c05e86ca972f 0x2fe6040816a97c7 0x83c0f88227045d 0x1f644118c4505be) (w 0x8c1d68bc2845f 0x5ac069834d0006 0x9641ee81390896 0xb140fa82af03f2)) (q (w 0x8ec11782c90596 0x16c3ec88230472 0x219a117c93f054e 0x9bc40842af85f2) (w 0x2f0e135881090cf 0x182c2d34c4f901e 0x313c3ba4c518b26 0xe942b64c7180b6))) (q (q (w 0x323e16f821d0a56 0xe942b68201170d 0x1eec0ed80df0a56 0x204464782cb058a) (w 0x1b6432888f90e16 0xa9424e86df0daa 0x314427a8c71047e 0x1f643eb88230c16)) (q (w 0x806097805b0eea 0x804433c8671049 0x205a100c05b0eea 0x4c440c83cf14c6) (w 0x37c412813f07ea 0xb2c40887bb04de 0x2e1e02d87750566 0x17e2638c503184d)))) (q (q (q (w 0x20942c985a7188e 0x2e1c16f821d18e2 0x17242e985af0ae2 0x255436f86510a56) (w 0x1b4c47986d511f2 0x1e6424e86d90e16 0x31c441242018402 0xa244e64b878c16)) (q (w 0x2e1c36a88f90402 0x2f0c3ba4201893a 0x122c3dd4b8780b6 0xc54408881901be) (w 0x1d4c02b89e1021e 0x17041298227012e 0x151c2fc85fd0b12 0x208c16f821d0ad6))) (q (q (w 0xe9402d87750fb2 0x1b6438586df0c8a 0x261c2a38c86844f 0x15bc2d985b50bf2) (w 0x7ec29985310b5e 0xa2453a85d30b9a 0x204c3eb8823044e 0x207c27a87d91042)) (q (w 0x26d436a88f90a16 0x169c1d284990da6 0x164c100881d0c16 0x27a2113cb87101e) (w 0x57c3cc8b93023e 0x67c02a80570ea6 0x25c134810f006e 0x96409f81410462)))))) (q (q (q (q (q (w 0x76c0ca80df04a2 0xb144088a750f76 0x89c15982c90596 0x208440987d71046) (w 0x207c02d87750fb2 0x19443228a490a16 0x126436a88f90dbe 0x207430585a7074a)) (q (w 0x2e1c40785930402 0x47e08589e0806f 0x16c3ba803710cd 0xaac223892c806f) (w 0x1dd41538c4e8403 0x8742b4422780b6 0x181c62282df0a8e 0x203c11782508ad3))) (q (q (w 0xb1440881f504d6 0x1dd43ec88230ad2 0x14a427a860700b6 0x303c24e86d90e16) (w 0x31f42d3822717de 0x181c2dd84970b26 0x1dd44338037104e 0x281424e403780b6)) (q (w 0x16c4338774844f 0x142c2598078845f 0x152440f85698b2a 0x14ac2a3881d13d3) (w 0x20a42d888ff1826 0xfd25c3c22f006e 0x165c40c881101ce 0x136412e88109787)))) (q (q (q (w 0x15c45e185a709ea 0x15242f785e90ade 0x2f0e308805b0eea 0x311e2ca850b0b4d) (w 0x2f0e3088bc3103e 0x204440f80e71875 0x1dd42cb85951032 0x30ee48a88f300b6)) (q (w 0xbe41ea810d13b9 0xc441de819898e3 0x277c62f82fd05ee 0x23cc0868109067e) (w 0x127436b89db0da6 0x82c13f82c08213 0x16dc58786a71826 0xfc430e86870d4a))) (q (q (w 0x38406d80e50622 0x191408789df01ce 0x127436989150dbe 0x42c19983f88333) (w 0x23cc17e82f70332 0x426084849d0da6 0xef425c852d0d49 0xc4462f88010aea)) (q (w 0x277419b810b00aa 0x205c53188190212 0x169c27a83a518e2 0x18445e1881d1876) (w 0x24544ed8b87104e 0x255447588f3136a 0x127436a86d30dae 0x1dd441088130fae))))) (q (q (q (q (w 0x8bc01b882900b6 0x4263088a62806f 0x135a0ccc54f0bd1 0x9fe1fc822f92a2) (w 0x1a1e36c85291899 0xfe2353c54713d1 0x1a74362833d0216 0x2e1e1a1844a93d3)) (q (w 0x2b244bfc97f0acd 0x164c5584bc38a92 0x313617c89a29877 0x23c206830f14c1) (w 0x654365881d0112 0x114c15182510052 0x205c01b8a8f0b2e 0x290c30f4c7197c6))) (q (q (w 0xcb41d380570ad2 0xe2418787531206 0x23c0a4840d02ae 0x25c2cb80890116) (w 0x1b2045cbe3102e 0x43c093807f038a 0x198c07186350c8e 0xd741dd83d70c6e)) (q (w 0x4cc1ea83cf0946 0x193c4b386db026a 0x1cec39a87390c8a 0x1e6441385b10b9a) (w 0xa40658289054e 0x249c04586cb002e 0x204c3eb882318e2 0x115c22987d91042)))) (q (q (q (w 0x11943dd881108c2 0x25c01b8a8f1052 0x16c3ba8be3102e 0x36402b810e80ff) (w 0x314c506408b97d6 0x184441385b10756 0xbd4322808a811f 0x15c25188730dbe)) (q (w 0x23c2d384f5074e 0xdc41088130fae 0x23e02d87750b2e 0x23c071c1570ea5) (w 0x93436580170056 0x205c03f858d0476 0x1eec408809717c6 0xdc547882908ca))) (q (q (w 0x11940ab87ba80ff 0x17aa047c0371052 0x14c43538987056e 0x1d42e7881d0a66) (w 0x1b5436988f9122a 0xa2453a81fb0946 0x208440987d71046 0x204423084570fb2)) (q (w 0x2832093c5b1006e 0x8ec365819714a6 0xeac093825304b2 0x20a430888270b62) (w 0x1fe047875300fe 0x207c093c3190c39 0x2fac045850b0136 0xbe417a8645103a))))))) (q (q (q (q (q (q (w 0x277c43986df05f6 0x205c1d380570946 0x1fc2d38a6309ea 0x165c408808f0ea6) (w 0x204c3eb8829151e 0xdc02d87751042 0x53460b879880ff 0x43a047c05b0eea)) (q (w 0x1a9430e809b01ae 0xf5c04787bb08b2 0xbec17a837b0632 0x1f5c02b8bb513be) (w 0x16c3ba88211026 0xf5c1e7408f806e 0x1f5c087805500a6 0x277a06bc8211026))) (q (q (w 0x434053809b024e 0x19ec13980df01ae 0x204c3eb86610d4a 0x116402d87751042) (w 0x21ca06bc03708c6 0x35c17a83d5021a 0x23c3a981570f76 0x207c27a823f0b3e)) (q (w 0x1b7c32283a50a16 0x1b5c4ed86d512aa 0x169c02d87751446 0x29e2047c5930c16) (w 0xc543dd89df02ae 0x205c531881908be 0x142c40f83a5011e 0x13d401b805b0eea)))) (q (q (q (w 0x23e2c9860b0b4e 0x17ec2e081ed0a29 0x206422f87bb0596 0x114c3ec882314c6) (w 0x35e2c9860b0b4e 0x49e439810d12bd 0x16c3ba82f9074a 0x164c30585a709ea)) (q (w 0x247a0a4c08f103a 0x52440b41c58a56 0x23e01b808f01ae 0x2e2c045407f80fe) (w 0xbec17a864517d6 0x15c25188730dbe 0x55c27a8753074e 0x204c3eb86110b4e))) (q (q (w 0x165c03f80311042 0x16c3ba8a8f1022 0x23c41484650f76 0xaec5c7408b806e) (w 0x245435385cd0bd6 0x294c299853111f2 0x128c50686d50da6 0x208440987d70756)) (q (w 0x204422e846108ae 0x20a42d8803708ca 0x38c0458827011e 0x23c41484650f76) (w 0x104454e408b806e 0x1eec07d808b102e 0x20a454784650b2e 0xdc229807f011e))))) (q (q (q (q (w 0x1fe30585fa806f 0x16c3ba8037189d 0xde02d877510ce 0x2ae2045c0571661) (w 0x17aa047c8f3136a 0x29454040d784ba 0x584408879901ce 0x16c3ba80371036)) (q (w 0x1dd40b4875300ae 0x206401b881b00b6 0x204413788251582 0x206c306805b0eea) (w 0x106c40b40e3806e 0x9bc4128c4301c6 0x206c02d87751022 0x29408740e3806e))) (q (q (w 0x5843a9879900ae 0x206c02d877502d2 0x11c463f4149806e 0x5640a487bb0c7a) (w 0x1dd407380371036 0x1854560881900b6 0x38c41480371036 0x11c457141499022)) (q (w 0x1dd40a4886683db 0x219a0a4c81700b6 0x1a5419e42738c2a 0xea42a4835d811e) (w 0x207c27a831500ae 0x2b4c40c85ad0b2a 0x37c4128ac10836 0x16c3ba881104de)))) (q (q (q (w 0x1eec41480371036 0x118e21e85e28713 0x1d4c0a480e30711 0xdc40d815902d2) (w 0x206c02d877504e6 0x19e42f54037806e 0x38e58283d080b7 0x42c1fb414985f2)) (q (w 0x1adc479869b0676 0x42e1db83d10d62 0x29b2139c0571589 0x13dc25d433b876e) (w 0x116c6344389895e 0x11541de8c5e8b9f 0x288c47d85d28c6b 0x39c1fb46478a62))) (q (q (w 0x140c3908b828cc7 0x12cc2c8467b90d2 0xf8401583e28d4f 0x94c11d8bb28ea7) (w 0x1adc5cd479984b2 0x205e2a385688f77 0x264240ec61110f1 0x117c62f48678c22)) (q (w 0x29a2481c0eb11f7 0x290e17182e50a12 0x21f2529c18f04b1 0xb941fb4a6d88fa) (w 0x12042fe4a7985ce 0x2a3e2ce84089503 0x14f42dd82a90bb9 0x2ae6137877a953b)))))) (q (q (q (q (q (w 0x1bc25c5c60f137d 0xe142044b8f8c5e 0x10442034bb3880e 0x180c61d4be38b2e) (w 0x2d1e20d8b469877 0x313e1f1836707c9 0x29525decbbd07c5 0x182c6174a5592aa)) (q (w 0x31a630a85a898a7 0x39c2a4822f14f1 0x2b042ca886110da 0x29e617482e50b52) (w 0x31c627f8a1510d9 0xba417382330af5 0x10ec1f44c7f8b62 0x2e0c2888812990f))) (q (q (w 0x18242c985a6991f 0x100c02584068c13 0xb8c1728a688097 0x32661918404992f) (w 0x29b44324c9b81f6 0x1a6c37c8c9716ea 0x21a427a82e50f76 0x104402547bb8a22)) (q (w 0x12f2536c5970782 0x5fc0c7886909f6 0x20b4118828904a2 0x16c463f87130b9a) (w 0xb9c2d3860b10fa 0x1adc37682e905c6 0x1ac440986b90e72 0x165c2724c7f9736)))) (q (q (q (w 0x327e07d840c993b 0x3286501830b099d 0x2e0a651c0490811 0x23b42b34ca58a0a) (w 0x19cc5c148ed8972 0xb944348505066e 0x29e443e4ca785c6 0x160426185a494f3)) (q (w 0x17ea485c90b1892 0x164c606c5f7181a 0x2b242d8881c9893 0x1c9c2d04ca988ba) (w 0x290e52185090d3a 0x1032655c05f0381 0x161c2ef4cad8646 0x15f42c3804a995f))) (q (q (w 0x32ce11986c69963 0x1e7a55cc1671571 0xb9c1e880a502c2 0x2523cfc85d05c6) (w 0x3c405b823b0792 0x32d627c85a0812b 0x326265bc4f51621 0x7e42a24c9981ee)) (q (w 0x32ee25984ce9973 0x264255ccab91089 0x13d453c4cbd8c26 0x59c3bd85ad1886) (w 0x2ae443a88450c2a 0x32fe0fb854494f3 0x16aa660c3c70095 0x1a741bc4cc38a1e))))) (q (q (q (q (w 0x331627f84d70df6 0x198c35f89550f3d 0x105443082e505ce 0x106c210877b108a) (w 0x1e7e55c887514f2 0x21f443684ff16e5 0xba417285930b2a 0x1e7c64b886494f3)) (q (w 0x217255cc69b09ea 0x151c4f187bb14c6 0x2e0c5ba84d710fa 0x1a5c34a88eb136a) (w 0xba4172859706f2 0x1e7c43283a509ea 0x143c436851110d2 0x16ec61b47bb9026))) (q (q (w 0x164c47589b51706 0xde443e86970d2a 0x21b43dd886113ea 0xe94409850f0a22) (w 0xb9427a8ab90d86 0x1e7c43282e905ce 0x26d453c85a68f77 0x31c41bc49f58f76)) (q (w 0x21941d289f50d2a 0x21a23ddc7bb0f3e 0x21b42a38569194a 0x23ac3a38ca90bd2) (w 0xb941f986bf0d8a 0x1e7c432845d05ce 0x21e4305887d0b62 0x16aa434c7bb0c22)))) (q (q (q (w 0x23d41bc49f58b26 0xb9c1d288d909fe 0x1a5c4758c8e94f3 0x204a1bcc4f506f2) (w 0xce425980510e46 0x9ac34d886d105a 0x1dec65386b718fe 0x16ac42e84191736)) (q (w 0x21c41728379035e 0x21842cb884505c6 0x21941d285c510d2 0x152466243798f3e) (w 0x9623bdc2e905ca 0x280c18585d50056 0x63c0d784cf099a 0x1eec1bc881c9027))) (q (q (w 0x133c1ef825486f3 0x207660086be8f77 0x100a422c45f0939 0xd34215885d865a) (w 0x31da434cc4f089e 0x2192438c9550e3e 0xde443a879f1486 0x1e7e28185a086f3)) (q (w 0x265606484131329 0x1f8a501c3c7080d 0x180c2d44a43816e 0x2dce20f85a89573) (w 0x2cf45c1cbbf0b41 0x300621e83e0967b 0x472638c0c904a9 0x124a63fc0270056)))))))) (q (q (q (q (q (q (q (w 0x2dc12a4c8f868e 0x11f42fb4c97831e 0x4ae0958286994b 0x4a2143c3df099d) (w 0xc9c6084129859a 0x30462ce8405080e 0x2d605a80bf0da1 0x94205fc20f0ac1)) (q (w 0x25ea107c18f0472 0x286c509497b844a 0xadc15d89869437 0x32a620d85a4994f) (w 0x68a662c5b111fd 0x331e26b84db0412 0x332629587210971 0x304a665c5310b91))) (q (q (w 0x13fc6444ccd8b62 0x3c009870c9913 0x1892667c78b0012 0x762312c3c5017a) (w 0x177c2ed81f70502 0x334609c82588503 0x30862cd83c71841 0x160420f80b907c9)) (q (w 0x16c414a85cc99a7 0x335e29f84d099ab 0x336610c838f0abd 0xedc22e871312b1) (w 0x107c3f687e9074a 0x16c40ba81730832 0x337628887d699b7 0x1f8c3454cdf8fea)))) (q (q (q (w 0x1caa670c05f00c6 0x25441fc472b876e 0x17b2671c315167e 0x338c3fc4ce58e86) (w 0x1f5a673c1710a1e 0xe4c0404ce9831e 0x1fe428787d68727 0x33b61d289de99d7)) (q (w 0x5c4677c31509b5 0x107c5934cf182ea 0x2df456e85c899e7 0x136267ac7f50a56) (w 0x33c4174cf78a92 0x33e617c84bc905f 0x136267dc17502de 0x3143454bbf977e))) (q (q (w 0x218c38f4cfd816e 0x168267fc5a10a56 0xfd25dfc549177e 0x5c467b496b92d6) (w 0x340627a8cf782ea 0x1772681c58f04a9 0x9bc4014d058a86 0x59c3b887df0c1e)) (q (w 0x1dc413787de9a0f 0x12a44c84d0982ce 0x341c2d3857d0b5a 0x13d4685cd091006) (w 0x1fa41798abe9a1b 0x1b1433183b7097a 0xc5437a86fb11d6 0x1fd43fc87ed167e))))) (q (q (q (q (w 0x1f5c288850f1582 0x34244018d0d1a16 0x5c40b387711a0e 0x2afe3ef817502de) (w 0x202c3fc845d19c5 0x341e0b885930b2a 0x30ec52482b304d1 0x117459f880b0dfa)) (q (w 0x143c67387f908a6 0x5cc0b88d070b4e 0x160c3dd842299cf 0x63c2d385ad0afe) (w 0x39c67387f50a22 0x1fc408287df07d6 0x37c13447bb957e 0x17e424582b30f6e))) (q (q (w 0x152440585bb0bee 0x29244da84d90a8e 0x1fe467d86f10dce 0x1fa4288850f0fea) (w 0x1fb42cb8a630b4e 0x5d40b981710f76 0x1eec3f646f18fbe 0x1bc427a85a70b2e)) (q (w 0x14420f89848de3 0x1a741fe833d0fd2 0xc541d280d50df6 0x1fd43fc8ce7167e) (w 0x5c427a85110a1e 0x30bc3f68abf0fe2 0x1eee3ef86f10ee2 0x1b0c37c84ff19e1)))) (q (q (q (w 0x1fa422e83151442 0x165420f880b0ff2 0x1eec2d385ad0b26 0x1bc43b88c2f0fda) (w 0x1bc63eb8abf0fe2 0x200a3ddc26f0ee1 0x339e37889858a12 0x54c3db84650e61)) (q (w 0x1fc42d087270db6 0x9bc3b88ce7157e 0x341e37888030fbe 0x83c54e897b132d) (w 0x202c4b7852916fa 0x168438f88eb1a0e 0x200c3eb82a719ce 0x1bc63fe816d0de2))) (q (q (w 0x96412981891401 0x1bc24cbc7fd02da 0x2efc4014a018c0e 0x2efe0ba81710c22) (w 0x265a673c6110de1 0x265e0d481ab19fa 0x1fa41938a870fd9 0x94c18780c919fa)) (q (w 0x2afc3f8890509e2 0x1fb422e849e9a0f 0x33ec17987e9166a 0x14343fa83a5097a) (w 0x2afc3f8817502de 0x1fb449787e89a13 0x15fc2ce80c909da 0x34244828d0704a6)))))) (q (q (q (q (q (w 0x9bc3b887d7132e 0x151c55f87f10fbe 0x1c74479871f11d6 0x168415387270db6) (w 0x2efc3fc8ce71006 0x24163788a011016 0x24be0ab8a2b0e9d 0x2db43db81530f75)) (q (w 0x168438e8915120a 0x28044058ce71006 0x241655f87f10fbe 0x26124cbc0c504b1) (w 0x1bc648286f10c22 0xc2a482c62b0fe9 0x10546214a0186d2 0x5bc2888904957f))) (q (q (w 0x169c3f489058fae 0x1bc4403860b14c6 0x26d426c4bbf8b2e 0x1bc4482880699cf) (w 0xa242948b2e920b 0x288a597c5cd0b92 0x295c5974d078db6 0x18ac3fa87d7031e)) (q (w 0x5bc20887e9120a 0x201c5df880b0b62 0x114c56449058de2 0x16c466e8cf4965f) (w 0x201c5df880b1a13 0x24142d584f50de2 0x2b6c3f849058b2e 0x34043fc4905920a)))) (q (q (q (w 0x164c2ca85ad1016 0xedc3f48ad30836 0x5d40b989b50e26 0x13d450a87f8977f) (w 0x2efc37384bb0712 0x2efe0ba816f0a56 0x202c3fc833b0fd1 0x164c2ca841b01ce)) (q (w 0x315c2d385ad0ee2 0x3374680c61502e2 0x33763ef89050fda 0x1dc41d4805716ed) (w 0x2b4c210874f0fd2 0x1a742c98c4302d2 0x12ec2d886ef1016 0x33743fa852b177e))) (q (q (w 0x5d40b78d0109ea 0x1fb437888070fbe 0x1b1a5bbc615120a 0x2efe0ba8173076e) (w 0x1fe429589b719e1 0x1f5c288850f0fea 0x26de0ba816f09ea 0x24143f686f1100e)) (q (w 0x16c422e8ac899bb 0x165440587f91a03 0x182c4054d0b8b26 0x169c2e485b11a1b) (w 0x1bb448a87371a16 0x5bc29584bb0dce 0x337448287ed02ea 0x2ddc3f886f1100e))))) (q (q (q (q (w 0x343668685a69a1f 0x205c3fc4d118b62 0x251c689c5e91592 0x202c1d285b108ba) (w 0x1bc440385a70c16 0x24143f68b770fe2 0x343e68787f519ba 0x1fe43a186f719e1)) (q (w 0x201c68785951a16 0x1fc448287ed0de2 0x11742f44d0f96ee 0x24bc3db4d158b62) (w 0x292436d8269057a 0x1fd468987490e8e 0x336c3b880e70a0a 0x1f7c0b981710b56))) (q (q (w 0x201c2d88d0f19ba 0x24143f6845d0de2 0x1fe2482cb770fe2 0x343c482859509fe) (w 0x2414628880a920b 0x16642fd490599ba 0xb5c0d481ba925f 0x18c0c6825914ea)) (q (w 0x1ff40b680f10d16 0x1fd25bbc32719fa 0x8ec4f08c970a0e 0x18c3a7868b074e) (w 0x474229816300a2 0x33f40b387f1080e 0x29d23a7c9051006 0x63c67081bf0352)))) (q (q (q (w 0x26243fa850d14a6 0x2ddc3a784130fd2 0x1bc440387fd02da 0xc3c2ce89051006) (w 0x1d3e3eb832719fa 0x307a5bbc4531869 0x1fa467d87f50a1a 0x3dc07884130d16)) (q (w 0x201c5bb840d0806 0x16743a787d70de2 0x1a2e38f88f911d6 0x114c23e88e31015) (w 0x105c4b484030f6e 0x25a637888070fbe 0x16744b4868b0fe1 0x168438e89150e9e))) (q (q (w 0x3382345c9051006 0x1424345474f99fa 0x952345c9051006 0x25541e7809719d2) (w 0x26243fa85a10e3e 0x1bc440389051006 0xed41e087e90a12 0x2414401868b0b1e)) (q (w 0x261648289848d17 0x2414401868b0f75 0x243c3f4468b8fbe 0x27ba5bbc0970192) (w 0x13342678ce106d2 0x1bc4259850d031e 0x1f7c3eb826f0ee2 0x2df260fc9051006))))))) (q (q (q (q (q (q (w 0x30d63fa8b7d8a56 0x25544758b77183e 0x1bc440385a10e3e 0x1fb43ef826f0ee2) (w 0x261448288030d16 0x261614d820e8d17 0x18043f884530e61 0x1fb4405830f12d2)) (q (w 0x1b6c6788cf709b6 0x1c7439389b5122a 0x200c27e817502e2 0x168434587f9120a) (w 0x9542c185890b1e 0x63c0d3821319fa 0x1fe4482880309fa 0x17c3a74b778d16))) (q (q (w 0x6ec1088b768e9f 0x26144bd818f0e9e 0x12625bbc7fd02da 0x136c3f88453065e) (w 0x1b6c4b4840d07aa 0x1fb44aa89b5122a 0x2ce438f871d0e4e 0x160c2c787e90b42)) (q (w 0x12402680970192 0x29d40d88a5304a2 0x5c43a781bb16ee 0x26144bd818f02ea) (w 0x200c27e87fd02da 0x1eec34587f9120a 0x1f5c48288030fbe 0x5b465a87f482db)))) (q (q (q (w 0x2414401868b0ff2 0x1c7c4758b7c8e9f 0x13e43a786f1100e 0x1a2c3fc816d0fea) (w 0x1e520b6c9051006 0x5b43ed829502b6 0x1a2e13687de89f3 0x13e44e746f19006)) (q (w 0x13ac1c3832a89f3 0x5b434587da8e9f 0x1e562a385668d17 0x1eee27a85111869) (w 0x1f7a3fecd0b0fe1 0x25a63b8890584d6 0x13e60b687db09f2 0x182c2d387bb0fad))) (q (q (w 0x23ac2d8880b0b26 0x2dde34588028f77 0x1fe227cc4f90f76 0x164c2ca880b19ee) (w 0xffc6788cea8f77 0x200c27c86f50f76 0x1f6a5bec7e90d16 0x1dc4482c16d120a)) (q (w 0x9ac3ed4b7d96fa 0x315c3fe4c1f82da 0x24143b883ff0ffb 0x1a2c4018b7d09ea) (w 0x13e63f484f90e82 0x16c436387410ff9 0x5d40b985931016 0x33d2345c4f9076e))))) (q (q (q (q (w 0x345468984990aca 0x1d0436a85b108ba 0x159662b87f11a1a 0x13e42b28d11177d) (w 0x200a27cc9b70d16 0x5b43ed84f904da 0x307c3b844f98fbe 0x92227cc7df09f2)) (q (w 0x7e42a145658512 0x1ae4517468b86de 0x337c67d87f18dde 0x1ff61db8b7709ea) (w 0xc5433b81530f6d 0x164c2ca880b0ff2 0x5cc0b887fd0b4e 0x307c3b88b77076e))) (q (q (w 0x201c5bb86110fbe 0x107c4b4417189f2 0x1fa40b687db0b5a 0x13e4403861102e2) (w 0x1ede2c383e68cef 0xf942ee80970ac9 0x12f425d82f30a52 0x1bf437a862f11d6)) (q (w 0x1fd42be85810f76 0x184420f851116e6 0x5cc13587710fae 0x5b43ed817502de) (w 0x1fa433b87df09ea 0x5be27c880702e2 0x1bc20b8c5b70d8d 0x5be0b687db02de)))) (q (q (q (w 0x201a0b9c60b14c5 0x182c308880b1a12 0x5bc3f68c2f09ea 0x5b60b687db12d2) (w 0x165c48284e50ee1 0x5b60b6816f0fda 0x17ea0b7c02d0615 0x31c5de41758b5e)) (q (w 0x13e6028833e89cb 0x12c20b6c16d16ed 0xba434944b185d2 0x19de17486ae8acb) (w 0x2f8a349c36f1971 0x181c54e46af8782 0x1bf62c98ab88de3 0x1fa03cc59500f1))) (q (q (w 0x1654353407f8b26 0x1dc627b8b748d4f 0x26623ddc5bb181d 0x146429c47d78c0e) (w 0x1f6e2cd8b5a8a73 0x33223efc45d1901 0xa9466847e98a06 0x1fd628888128fdb)) (q (w 0xec61d983430761 0xece248834d0929 0x1246276857f09e1 0x1eea24ac3c517b1) (w 0x117422844ed8c06 0xc0058bf688a3 0xac4585899a8017 0x1592278c447019a)))))) (q (q (q (q (w 0x82c13c86651586 0x172447085e903d2 0x1b1c3548747171a 0x239435f86c511f2) (w 0xde411b80e9010a 0x1992042c16d076e 0x17a40f4820b04f2 0x1d1c5c685c911c2)) (q (w 0xfdc35f86c511f2 0x18ec30b831701da 0x15960b683790c72 0x23840f4827917a9) (w 0x23e43a38b8d0b92 0x18ee0b686bf0d8a 0x2eac2e481e90cc9 0x1b1c38987410e5e))) (q (q (w 0x5b413282790576 0x2c409886aa8f77 0x1b1c5c682430682 0x17b43a0874711f2) (w 0xc4418a86770f76 0x1884311863b07e6 0xde407680e70c3a 0x492058c16d0aca)) (q (w 0x153c35084290262 0x2e3447085e904f2 0x18ec47c87470c92 0x239435f86c50d82) (w 0xedc1bc80850162 0xbd417d82f913ae 0x188c33b8712810b 0xc5c18a80e904ca)))) (q (q (w 0x24541f983f511c2 0x2c60b6837911e6 0x1ac42e68085079d 0xbe417d80b10e5e) (w 0x14ac33b4085876e 0xaec0f4857b0cd2 0x173418a826504f2 0xfd44708bab0b92)) (w 0x23cc48a873907e6 0x2141e686b10d72 0x42c16d076e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1053962173398220933),(5,995412076083191943),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,103366240837765),(20,103366241173637),(27,168),(28,13208337187768711176199),(37,9076798002144061571207),(45,1616862093402554430),(52,3166850110876437549465608523531967169692860433),(57,3189150858733221330172583010611119795462086660),(58,1711436586065633340),(60,9187550532977523703905),(63,1148555360644874430),(66,38388007008273741109698615),(67,1022563257273840241868556894227),(69,1477237856945774609),(71,124825649627337670324174870),(72,4746658316116929172625806335336584),(73,572025878931578974),(74,968373436022988947),(90,7822126636516986896468),(95,139654017433777),(107,14093884496544365207591),(108,119988322814686348131360772),(113,267426484283635822124312592404),(119,563009333559427132),(121,563017030409396318),(122,9335178527112722612397),(127,117658348617879),(128,954848893111279751),(129,7896021713497137275014),(132,139104932782293),(133,31435281426293639801413652),(143,31435650401713008331137047),(147,3837359663230055120921),(148,77078245219249011094184093),(149,75564874335441879278280851),(158,37782732284096246259638301),(164,32644834507279763442909204),(174,86321931223070),(182,35),(183,116561924366501),(184,15385156568508619440178),(185,140204444410069),(186,9445881518899099844731),(194,1315079681447600132),(195,1315106069726666756),(204,1720444884831944783),(205,1026919682631049348),(209,1324087980348203014),(210,1324114368627269638),(215,136904768676053),(216,126455515504774),(226,4612235518062046781520),(227,14499618255385133416482),(246,4685864854621132079124),(247,436900846740488214),(256,140204712829085),(263,1031427681311695017),(275,572024229395677246),(277,7822131125818600448055),(279,12654961887705280823366),(313,1477237857079992337),(319,272378244514564324466885181462),(320,633901773896631326170330546338),(322,4686035998007330529311),(323,70126147164367078200475797),(335,8633927506343123763357),(336,9335106447525834768546),(342,572010484829143110),(343,1531279404347662361),(354,1148546560659128482),(368,80273342496835),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(385,11953940565911115702276),(389,116561924366468),(390,125358017388676),(399,12027736550504854511622),(404,126458200178887),(405,117661570228358),(406,126457663250566),(413,4685936913318305644566),(416,15053020595190753755202),(418,923326993851793540),(421,932334193106534532),(424,986377388634980484),(426,119860593524899),(430,272378244514514777173261467656),(432,15680218895398507937804),(442,13208337187768711651407),(444,67),(452,1603340847884836900),(457,6493907013966452818001),(463,15385147562957692182545),(464,23623114829),(472,15034097808),(473,1144037465621446814),(489,2535568626940742438815529783754772),(491,2150145892881844370974053398265860),(510,1477236208819634246),(511,1121531562716471449),(514,999917878962077846),(517,4686036004056255299632),(550,1135030266232471708),(552,4685936918815998361662),(561,9445872506202488479932),(571,2555846082063747991168796903096350),(577,77380661420849020926410911),(584,1071984270166769830),(586,1026939476591943827),(600,222108194734179),(602,15436906723),(608,4612122919274128310294),(610,139104932790453),(625,572025878931578967),(626,5111721883152247919017174500581509),(630,1148557009912176828),(632,1153060607123431581),(636,1477256001304002628),(668,307042076661112988414421516332),(673,130307430383788),(674,138554371571884),(683,13503584176538181550126),(687,131407076245678),(688,139654017433774),(692,1121527164602982497),(737,1144052860663316666),(743,436896997980102678),(766,1153061708313116862),(767,1035914782559625239),(772,140204444549345),(779,14351864145614343290884),(780,138546787033113),(781,14352044302795457003554),(782,14647012050793696116740),(783,3136306818988283953160),(784,14942159955973048942596),(785,15089733908562725355524),(786,959366236768223379),(787,229256563998828),(788,8560320698775009263749),(789,68726255427620),(790,235851754487888),(791,3547445),(792,463918596079403028),(794,53332421566486),(795,14352044320389790793794),(801,3514649),(802,3547417),(803,68725986926652),(805,36875595197513759977611284),(806,1031423832416747653),(807,3547421),(808,3547423),(810,3252517),(811,3350821),(813,3252519),(815,3350823),(816,14499618272979467206722),(817,12617964804669589348377),(818,14610298719827390726178),(819,14905446625006743552034),(820,15089914065743839068194),(823,3350833),(825,2924873),(826,314474552747736232911740125215),(827,224307217989731),(828,3137895),(829,138553766912067),(830,3252537),(831,139104798285972),(832,28790497360),(833,14314948152665208881180),(835,1589900967972503632),(837,15906668685),(838,3187015),(840,3252549),(841,16913375373),(844,1121523866067984537),(845,3481929),(846,3514697),(848,14942340130748496445506),(849,1035926878865449012),(850,14610298737421724516418),(851,9224493560170953719986),(852,15385134048311459332122),(854,80273342496875),(855,1121518367436087446),(857,3726665689088762986518),(858,454915245250093078),(860,3514709),(862,13208364209916567396390),(864,3449175),(866,3514711),(867,1878068121400131634),(868,1896082519909613618),(869,92368775725188),(870,1026900988382969956),(872,954843394345042004),(877,3514721),(878,1134987379439861884),(880,1143994578694602878),(881,963850593599782998),(882,80273342496822),(884,15385071003414905397316),(885,3449189),(886,3481957),(888,140204712960173),(889,4686036001307274739750),(891,3449191),(892,3481959),(894,140204713124056),(895,15054128489496455102530),(896,1035908187637710950),(900,66527701630993),(901,3481969),(902,684627416702812184),(905,1860053722890649650),(906,1008886589873487968),(907,810728206269186100),(908,657604719426961424),(909,544992186069606422),(912,23958855784),(913,623997044066210344282984095880),(917,3800484190580992409622),(918,114856402490096809503858748),(920,23623114846),(921,8412530547011919970441),(926,226507784929388),(927,1117012568181407864),(935,609136625549358436973200851078),(936,9445872513899875238061),(937,990910679573217413),(940,9445872513899271258316),(952,1612358492500041798),(957,69825901232195),(958,77380587534781988810170516),(970,1657456061760471120),(972,887312492832915590),(975,25233924197),(976,4686036000206823546911),(987,1130524467044843668),(992,711649014467035166),(1003,77078356106875737340190885),(1005,77380661434351023514378446),(1007,38388006895679902000275509),(1009,1031423831812767891),(1011,1035926876180766772),(1012,563016480653590596),(1014,121508182917277),(1016,196269604249682),(1018,636377653938286083874718392489),(1024,983027757818548724375484547076),(1034,1144039658134085701),(1035,1121523316177100897),(1038,12654952880505891864644),(1047,959366238378991749),(1058,193520556761119),(1059,125352446599222),(1070,609136020754362200886062203014),(1071,5192923331761314540496532849467602),(1073,15385147566807795408932),(1075,1139548161390117045),(1076,2810228771083757405083885074583428932796842118),(1077,1477237858892283912),(1079,3579051200253008257049),(1080,2793593),(1081,468427692929744904),(1083,1116972980930379896),(1085,126037453485805520191922244),(1087,130307430523045),(1132,1540287703718486098),(1133,12618036870511105556559),(1134,126451958226998),(1135,846776247090651269),(1136,1720444885033271358),(1137,14093884498192558907423),(1138,1540282755446382614),(1139,14021056788619290386500),(1140,1720444882952806462),(1141,3416421),(1142,33249445004552116728627268),(1143,12618009843414641926169),(1144,9408812373322977894598),(1145,3383639),(1146,2810185),(1147,14093884498192760234015),(1148,3416445),(1149,436896998113927190),(1150,4612235516962065334352),(1151,563017030879158366),(1152,4612235513113774637133),(1153,436896998114123807),(1155,1720444884832018494),(1156,1540282755446104086),(1157,42540427931310390674857142852433633428),(1158,1153061709319864540),(1159,186922815889428),(1160,9408839395470833500310),(1161,3468379745757912358932),(1162,3383679),(1163,3137917),(1164,4686035992508430213151),(1165,689133764974657566),(1166,12617964806318856790047),(1167,4612235518062315241552),(1168,1148557009912430812),(1169,141303955292256),(1170,138546787385374),(1171,1053947327709200543),(1172,13208364209916567396422),(1173,25703686248),(1174,140204712886460),(1175,9445881521098727342270),(1176,2810197),(1177,136347495694366),(1178,141303955308668),(1179,76775202224713441028612180),(1180,123155570753566),(1181,10268442654),(1182,1148557008301686972),(1183,140204712886453),(1184,8117382627536097214488),(1185,2892119),(1186,3137889),(1187,210562987049040),(1188,228704928907344),(1189,187473242865744),(1190,9445881521099733975199),(1191,141295700902008),(1192,2941271),(1193,13134550210373355077668),(1194,3416405),(1195,2892117),(1196,226505905651792),(1197,27918082128),(1198,25569271888),(1199,436895898468384788),(1200,436900846740586566),(1201,4685968444013859700798),(1202,1720444885033402462),(1203,3449173),(1205,115465033918161135642271766),(1206,3579091735399239286804),(1207,1153061709319864508),(1208,6863004042621361627236),(1209,86871686496284),(1210,4686035991410395021332),(1211,74357498236005667501834374),(1212,135802303979668),(1213,1053944579265732770),(1214,136905774579798),(1215,1724939137671037008),(1216,3023207),(1217,9150274193224595308596),(1218,125906632220841),(1219,2150158270771006118241827568320546),(1220,815220260151795797),(1221,103366240968851),(1222,117110606307475),(1223,188572754493520),(1224,1153060609606779061),(1225,702609372706209815),(1226,990910129817165977),(1227,846776246755074181),(1230,633901773306272447823716139170),(1231,1720444883556876350),(1232,2924885),(1233,257522057164249056065618214932),(1234,1026904286045216792),(1235,1148557009912512744),(1236,98966314942516),(1237,116558500986964),(1238,117658012614742),(1239,127554691555464),(1240,3449209),(1241,544992735221399572),(1242,3383655),(1244,1720444882952871998),(1245,17114800344),(1246,1148557008301629628),(1247,9445872513899069612189),(1248,22885113960),(1249,1044934630963486856),(1250,115465033918152339079282710),(1251,15237582613719651172374),(1252,13023973324874504978454),(1253,563016480854794300),(1254,208915598712892),(1255,229256563998780),(1256,1157562007659987028),(1257,13134568226422340083780),(1258,9445872512250003554485),(1259,4686035992510107934751),(1260,1724930340168548422),(1261,3449161),(1262,3837359668177857445896),(1263,468427692929761288),(1264,3837359668177857462280),(1265,9445881522749001547998),(1266,5829855722268025618455),(1267,563017030140936252),(1268,129661131499822509671890969),(1269,563017030140821564),(1270,76170960756909156876255428),(1271,9298226493818341236872),(1272,27649646686),(1273,114861087508177387602190381),(1274,140204444549336),(1275,2793801),(1276,1535784652907266116),(1277,9445881522749001547966),(1278,103366241001619),(1279,8560081976655388745861),(1280,130306356584580),(1281,9076798003793396162710),(1282,1589840495638200382),(1283,9924825742699498405954),(1284,671089676497059908),(1285,102767402575407293557022802),(1286,563017030879158352),(1287,109413085282471),(1288,208915733127276),(1289,1531270608053510173),(1290,140754200363239),(1291,9408961004756541432034),(1292,208915733127228),(1293,3579091735399373381661),(1294,117653515968537),(1295,125352715067446),(1296,1540282755446382662),(1297,2883681),(1298,23019135070),(1299,116553870123033),(1300,1148555905367113890),(1301,193520556818449),(1302,186923755413524),(1303,186923755413586),(1304,810733700538114069),(1305,3121493),(1306,574473397570256365456716374036),(1307,1878069769795043388),(1308,140750106255527),(1309,208919893876858),(1310,1026919676791791668),(1311,125350030385206),(1312,1711436586065436741),(1313,1031423831812808851),(1314,810694665794953237),(1315,810727104274112564),(1316,3547447),(1317,3023201),(1318,486445940870873136),(1319,70730683680981960566825122),(1320,1026919679476473908),(1321,1031427680908943508),(1322,2793569),(1323,3121249),(1324,1589827848435712068),(1325,436895897662955545),(1326,3579091736498750930966),(1327,468427692929761348),(1328,55531847458886),(1329,140754200223957),(1330,99517749108884),(1331,139646432878617),(1332,1477237858892300356),(1333,139104933036264),(1334,1121518367436087431),(1335,4612235516961259929620),(1336,208915598770259),(1337,13134635782615975370820),(1338,1053946228801650850),(1339,1481698022776799240),(1340,463924094242054211),(1341,139104932921575),(1342,38388006945228844958466096),(1343,9335097462319832473764),(1344,9445881514501254799550),(1345,193522570109015),(1346,3136315801445440061448),(1347,12618144956902162473030),(1348,711616573504430103),(1349,7822131125819473125460),(1350,1153058409375604889),(1351,8523368657784919343254),(1352,810695765172363287),(1353,186926976639058),(1354,3800466180030908203030),(1355,4612235510914549719069),(1356,208915598884965),(1357,529884582912779015230491066423),(1359,1711436586065240109),(1360,139648245415966),(1361,29319919505397767626743839),(1362,1143998424501968983),(1363,123151745196057),(1364,8560320698774472663204),(1365,1044961022799618212),(1366,1121531562716569753),(1367,972895731307806868),(1368,9445881522749001416894),(1369,4612235505416387600413),(1370,12618144960200696913945),(1371,13208364209916567248966),(1373,702608274738061333),(1374,1531271707766267929),(1375,140204444491991),(1376,140754200305879),(1378,1477237857079926792),(1379,1261089810957910024),(1380,1720444884832018526),(1381,13208364209916567281702),(1382,1724939137402404912),(1383,2941269),(1384,314473646274691918429740843030),(1385,1153058410315129045),(1386,1121523316177813670),(1387,1535784652907249672),(1388,25692699239099677586669576),(1389,16711950551),(1390,3121509),(1391,74357239914028594649227462),(1392,188571949088788),(1393,423386199433068564),(1394,103915996954748),(1395,1950072384023330824),(1396,1062975421308764229),(1397,38388006841633956014825497),(1398,31435023104297871358459912),(1399,9076870067985174544455),(1400,99515734925349),(1401,139654017376430),(1402,1607842246274088968),(1403,1139548159779479740),(1404,886468435123296013548869959702),(1405,1544791851490902024),(1406,14093884498192089145375),(1407,13208422760010325221446),(1408,1535796200598241340),(1409,2109620688359891957056469400207368),(1410,12581165904211053658180),(1411,7221171720671603667255883295662148),(1412,136904701681880),(1413,138001327235220),(1414,9445872497403912167572),(1415,1720444883154198590),(1416,572025880273813564),(1417,3088727),(1418,15053020599039849799746),(1419,4464580491881843695638),(1420,76473782476075430529114247),(1421,4686036011203080994878),(1422,13134969046789176180772),(1423,1035945576267300947),(1424,103366241058837),(1425,9076843046387410083975),(1426,23019331688),(1427,7969952822025031950489),(1428,38387859353252509715259414),(1429,77380661366797577248817318),(1430,124807187701924),(1431,1720497661725851751),(1432,1477237856945709064),(1433,124806717800596),(1434,968391031027835033),(1435,77380661420849018577494191),(1436,544992735355641876),(1437,117658348609669),(1438,4464580496830585421862),(1439,1612345298226176038),(1440,1153060605445234797),(1441,38388006850642804537008153),(1442,83572548050968),(1443,9335174021313602404500),(1444,1139539361270186146),(1445,7969952822021810364549),(1446,1134993975838171159),(1447,1135032458745126981),(1448,1139540462862303411),(1449,9261373529272213880982),(1450,9445881521099733065823),(1451,572025878663118910),(1452,193522570109019),(1454,105011816611870),(1455,130307430523052),(1456,38386973864499874327928857),(1457,77078171589914098054824056),(1458,633902378470284645573112332408),(1459,1153060607593251003),(1460,1121526065091354820),(1461,140204712845471),(1462,14093884489946423025695),(1463,9445872513899875115196),(1464,633902378470284644474674446456),(1465,1153058410315030681),(1468,1148557009710989502),(1469,14093884496543291498527),(1471,1265581322467524670),(1472,13134644787616005505092),(1473,24093073512),(1474,1711437685778587708),(1475,8265136760400524206236),(1476,1878069771070382116),(1477,9335178538108174377117),(1478,25502392427),(1479,2924853),(1480,208915598377019),(1481,208915598368797),(1482,9408965508355497582782),(1483,9076770979996407218326),(1484,1720444884831576111),(1485,22817710147),(1486,140204713017532),(1487,1603340298196131876),(1488,208915598286893),(1489,13134568226422474448964),(1490,103915996545052),(1491,1153061709319864501),(1492,9445872497403442266260),(1493,210015244607582),(1494,990910129817288852),(1495,8634103167071704154212),(1496,940942028867007175288410374204),(1497,9076770979996205965462),(1498,12101532540045589946385),(1499,76170185763930494244798588),(1500,3088713),(1501,1720444884026376251),(1502,623989487689483388551901184148),(1504,981902380337037398),(1505,38387896264764402701156432),(1506,208919893893245),(1507,9076798001594171441302),(1508,186923084324932),(1509,940942028867007175288410308644),(1510,15385147564608570400813),(1511,12101532542244747280389),(1512,14056905430107817787460),(1513,37783433354957087979618372),(1515,8412688192243149996164),(1517,9372080983420290474079),(1518,5172623582533857315642940379562130),(1519,609133602681357536391301628050),(1520,572025878663118908),(1522,579424855201029313284707827860),(1523,2941239),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1526,1121517267924459668),(1527,1148557009912430780),(1528,1153056760309465214),(1529,12617949347),(1530,138000857333908),(1532,4543774787472882829974632513241224),(1533,126037194979186909125451844),(1534,15385147564608570695748),(1535,99516809453716),(1536,9335065929974743187652),(1537,64382642513860942950875268),(1538,202866405654608),(1539,208915598770267),(1540,436900846606368788),(1541,1860056473280561214),(1542,77380661420849021262217422),(1544,69823657410009289765077124),(1545,572024230268117086),(1546,7895918079571503816727),(1547,1531270608053313561),(1548,13134644787616005505101),(1549,130307430326404),(1550,196268530483268),(1552,1148538315999994054),(1553,1315111018065862660),(1554,28253823080),(1555,23690420328),(1556,66527433597022),(1557,131407076188294),(1558,131407277514886),(1559,140754200223897),(1560,25233924199),(1561,69827109330975),(1563,487341179120531968354922240494395137384530),(1564,66527433597008),(1565,1148557009912316094),(1566,4686036004056255488080),(1567,1139547611433017560),(1568,1724947384947744828),(1569,140204444491992),(1570,1148557009711120574),(1571,140754200355045),(1572,77380661420850670529659086),(1573,633901773896644844117984641221),(1574,31435797993682746101497876),(1575,972894631594926228),(1576,17114800360),(1577,140204444410009),(1578,136904768757976),(1579,136904768757913),(1580,140204444491929),(1581,126457663250569),(1582,124825428261900238379860023),(1583,436900846740586518),(1584,4686035998008270037021),(1585,209463475421264),(1586,4612235510914549940284),(1587,13135149190774271000644),(1588,136905708282072),(1589,38387453493361538668879903),(1590,38387195238944505057239057),(1591,130307430326444),(1592,959366238378950809),(1593,4686035998005518393373),(1594,4686035996356855111709),(1595,3080313),(1596,8120967262),(1597,436900846740611094),(1598,139104933036248),(1599,972885831676248197),(1601,463924093771833366),(1602,609136020532996765652402487430),(1603,8302007727800557535380),(1604,196819494387791),(1605,495453140125614128),(1606,23623114769),(1607,9371954918370355814558),(1608,128101225603166),(1609,12618009843415648559126),(1610,991329),(1612,8191327264457945718919),(1613,8191327264457945768071),(1614,136904768675993),(1615,74357129229057803179778183),(1616,76473118411324070242320516),(1617,74356907868128918665224327),(1618,77380661420849021799112919),(1619,21103644591356310488466181658901839906),(1620,9445854497302006997205),(1621,8560081976655523029127),(1622,74357129229057803783684231),(1623,1153060607593439420),(1624,1130525566757953671),(1625,15385134050509878386741),(1627,1049408540555288636),(1629,1044962122512498852),(1630,1139548159779504309),(1631,138554371571901),(1632,9076798003793396162695),(1633,1121531562649387177),(1634,572025879401341022),(1635,886453928013460644046087569414),(1637,208915598884941),(1638,572025879535558750),(1639,981897982155882520),(1641,9187591054926460166291),(1642,1711437685778194461),(1643,8449626711987856973988),(1644,16040902799),(1649,3800484194429417340950),(1650,1891581670672023614),(1651,15237506058024618049574),(1654,57181114777608),(1655,13208337187768711700518),(1657,9187437930889862357145),(1660,13134550210374361849892),(1663,563016480854941732),(1664,14093884498193163231319),(1665,116010624778388),(1666,77380587633862829074251948),(1667,3514465),(1674,14093884498193632993367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc17c8ad70799 0x49630289e28163 0x2b1a098c3690bc5 0x36c1fb42438c8a) (w 0x6f2132c315077e 0x39c31844298a22 0xb4263830c8acb 0x3245938c4f005b)) (q (w 0xe9429580ee8af7 0x1ccc02f82ee8c77 0x19260bb858f004a 0x12bc355c31509ad) (w 0x16ec303892e8e67 0x1fe645a8bae8f77 0x1b523fec5751365 0x200e2958a2310c6))) (q (q (w 0x201e07b80f10dc1 0x11d633086cf08e9 0x12e2330c31507ed 0x15d417b86cf8a5a) (w 0x204e0678c029017 0x24162cd83c70819 0x23e44aa8a410799 0xb6c2fc83b2925f)) (q (w 0x104c43443b382a6 0x22ba4b4c0c9132a 0x25a41d986010de6 0x6a41098211114a) (w 0x29d44bd81bb033a 0x1c45488a3115a 0x8e42c4858300c6 0x96415282a70512)))) (q (q (q (w 0x20bc2c780c9031a 0x29d40d488688423 0xb5c1a98b3b0376 0x1d4c08e8bbd02a6) (w 0x160c0318003000e 0x63412c82a5054e 0xece417858f0192 0xf6c017836d00e1)) (q (w 0xf6e0d4851280e3 0x1d94434c3a71871 0xf6c53a88c90ecb 0x13d403883e70612) (w 0x58c16b81bb0386 0xa941518063000e 0x163c064818d04b2 0x6ea038c41f105e))) (q (q (w 0x148c53a897b0426 0xbe349802e87b7 0x842349c30909a2 0xa9c1d9869300e2) (w 0x18c0c682591666 0xf9a038c0c90006 0xd141a882eb089e 0xece18683e68423)) (q (w 0x1a4e232845f1141 0x1a4c3e2845d0fa9 0x234c31d88b68d27 0x25a62ba83f4905f) (w 0x13d453a8c291191 0x6ec0e18693034e 0xb4c16b82db0bf2 0x84402f83db02a6))))) (q (q (q (q (w 0x160c2c4817b0b1e 0x324521818f04aa 0xa9c20f841300e2 0x144a1edc2a50536) (w 0xb5c0dd81c30356 0x163c11d821100be 0x1c4064825502f6 0x266615282a7083e)) (q (w 0x234416982db0bf1 0x141c1f38b110b02 0x2334464830d089e 0x148c1a48353116a) (w 0xa2420f80c90a4e 0x144a4cdc2a5054e 0x69c10d804709e6 0x137c1c38328936f))) (q (q (w 0x32ac4db8219009e 0x16042c582ef034e 0xd1c21583b28653 0x1a4c63c44df891e) (w 0x2cac1c284de936f 0x20bc4db855b0bfa 0x8440d38cab0a26 0xa2420f84130652)) (q (w 0x25ec53a82a5054e 0x5dc14d80711336 0xb4c0a983db1332 0xca6064811305b6) (w 0x4b41a3842f0765 0xca41d9c3c50c4a 0xa6c03880c902a6 0xca61ed8113054a)))) (q (q (q (w 0x5dc06486490421 0x10be1d28c3887b7 0x137e29587210711 0x702194c11b0651) (w 0x21da312c2250236 0x107c0d38649992a 0x1c8606482530476 0x114c349855b0c01)) (q (w 0x12f417e8622905f 0xef41df880b0682 0xc41fa85cf0aea 0x215c44e80eb074a) (w 0x231c3e88877116e 0x1b5447583791852 0x5b424e86d311e6 0x1a4c162882e8b9f))) (q (q (w 0x144c0a981d30b9e 0x1c4390862509ea 0x2fcc529841f0826 0x94c11d85890b06) (w 0xca412c818902fe 0x141c21745cf8192 0x173c0ec89711192 0x624129823917e6)) (q (w 0x107c064832904b2 0x177422285428653 0x11c458d88ad1322 0xacc16a82c5115e) (w 0x27122e7c7f31152 0x18960758471057a 0x156c10d804709e5 0x245431288af0a26)))))) (q (q (q (q (q (w 0x141c2d0871d11e6 0x1f1c2e788ab1146 0x7640d38cab02a6 0x624283871512f6) (w 0x163411d8239109a 0x96445185830b12 0x1c40648a5304a6 0x104c44987f31152)) (q (w 0x11e20f83291156 0x173e23882bd1635 0x17ec1e1855d091d 0x6ea1e1c5910bf2) (w 0x14ac5e54721834e 0x1c7c417c8eb11f2 0x63c27a88a30b42 0x26660dd81c102fe))) (q (q (w 0x17c38a8a430765 0x228a08ac0c9022a 0x290c2808315167a 0x69c0d48715114a) (w 0x1c408a8999033a 0xa9414484131126 0x22a414d897b14ea 0x11c15388ad0fe6)) (q (w 0x54c20f83291156 0x11c5218494808f 0x229426f88a2822b 0x13d42ad817f031e) (w 0x22b40e0821b0376 0xa9c53a82d305ae 0x24210dc7f31152 0x94c12c858f0af6)))) (q (q (q (w 0x54c454821b0653 0x47407b8049008a 0x1c5402380c900be 0xca210dc071022a) (w 0x4740a980f71152 0x1c5402380c900be 0x173a1d9c071022a 0xb5c45681c109ea)) (q (w 0x86c45783b3054e 0x224c02481530f8e 0x17c08e884d01ee 0x45438a80470192) (w 0x16042bd421b80e2 0xb6c0e081bb16e6 0x22ac19483b385ae 0x47407b80490436))) (q (q (w 0x54c08a871500be 0x11c03880c91152 0x86e2c78bd6822b 0xca60648a5304a6) (w 0xe9c1e1828511a9 0x16042c3858b0782 0x215c46981d90af6 0xecc3b387d11192)) (q (w 0x58c0a982d305b6 0xa9c15181b50372 0xca412581770536 0x6d60388047022a) (w 0x1c40e08cab07b5 0x12540c782a5054e 0x92e02382d7031e 0x1242d6849510ed))))) (q (q (q (q (w 0x92c0d9811d05b6 0xca4064818f036a 0x7620dac071008e 0xd4c02f897b0e42) (w 0x163c11d8bbd0422 0x6d412a83b382f6 0xa8c153829b054a 0x11c03880c90652)) (q (w 0xa6c15283b2836b 0x96412a82a3054e 0xca602380710192 0x1254108c2ef0421) (w 0x63c0bb8071054e 0x6cc08e804902b6 0xece02380c90652 0x94c3cc8b350205))) (q (q (w 0x4740a980490766 0xca402380c90366 0x6ce2958c3c8207 0x227c1d9c45f1851) (w 0xecc3e443c38fa6 0x13d41e18cff112a 0x4545de83530122 0x54c0ad818f02fe)) (q (w 0xbac02f811d01ee 0x8ec023858f07ca 0xca40bb807104a6 0x32aa048c1b50192) (w 0x177434982dd1922 0x150c07b8091173a 0xbac02f8153023a 0x163c11d8c4f07ca)))) (q (q (q (w 0x1c406482530b12 0x5dc0da8115008e 0x40c1948189031e 0x225467f889e8123) (w 0x117c1d5874c8787 0xf0e1e18c291872 0xa9c0bf811501ee 0x58c27a818f036a)) (q (w 0x92c0dc811d02a6 0x32419481030122 0x3c41e143db808e 0x58c0a983db0422) (w 0x92c27a81b9023a 0x40c04882a7054a 0xca40bb817f031e 0x1c40238115036a))) (q (q (w 0x180c4f140478192 0x166c23e840c80e3 0x7f4104856a8123 0x4562b881988207) (w 0x120a0ccc40f1801 0x78429c41b58596 0x2b22104c5670ad6 0x1f8c24a4211928e)) (q (w 0x134202424b817a 0x10c20243298092 0x2b342f743c3807e 0xd6c297898687b7) (w 0x120e0b684bd0976 0x137e2db84670bd1 0x14e6070846907e9 0x5b4233846d130d))))))) (q (q (q (q (q (q (w 0x1ce0b680728af7 0x185a034c16d00d1 0x5b400045cf82da 0xf5e0b683d68003) (w 0x187230bc16d0c45 0x5b4310461d82da 0x188e0b686668c43 0x1992333c16d0cd1)) (q (w 0x5b430d466582da 0x71e0b681c68c37 0x261a334c16d1001 0x5b406c472182da) (w 0x5b60b68ca681b3 0x1d363c684131139 0x1d34208841f0f01 0x143c28888b08e9b))) (q (q (w 0x16ac2ca88509003 0x1c8417b84b8930f 0x220420c877e9333 0x26de2328a2a9337) (w 0x68a4e2c6210c45 0x20c01c86210cba 0x167c3a6899a9483 0x2a761d387689337)) (q (w 0x2ae62d3859310b5 0x68e332865b0345 0x30fa561c59300e1 0xe942b54ac7882a) (w 0x2cf62578c4c959b 0x2d6e2c985951189 0x4c004800f0e29 0x11746664b759152)))) (q (q (q (w 0x2df630b834096ef 0x944011823b0e19 0x10ac1c58cce975f 0x15642158cce977f) (w 0x181c2cc8c451562 0xa9c5ce893f06d6 0x31145df8ab09797 0x2e7449f836b0c0e)) (q (w 0x13f42174bbf854e 0x333c21a87830f0e 0x26143ba4bd586d6 0x1e2c0f8854303b2) (w 0x2f542ae82df0ee6 0xa9c5ce836b0c0e 0x2efc2c9878d127e 0x30a43c14bd59796))) (q (q (w 0x114c2158ccf0902 0x1e3427e8bd50bfa 0x2f2c5df87870b26 0x2e7449f836b0c0e) (w 0x140c1d94bbf854e 0x1dcc16286f10f0a 0x2efc165876f0f16 0x278c2408cce8767)) (q (w 0xecc3c189d5086a 0x2e7449f836b0c0e 0x2efc16286f1054e 0x333a5e5c78b0ee6) (w 0x166c4f1842b090e 0x2f661ee844a97ab 0x10ac3f68259094e 0x1e342c980710b52))))) (q (q (q (q (w 0x181c5ea87811796 0xb140fa893f06d6 0x2e743c58773177e 0x2bdc5ec4bcb854e) (w 0xa9c2d487ed04b2 0x96404b863097ab 0x1e0c21e877f054e 0x1e1c5ea878d0766)) (q (w 0x16ec3038ccf0ab2 0x2e740fa893f06d6 0x1e2c3b982c5054e 0x1de40758bcb0be6) (w 0xece5df82cb0ede 0x1dfc22f8b2115c5 0xecc21a84370f06 0x7d43bc893f01d6))) (q (q (w 0xb2c3b782a7173a 0x1e2c3b98bbf058a 0x3f461689048767 0x94412c823b0016) (w 0x181c6288bd514c6 0x2e7449f836b0b76 0xe4c61c4905854e 0x2c1a6807d175e)) (q (w 0xf743c1816b0896 0x163c11d8bdd15ee 0x16ec12887ed04b2 0x7e4164893f06d6) (w 0x1e04482878d0a06 0x2f2c2f985f50766 0xa9c5ce81f103ea 0xb1437887850596)))) (q (q (q (w 0x7c63c58773177e 0x1e12098c3670261 0x1634294852b09a2 0x70401281bc83f3) (w 0x2a405187a28727 0x17ce0bc8a4e8767 0x159a2facaf50971 0x24542a785e906ee)) (q (w 0x1fb6392870b0e3a 0x6ac482c32709dd 0x11543524a4f8b3a 0xbd45be4af588b6) (w 0x2c86287882295ef 0x2efe23880e107e9 0x13325e5c26b10a9 0x14841a484cb02de))) (q (q (w 0x10c195416f8a4a 0x13ac02684e897ab 0x2f761938c9e97b3 0x17725f1c0eb162d) (w 0x2125fbc5210a4e 0x123a601c5b108ba 0xd3c4688bf10596 0x14ac1e94bf186a6)) (q (w 0x9b446443d3852a 0x23442c98bf0981f 0x2dd444d83b708a2 0x107c21084191116) (w 0xacc1a9834f0692 0x241e2d8890688a3 0x5ba60fc26f10a9 0xf0442e4c35835e)))))) (q (q (q (q (q (w 0x1c82626c59714da 0x164c2fc4c818a66 0xc3c3b84c918c16 0x23345728bf6992f) (w 0xc5419b4c9f83a6 0x1f3e0ac87ce994f 0x17e265ac167008d 0x307c4644cb98b32)) (q (w 0x315c03c8b74983f 0x334607483f49993 0x2b92622c5991889 0x47250cc2891432) (w 0x133266dc0f10172 0x75c0e988b512e2 0x6620e9c5250a42 0xf043a941998782))) (q (q (w 0x2c741f341d7887a 0x78c0f484ba92e3 0x149c2cd8ca4963b 0x164c4d34ca58a46) (w 0x33761058720934f 0xc7618e80ed15f1 0x2be60c286550cc9 0x337e1fe85630e65)) (q (w 0x328a670c58304a1 0x199c3814ca3809a 0x33a6026832c8e07 0x172a675c54d0e41) (w 0xab44684cf18b62 0x11441db83151922 0x22fc454888b1136 0x332462b841f0832)))) (q (q (q (w 0xd4c1a783490a4e 0xd262d685230a4a 0x1d0c360831507f1 0x152422e80e71a2a) (w 0x164c2cb88d11136 0x114637384b886a7 0x14ac25782f9011e 0x22d427f83150a92)) (q (w 0x18240b788bf11a2 0x222c20a889b142a 0x20f20b7c5ad0836 0x22a25e5cc9f1796) (w 0x226c1a980e702de 0x169c2ca8597117e 0xc54085416f9796 0x5bc42a435385f2))) (q (q (w 0x2dda0b7c3490f16 0x71445a43498a92 0x16c461a83a509fe 0x148c03c88bf0a92) (w 0x22a430588d10a4a 0x5bc30888cd0c2a 0x1e445f83491136 0x184446888a9119a)) (q (w 0x1494291860b0c2a 0x26d4355416f82de 0x128410886d30ade 0x11742a483a509fe) (w 0x14965fe86d4838b 0x188666386210cb9 0x1bea32ecb2102dd 0xc543b883a50c5a))))) (q (q (q (q (w 0x1bb425c4b2188ba 0x332618683e0986b 0x26d461b8a8711a1 0xedc51786b111e6) (w 0x2dcc44d888b062a 0x5bc27a8527185e 0x2fc46484c37895e 0x148e291852711a2)) (q (w 0x14ac5f8c3a51879 0x22fc0b784f519eb 0x33ee159890699ef 0x1aaa33ac6750f9d) (w 0x1bdc3e7c8d90aea 0x117468a87430d82 0x33fe232821099fb 0x164c44d8b2111a1))) (q (q (w 0x197445f8c37185e 0x2c860b78511116a 0x222c24e82f90a49 0x3124291845314c6) (w 0xd3c29388d10b26 0x144445a865d09ea 0x2c843c58bcb092e 0x1e2c5e58cf502de)) (q (w 0x197445f84f51642 0x148e0b78511116a 0x15242d88c410bd5 0x148c0b388a88a4b) (w 0x222c05183529643 0x2b0421e87af1136 0x2fdc2ed82ab107a 0x148429388cd193e)))) (q (q (q (w 0x22d432e88bf09ea 0x148c454816f0a22 0x1142051cb210f16 0x215418a82f918ba) (w 0x2b4c229889b1116 0x149c2c98c49194a 0x22fc25784f5069e 0x14ac29188a90cba)) (q (w 0x5bc28888b50146 0xd4e12e8906869f 0x215437c86750e8a 0x13d4531889b0e66) (w 0x22a40b78511116a 0x197445f85490a46 0x1146051834f11a2 0x114444582f917a5))) (q (q (w 0x14ac1a788d10b62 0x144445a84af0146 0x197445f816f09ea 0x33dc45a40a39046) (w 0x182c468816f0a22 0x184446686151152 0x28e32e80a31046 0x5be25c8673066d)) (q (w 0xd3e297852d0e41 0x1724228ca33145d 0x148e4ec8ac88a43 0x1d0c2ba86f70d55) (w 0xc542a48ac90a46 0x197617c83d08a4f 0x19d63c580a3183d 0x1e2e25e8c230971)))))))) (q (q (q (q (q (q (q (w 0x154e23085530bd1 0x185a3d7c2970e41 0x172a06dc0db01ca 0x2b22072c5b5051a) (w 0xbe43f4488b8b62 0x7842b3489b895e 0x71c32c41e18ad6 0x1c7c47c8cca916b)) (q (w 0x233630685fc917f 0xdde1bb837b066d 0x24ba45ac8b50349 0x67467748d1876e) (w 0x22a40b38674925f 0x21540518c0e9153 0x15bc26c483d907a 0x27662a48ac910ab))) (q (q (w 0xc72590c0ed0c39 0x31c08e431d8342 0x2f4e17c887a9797 0x1d925fbc0430819) (w 0x19d405188c902c6 0x2bc30e46759152 0x232428181d28ecb 0x208c33a84f50146)) (q (w 0x181455840a3907a 0xfcc1be896483a7 0xb2c3dd467588da 0x208e2da85ca8f77) (w 0x20f60a681610f8d 0x22a617d831116f9 0x1e4213ec27d0e25 0x23263bb878f03e2)))) (q (q (q (w 0x21343ce8605137d 0xbd41a049bf8b76 0x2dee2dc8b7a981f 0x17b203bc077009d) (w 0x12c260fc5b904f2 0x308e18883150d42 0x1742258c4b10e25 0xf3261bc5b5051e)) (q (w 0x110c3d64c0f981e 0xc5c4544c41914e 0x5543c948a985ea 0x179c2a484b0993f) (w 0x179e0b388ae8963 0x762162c0a30589 0x28c49341d98146 0x1f5e05187d6924f))) (q (q (w 0xa7a391c0a30e45 0x28c4f6429f8146 0x29d60518a7493db 0xa825a4c0a31691) (w 0x28c00442a18146 0x2676051899c8013 0x4a007c0a3001d 0x28c5f240138146)) (q (w 0xa06051828097cb 0x17ca4bdc0a312f5 0x1eec41c40a38146 0x9f22f9c7bd1086) (w 0x98c3894235846a 0x1e0c0ac876e84fb 0x59c3d347bb9276 0x2438b4ca582b6))))) (q (q (q (q (w 0x218c57885d299df 0x1a0e30d868295e3 0x5b439082b508e9 0x11d62f98840856b) (w 0x2e242e981e30309 0x2ffa2f9c8f90a56 0x23e45784cf582fe 0x2ce438f809715e3)) (q (w 0x33de3c7852b0b42 0x2944318cf50f39 0x168459c871f012e 0x33dc25b8859143e) (w 0x216a67accf704de 0x91c2e94cf784de 0x9bc13687769a13 0x1de45228b389a17))) (q (q (w 0x33d667a8d0b1a1b 0x1f4a685c26d0ef1 0x2bd432a85f302a6 0x25541e6830105fe) (w 0xde41db85a10e3e 0x1c7a687ccf5047e 0x2bc629585a115e2 0x343e67a8d0f1275)) (q (w 0x14ac5c48d090be5 0x9b442c45f391f2 0x2bd432a85f31082 0x25541e6830105fe) (w 0xde41db85a10e3e 0x28ba180cb391a1e 0xc043dd45f392aa 0x2bc2180ccf5020a)))) (q (q (q (w 0x59c4564d09812e 0x342659c8d091a1f 0x26a465280ad1671 0x24c43304d1188be) (w 0x344e13687169263 0xc0422f8d091a21 0x7e42e9430199ea 0x294c0c7828904aa)) (q (w 0x2945d241f98f0a 0x33d645c878f14a6 0x20f43d381590f25 0x1a0a3c9c7bb014a) (w 0x22a41fb4d098b6a 0xbcc0fc80e10136 0x23e447983cd1736 0x168438f871d12aa))) (q (q (w 0x11a404b8037076e 0xc0404b8cf50f26 0x7e659c842f006e 0x7e43bb826d1a19) (w 0x4c0078cee8f27 0x1e4c1378a449153 0x1cb20fccb3903f2 0x1c7c1e688f905e6)) (q (w 0x2ccc14485a11382 0x228c456818f14a6 0x25c0b383b7085e 0x1e4e0568ca48e5b) (w 0x17c0d849c19352 0x33be13686e49737 0x33d60088007001a 0xc04396842f1381)))))) (q (q (q (q (q (w 0x216a0fcc1f9006e 0x1b92180c84304da 0x1cb60088007001a 0x1efa0fcc1f91671) (w 0x34363ce89c1829a 0x171446480a504de 0x34440548d0a9a23 0x345e1388d0a9a23)) (q (w 0x7e422f8d111671 0x2944df8a449a23 0x26fe2e288c904de 0x2b43c181610ed9) (w 0x2a124dfc9bf0152 0x1efc0708a4580ae 0x21340b481590eae 0xedc2e288c904de))) (q (q (w 0x7e468889bf1a2e 0x34460a687b4937f 0xfac3498b39014a 0x2940b087b49a33) (w 0x1ac1b04d1b8f22 0x22bc68d8b3886c3 0x26fe4df87911a32 0x342e2e28d0b1191)) (q (w 0x34663e4814d0f51 0x25ea68dc26f1055 0x96412987d70472 0x1ef23ebc2a717e6) (w 0x9b46864d1d82a6 0xdc3eb8d1d015a 0x117c0fc89bf012e 0x13840dd4b399672)))) (q (q (q (w 0x8a40c489c30abe 0x27542a185f70392 0x59c08b844b069a 0x1f5c5ce80c106d6) (w 0x181c2dd82a7127e 0x347e0b3884c89c3 0x159a4d4c9a904da 0x54c4b9435b86b6)) (q (w 0x25ec16282de92e7 0x13844c28bf30de2 0xdc4d48607054e 0x7e422983cb1672) (w 0x54c34941f9937e 0x7e455285e689c3 0xb3c0ec41f9937e 0x20ac05487788bcf))) (q (q (w 0x26fe01c8cc69353 0x20d259cc50d1975 0x1d5a65dc7830152 0xc5c1fb4cc78756) (w 0x348e25784bc9a43 0x28c43b680ad0eed 0x349605487849463 0x1e9a690c0ed1a41)) (q (w 0x1d2a0aec15d193e 0x1e3a64fcc390756 0x34a642c8d2784de 0x2ce2695c1611099) (w 0x12bc0b74b39831e 0x9b44264d2d862a 0x34c60ac87be9a5f 0x2c5a4fcc9f907a1))))) (q (q (q (q (w 0x7e46144d3381c2 0x4c00780149a6b 0x2aec3bc4d378012 0x34e60fc8b169577) (w 0x21343bc80e11a61 0x12ea69ccd351a72 0x2f8c3dd4d3b82fe 0x34d40fc8d3904de)) (q (w 0x2c5c075893a97c7 0x34e615085de962f 0x34d45f18b171a3d 0x16cc35441f983f2) (w 0x2a860758aa08d53 0x11746144b1790b6 0x347e515874a97c7 0x1dba5f1cbe303f1))) (q (q (w 0x346c3bb4d35829a 0x34f6698884c9a37 0x11c469fc7bb04de 0x2ca26a0c1f917c6) (w 0x9bc3dd8b2981d6 0x34fe5f18d3e9a87 0x1de2586c2a71619 0x350c6a08d3f1a66)) (q (w 0x303a5f1cbe303f2 0x6741344c0f8c2e 0x2ac04e8c0e9a67 0x24ec594884c981f) (w 0x25ca594c1671852 0x2ca40fc49939326 0x6ea0fccd4117c6 0x25ec594c1a700be)))) (q (q (q (w 0x2bde17d8af697c7 0x26e04d80a70c2d 0x6fa053c5510bd5 0x5c269fc1ab0a1a) (w 0x2b40ae41718cee 0x2bdc30b817082bb 0x229a0b8c2fb05f2 0x17a43e6845d02b2)) (q (w 0x1c7447989150c4a 0x7e428d851f0b42 0x12e233bc1f910a6 0x2a4c3eb4d4185f2) (w 0x255447c8b8d1196 0x20841db85a10e3e 0x7e433b88cf1076 0x1b1c11988528cef))) (q (q (w 0xedc28f85a10e3e 0x7e60fc86770a3a 0x19de50982951601 0x2c063308951167d) (w 0x1d3e287874f09dd 0x350e2778af309d5 0x35163d880a50f19 0x1f9c49489510cc1)) (q (w 0x20743304d479072 0x182240ec52b095e 0x14442d54d498a22 0xbe01784d29a97) (w 0x1e42269ca4b0ad5 0x1e0a525c7b5014a 0x1dc26a6c7a7014a 0x28cc54c4d4f92a2))))))) (q (q (q (q (q (q (w 0x1d1c2f64d51945e 0x7a43414d538d8a 0x241c33c84dc8d07 0x12b451a4d558a92) (w 0x355e26d8a358ade 0x28526accacf0ee1 0x205c41c4d5b8a1e 0x29fa40bcac90bd2)) (q (w 0x5343e8418b8316 0x357e0a9878c9abb 0x4a60ec8a290251 0x1f42649c0eb1925) (w 0x15440d24d619206 0x28ba0d2c2690bd6 0x24c45174d6394aa 0x29143b34931876e))) (q (q (w 0x3514075878d1acb 0x584499816702d2 0x25326b3c3b71156 0x253c3e885bb13aa) (w 0x114c22e845f11aa 0x359c15384b718f6 0x357c3e8494d91a6 0x303a6b3c0eb01ce)) (q (w 0x54c3e84d699a42 0x22ac6b6c8fb1ad7 0x1d9a6b7c3b702ce 0x5a46b24d7180ae) (w 0xedc6b2c1611a8a 0xf3a6b9c1f90f1a 0x5346a28d7594aa 0x22ac63d845f0fa2)))) (q (q (q (w 0x7e41db8d6f1ae6 0x359e0fc88571ace 0x76257fc54915fd 0xa841078b2d14fe) (w 0x83e0df81c3041a 0x173253fc0e915ed 0x33842d4445188a2 0xedc22886150512)) (q (w 0x316442d85b10842 0x11440bf862a88a3 0x15bc61a445190b2 0x14ac5178d510d6e) (w 0x1f4a61ac3b705f2 0x23cc48a862502aa 0xedc04b83d10d62 0x160c49185a89aa3))) (q (q (w 0x2d3c46b8d5104aa 0x316424b84b7186a 0x248c50a4d518842 0x1cac6b7c8c30a1e) (w 0x18ac0aa8b4d1ae7 0x125c2288d5102fe 0x29cc54c44519ace 0x2d362878c5094e7)) (q (w 0x1b726a8c1191375 0x22b26bbc06300be 0xedc2288c351ac6 0x7dc1b4854488a3) (w 0x2ccc26784cd03ef 0x358e0c7851114a6 0x21440ce83151aad 0x17c4da8d3f037e))))) (q (q (q (q (w 0x3141e786e50d62 0x63c5218d63012e 0x355e1db884f0a22 0xf3a634c42118d1) (w 0x116c4aa88f31ad2 0x258436a86d308aa 0x303a6b4c3b70946 0x23e41e785cd0b66)) (q (w 0x1b54188831712aa 0x228c1d284a31ad2 0xa242c187a918d2 0xedc12c82551ac6) (w 0x31a64eb893a981f 0x28042664d799176 0x2ab42bf84cf1af7 0x125c62c8d790a22))) (q (q (w 0x35d44514aad8796 0x300c49d4d75876e 0x24bc4624d7993ae 0x1b8402f8d3f037e) (w 0x24bc2888c50925f 0xf3c35889b5146a 0x2ab46ba85111af2 0x303c04b80b7018a)) (q (w 0x56c6ab8379076e 0x1f22497cd6708a2 0x316445d89d702aa 0xc544008c50946b) (w 0x300c45d83a51ad2 0x63c3d48a351146 0xde40ad8d57125e 0x1c8a497c4511ace)))) (q (q (q (w 0x1ac44da84db095a 0x34fc4618315079e 0x358c04b80c50dba 0x290c6bb81bf033a) (w 0x24bc45c8511031e 0x11466b383b708a2 0x1f2a497c61d15e9 0x108461f4a3593ae)) (q (w 0xcdc2b184b8955b 0x96261fc733181f 0x35641e84d3f854e 0x214451f8d57862a) (w 0x5543e54d59876e 0x35a618a877082ab 0x5566ac862502aa 0x20542578315187d))) (q (q (w 0x1a6c376815516b6 0x1adc47989b5122a 0x2ab42ca83cf0d62 0x31f20aac3b718b2) (w 0xa9c6704d758232 0x29fa69fcd3f1aea 0x236c330833708aa 0xedc690831511b2)) (q (w 0x29fe2878a6a91b7 0x12f2583cc1d160d 0xedc3f8c4af0fe2 0x18445834c1d85f2) (w 0x359c1db82f9054e 0x150c5f74d7588a2 0x255c5174bef89da 0x231454188a49aef)))))) (q (q (q (q (q (w 0xf444aa86d514fe 0x2fbc1db82f9167a 0x54c3e54a7f82aa 0x214445289031af3) (w 0x29fc2ca83b7167a 0x35d404b824f02aa 0x114469f818902fe 0xb3c61d41559ace)) (q (w 0x2fbc4b082a108a6 0x29aa167c2ad1176 0x1f2416783151002 0x2ab445183b71206) (w 0x2752167c18902ee 0xab445149618c1e 0xc5433f824f12c2 0x164c2ca88bb1162))) (q (q (w 0x34fc0aa884f059e 0x5562288d67076e 0x83e0c789af041d 0x18c02f82f11941) (w 0x14440c78a43041e 0x11446b383cb02aa 0x1af4131890682ab 0x83e4da89150e26)) (q (w 0x1b142d886630f1d 0x1dc437a86fb0d8e 0xbe46ab42cf895e 0xa9455d4451876e) (w 0x28d4461467f9ab2 0x1c4c18a82ce8e27 0x954118867f02b2 0x2cc2167c3b704b2)))) (q (q (q (w 0x1d8c35b80570d36 0x1c4c17c815707a2 0x356422883b70f0e 0xb3e0aa82cf012e) (w 0x2af40a7c14f0f51 0x198c3e486bf12aa 0x22c43c2831513ae 0xedc167884f1172)) (q (w 0x6740df42cf82aa 0x1c4e30a8a148cff 0x359c16789618a1e 0x198408383d0859f) (w 0x1b9c37788f30d72 0x12bc18a84b90bea 0x18242878a1f10a2 0x216451f885b0ef2))) (q (q (w 0x39c40e4107876e 0x1e4446b8815118a 0xb4c03f45f5876e 0x96412a8589094e) (w 0x15c3b144a79886 0x1e1c0738169021e 0x198c48e87ba946b 0x19144798a35062a)) (q (w 0x25c1e886bb0d62 0x129e24b83b7094e 0x23ac34d86f9187d 0x129a53fc6bf0d86) (w 0x258408385f505f2 0x2af40b087a8820f 0x200433086bf12aa 0x1e1430480e7094f))))) (q (q (q (q (w 0xb3c083884f1176 0x41e0aa8d67076e 0x2134428854919f9 0x254439942cf90b2) (w 0x229407385490cc2 0x152413f49518f06 0x230c07384af062a 0x2544601845d0f1e)) (q (w 0x300c4514951876e 0x254616789511172 0x287c42883a51a59 0x2cc642c8a3f109a) (w 0x2cf61d2852b02dd 0x108c59889bb0be9 0x17d64a883cb07d6 0x17d4598c9bb1175))) (q (q (w 0x108c2d5850f12a2 0x359c1f583cb020e 0x14ac5d8410782aa 0x1ae439c86b70dda) (w 0x17d61db82f907a2 0x17d446b84511185 0x338414485950b26 0x41c2c18255012e)) (q (w 0x159445844519ace 0x25c42787850beb 0x160c2ca825508a2 0x41e0aa8d67020e) (w 0x1e1a228c62b10b1 0x39c6b94c1d983a 0x359c228862b0f1e 0x125c083817f02aa)))) (q (q (q (w 0x1f24052814e88a3 0x1c4c458414f93ae 0x53e0a785651002 0x53c45d84a70c11) (w 0x213c45c878501ce 0x5546b383b708a2 0xedc3f88850829f 0xa943d5445185f2)) (q (w 0x129e04b80a512f2 0xd040b6865f0349 0xc4423385370a6a 0x348433188e5097e) (w 0x292447989150dda 0x1aec35886b70aee 0x16c425383d11346 0x3074073872b16b6))) (q (q (w 0x5fc1bc83b708a2 0x1caa0d2c2f90b2a 0x21643c788c301ce 0x6962ca817f034a) (w 0x143c4a8862b129d 0x7e40d285ab0b52 0x108c083817f1ace 0x5541e583eb029e)) (q (w 0x228c6018b30820f 0x108c083884f1172 0x359c1f583cb029e 0xac4583410782aa) (w 0x337a0a7c0971576 0x1ac435b89b50d36 0x53c0d2c0e307a2 0x356c42884af062a))))))))) (q (q (q (q (q (q (q (q (w 0x53e17c83b70c1e 0x714428850f130d 0x108c42686fd10b6 0x53e1f583cb029e) (w 0x1eaa228c1590f95 0x25c0528b070562 0x1aec3228a34894f 0xedc3c384a707a2)) (q (w 0x129e3078d5b05f2 0xedc04b82a7160d 0xedc0d2860f05f2 0x129c18a84af05f2) (w 0x330a0d2cd6702aa 0x17cc35f44a78b2a 0x39c22e86b28a6b 0xedc4528787118a))) (q (q (w 0x1e0c0e287908aef 0x182453f86628c13 0x129c2bb84af062a 0x53c0d284230dfa) (w 0xedc1f583cb05f2 0x53e08381551ace 0x1ea45c582b11615 0x17d20d2c097014a)) (q (w 0x6960d2860f1ab6 0xc54293856f04fd 0x22ec458845d0a92 0x108c45186fd094e) (w 0x213c3c280e7034a 0xfac1e58107029e 0x2802083c1551ace 0x53e26784cd0056)))) (q (q (q (w 0x15fc0d2c6150b4d 0x63c2888d63029e 0x53c12a45778796 0x15da2fac57f0b06) (w 0x16ac2d384230c1e 0x41c288818f0bea 0x5546b383eb0796 0x8e40c481d8820f)) (q (w 0x29720aac25304b2 0xe6622d83990636 0x13622bbc60b1189 0x3202304c54d033e) (w 0xa9c128465f8a62 0xea40b287548d67 0x20e43f384af02de 0x315a0b2ca3d106e))) (q (q (w 0x20d429581650a1e 0x59641b81f9107e 0x143c41c83a511b5 0x2b32389c1f9107e) (w 0x8340d880790a8e 0x6c60df81c3043a 0x6740d58b3f1071 0x2c20d8c1bf0362)) (q (w 0x2c60288065148e 0x20fc315817f0361 0x1c4c38589b503f2 0x1ac447986b70d36) (w 0xde441583b7145e 0x2c608387770162 0x1bb405884ad1701 0x1ddc0b28a2f0d6e))))) (q (q (q (q (w 0x41c51e8837076e 0x143c40e88388163 0x6c6591874e82cb 0x20e43f38afb0cc1) (w 0x2c040bf867e841b 0x20e233fc3b70e56 0x39c0b2867f12c2 0x7e441f88411056)) (q (w 0x83233fc107076e 0x20d433f805112c2 0x28f441580b101ce 0x7e441f8841106e) (w 0x210a106c3b7020e 0x19fe601842313ea 0x39c0b2820d092e 0x20dc51e80b1020a))) (q (q (w 0x20fc1db83eb0796 0x41c420882b03f2 0x5962888c568163 0x20d46018c511085) (w 0x2104415877702ca 0x41c41f80b10a22 0x5343cd420d83f2 0x1afc4aa8abd0e27)) (q (w 0x18546ad88390cc2 0x352442189d70f7a 0x20fc0588841076e 0x20ac10680e703f2) (w 0x19fc41a472b820e 0x144410681050e56 0x20fc1f583cb0162 0x41c420882b03f2)))) (q (q (q (w 0x83658283cc8163 0x1ef433fc2cb00fd 0x1dc456783cc8e57 0x210c2888837147a) (w 0xedc2108c590b5a 0x183c6ad87e71072 0x12bc6078d468fe3 0x20e41db8837147a)) (q (w 0x15bc06b481d8fce 0x39c19d85490d56 0x1d1c40e8d491086 0x1b14475869b0df2) (w 0x39c33186bf0d86 0x20e43f387f10eee 0x20ac1db860f1ab6 0x7e4083883f0162))) (q (q (w 0x1fc63088d5a81af 0x14d61db853511b1 0x20e240ec56f0905 0x2c422e85350fe2) (w 0x35c41a81f9107e 0x1a5a29ac107106e 0x1f9c1d283fd0be6 0x14d442186031ab6)) (q (w 0x7e441f80b1076e 0x41c41b80d7106a 0x23cc3698a828a6b 0x2a1c3f887e692a3) (w 0x254442181f9107e 0x14d428889a71086 0x20d405881f9107e 0x1e6a058c10701ae)))))) (q (q (q (q (q (w 0xc2c4f640d78556 0x63c2fa85a68a6b 0x2cec63f49618a22 0x15642cc81249347) (w 0x2806215844a824b 0x28d65298b2d029d 0x3382106c2f90419 0x15c56c4a47831e)) (q (w 0x2a1e08c87d694ff 0x1cae229845f0e55 0x9fa567c09701c5 0x2df256cc46d0636) (w 0x15fc2674afb862e 0x2c163758d3a9603 0x1af2585c69707f9 0x5fc1c4405b80b6))) (q (q (w 0xe9418a89f89663 0x236a4fcc3b705f2 0x1ac435b88f30d36 0x2a7c0b685ea91b7) (w 0x119c39788d10e8e 0x23c35f86c508da 0x15243308527062a 0x17aa468c5b1076e)) (q (w 0x26d448a84dd04ce 0x3a457b83d10d62 0xc54468846d08ce 0x16c41db85490a4e) (w 0x2a7e0b388aa87a3 0x31a44574b3b83f2 0x2cec30a884d0c16 0x3b40ae83d09677)))) (q (q (q (w 0x5764eb837911a2 0xd721e8c9d71271 0x215a1aec549062a 0x24e63c688d184d6) (w 0x7b25c0c1f90162 0x2cec5c041ed8152 0x2a9c3c14b818c2a 0x2cec0588b811717)) (q (w 0x2e0614a8aea9677 0x234a0f6c0e103d9 0x2cee0fc8b3b1246 0x35b2607c45f1ad5) (w 0x7e43c68b3b076e 0x30fe0fc8d5e983b 0x31a63e880eb10ad 0x23440fc8c1d187e))) (q (q (w 0x236260ec1f90162 0x29ba4c7c3a5131e 0xedc2d88d150ac6 0x1de43ef8790987f) (w 0x2a963058aa498ff 0x245436a8c3f0931 0xedc1e786b112aa 0x2b40ad8992987f)) (q (w 0x2c5c4c9cc7b187e 0x182c0588aa518f6 0x2c463f8b3b183a 0x2a9660e860b1676) (w 0xc5446c856f045d 0x152422e822f8a4e 0x25540b883cc962f 0x3a418884990daa))))) (q (q (q (q (w 0x254447283f31a42 0xde41db83a5162e 0x1eca0b8c23308ba 0x1e3c22e815b1436) (w 0x7e41db8aa5129e 0x30fa4a8cb3b0162 0x2a45338aa588ba 0x2c430589510c32)) (q (w 0xf3a4a8cc1d1676 0x2a7c3c64a679296 0x215c0a98d60953f 0x2a7e1db878d153e) (w 0x7e44684b3b83f2 0x16b259dc0b11676 0x14442d34c1d8a1e 0x14442c985a4987f))) (q (q (w 0x16963c284230f22 0x1e7232dc65b15e9 0x9ac4284c7b84d6 0x1d3e2ca874e98ff) (w 0x32063c88c57115d 0x1e123efc7df0ef1 0x1444400884f02ba 0x5744524ca18162)) (q (w 0x1db20aecc57059e 0x275c3b78ab3029a 0x32846ad815d0ef2 0x2c44a88b3b186a) (w 0x14442d6415d8b62 0x1e1462c88ba859f 0x3202559c5111146 0x57455985a70b26)))) (q (q (q (w 0x57661a8b3b12a2 0x2c43ef845d1325 0x284c68c47df82ba 0xedc4c788db08be) (w 0x20042d34993874a 0x22ec2c9884f1326 0x30d43ef83790162 0x20064a88b3b02ba)) (q (w 0x236c22f8a1312e5 0x2ae45ad83a5131e 0x169440085110b4e 0x2c41db83eb0796) (w 0xde461a8b3b12a2 0x5763ef815d092e 0x34322d2c26b109d 0x9ac1db8b8103da))) (q (q (w 0x2ae20f6c0b102ba 0x7b42d2851104d6 0x30d459d89510162 0x1444427415d82ba) (w 0x16966ad88c283db 0x59c456817110b1 0x5c60ae80b10f1e 0x2c40b8815d0c31)) (q (w 0x2b44fc85a482e3 0x3164456815b0f66 0x169430c878e8b4b 0x235c2c98c3f1172) (w 0x5744a88b3b02e2 0x56c3d8415d8162 0x169622f891282e3 0x5760ae86111675))))))) (q (q (q (q (q (q (w 0x8ba3efcaf30ad1 0x356c428422f8a92 0x236e4aa83cc9003 0x2cfc494854d1481) (w 0x12bc49888db0dea 0x2bc18a83b705f2 0xff42b189288a9b 0x38c46d86970dea)) (q (w 0x1c2071c2f9095e 0x288439984530a8e 0xbe446d86bf0dea 0x1c618a8593076e) (w 0x213246dcc050acd 0x15340b2c84f02ca 0x153407181648a9b 0x200418a8379076e))) (q (q (w 0xedc58b41658ef2 0x244e6ad88510a9b 0x23644df839b0cb5 0x1a5c35f86f5066e) (w 0x12bc49882f90be6 0x21444278315076e 0xde44898ab90a22 0x2c40ae81651ab6)) (q (w 0xe6e0ad87b482cb 0x247435f89551426 0x30fc2c981530faa 0x1c455045f3876e) (w 0x2b42d240719262 0x56c0a987a90f92 0xc542a685f300e2 0x1c60b280b102ba)))) (q (q (q (w 0x284c2a6c15b0f55 0x117c1fa86bf12aa 0x1c40a985ff0f96 0x5746ad80b1076e) (w 0x26ec58b879080e3 0xf2c03887870846 0x5746ad83b707d6 0x3ac3184071892e)) (q (w 0x28c40ac876f0b4b 0x356c3c380b1047e 0x1c43c1816102ba 0x59c3e345f382ca) (w 0x16922ffc93101d6 0x17fc3d487c9015a 0x16943e345ff82a6 0x315c3d38153015a))) (q (q (w 0x17cc05885ff0a22 0x17cc0ad816500e2 0x16960b388a482cb 0x1c40ae8d5b02ca) (w 0xedc50d40718be6 0x3844e0416588ba 0x2a40b2879d15c6 0x216a2f9c26b08ba)) (q (w 0x9ac2f984230dfa 0x125c08283eb0796 0x2c413580708be7 0xedc57083f28bff) (w 0x34c232dc3150152 0x17fc426865b08e2 0x196e03880b10be6 0xc5407181ed1571))))) (q (q (q (q (w 0x196c40080a9076e 0x57403885ff1002 0x228a038c0370162 0x1262071c8a5188e) (w 0x1bc416241ed9aee 0x2ac232dc5fb0bff 0x1e5c22582c50856 0x24b428a86f102b6)) (q (w 0x1bc655685a709da 0x112c1a6842b1891 0x20062dd84ed125a 0x2ab4400812f0de1) (w 0x17e41c58ab08de3 0xbe458348018b76 0x117c07586b49227 0x20ac23a8835106e))) (q (q (w 0x112c08c842b04b2 0x142c5f781f502b6 0x13b449686f109aa 0x10842f285c512de) (w 0xf2c4d3859318fa 0xb8e1718af688eb 0x2eaa35ac4230b51 0x117447286c50e8e)) (q (w 0x23966ad80368de3 0x1eb40568631117a 0x2546038861102b6 0x20ec1538a8708e9) (w 0x1bc4467895108eb 0x1bc6038861118fa 0x1ad22f9c5f30f11 0x18441f583cb0de2)))) (q (q (q (w 0x56c3d646b5892e 0x2c5c45e46f1815a 0x52445949518a16 0xedc2d386f112a2) (w 0x17cc308851d0a32 0xbe456745f380e2 0xedc4a888b31226 0x214a378c51d0a32)) (q (w 0x1bc42d3491381ce 0x18442f9883b054e 0x30fc01b45f380e2 0x25460a488b30de3) (w 0xedc0ad87ad015a 0x1c4308851d0a32 0x244c3c48c7d08ea 0x184435a85f3119e))) (q (q (w 0xedc4a8447580e2 0x2a4308851d0a32 0x2c322f9caad0f12 0x1ad604b80a51882) (w 0x52445989611041 0x14641db83cb0d6a 0x2ab43c486110a3a 0x17cc41d4149914e)) (q (w 0x1c423a88a70292 0x136413385f08293 0x1afc37a874107ea 0xa9c549897888eb) (w 0x11d44aa8cb31076 0x146c28f83b708ba 0x22f42c988cf0a3a 0x2b4223ac8530b2a)))))) (q (q (q (q (q (w 0x5643e68471057a 0x229c0b3878901ce 0x164c467885308ea 0x1c428f851b0292) (w 0x1c427a8a6a80e3 0x11d628280708293 0x13664528c570f0d 0x258441c81650a99)) (q (w 0x2d6c3c388b1103e 0x13fc30885950796 0x59623a814900e2 0x13d40b284ff09b1) (w 0x5960a4859500e2 0xa9c128818f103d 0x21442c1826b1072 0x13fc2ca88b10b2a))) (q (q (w 0x1c40a4816508ea 0x15442a7881c80e3 0x5265bd85ef0bda 0x1c40fc8b3b1049) (w 0x25541d5894882cb 0x141445b447588be 0x147e0388a9e89b3 0x17c64d7897b0381)) (q (w 0x228a2f9c55b1889 0x28c0de46b58a06 0x26140c7818b12f6 0x142428f418b8966) (w 0x14240fc416582ca 0x1c40b288c70a3f 0x26d448a89d882cb 0x1f3627e81f88f5b)))) (q (q (q (w 0x1a609a806b00d1 0x2532035c8d102c9 0x1c40b285c501ce 0xb142f94165916e) (w 0x17822f9cb490552 0x1ac41f481d8a86 0x39c0708d3c80d7 0x2086138882a903f)) (q (w 0x22c23f0c26b0fc1 0x1c403548d189fa 0x63c51a406b8a3e 0xa9c27a81651227) (w 0x209459d83cb00d6 0x1c442b8071118e 0x1c6137884e80d7 0x179a035c51f00d5))) (q (q (w 0x157c4fd4165859a 0x152c67542cd9002 0x2d606180b48bcf 0x75a4a6c597158d) (w 0x141440541d7881e 0x6d630681b49017 0xf5a4a8c41319b5 0xef429c43d785ce)) (q (w 0x264e2088c4c8a73 0x552094c29f0251 0xba4611415597e6 0xba628c865e853f) (w 0x62a1a7c519069d 0x146c2f3418b8a1a 0x2162d880848bcf 0x149a1e9c0ad07a5))))) (q (q (q (q (w 0x13fc117452789fe 0x197e2828802845f 0x27f2241cb9f0905 0x7d463748038562) (w 0x17842c783e70992 0x96422382530b12 0x16b2158c2b1019a 0x16041f083691896)) (q (w 0x15f421e85db0836 0x1cca4d7c60f15a6 0x147414f473389f6 0x147607088fa853f) (w 0x25ba4e0c50315e1 0x1c0c2ab49d996de 0x142c2ac8a168aaf 0x13dc46247038966))) (q (q (w 0x285e150815493f3 0xa861508b6703b1 0x177a468c50311a1 0x140c3fb45858b0a) (w 0x28d63078ca89437 0x24b2269c4d30941 0x1d44486492d8be6 0xdf466e47518b76)) (q (w 0x14ec18284d086fb 0x79c0ee856c9483 0x10dc222873e83bb 0x24542a3896a83cf) (w 0xc3c369849111e6 0x2a1e22e8a5d0942 0x215a54fc39d0acd 0x2a7a550c0370fe2)))) (q (q (q (w 0x2a7e26f83410a5a 0x19a41de880b0d49 0x20845504aad87ea 0x2a8613788218ef2) (w 0x20fa559c26b1041 0xdc5508ab30fe2 0x1ddc136878c9543 0x1dd2410c8211542)) (q (w 0x1dd655088210fe2 0xd54007801305d5 0x2bea1aac309060a 0x208619f833d05ee) (w 0xb9617282e707e5 0x1ef2347c68f0605 0x39c5444aa182b2 0x2ace6ad88289513))) (q (q (w 0x123e1a18347091d 0x2ae621b84451151 0xde42e786390165 0x173e1df8cd08167) (w 0xc94279838f009d 0x18e61868c00864b 0x2ba2567c26d1091 0x15d44b84ad18a52)) (q (w 0x9bc4644971876a 0x2b8e0c4825095c3 0xb42578c0510101 0x31f257bc1c9039a) (w 0x39c3b74afb883e 0x30fc4074b0781d6 0x250e4a188ee9677 0x1e425b3cb8f0711)))))))) (q (q (q (q (q (q (q (w 0x2e0642d8b6f84d6 0x2fe25c7c22d0ed5 0xb1c10a836f06ca 0x7642a181b905be) (w 0x16f4571825112f6 0x2fcc43385e30b12 0xb1e15389d50b4e 0x94c0e485891a09)) (q (w 0x16a422283dd142e 0xa9c27889d5058e 0x161c1f042c7808e 0x13c6697883486df) (w 0x1e1a433c2c91501 0x5ec3594a818e66 0x1d4c31c46b382ee 0x151c3e74639887a))) (q (q (w 0x291e1538a468f9f 0x342a433c55d10cd 0xef45be4bf98bca 0x301633082651912) (w 0x9bc415827117f1 0x2fe65fc843d127e 0x26440c7858904a1 0x150c2314c23854e)) (q (w 0x1d642c482a715c6 0x107c2d64759887a 0x18e62c38638986b 0x28d2620c5871801) (w 0x242c5a34a358afa 0x3102485c41b087a 0x10f423185df0986 0x106c21e85df146a)))) (q (q (q (w 0x28d64758b3088c7 0x9fa092c4810249 0x35a240c54708a6 0x15c411740d7854e) (w 0xdbc2ef422f8a4e 0x149e5f987dc86df 0x2cc62a5831b1251 0x2ab25a3c3bf07ed)) (q (w 0x58c3aa4aad8622 0xdc1d58497008e 0x11c68e4c4184da 0x1b6c62084a0988b) (w 0x1d5a620c5a10e4e 0x128462083ab02c6 0x31062d087270db6 0x3112074c0e91641))) (q (q (w 0x117c01b849704da 0x146c2b34b219882 0x6c1814c458a32 0x1efa181c33d066e) (w 0x310422f8c4b82a6 0x3a45a34b219642 0xbf417b8af50c3a 0x23cc18a831d066e)) (q (w 0x1c9c34e871d136a 0x128419a83f8968f 0x2b8219ac3a115ea 0x179459085c504da) (w 0x3106495862495c3 0x1b6c626c1571a3d 0x1dbc2d0845d0e4e 0x2c843c88b251882))))) (q (q (q (q (w 0x1f52570c26f15c2 0x2c843bc4b259a22 0xfb426b4b2195c2 0x9c45904c6f8aea) (w 0x2752590cae11056 0xa9c5ae8ab1148e 0x117c229885b0c0e 0x2b845908c2908ba)) (q (w 0x1dd43c34ae1806e 0x2b862848ae09643 0x27225aec26f10a1 0x13f43c349c98566) (w 0x2b8402384f09903 0x13c601b8ae10f06 0x13c21d1c3a30acd 0x2e0c5404ca182ce))) (q (q (w 0x1e145fc87910a92 0x2a0627888d11942 0x1f725c1c26f1099 0x2b845c14ca98d66) (w 0x9bc6b4885a9967 0x2fe42d0871d136a 0x2a0403881051966 0x33c38648d191a2)) (q (w 0x2f3e02a8bce9503 0x188618a82650c41 0x13725fccae11a5d 0x99e4da808f04ce) (w 0x330e13681670ef1 0x354c6204bf997f2 0x184c6114c4188e2 0x10f4650877719a3)))) (q (q (q (w 0x234401b8bf909e2 0x9bc668882a97f3 0x2fe41388cb3087a 0x1692468c03711a2) (w 0x2fe6468878715c2 0x23465fc88d116b9 0x13c65708b8309e1 0x1dd2556caad07f1)) (q (w 0x2d7627888d102ce 0x161c2a1813107cd 0x2ea465e85e303ea 0x2ea621e8613054e) (w 0x2fe65ae84f10192 0x1de42d782bd1881 0x2fe44a08cbd0f76 0x13c421e8ae10b8a))) (q (q (w 0x2ea4278494196ba 0xea45764ba996ba 0x9bc3ab805717f3 0xb7c10b84f3061e) (w 0x1504051897b0542 0x27540b4881f0b7a 0x32f43ac85e30b0a 0x2b843098ca9054e)) (q (w 0x8fc278843d11a2 0x2ea404b803716ba 0x1c522a0c5091282 0x10f4668458580be) (w 0x1504278803716ba 0x23cc4da862089e3 0x150602980550da6 0x1d6618a89e10942)))))) (q (q (q (q (q (w 0x17b20a4c9b90291 0x2ff240fc5b9056e 0x3112468c50505f2 0x26845d14941874a) (w 0x100a4dcc2f90cba 0xf4a570c3c1081e 0xd7c03643d385f2 0x1ccc0c085e680db)) (q (w 0x1b0c47586f90712 0x15c42d983f70d7e 0xc5429585cb1046 0xd7e39786e71832) (w 0x16e15d819f00b5 0x13ae2758a0f09d1 0xeba411cd171a35 0x12ac1a3834d02d2))) (q (q (w 0x166c0da43af886a 0x5ec0be8590836b 0x20c40358832941f 0x2ea602b875a96bb) (w 0x2ff6278806b0da1 0xe4e1c980670381 0x1faa620c2f91745 0xcb2650c7ef00d6)) (q (w 0xeba1c0c381001e 0x9bc38643af88f2 0x59c668c6e51967 0x33760dd803699b7) (w 0x124a5a9c57d16a5 0x10c620284090862 0x337e230854f0bdd 0x1ea653c4ff194d)))) (q (q (q (w 0x74a0a3c147071a 0x4aa0e9c59b08fa 0x18a2095c5bd053a 0x100a1c6c1971666) (w 0x100a675c5830b1e 0x1722682c2ed05de 0x2122684c5d31a12 0x133a685c84b00d6)) (q (w 0xe9c4f04d0d8a16 0x34662d982e89a23 0x346268ecb930b9a 0xc540f74d198b6a) (w 0x13ec257835e9a3f 0x23c5aa83f886bf 0x9c4f74b5591e6 0x1616031858493df))) (q (q (w 0x34b603584f11105 0x144a0aaca7502a9 0x6ec0df897b130a 0x121c24288a89a77) (w 0x34fe03587ee9153 0x32864d7894d1941 0x1b2a6a3c50f0d95 0x1f7c56a4d498a22)) (q (w 0xb323efc1cf02f2 0x1d3a6a9c5930c06 0x355e0be8179001a 0x3400380110d95) (w 0x357e1e08a0e9ab3 0x357a6b1c50d0d95 0x5ec6384d5f8b76 0xc4c19b4d6782ee))))) (q (q (q (q (w 0x166c6af437586ea 0x1d9604f87649abf 0x35b60d0831909b9 0x8d632982350c35) (w 0x186e3dc81530ee5 0x52329c26d10ed 0x4f400a4d73852a 0x44035880902b6)) (q (w 0x4f63b9800d000e 0x182c61f863b0d99 0x5463982950dc2 0x20240b3815b0fe6) (w 0x34003877318fa 0xe941424c738022 0x35de305880d1aeb 0x1b8c20c859718e5))) (q (q (w 0x44003861b027a 0x443658773001a 0x202209ec00d000e 0x185430887f31aee) (w 0x1b346a783f898e7 0x14440758471062a 0x31cc6178c350fde 0x107c4dd880d1ab2)) (q (w 0x1c008813d0da2 0x194c30d8773001a 0x1b940068011000e 0x4f600680070022) (w 0x25c1e782891395 0x5dc0bd82550a4e 0x168438f89550fba 0x1fac28088090c37)))) (q (q (q (w 0x5dc09e87dd18e2 0x1b2a329c77302f6 0x30bc27a87ef0162 0x15141a385c298e7) (w 0x1fdc2cb84d1141e 0x28b437182f3076a 0x259c48783d5079e 0x72c2f28a190e6a)) (q (w 0x5dc00680070022 0x25c0ea81cf02fa 0x31cc62849678fd6 0x444b386e10c16) (w 0x149c3ff800d000e 0x201412a8c710fd6 0x5ec3b98ca90ca6 0x4f60bb813d0fba))) (q (q (w 0x25920bdc9b51911 0x5dc55546539256 0x3524402492b82fa 0x1334495854492cf) (w 0x16543ca84f29257 0x14141d2817d02f2 0x1e542d088768f2b 0x1c7c35287fb0a5a)) (q (w 0xc3c18a83110e0e 0xfe433488eb077a 0x1c0088aad07ea 0x14143ff87e5001a) (w 0xdc3a788048cd3 0x34003801117fa 0x28661f5817d02f2 0x201447587070f29))))))) (q (q (q (q (w 0x202429587e90972 0xc5417e87fb1432 0xfe43348575061e 0x19a62828a2507ea) (w 0x1f7c56a87030655 0x1c02195c179001a 0x1c008832b1a3e 0x19a43fb83eb001a)) (q (w 0x5dc0e5892a8657 0x1e566b1870382fa 0x21dc2e2871b0ff6 0x3400880070656) (w 0x2022334c6690fee 0xcac43b866917fa 0xcae00680070022 0x3562334c8d11291))) (q (q (w 0x4f43fd83eb1aae 0x1f7e396832b01ce 0x1b446ac80471a25 0x44003850903f2) (w 0x1dcc3ef8877001a 0x1c008832b01ce 0xcae3968497001a 0x80c0e3866b0445)) (q (w 0x14ac146856d0ace 0x19ae6a48702838f 0x23e42e9852b0fee 0x202414484990daa) (w 0x1c0088ca90a4e 0x31e440283a5001a 0x1c008866a8a4f 0x30fc3ec47df801a)))) (q (q (q (w 0x1f7e2cb87df0c22 0x44003832b0dc6 0x1fa663c8805001a 0x149a334c3a50cd1) (w 0x3441f245278fc2 0xd1c2168cc881a3 0x283c4dd842d8b86 0x202433486d10782)) (q (w 0x149c3b9841918fa 0x20142cb87e90d9a 0x4419586e318f2 0xcae0ea800d000e) (w 0xf042cb842d141d 0x44406845d0dc6 0x26ec0ea800d000e 0x5343cb41d58656))) (q (q (w 0x151c2d7891e885b 0x182c16585fd00fe 0x117422f880d0f72 0xe940ea84110fde) (w 0x14ac282832b08a6 0x3400380110d9a 0x16bc54c41d59012 0xb2c2cc86010a4f)) (q (w 0x117c5a387b90ff6 0x114c39687ff0fca 0xcac2a3871f11f2 0x1414392870b0ace) (w 0x88a3cbc52b074a 0x66f8cde 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(5,995412076083191943),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(17,103366240837765),(20,103366241173637),(22,128106796458149),(23,623991905946860888497117528197),(27,168),(28,13208337187768711176199),(35,1008923426667438233),(37,9076798002144061571207),(45,314473646274736963223181254703),(52,47189743978921096183509524786616369169),(53,16979255381),(54,9887945740058032709636),(56,125352446558233),(57,389300641935207681905832873525591345864708),(58,1711436586065633340),(59,59847953106111429574983815),(60,9187550532977523703905),(63,1148555360644874430),(66,4686035996358533095479),(67,1022563257273840241868556894227),(69,1477237856945774609),(71,124825649627337670324174870),(72,9408852905719624155286),(73,572025878931578974),(74,968373436022988947),(77,15089819494548301324294),(81,1040433780048076967),(83,1720444884831682607),(88,6235476935654773530676),(89,25388475337673277540712452),(90,707149264137011284),(95,139654017433777),(104,4381527900321333847748344156405892),(107,139100904914972),(108,14647012062339038109700),(109,15089828501747556081668),(113,9445854485198653915232),(114,1711436585125765173),(116,14647106643980540108804),(119,563009333559427132),(121,563017030409396318),(122,9335178527112722612397),(127,117658348617879),(128,954848893111279751),(129,1657381842846081063),(131,6678482521300979605589),(132,139104932782293),(133,31435281426293639801413652),(138,1720444882952806479),(143,31435650401713008331137047),(146,1148557008704381135),(147,3837359663230055120921),(148,77075699505508196780597405),(149,9334908288042517389459),(152,1153060606586691772),(158,10939588632),(163,1004407731942195343),(164,520010609877134895316269239687404719472671),(167,8560320698774942154901),(170,815247201408401556),(174,9482387620504831451221),(178,1148522919883980959),(182,2576128490155799620174094440783916),(183,32644834507279763107266628),(184,136349710483484),(185,140204444410069),(186,9445881518899099844731),(189,227056064151631),(194,1315079681447600132),(195,1315106069726666756),(197,9335092958717185171618),(204,1139534415213011140),(205,1026919682631049348),(209,32038674285319895036256262),(210,136905708339425),(215,136904768676053),(216,5050929127934815293999836757803145),(217,4686036001857165107280),(218,1148555359034204319),(226,69825901371479),(227,61147023369781310738791341214644142096),(233,1148557008301646014),(234,9298280534815450357857),(235,1139534415213011077),(236,102266259734690),(238,1657381842846064677),(240,1657385142991847469),(243,9335169515514951745656),(246,3726679203735935795280),(247,436900846740488214),(248,1148557005348339736),(251,138554371514557),(252,66527433515093),(256,140204712829085),(260,61147003097275227364555517762478899266),(262,3984965149814424248402),(263,562167574183426718256319061290772257718327),(264,4686022490508124471376),(269,8412688192241069621380),(275,572024229395677246),(277,7822131125818600448055),(279,69825901346903),(282,8377360631211311268886134110142508),(289,1950140553945595912),(293,972894629648474259),(306,1540287703248216083),(307,1022571721747150195295640870967),(313,1477237857079992337),(318,124826092322162295106363431),(319,272378244514564324466885181462),(320,77380587633858430155210914),(322,4686035998007330529311),(323,70126147164367078200475797),(335,3689794720588882346055),(336,77380587498728999716487330),(342,572010484829143110),(343,1531279404347662361),(344,139102516584605),(346,144295676237479092629783422816950273032236),(354,140200551743650),(355,5192923331458751026181299634512034),(358,77380661434359820144066734),(359,1153058409174204585),(368,80273342496835),(369,32039855016569794759639046),(370,188022797295683),(372,37782953658532082238308398),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(384,139650057355385),(385,812186592599971418776158175302),(389,116561924366468),(390,125358017388676),(398,108211478896886720403791879),(399,12027736550504854511622),(402,609136323133350497794323972231),(404,999917878961823879),(405,10939539550),(406,126457663250566),(410,8032705816200787119288058395148297),(413,4685936913318305644566),(416,15053020595190753755202),(418,923326993851793540),(420,572025879065796695),(421,932334193106534532),(423,32946955232168386186657838),(424,986377388634980484),(425,14093884498193162887207),(426,1031444175731146949),(429,13577299091389214728261),(430,38387232159450403627515912),(431,8356662272847876048964038380920854),(432,128452353191104577026629649),(439,77380587498748243787415740),(442,108210962388052657274740804),(443,1477237858758156356),(444,67),(446,2251609936497299083896645445173292),(448,1035947775090065607),(452,1603340847884836900),(454,8560320691626036068485),(457,70124191552762044587573382),(460,463924093772226582),(461,139648245415964),(463,15385147562957692182545),(464,23623114829),(465,13577299093589848596497),(471,9445872500154771898583),(472,15034097808),(473,954848886466486293),(481,999917878961578119),(488,554643383698486620178784886839),(489,37782769240641937435172893),(491,32039670540121858879045636),(493,38387453524886736060530736),(510,1477236208819634246),(511,1121531562716471449),(514,999917878962077846),(517,4686036004056255299632),(532,9187509969790390550692),(534,10940047388),(535,8121024609),(536,5152341173534668555024111376777366),(550,1135030266232471708),(552,126458937524254),(561,77380587629359780612186300),(570,1535780805086011409),(571,2555846082063747991168796903096350),(576,591802740230241978953385951254),(577,59152755433121046056936128967443071012),(583,1008928926440464542),(584,1071984270166769830),(586,1026939476591943827),(595,136904701575337),(600,1022660578643478133876143570994),(602,15436906723),(608,4612122919274128310294),(610,139104932790453),(617,4058752123909970722864),(620,136354743648361),(623,1720444884026613847),(624,1144031963364728927),(625,572025878931578967),(626,5111721883152247919017174500581509),(629,74357719601440902301991080),(630,1148557009912176828),(632,139102516093015),(636,1477256001304002628),(654,436896998113927193),(655,8120885333),(656,4612235516962333696082),(657,38387896242240905932324934),(658,4686036001307274756156),(659,208924054626405),(666,76170886956420412948971652),(668,1540281106178498585),(672,7159948112750666827515162131636233),(673,130307430383788),(674,138554371571884),(678,126454105686044),(681,14093884496543895789647),(683,311994441502579288907440308268),(687,131407076245678),(688,139654017433774),(690,3800421139084684238868),(692,1121527164602982497),(699,1157562008867946598),(701,2576128491667288936085707345477676),(706,8264902537481343279200),(722,126454105686112),(737,1144052860663316666),(743,1540282755446136851),(755,33551491928950896100589612),(760,1044937379474096264),(761,1148557008704086178),(762,9113736533434378395812),(766,1153061708313116862),(767,1148557008569884834),(772,13208337187768711438383),(779,1842008532686258180),(780,138546787033113),(781,6014201584510168637492),(782,1787965337157812228),(783,3136306818988283953160),(784,487341176037229328882878199315766557327364),(785,1819512527466643500),(786,14094852773211485429791),(787,229256563998828),(788,8560320698775009263749),(789,68726255427620),(790,235851754487888),(791,3547445),(792,463918596079403028),(794,53332421566486),(795,14352044320389790793794),(796,76473819383094722090934476),(797,68726255525948),(801,3514649),(802,3547417),(803,68725986926652),(804,1116972980930379873),(805,36875595197513759977611284),(806,1031423832416747653),(807,3547421),(808,3547423),(809,4686036011203483730014),(810,3252517),(811,3350821),(813,633902378470293669817414828194),(814,1531279404348096532),(815,68726255525924),(816,1540287703248683030),(817,12617964804669589348377),(818,1783483730447679532),(819,1842030525603495980),(820,563005485268844629),(821,76171514145684280027693188),(823,1841999188716781584),(825,2924873),(826,115465033918169381509677135),(827,37783433354946641343717405),(828,3137895),(829,138553766912067),(830,3252537),(831,1148555360644874399),(832,28790497360),(833,32947139568993738032529436),(835,1589900967972503632),(837,15906668685),(838,3187015),(839,14315123807345938309124),(840,3252549),(841,1144031963700273247),(844,1121523866067984537),(845,3481929),(846,3514697),(848,14942340130748496445506),(849,1035926878865449012),(850,14610298737421724516418),(851,9224493560170953719986),(852,15385147559110341443610),(853,13208364209916567371863),(854,80273342496875),(855,1121518367436087446),(857,16980025507),(858,1026943868463816800),(860,3514709),(862,13208364209916567396390),(864,3449175),(866,3514711),(867,1878068121400131634),(868,1896082519909613618),(869,92368775725188),(870,1026900988382969956),(871,13134550210374361784388),(872,954843394345042004),(877,3514721),(878,1134987379439861884),(880,1143994578694602878),(881,963850593599782998),(882,80273342496822),(884,15385071003414905397316),(885,3449189),(886,3481957),(888,140754200477925),(889,4686036001307274739750),(891,3449191),(892,3481959),(894,140204713124056),(895,15054128489496455102530),(896,1035908187637710950),(897,138554036232355),(900,66527701630993),(901,3481969),(902,684627416702812184),(905,98966717235228),(906,1008886589873487968),(907,810728206269186100),(908,657604719426961424),(909,544992186069606422),(912,262470492037476332793191841836),(913,76171514145718916993065096),(917,631424987086559104494945886260),(918,1335350),(920,23623114846),(921,1612349146651205719),(926,226507784929388),(927,1117012568181407864),(934,977398225181523992),(935,75264155684703894810968198),(936,1153061709319733421),(937,990910679573217413),(940,17282053276058650089243089998113587225),(946,14647097636781151133702),(952,1612358492500041798),(954,139103724535960),(957,69825901232195),(958,77380587534781988810170516),(965,881501563393400308432514744324),(969,689103525250506773),(970,76170850062897626483835012),(971,113950667072311857104298071),(972,887312492832915590),(975,25233924197),(976,4686036000206823546911),(982,15237582619218283315238),(983,20771337592410081520240228794521468957),(987,1130524467044843668),(989,6442696728),(992,711649014467035166),(998,66527366406229),(999,108211479504873220928684119),(1003,1148557005348479124),(1005,77380661434351023514378446),(1007,136904567349411),(1009,1031423831812767891),(1011,1035926876180766772),(1014,13909417055807135875151),(1016,139104932913321),(1018,636377653938286083874718392489),(1020,1026940575633997924),(1022,544992736160948244),(1024,9445881522749001294014),(1025,139100368904339),(1027,9371914347487110922366),(1029,195719848419405),(1033,7859209291242790887558),(1034,1144039658134085701),(1035,7748497031952146794153034841309236),(1038,76473782489603825087250604),(1039,1720444882952609847),(1040,3657466509564609364549745593785629328673931268),(1041,12080840825),(1047,15385147564608570490916),(1054,10536878110),(1058,193520556761119),(1059,125352446599222),(1066,13208422760010325221414),(1070,609136020754362200886062203014),(1071,5192923331761314540496532849467602),(1073,15385147566807795408932),(1075,1153061707440578735),(1076,66527433596945),(1077,1477237858892283912),(1079,3579051200253008257049),(1080,2793593),(1081,468427692929744904),(1083,1116972980930379896),(1085,126037453485805520191922244),(1087,130307430523045),(1093,1720444885033345118),(1101,563016480787832917),(1108,9408843898519966613556),(1114,32040297616812779986280454),(1119,207266331443277),(1124,684616420914790424),(1126,1148548761964495038),(1128,229256563826773),(1132,1540287703718486098),(1133,4058770142156972343376),(1134,126451958226998),(1135,846776247090651269),(1136,1720444885033271358),(1137,14093884498192558907423),(1138,17181909223),(1139,14021056788619290386500),(1140,1720444882952806462),(1141,3416421),(1142,33249445004552116728627268),(1143,12618009843414641926169),(1144,9408812373322977894598),(1145,3383639),(1146,2810185),(1147,14093884498192760234015),(1148,3416445),(1149,436896998113927190),(1150,4612235516962065334352),(1151,563017030879158366),(1152,4612235513113774637133),(1153,436896998114123807),(1154,74357498236005668642668679),(1155,1720444885033345086),(1156,1540282755446104086),(1157,77380587629359780612186260),(1158,1153061709319864540),(1159,186922815889428),(1160,9408839395470833500310),(1161,8560320691076750287017),(1162,3383679),(1163,3137917),(1164,4686035992508430213151),(1165,689133764974657566),(1166,12617964806318856790047),(1167,4612235518062315241552),(1168,1148557009912430812),(1169,141303955292256),(1170,138546787385374),(1171,105014904504479),(1172,13208364209916567396422),(1174,1148557008704340130),(1175,2150175607069896720337864199553028),(1176,463926292795531286),(1177,136347495694366),(1178,141303955308668),(1179,76775202224713441028612180),(1180,136349643374645),(1181,10268442654),(1182,1148557008301686972),(1183,140204712886453),(1184,202317321011297),(1185,13023838213036252061721),(1186,3137889),(1187,210562987049040),(1188,228704928907344),(1189,187473242865744),(1190,139104932864215),(1191,141295700902008),(1192,968391028141875336),(1193,13134550210373355077668),(1194,3416405),(1195,2892117),(1196,226505905651792),(1197,27918082128),(1198,25569271888),(1199,436895898468384788),(1200,9445854487954815623337),(1201,4685968444013859700798),(1202,1720444885033402462),(1203,70428378335504921005162616),(1204,1540285504695230486),(1205,115465033918161135642271766),(1206,3579091735399239286804),(1207,1153061709319864508),(1208,881479806750249125659288428580),(1209,10267901980),(1210,4686035991410395021332),(1211,74357498236005667501834374),(1212,135802303979668),(1213,102266461036706),(1214,136905774579798),(1215,1724939137671037008),(1216,3023207),(1217,9150274193224595308596),(1218,125906632220841),(1219,1121523865060425782),(1220,815220260151795797),(1221,103366240968851),(1222,117110606307475),(1223,463924094242054226),(1224,1153060609606779061),(1225,9187514498681872752846),(1226,990910129817165977),(1227,846776246755074181),(1228,3969679664935341329451999059053977205614166060),(1229,1121515609998917656),(1230,77380587498732848208527522),(1231,1720444883556876350),(1232,2924885),(1233,7969957318475283374213),(1234,1026904286045216792),(1235,140204713124072),(1236,810731501515096085),(1237,116558500986964),(1238,117658012614742),(1239,139104932864213),(1240,3449209),(1241,544992735221399572),(1242,3383655),(1243,1585336894332592145),(1244,32644834516288611965091860),(1245,17114800344),(1246,1148557008301629628),(1247,886453928013460644046087569431),(1248,815232904804114533),(1249,1044934630963486856),(1250,262463237744553761983627837444),(1251,15237582613719651172374),(1252,13024261573393068515350),(1253,563016480854794300),(1254,208915598712892),(1255,229256563998780),(1256,1157562007659987028),(1257,13134568226422340083780),(1258,9445872512250003554485),(1259,4686035992510107934751),(1260,9445881522749269713084),(1261,3449161),(1262,3837359668177857445896),(1263,468427692929761288),(1264,3837359668177857462280),(1265,9445881522749001547998),(1266,5829855722268025618455),(1267,563017030140936252),(1268,129661131499822509671890969),(1269,563017030140821564),(1270,9298203974172413624516),(1271,76171071437359853291774085),(1272,27649646686),(1273,114861087508177387602190381),(1274,140204444549336),(1275,2793801),(1276,1144040757645877349),(1277,9445881522749001547966),(1278,103366241001619),(1279,8560081976655388745861),(1280,8265145769249046364316),(1281,9076798003793396162710),(1282,1589840495638200382),(1283,9924825742699498405954),(1284,671089676497059908),(1285,102767402575407293557022802),(1286,563017030879158352),(1287,137455463973027),(1288,208915733127276),(1289,1531270608053510173),(1290,140754200363239),(1291,9334867748498441519252),(1292,139103724396631),(1293,125355265302633),(1294,117653515968537),(1295,125352715067446),(1296,1540282755446382662),(1297,2883681),(1299,116553870123033),(1300,1148555905367113890),(1301,193520556818449),(1302,186923755413524),(1303,186923755413586),(1304,810733705034899477),(1305,3121493),(1306,1878091761571389541),(1307,1878069769795043388),(1308,140750106255527),(1309,208919893876858),(1310,1026919676791791668),(1311,125350030385206),(1312,9335083949870810767524),(1313,1031423831812808851),(1314,3136315801445440061457),(1315,1139546510780178601),(1316,3547447),(1317,9371648634557662142485),(1318,486445940870873136),(1319,8560329705974398263431),(1320,1026919679476473908),(1321,1031427680908943508),(1322,2793569),(1323,3121249),(1324,1589827848435712068),(1325,436895897662955545),(1326,3579091736498750930966),(1327,468427692929761348),(1328,55531847458886),(1329,140754200223957),(1330,99517749108884),(1331,3579091735399373602836),(1332,1477237858892300356),(1333,139104933036264),(1334,1121518367436087431),(1335,4612235516961259929620),(1336,208915598770259),(1337,114861087508179586827198532),(1338,103915996954786),(1339,1481698022776799240),(1340,463924094242054211),(1341,139104932921575),(1342,38388006945228844958466096),(1343,25692699239099677586669585),(1344,64381978300462753186365464),(1345,193522570109015),(1346,3136315801445440061448),(1347,574473999819390235344433184790),(1348,86867257270295),(1349,7822131125819473125460),(1350,1153058409375604889),(1351,8523368657784919343254),(1352,810695765172363287),(1353,186926976639058),(1354,3800466180030908203030),(1355,4612235510914549719069),(1356,208915598884965),(1357,529884582912779015230491066423),(1358,1134986279256858705),(1359,555404300916011506268322936294008110563394),(1360,123707138146334),(1361,29319919505397767626743839),(1362,4686035998007800537108),(1363,123151745196057),(1364,8560320698774472663204),(1366,7221384601927126756510013075931140),(1367,972895731307806868),(1368,9445881522749001416894),(1369,1153061159295574142),(1370,12618144960200696913945),(1371,13208364209916567248966),(1372,9335047913926496256052),(1373,702645110458204181),(1374,1531271707766267929),(1375,140204444491991),(1376,140754200305879),(1377,1148557009912447198),(1378,1477237857079926792),(1379,1139547611433017559),(1380,1720444884832018526),(1381,13208364209916567281702),(1382,1657385142991986736),(1383,116556353404981),(1384,1031448570488528965),(1385,1153058410315129045),(1386,1121523316177813670),(1387,1535784652907249672),(1388,314470019275912684101796749334),(1389,16711950551),(1390,3121509),(1391,74357239914028594649227462),(1392,9076811516241478590662),(1393,846776247694762153),(1394,103915996954748),(1395,1950072384023330824),(1396,1062975421308764229),(1397,38388006841633956014825497),(1398,31435023104297871358459912),(1399,9076870067985174544455),(1400,7674638247921714298889),(1401,139654017376430),(1402,119687567288493311217205314),(1403,139650795937950),(1404,32038674276312695781498884),(1405,1139547611432919193),(1406,14093884498192089145375),(1407,13208440781555660283974),(1408,1112516666678870180),(1409,2109620688359891957056469400207368),(1410,15532901663382566641762),(1411,711652309847171095),(1412,136904701681880),(1413,1873552976028237894),(1414,1153060607593193620),(1415,1720444883154198590),(1416,572025880273813564),(1417,3088727),(1418,15053020599039849799746),(1419,4685941425714831745106),(1420,76473782476075430529114247),(1421,4686036011203080994878),(1422,13134550210374361653293),(1423,1035945576267300947),(1424,1139509671972618264),(1425,9076843046387410083975),(1426,139646432690204),(1427,7969952822025031950489),(1428,6494042136800291659911),(1429,77380661366797577248817318),(1430,124807187701924),(1431,1720497661725851751),(1432,13208337187768913027151),(1433,124806717800596),(1434,968391031027835033),(1435,77380661420849018577494191),(1436,1040457421158785193),(1437,9445854497301805301812),(1438,37782769240641938240618564),(1439,1612345298226176038),(1440,1153060605445234797),(1441,38388006850642804537008153),(1442,83572548050968),(1444,139100905914530),(1445,7969952822021810364549),(1446,140204444541097),(1447,1135032458745126981),(1448,1139540462862303411),(1449,1130522268155822230),(1450,68626588210679803741823939762308300822),(1451,572025878663118910),(1452,193522570109019),(1453,136905774579814),(1454,1139528367697461300),(1455,130307430523052),(1456,38386973864499874327928857),(1457,77078171589914098054824056),(1458,633902378470284645573112332408),(1459,1391671665398423588),(1460,1121526065091354820),(1461,140204712845471),(1462,14093884489946423025695),(1463,1143997876691984437),(1464,633902378470284644474674446456),(1465,1153058410315030681),(1466,1008926177124515936),(1467,572025879535558743),(1468,1148557009710989502),(1469,1720444882952609823),(1470,262470492037476332790507159556),(1471,1265581322467524670),(1472,139648178307125),(1473,123153423269913),(1474,1711437685778587708),(1475,8265136760400524206236),(1476,1878069771070382116),(1477,123155503644725),(1478,25502392427),(1479,1144011623473594384),(1480,208915598377019),(1481,208915598368797),(1482,9408965508355497582782),(1483,9076770979996407218326),(1484,1720444884831576111),(1485,8486285993161497190537),(1486,140204713017532),(1487,1603340298196131876),(1488,208915598286893),(1489,13134568226422474448964),(1490,103915996545052),(1491,1153061709319864501),(1492,954842291477094409),(1493,210015244607582),(1494,990910129817288852),(1495,56826191981916165036359704),(1496,940942028867007175288410374204),(1497,9076770979996205965462),(1498,12101532540045589946385),(1499,76170185763930494244798588),(1500,3088713),(1501,1720444884026376251),(1502,623989487689483388551901184148),(1503,12618144951404268347417),(1504,981902380337037398),(1505,38387896264764402701156432),(1506,208919893893245),(1507,9076798001594171441302),(1508,186923084324932),(1509,7969952790685863182469),(1510,15385147564608570400813),(1511,12101532542244747419653),(1512,14056905430107817787460),(1513,15385431333716494164053),(1514,117661570228361),(1515,8412688192243149996164),(1516,9076870068535266394247),(1517,9372080983420290474079),(1518,74357461301979076927676551),(1519,609133602681357536391301628050),(1520,572025878663118908),(1521,56221507733704562818883719),(1522,68916815471344631917691028),(1523,2941239),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1526,1121517267924459668),(1527,9408979025202096079020),(1528,4686036004056255488097),(1529,12617949347),(1530,138000857333908),(1531,74357129229057799958372487),(1532,31434653966752764534071304),(1533,126037194979186909125451844),(1534,9334710100518767632471),(1535,99516809453716),(1536,9335065929974743187652),(1537,4686035998007800537143),(1538,3992298914429289661154767546009636073489088516),(1539,208915598770267),(1540,436900846606368788),(1541,1860056473280561214),(1542,77380661420849021262217422),(1543,9150274177280133292119),(1544,69823657410009289765077124),(1545,572024230268117086),(1546,7895918079571503816727),(1547,1531270608053313561),(1548,13134644787616005505101),(1549,130307430326404),(1550,1153058409308422313),(1551,1720444882952626235),(1552,1148538315999994054),(1553,9445872502353861976233),(1554,28253823080),(1555,23690420328),(1556,66527433597022),(1557,131407076188294),(1558,131407277514886),(1559,140754200223897),(1560,25233924199),(1561,69827109330975),(1562,1153058409375506585),(1563,1711436585125765149),(1564,66527433597008),(1565,1148557009912316094),(1566,4686036004056255488080),(1567,1153058410315161769),(1568,13134568226422474448981),(1569,140204444491992),(1570,202317321011280),(1571,140754200355045),(1572,77380661420850670529659086),(1573,10268098590),(1574,12987223983801670287384),(1575,972894631594926228),(1576,17114800360),(1577,140204444410009),(1578,136904768757976),(1579,136904768757913),(1580,140204444491929),(1581,126457663250569),(1582,124825428261900238379860023),(1583,436900846740586518),(1584,4686035998008270037021),(1585,209463475421264),(1586,4612235510914549940284),(1587,13135149190774271000644),(1588,1116979577060253719),(1589,38387453493361538668879903),(1590,38387195238944505057239057),(1591,108202919607636519708975187),(1594,4686035996356855111709),(1595,3080313),(1596,8120967262),(1597,85765463965721),(1598,139104933036248),(1599,126450682732569),(1600,1035911485299957784),(1601,463924093771833366),(1602,609136020532996765652402487430),(1603,8302007727800557535380),(1604,196819494387791),(1605,495453140125614128),(1606,23623114769),(1607,9371954918370355814558),(1608,1148555360645005502),(1609,12618009843415648755743),(1610,991329),(1611,1612398076529270885),(1612,8191327264457945718919),(1613,8191327264457945768071),(1614,136904768675993),(1615,5608458783281478639640),(1616,139104932864163),(1617,9076770979996205637767),(1618,10268442652),(1619,1477237308465479748),(1620,16979877940),(1621,8560081976655523029127),(1622,74357129229057803783684231),(1623,1153060607593439420),(1624,1130525566757953671),(1625,5608467797629438206007),(1626,117110136447129),(1627,1049408540555288636),(1628,9445881521099197178046),(1629,8264952076524132671509),(1630,1139548159779504309),(1631,138554371571901),(1632,9076798003793396162695),(1633,123703178731544),(1634,572025879401341022),(1635,79171347423286),(1637,208915598884941),(1638,572025879535558750),(1639,981897982155882520),(1640,684627416702812281),(1641,9187591054926460166291),(1642,1711437685778194461),(1643,8449626711987856973988),(1644,16040902799),(1645,1013390189500858489),(1646,96768164659336),(1647,1720444883154100286),(1648,135802303979684),(1649,3800484194429417340950),(1650,1891581670672023614),(1651,15237506058024618049574),(1652,126457663250599),(1653,999917878962077875),(1654,57181114777608),(1655,657599221734514741),(1656,1711437685778645052),(1657,9187437930889862357145),(1658,10939736117),(1659,139646433435673),(1660,13134550210374361849892),(1661,1720480069539831911),(1662,38388006954236044213231703),(1663,4686022490508124356639),(1664,14093884498193163231319),(1665,116010624778388),(1666,609133602681357510002217107588),(1667,3514465),(1668,940872212773726096157198090268),(1669,139102583947318),(1670,9187519006130528878756),(1671,138548733771872),(1672,3837359668177185939464),(1674,14093884498193632993367),(1675,10201538613),(1676,4612240021110173220910),(1677,98966248038452),(1678,940872212810493491212571754525),(1679,463924094242054166),(1680,1540278906819895303),(1681,13134550211474074664996),(1682,8412399899736201928725),(1683,1134990677303566391),(1684,138548666663033),(1685,10536878134),(1686,1139533859148005463),(1687,123153423269941),(1688,15099936798),(1689,11437733460926244732950),(1690,86321863573528),(1691,981897982155915292),(1692,77380587633858429484122274),(1693,614087779398659011817866805384),(1694,6442893342),(1695,139102583545941),(1696,13134568226422340206677),(1697,76775866388575340004229286),(1698,9150287705672744869909),(1699,9187528014423926030468),(1700,9187528013324414402692),(1701,1121531562515169449),(1702,8264843990133075779605),(1704,140204443902101),(1705,9408979025202230313134),(1706,38388006927213894478315558),(1709,140754200354985),(1710,136349978918942),(1711,1148557007630540963),(1712,74959230527719588487643191),(1713,8597223195766454009988),(1714,614086267171252616338778300438),(1715,117110136397977),(1716,1612358492500041815),(1717,136349710483486),(1718,13208364209916567019527),(1719,9298280502373884149856),(1720,1116971880478351369),(1721,47153494017794987226800181),(1722,572025878662799391),(1724,126454105686046),(1725,70126147164364328347664516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8637184131965 0x3400380110f2e 0x1f823f4c72d18ee 0x443f4880d08ba) (w 0x1cb4195800d000e 0x1fa62958a108fc3 0x3400380110d9a 0x3f459a87dc9257)) (q (w 0x11dc390813b01ca 0xc3c19b82f305ee 0xf04488859b0806 0x24ac40687970dc6) (w 0x27cc1bf82030fc2 0x1c2c603856d0ace 0x1c9447588f90d3a 0x21dc63b871f0e4e))) (q (q (w 0x1b34282852b03aa 0x1f9400680070022 0xcac22983a50ffe 0x80c2b3413b9012) (w 0x1c0088cb283ab 0x1fea23bc72d001a 0x11dc082813d1ac6 0x1c0c00680070022)) (q (w 0x1c00889670276 0x4ee09d8703001a 0x354a23bc26f10ed 0x28643dc88050596) (w 0x357c3f7845f09e2 0xadc5dd4797839e 0x1cb41368ca88fc3 0x424402492b8276)))) (q (q (q (w 0x203422e86e31256 0x1c008813b0f2e 0x10b209dc32b001a 0x1844617870d10de) (w 0x1b8c3f586cd05f2 0x10b60068011000e 0xff42a38aef0ff5 0x16c434b891f187a)) (q (w 0x10b440488d10a56 0x11743dc86e30b2e 0xe940be817908ca 0x4436685050656) (w 0x4ec3f5800d000e 0x1440dd87d8885b 0x1c1c2b6833f043a 0x5dc468852b0d2e))) (q (q (w 0xbe428283a502f2 0x1c323cbc13b0fd6 0x4461787b984d6 0x34fc305800d000e) (w 0x20245f78ae50e2e 0x72c216880d0f2e 0x44366872d039e 0x4ec3f5800d000e)) (q (w 0x202c00c8b7c8397 0x1f945178a2d0776 0x25545e488eb0ffe 0xd419583770e3e) (w 0x1c9c34e833f07fa 0x14140e588770b42 0x1c00886cd05f2 0xe9409d87eb001a))))) (q (q (q (q (w 0x73e38582088397 0x239a195c2bb05d1 0x19221bbc2f50a62 0x10b600680070022) (w 0x1f7c3f7806b0cd5 0x340038011085a 0x4ee0e5813b0fd6 0x1cb20e5c26f0dc9)) (q (w 0x78c0b6442d84de 0x30641c485cb120e 0x119c47588f90e8a 0x9fc37a86f915b2) (w 0x16c409e84af01ce 0x1b9418a8d690a92 0x16543f7880d0e02 0x445698a630b26))) (q (q (w 0x1ffc3f2800d000e 0x3284404852b0a0a 0x1c020f1c13b0fe6 0x2c43a780a91372) (w 0x5f40bc83eb076e 0x4400680070ffe 0x5e456086e282f3 0x3284404852b0a0a)) (q (w 0x1fcc30a81e30fd6 0x4400680070276 0x315c28787fa82f3 0x1f640bc8773027a) (w 0x44366813b0fe6 0xfa20bcc00d000e 0x32843f9417d887e 0x1c0bc866b0276)))) (q (q (q (w 0x286a09dc011001a 0x186c0bcc4f50e06 0x1fac09d8877047e 0x20240038011001a) (w 0x1e543fb41e38d66 0x168438f88f900ea 0x1acc0bc82891012 0x44003813b10ee)) (q (w 0x167450785af001a 0x4f203ac1e30782 0x21dc03a8701085a 0x3400880070276) (w 0x21dc6b38cd080eb 0x3400880070276 0x1acc0bc81f90da2 0x44003813b10ee))) (q (q (w 0x1d45f94179801a 0x4400381790dc6 0x272c4d94075801a 0x1d467a871682f3) (w 0x44003813b10ee 0x33bc38b4011801a 0x165c20a840280eb 0x13440c786ca8277)) (q (w 0xfa62958c4083c7 0x12e2216cd4913d9 0x12bc5e1832f865e 0x1444366852b0ee2) (w 0x13a230dc5b109ea 0x267c2a387010a1e 0x4417682f10bde 0x105c2328b748cd7)))))) (q (q (q (q (q (w 0xd442068d051236 0xbbc1a2834b05da 0x54c3e046b387d6 0x1cb637282bd0e07) (w 0x165c3a7c4770dc9 0xc7a3cac72d0e1a 0x84c2b0431f8d1a 0xf92277c4ef09d2)) (q (w 0x351c3a7468d8822 0xbc417685e509de 0xd2c396870d0f2a 0x2b6c3a747978022) (w 0x34da3ecc72d0e1a 0x1b4417c886f029a 0x1cfc61f8a630d9a 0x55c38c83ab04de))) (q (q (w 0x1c3437282bd0f82 0x1f645ba87950e5a 0x441a883450696 0x186c36547df8d96) (w 0x1d043a188eb0dee 0x100c2d584531592 0x1e5400882ef05da 0x186e2d887970e02)) (q (w 0x6ce1d284ff0365 0x186c2d189ed0d9a 0xbac17886110dba 0x1f645ba87970e02) (w 0x441a883450696 0x1c3437284770fbe 0x18444f644778e5a 0x1b2a30dcc3f0a22)))) (q (q (q (w 0x19ae36989150cd6 0x11fc2048c2f01f9 0xbb409d8615082a 0x1cb62cb801105de) (w 0x19ac51581570e31 0x1cb45ba859708ee 0x441a883450696 0x1cb42f284930cd7)) (q (w 0x1e5600883510696 0x341420c866b01f9 0xbbc1768795081a 0x1b7a335c0110b2e) (w 0x323402b80a515ce 0x55c0a68719002a 0xd2c5ba86d101aa 0x1c340088351068a))) (q (q (w 0x341435987c10822 0x19ac2298465081a 0xbb42cb872d16ea 0xd141a8834b05de) (w 0x32dc277466b8022 0x245448387010b3a 0xbb417885cd0e5e 0x11dc2f280110696)) (q (w 0x1b7433588770b62 0x1fe238cc289054e 0x1cb627a850313da 0x2a6429481e30ff1) (w 0xbac1a882f10b92 0x23e400883450696 0x16c439685a10e3e 0xd2c17582f10dba))))) (q (q (q (q (w 0x21dc008834506a2 0x336c43b41e38cd6 0xd3c6a0472d8cd6 0x2cd459c86d10d9a) (w 0x9bc4758ccf0d96 0x13d42d086e50e3e 0x151c2a8859d09d2 0x17bc2b785b90e02)) (q (w 0xb8417885ed133e 0x2c3c66f82eb05da 0x2dd4335887708ee 0xd441a2834b0e5a) (w 0x2b8c40e44778022 0x291c2be85830896 0x1b2c3598b350296 0x1f04372826f199e))) (q (q (w 0xbac23b845308ca 0x78c38c866b10ee 0xd141a5872d16ea 0x1c020a5c01106a2) (w 0x19ac43b859d1862 0x78e0a587431362 0x13d427e84ef0e01 0x441a582ed05e2)) (q (w 0x21dc2f281e30b42 0x52c3a189b10cd6 0x1d6335887700ea 0x2dd40a5c45318f1) (w 0xd1403a86e108fa 0x78e00883510696 0xd2c0f18c530e7d 0x1b84008834506a2)))) (q (q (q (w 0x32545ba41e380ea 0x100c20c841710ee 0xd2c17782ed03c6 0x166c008834506a2) (w 0x1b2a0f1c0750dc2 0xbc40e5873f0c36 0xd141a8834b05d6 0x1d4370859b0022)) (q (w 0x256a20bc1e30e1a 0x49a23bc3a511a2 0xe940f1870d05f2 0x49e20b86cd0a0a) (w 0x1b4220bc1730e9d 0x78c3868417024e 0x1d3a093c0750dc2 0xbbc176847d0276))) (q (q (w 0x4ec0938b748277 0xd441a581e30e1a 0x1d43708011068a 0x49e0528a4480eb) (w 0x13ba09dc43f07c1 0x1b2a0f1ca150c16 0x141438087f91672 0xd2c175835109fe)) (q (w 0x78a20bc011068a 0xbc40f1c5950a1e 0x13a6008834b05da 0x17be47989b51809) (w 0x277c51180530da6 0xe940b782f705fa 0x14ac25780e7062a 0x1c6620d8c428d67))))))) (q (q (q (q (q (q (w 0x144436686b316ea 0x13a438082e118a2 0x2c43688cf30e1a 0xd141a580751782) (w 0x105c11f86ad06a2 0x1b7400882eb05de 0x1cb628889ec8d67 0x23c3978a990ff2)) (q (w 0x1acc37085b10a92 0x1c0418a82f10dba 0x33cc38680e709d2 0x8fc35680b10da2) (w 0x2f0417582ef082e 0xd441a2834b00ea 0x114c62446b38022 0x1b8468f85bb0c06))) (q (q (w 0x1acc4d78b75038a 0x1c34274870101ce 0x1ab405886d119e6 0xbac1778417047e) (w 0xd141a580751782 0x105e372801106a2 0xbc421644e98d96 0x1d45e0806b05d6)) (q (w 0x441a883450696 0xe944688b0a885b 0x12fc1238bb08d67 0x255447588f90cba) (w 0x1c0c667424785f2 0x2f0437280e701d6 0xd441a5834500ea 0x5746ad47038022)))) (q (q (q (w 0x1afc33087010d96 0x1b34282852b048e 0xedc36e8703085a 0x1d45e086ad00d6) (w 0x441a883450696 0x71a123c4e90e2e 0x1b4c1af8293191a 0x198436188f30e16)) (q (w 0x2dd438084f5074a 0x2b4c6ad85a70d9a 0xbc42c9860b0c36 0x2f0417582e10d5a) (w 0xd441a2834b00ea 0x1c5c12386d10022 0x189c35f41c789d2 0x13ba216c5b10cc2))) (q (q (w 0x10b438085950a1e 0xbb417881c70dc2 0xd141a580751782 0x172a0e3c01106a2) (w 0x23e436383890482 0x16c46b486f511d6 0x1b92120c4af0a56 0x182c5b9870d01ce)) (q (w 0x1c0412086e10b26 0xd441a580751782 0x1cb436684e90e2e 0xd1412386d10b8a) (w 0x78c178801105d6 0x14ac1a582ed038e 0xd142e2872d0d9a 0x71e178801105d6))))) (q (q (q (q (w 0x16543ba850f07fd 0x3124229898e83c7 0x2c5c37085bb0c06 0x1c0427f89af16ea) (w 0x13a412386d103c6 0xd141a580751782 0x71c36e801106a2 0x2dd420d8c00838f)) (q (w 0x106c09d8d728483 0x26d45ba83ef06be 0x15246b48cfd045e 0x2f0417782eb05c2) (w 0xd441a2834b00ea 0x1b4427487170022 0x3421afc505048e 0x34620d8c590276))) (q (q (w 0x276c41080530bdd 0x1cd42a583ef0e1a 0x247c47e80c30e5e 0xf841f2844f0b92) (w 0xbbc17582e10d5a 0xefc2b882470da2 0x5bc17e82f7077a 0x2f0418a8b75074a)) (q (w 0xd441a2834b00ea 0x141436e852b0022 0x14c576413b8aea 0xfbc0738758885b) (w 0x14c4ef43ef8aea 0xfbc1cc83410c2e 0xbf409d841f0e1a 0xb84356816f05ee)))) (q (q (q (w 0x14141de83bf0aea 0x1d45e083150a56 0x1b840688b75074a 0xbc439686cd06be) (w 0x91c36881c70dba 0xd2c17582ef09d2 0x3460088351068a 0x143c37283ff0f71)) (q (w 0x1c5c06887010b2a 0x34612386d109d2 0x1c3422983ef1a3d 0x16ec3018b731892) (w 0xe940e286e10b26 0x1c0427f81c705c2 0x91c36880d103c6 0xd2c03a8bc109d2))) (q (q (w 0x9040088351068a 0xd2c175835101a2 0x1b4400882ef068a 0x1aaa068c6cb048e) (w 0x3443a7413b8a92 0x358c38041c78e1a 0x27b43488303062a 0x12643fc853115ea)) (q (w 0x1ab41788a990b92 0x14240fc82eb05c2 0x1b6c34e871f11f2 0x2ff436e8c770e4e) (w 0xd141a580751782 0x34443b801106a2 0x10741f04241874a 0x71c177824116ea)))))) (q (q (q (q (q (w 0x21dc28481f90da2 0xd2c03a8bc101a2 0x441758351068a 0x10fc6b985cc848f) (w 0x10745938717048e 0xbbc175824116ea 0x23e428481f90da2 0x2ff436e8c770e3e)) (q (w 0xd141a580751782 0x34443b801106a2 0x59c2274241838e 0x5fc124809707ce) (w 0x14a429587f909a2 0xbc400a82950ba6 0x7e436882ef05d6 0x23e4394862f0a12))) (q (q (w 0x2ff436e8c770e3e 0xd141a580751782 0x34443b801106a2 0x561208573038e) (w 0x5f2123c0d10c91 0x2d41238b75083a 0x7e436882eb002a 0x2f0406888770a12)) (q (w 0xd441a2834b00ea 0x342200ac1c70022 0x159c2b68ba10406 0x65409440b58b8e) (w 0x34643fc81fb09a2 0x2d42e985290a56 0x4bc22d845f0f82 0x2dd422783a50932)))) (q (q (q (w 0x2c9c06483e7083a 0x1ab417880150e2e 0x1b4417782eb05c2 0x1c7c47c850903f2) (w 0x1c9438587270db6 0x16c437081c718ee 0x21dc5fe86dd0482 0xd2c03a8bc101a2)) (q (w 0x560088351068a 0x12a03ac47b0095 0x15c41fb40b588f2 0xf344fb8ca681a3) (w 0x15bc1064129876e 0x23e43f4412f8ae2 0x4bc2e4417d8e3e 0x17c03186e2838f))) (q (q (w 0x313c01683e4841b 0x9062888912805b 0x91e20d890b0ef9 0x210c4488cb51051) (w 0x198c5e7862085c3 0x1bbc47989b50d3a 0xbbe18a84af0dce 0xbbc25d852b1269)) (q (w 0x21f41da83c11142 0x2f5c2c085a9095e 0x13d412586e10062 0x92e25388c51176) (w 0x12f437687371399 0xbcc46b84f7095e 0xf8c1f282890bae 0x16ac2d6858112f2))))) (q (q (q (q (w 0x22ec25388c50496 0xbbe25389f88497 0xe842e98b930f5d 0x218c37686d50e6e) (w 0x14ac3048b310976 0x12bc43e88cf0c6a 0xbc64be885b01ce 0x22bc1788b890de9)) (q (w 0x2a62178c9350c2a 0x23cc18a80e701a2 0xf0429385908607 0x1cdc42d83031142) (w 0x14ac25d86e70dda 0x12bc0bf82f1126a 0xbc617784a7118a 0x1b9c37687370605))) (q (q (w 0x275446b852b0976 0x298c2d488a110b6 0x9343da82ef05e2 0x12bc12580cd049e) (w 0x5fc25388c5096a 0x92e0c788bb031a 0x43c5e7861d0669 0x233c321869d0db6)) (q (w 0x39c18a84fb10fa 0xbf42f7424d84ca 0x93437784bd05ee 0x12bc43e88cf11e6) (w 0x93645080e709f6 0xb1c177c65f11ad 0x22bc45d880d0b46 0x55c34942c78836)))) (q (q (q (w 0xb1c0e0819d19c6 0x14402b876b045a 0xc4126863d021e 0x104445080e71176) (w 0xbba126c41b115e 0x106c45788bb054e 0x1b8405e823b04a6 0x9364218791049a)) (q (w 0x12f405082f70bdd 0x26d4477831d164a 0x1a5c34a88eb11e6 0x233c1d2810d067a) (w 0x12bc20d88af10fa 0x39c18a88bb09f6 0x1e4412684111142 0x253a086c85b1122))) (q (q (w 0x22bc46a8d5b0cbe 0x106c0c788bb02fe 0x231446a87910496 0x63c0c6824b021a) (w 0x1e44421889102fe 0x43641488d505c2 0x1ed2125cc831141 0x25c0618249052a)) (q (w 0xb41e0824a849b 0x107c25388c50222 0x25f2016c0d50faa 0x35401683ff1906) (w 0x1f5420f84a7118a 0x18b4338402d915e 0x6bc4a78693049a 0x2d9a088c8d5186a)))))))) (q (q (q (q (q (q (q (w 0xb7c4a7824d0a56 0x7240e681f305a2 0x14440db88bb0336 0x31c3b583ab0222) (w 0x8cc016811d02c6 0x231411f817f10b6 0x59c457841f094e 0x2a52016c8d51052)) (q (w 0x25f434983a701d6 0xffc0d7876b10b6 0x1f5401681b900ca 0x22bc20f84a7118a) (w 0x54c46a882902ce 0x116c1ca8a5c805b 0xb60168b8080cb 0x432088c3c10d19))) (q (q (w 0x1bba016c891005a 0xe2c202410d8c5a 0xc8456f41f3870e 0x33dc016424b8b3a) (w 0xa5c29985d2849b 0x59c0238300858f 0x9343c8802d1122 0x12cc686402d9052)) (q (w 0xf1405e83e2849b 0xb861538cbe85a3 0xbbe37e8c431159 0xbc61a1834d089d) (w 0x321a180c45d17c1 0x14445464303860a 0x1f610c807c8643 0xcd639a86eb1881)))) (q (q (q (w 0x1482031c063006d 0x245c54c4351825e 0x20c21afc5b111c6 0x107c4dd43998162) (w 0x21043018a62878b 0x107637e884087df 0x12bc27d8a9104fd 0x1ddc3ba88390fce)) (q (w 0x114c2a3841d083e 0x180c2c98c3b13f6 0x20dc1f788331082 0x1f743a882c4883b) (w 0x12744a187bc887f 0x1bea246c453091a 0x2b0c2a387331a0e 0x1f9c21f8ab9091a))) (q (q (w 0x20d43bb87751072 0x20cc301841b083e 0x107441b884107de 0x2cea1f7c8410dfa) (w 0x180c1f7841d8b26 0x180c20e43ef9082 0x2b1c41a441d9082 0x22c0af8754887f)) (q (w 0x1ba41a686970896 0x356c51e8c490a0a 0x20dc4188497101e 0xa046178777083a) (w 0x13b445485bb0592 0x25bc29483ef16ba 0x180c3ee82c50552 0x2d742c9843f1082))))) (q (q (q (q (w 0xaba21fc84107de 0x35c3bb83a51296 0x107441b8831185e 0x74c41a860308a6) (w 0x10fc61d88a909da 0x74e42083ef16ba 0x13dc1d2810d1881 0xfbe2cb8c7c821b)) (q (w 0x210c0f181c51071 0x21041f58b5d03a6 0x104463e41e3901e 0x78c41985971082) (w 0x33fc5a0810c883b 0x35c0a687bd08ca 0x28f41d2886f0f36 0x30bc61f8777106e))) (q (q (w 0x210420e88310c22 0x20cc2cb81d31086 0x106425340d783c6 0x20e43f88840821b) (w 0x3e468240d781ae 0x2faa0e9cc1101f6 0x35c40741e38caa 0x20d44a6884081af)) (q (w 0x26bc5ae441d81ae 0x35c41a8841083a 0x8bc2388aa081af 0x107656d88331072) (w 0x10fe206858b1415 0x105420d83991065 0xcbc49443999076 0x1cbc39a89b50dd6)))) (q (q (q (w 0x356c41c432f895e 0x1074421448d89fe 0x107630a8c1d1886 0x185420e848d0731) (w 0x8b44ff4399806e 0xf5c01e8268883b 0x12c42f544bd8af2 0x5b414c84bd04f6)) (q (w 0x29435085330d0a 0x43c1bb85c90b9a 0x19144aa88f9122a 0x1b7c36a86d31492) (w 0x10743aa8057191a 0x5441580170322 0x20b406a80f901f6 0x118422b85b11076))) (q (q (w 0x11943de845d1066 0xda44f740f9906e 0x9ee0c884cd099e 0x10fc0b68c0b0d61) (w 0x30f429485310a66 0x293c41c86a309fe 0xf24415827b0cd6 0x3e420683b50b16)) (q (w 0x171441d882d061e 0x115c22983a50b62 0x10643bb80d708c2 0x165c41b85110b56) (w 0x1c4a07cc45d1066 0x1ddc26582f310de 0x20c428885ab0832 0x20cc23287bd0b2e)))))) (q (q (q (q (q (w 0xe6441a83a508ba 0x14a45064299907e 0x11dc41b82990793 0x20d41d288310b62) (w 0xa6641f80d70732 0x13fc26b86810df5 0x12b425988390d46 0x20dc07c8299074a)) (q (w 0x20d406b883108ee 0x30f207cc83f0732 0x13d4288883914a2 0x3e420881af094e) (w 0xe9406b845d1066 0x3e641f8399106a 0x205a14cc5b10421 0x126441b86d3122a))) (q (q (w 0xe9406b85b10cd2 0x2a6440b8836883b 0x1b5436988f9122a 0x20cc06b85b11506) (w 0x107620e8831035e 0x20e441b852b1785 0x107427a850f0a22 0xe9406b85b101f2)) (q (w 0x3e641f8399106a 0x8740dd805113c1 0x12ec2b6819d02fe 0x1c3c37786fb09b6) (w 0x1f9c41c89e9095e 0xf144198d5b0eee 0x14ac334883102e6 0xe6441a83a5091a)))) (q (q (q (w 0x164c3058c3f106e 0x234441b43c581ae 0x164c3058c3f01ae 0x10761cc883512b6) (w 0xb7c21fc2890c75 0x17043de897b0596 0x5cc419872b08be 0x30fc41b80d70fba)) (q (w 0x20c2246c5930c16 0x20d41e2848d083a 0x3e442183a50732 0x203c41f8399106a) (w 0x14ac27b8ba281f3 0xf161db851c8733 0x2f4219ac335038d 0x3304196441d8aea))) (q (q (w 0xe3c03e448d9842 0x154029861c80fb 0xf042098402871f 0x12f628680368963) (w 0x100a265c31305c5 0x136e2cb84110782 0x135a274c4531851 0xb6c2ed451d8bce)) (q (w 0x17fc40045218bc2 0x119461445278b36 0x181c2cd865a8ae7 0x20d40b38d1a8af3) (w 0x149e30385268b8f 0x135a2ebc4650941 0xed42ba8403061e 0xf601e81a28bdf))))) (q (q (q (q (w 0x100a0d1c343191d 0x1262089c40d0226 0x1886230861b872a 0x132e1dd83b90995) (w 0x293a313c3b71205 0x28aa316c4b30a1a 0xc9c5474643984e 0x19560638b4a8c93)) (q (w 0x158e4b285630931 0x101c187845313c1 0x167c07c44078812 0x1abc04482ec81f3) (w 0xb02044c4db14da 0x17b44b2820b183e 0xb0635086890b62 0x2eb2176c5bf1819))) (q (q (w 0x85c4f144db8612 0x85e2dd85fb0502 0x10443a9808917d9 0xe3c35242818782) (w 0x196e3a683e2871f 0xbe429589d30cb9 0x102232ec8eb12aa 0x26fa331cbb318b6)) (q (w 0x23cc1fc83f30aea 0x18a4175466b936a 0x65c00a4671899e 0xc1c26846718ce2) (w 0x65466b4685832e 0x2ec06580148d13 0x1dfc03587808177 0x1a3628488248197)))) (q (q (q (w 0x1a46446806b1139 0x1a8e57981d10b85 0xd2e05c80c70695 0x1a0a355c0bd1501) (w 0x8ec00a468384f2 0x1ab612c819704a6 0x51a357c0110589 0x18344334147842a)) (q (w 0x1b363088c2e8d97 0x1aaa036c1eb00d9 0x440c541eb8192 0x1aae1518ae28317) (w 0xe32231c60f08c5 0xb0c095438d819e 0x2d61e380b48257 0x74a123c60f048d))) (q (q (w 0x13fc09d41d38b3a 0xb0e28c86828277 0xd72032c31100c9 0x13ec197435d89fe) (w 0xb961728aac865f 0xb02341c505153d 0x2e7c0a442c19756 0x1b464d281f88293)) (q (w 0x261415180a31901 0x1b740208bae8dbb 0x63c4bd81bd0386 0x13d43b986d1130a) (w 0x72a368c03703f2 0x9641288023011a 0xa8c05188dc8047 0x6f40e180410046))))))) (q (q (q (q (q (q (w 0x9bc27a898512f6 0x7e40088037031e 0x9bc42381f88047 0x59c41186d10046) (w 0x1a8405386228047 0x1e3c0548840811b 0x1b4600480148397 0x12cc59c818f1af5)) (q (w 0x1b8e2838c248dbb 0x2212374c46518d5 0x1c0644a86fd80d6 0x59c03589d71159) (w 0x12a381c1050f76 0x2172389c59b08fa 0x161c2be83431962 0x81410584dc8e2f))) (q (q (w 0x1cae53b808a840b 0x315c3c780e710b1 0x72c085472d913e 0x232c08383150f1e) (w 0x42e5a78167104e 0x8bc06d846d0d05 0x1a743828745179e 0x152437d89b50df2)) (q (w 0xbbc3c788d71ad2 0x42c447841b02ce 0x22e424b88791196 0x143c28888c3062a) (w 0x227c413872d09ea 0x1be439988b881b7 0x19840ae86c30642 0x15241db88cb09fe)))) (q (q (q (w 0x316425388d71186 0x36c44f88270842 0x13fc30c80b08217 0x209c24b8d6f1196) (w 0x227c447810b0f1e 0x9fc23889248217 0x16b428888b9095e 0x152444f84ff062a)) (q (w 0x129c46182ef11ae 0x125c085841b1246 0x2b0206dc0db104e 0x36e24b80db1246) (w 0x28e0e089c30145 0x42e06d802311a5 0x234a0e5c26f10b1 0xc29a427f8a3e))) (q (q (w 0x12cc27789770686 0x1da423a8a1285df 0x54c0b187b30fa6 0x42c45683b702b6) (w 0xc860e288c28217 0x42e30c810b0f1d 0x11d6259827b0db9 0x13fc28288c31172)) (q (w 0x9fc06b83cb09ea 0x232c413810b0162 0x125c023882681af 0x2a7461c410b9a1e) (w 0x9fe687850902c6 0x106430cc9bb11ad 0x42c44780d7113e 0x1f4a341c27f11a6))))) (q (q (q (q (w 0x152442c81530dd2 0x22b446183a50d06 0x9fc46980db021a 0x42c44780d7113e) (w 0xee41dd82e28217 0x209a13fc3d5079e 0x115437f410b8216 0x2c7467842e3893a)) (q (w 0xeee47c88eb0a6e 0x14de2958c071629 0x2261e0808917ad 0x1a0e36a8571139d) (w 0x23cc1e683311441 0x126436a86d312aa 0xc4c52f4331876e 0x3846414395872a))) (q (q (w 0x157c51486008d87 0x38423889688abf 0x1cb62a882e88dff 0x1cce6188b130cc1) (w 0xd6624c83590b91 0x222a3a7c0e107f1 0x1194113475188a6 0xfc43634755857a)) (q (w 0x325441f425b84b6 0xcfa1f8c83501f2 0x5b4053433f80aa 0x171c41f40a78e42) (w 0x3e61f8849701f2 0x70a176c34d05d9 0x29d407c420d841a 0x171e4c280f887e3)))) (q (q (q (w 0x2eda363c2a701f1 0x202453a8155131a 0x349a3acc1ab0352 0x1dce42c84f10216) (w 0x3a3bbc0bd176d 0x96203ac0b500ea 0x1bf205acb2d050e 0xa0c0ec428789e2)) (q (w 0x17ac1bf808c8507 0x4540b6408d91c2 0x121c5b1411591d2 0x1bf657f8ac886ff) (w 0x19223bec0b90029 0x15c447d479581ee 0x117c4248a9701d6 0x27aa3cbc7c30f46))) (q (q (w 0x255414a8a130ae2 0x223a3cdc4a30daa 0xbb23d7c89f01ae 0x11840b642ed890a) (w 0x82c01d89c48f73 0x2bc1138293051a 0xc046668c5f013e 0x117455282ad0b62)) (q (w 0x15c4113409f876e 0x280a149c45d18be 0x2aba3dec59b090a 0x21fc12c47998f32) (w 0xa9e1538b9d127e 0x1e8a3e0c7bd1779 0x158a3ecc7a50046 0x1b6c38e891508ca)))))) (q (q (q (q (q (w 0x1c7c47c8a110e4e 0xafc39047dd8b42 0x1dcc3d742b98572 0x42c3c742bf913e) (w 0x1b6c2b18a108ee7 0x1c7439388f9122a 0x265a2b1c5a10e3e 0x34b444941938326)) (q (w 0xa1e14388948fbf 0x29ea2b0c60b0ac1 0x185442647e58a16 0x142c36e47e7988e) (w 0x187c20c89a88fd7 0xc3c2f8805117aa 0x158427781d10352 0xbcc1d285950c16))) (q (q (w 0x1e43f5830b0686 0x2c24623827b0fce 0x142c25987e51092 0x2da42d883c88617) (w 0xe94305830b10b6 0x1f9c3f28859188e 0x182c5bb885a8617 0x1f9442c8595187e)) (q (w 0x12cc3f380790a8e 0xc2c208884b0a16 0x27dc1ea40799612 0x1e603c88108617) (w 0xeb20c8c191006d 0xc1c00443838706 0xc1e06d88ac8013 0x1a5c10e84f90385)))) (q (q (q (w 0xbe4468840b02fe 0x212428283a50c56 0x23fa1d6c52b0822 0x16c41d6884b08ba) (w 0x14ac2878b4d10b6 0x213442c8079109e 0xf2651981c6875b 0xd46295850506a1)) (q (w 0x1fc41d6440b876e 0x13e60b48756875b 0x197434b85618116 0xbe408380d71352) (w 0x1de44258d0b0a0a 0x106c21084151092 0x1e44278853075a 0x143c26a898680f3))) (q (q (w 0xed4201407980f2 0x19a41a8830f08a6 0x3ec32443ad8d66 0x216c33f87be8be3) (w 0x187e229845d08be 0xaba03cc079006d 0x1e921e4c52b0792 0x107232ec7a300d6)) (q (w 0x14ac0e3835105f2 0x11d445d41c78f0a 0xf2c46781070a0a 0x41e450850f00d6) (w 0xcc220ec4211701 0x356c0ae83a509c2 0x3e420e88af0846 0x22841e588cf020e))))) (q (q (q (q (w 0x57630a8c1c820f 0x165428781070b55 0x4345c041079052 0x572198c829020e) (w 0x129c414415d882a 0x11d60838415083b 0x1386083810d1051 0x18ac527817f1659)) (q (w 0x237c4fe88bb082e 0x167c4a782a50482 0x3e42d381070796 0x20a428785950662) (w 0x1fd401387228483 0x16542d386dd1672 0x20a4013c50b0966 0xcc407c81070796))) (q (q (w 0xcc652a82ae820f 0x9043da81071176 0x11d445784e10f22 0x8ec05e8256820f) (w 0x95e5c080f88483 0x14402b8b8f0385 0x11d65b78078882f 0x22442ca850f07fe)) (q (w 0x8940de44e1820e 0x3e40aa86b38352 0x143c25383df09c2 0x2244016880d1052) (w 0x23e453943df820e 0x20a2270c52b11d6 0x10441f046dd8a1e 0x3345ff47238782)))) (q (q (q (w 0x192437047e581f2 0xf0405c80c7100e 0xe2c36e84908fcf 0x328c19385f10926) (w 0x129421583c10b2a 0x10441ef8ab30e46 0x95a1c5c1071122 0x2241c586e1092a)) (q (w 0x1f9c016824d101a 0x224420883df0222 0x11d407c4089820e 0x10443f38089019e) (w 0x41c44883df0222 0x1b7c12182588113 0x3e431d8a230512 0x20a44a7841704d6))) (q (q (w 0x168c457879101ce 0x228420e841b083e 0x93445d8ab30112 0x41c448802d07be) (w 0x2d2044c0790b3e 0x13341268305197e 0x222083c18f0966 0xa542e94111969a)) (q (w 0x12cc13d87ea8487 0xc5c1fc42578a1e 0x16cc63240ed81da 0x5b412d8d328717) (w 0xc3c188829f15aa 0x173c05980190672 0x276c1248cd501da 0x292431788f90d82))))))))) (q (q (q (q (q (q (q (q (w 0x17a43a487410e86 0x13342a382f302fe 0x1e14259856916d2 0x14a4299852b0a62) (w 0x8cc2d8878906f2 0xe9422e838b00f2 0x6463185ca8033 0x661d285b108ba)) (q (w 0x1d1a059c2bd1a69 0x1e405988e10d02 0x1db41d2808908ba 0x660448019052a) (w 0x2ce3a386db1505 0x1e142b485470bd2 0x96e2d8845d0a56 0x23fa14fc18f0169))) (q (q (w 0x2242d8845d04b6 0x224271877284b7 0x6bc3c08b4d0fe2 0x129c20d87830a1e) (w 0x175465f43398efe 0x63c14f8305099a 0xce43c284b31672 0x1dfc2538d5b0a1e)) (q (w 0x1e045a68018853f 0x106c3c1850f035e 0x1dd43c7877f094e 0x120a00cc29f01f2) (w 0x1dfa14fcb0f02fe 0x138c447433982b6 0x143c62b88830fe2 0x24da1c5c8850112)))) (q (q (q (w 0x220c3f8888f04ae 0xe2a1efc50f18ae 0x245468a85470ad2 0xf7c07c8cd50e5e) (w 0x1e8c4408b4d0112 0x220c3f8888f0672 0x1a643bf850f18ae 0x6219cc50f0efe)) (q (w 0x143c2ca833907fe 0x1e045a6825a8033 0x641e587f10f5e 0x2d34601808884b7) (w 0x2a6a19cc01900f2 0x1ebc03c8089074a 0xce45a683cb0fe2 0x641e587f10f5e))) (q (q (w 0x315c449425b84b6 0x6943c143398f02 0x620d2c50f0b2a 0x69462b807907a2) (w 0x1fc43d7850f0112 0x96c19c80190796 0x4bc33b41a58a1e 0x692097c5050a56)) (q (w 0x14145e941a5969a 0x1e1428281c684b7 0x71e3f8878f0032 0x1dbc27381570725) (w 0xd0c14284ef017e 0x9ec5a685350112 0x71c259862d0ad2 0x143c03c8595074a))))) (q (q (q (q (w 0x640ae87830796 0x4340d287f10f1e 0x2b743f44019834a 0x43607b8014817f) (w 0x266200cc019006d 0x434608415d963a 0x12e42ba8350821b 0x3e20d2c7350dd6)) (q (w 0x3c460841c78f32 0x2aa4126410d821a 0x94e12980f8849b 0x305213dc603042d) (w 0x129c01b433981ce 0x4c00786d086a3 0x14ac0d287e88027 0x170c0e884ea834b))) (q (q (w 0x8ec1a386a70d46 0xbbc25980150a6a 0x153c4b1438b8b2a 0x142c259824c8727) (w 0x141417c8bfa849b 0x156424389e287a3 0xfe6287881a87bf 0x1cd21ffcd5b1035)) (q (w 0x41c1a84417960a 0x6ac00a410781f2 0x5546a180cf017a 0x29d459681558022) (w 0x12ea20ec0110d66 0x14140aa84ad017e 0x12b40d841558a56 0x1fa439a86eb0976)))) (q (q (q (w 0x7440d482250146 0x14ac20e817f02aa 0x206c08388a30a0a 0x314453d89230112) (w 0x3e42ca83f90b4e 0x4141f5842307d6 0x1d7a051c3510032 0x55634b808b02be)) (q (w 0xfe42d3892307a2 0x220c17c80190b2a 0x28c44985050822 0x248a0d8c0f906a2) (w 0x1e9c1ff85050792 0x104444180190362 0x6c61a880a31126 0x9342668cbf04b1))) (q (q (w 0xc9c1c58197029e 0x184430582ef07f6 0x38c259850b004e 0x224c20881b11146) (w 0xd442ca84d50146 0x1854472402781f2 0x14140d24027804e 0x38e3e980a385f2)) (q (w 0x6961d2895d0fd1 0x2220d8c885111e 0x21ba0e8cb4d0146 0xbe40e887b3074a) (w 0x7463f880270032 0xee404687b90229 0xa3c4aa8915079e 0xbd436a86d3052e)))))) (q (q (q (q (q (w 0x29443784a313d6 0x22e43d483a50b62 0x1e41bc81d11166 0x2d3404482570362) (w 0x6407c80270fe2 0x22e46ba87c883a3 0x38c1d286e8849b 0x12442a3814d049a)) (q (w 0x237c00a81ab064e 0x6c40e882a513fa 0x64082842304ae 0x143c013849706a2) (w 0x3e45a680890fe2 0x5fc32f408980f2 0x107444f88950363 0x1fc40448411020e))) (q (q (w 0x165401b850f169a 0x22607c802706a2 0x41e3ac83a5150d 0xaec15b82e911f9) (w 0xe9431a80650526 0x44422e81070b62 0x3e41bc850f0fe2 0xfac211807901ce)) (q (w 0xd4400c81050112 0x9e01b8027092e 0x22622a85b311f9 0x17aa083c5050791) (w 0x1ce43a385c90656 0x1ae43f085b106f2 0x9a088c6b1122a 0x6600c807904d6)))) (q (q (q (w 0x9e21c84490025 0x4a03cc80b07ad 0x24b40e8c437088a 0x1f0c07187c8849b) (w 0x95e31b868e81c7 0xade44589171709 0x33ea174ca1d0f01 0x14c40b642ef922a)) (q (w 0xa9615280f88657 0x264a1a8c35507c1 0x1ba21c5c2f10856 0x322413f43c98a92) (w 0x15c460943f98aea 0x23c41c389e287f7 0x2ef21ffc59b090e 0xa407c441d8b7e))) (q (q (w 0x10de2c383e48053 0x19aa21cc1031169 0x33407c4449862a 0xe3e132838e819b) (w 0x1232060c0c101f1 0x296223ac34d090a 0x8ec07c448d874a 0x15445cc856a8477)) (q (w 0x129628689128923 0x3e20c4c18901f1 0x95407c425184a2 0xa6e14d80f884ab) (w 0x3e2151c2a301f1 0x96407c40c98192 0x2de05b80f884b3 0x3e205ec0bd01f1))))) (q (q (q (q (w 0x33c07c40c5818a 0x6360c680f8819f 0x3e211cc23901f1 0x65407c418f831e) (w 0x65e0cb80f8832b 0x3e20cdc23f0335 0x2cd407c424f849e 0x138e53280f8894f)) (q (w 0x3e2273c64d01f1 0x2ccc07c44eb965a 0x142e4ea80f889df 0x3e2286c87b01f1) (w 0x125407c450f8fc6 0x14d649f80f8892b 0x3e22accba501f1 0x264407c456994a6))) (q (q (w 0x165665e80f88ad7 0x3e204ac09501f1 0x290c07c45a3932a 0x17264bc80f88b87) (w 0x3e2023c04701f1 0x2ebc07c45cb9026 0x7c60f880f88b9f 0x3e22eacce101f1)) (q (w 0x270407c45f19312 0x18de11f8cba8c5b 0x3e2326c23f1461 0x2c3407c465f93fa) (w 0x19de3eb80f88cd7 0x3e22fac5f501f1 0xac407c468192c2 0x62e0c580f88563)))) (q (q (q (w 0x3e2347c91301f1 0x291c07c46999006 0x1a9e61180f88d47 0x3e2150c2a101f1) (w 0x1aac07c46b3942e 0x8fe11f8b208d57 0x3e21c6c38d01f1 0x34e407c46c19a76)) (q (w 0xb4616880f88da3 0x3e2170c2e101f1 0x1a1407c46dd931a 0x19c633880f88d0b) (w 0x3e2344c68901f1 0x2ec07c41eb83d6 0x1ab635680f88177 0x3e2085c10b01f1))) (q (q (w 0x340c07c46e997ea 0x1d664cb80f88e93 0x3e23b9c77301f1 0x2d407c42bf857e) (w 0x90612080f8816b 0x3e20c9c19301f1 0x2e9c07c47758eee 0x1e664c580f88eef)) (q (w 0x3e2153c2a701f1 0x96c07c44c5898a 0xf461e880f884b7 0x221a07cc4a501f1) (w 0x212a252c88d0032 0x59c3c087a384de 0x11cc23582b88f73 0x1f5e13787808573))))))) (q (q (q (q (q (q (w 0x31043f1c9a1055d 0x1f0a3f3c5dd0a52 0x225a3f5c4f100d6 0x16423f8c4a500d6) (w 0xd422c8c5c10472 0x23521a8c40f0782 0x117c23888ab127a 0x1fce2cd8bc68b83)) (q (w 0xe623facc6319a9 0x216c4278859017e 0x1fde137877e817f 0x1fe624b89ab094a) (w 0x142a3ffc7f71091 0x8457c48038d46 0x23e443184e11726 0xb5430048098a56))) (q (q (w 0x117c67142d58bee 0x13c4685480b81d6 0x35e03580d6901b 0x1ec2407c58304a9) (w 0x11c411747d98fb2 0x70c5cd81bc9023 0x13fc25783d29027 0x144458085aa87a7)) (q (w 0x206e24b89ac902f 0xcd627f852b0669 0x28bc1ca831900f1 0x220203cc2f914c2) (w 0x1bb46914395866a 0x206c5f88892903b 0x13dc295860b1142 0x208e44e8019112e)))) (q (q (q (w 0x208c1cacb730729 0x6444b8d4b112a 0x1bb41cc4823913a 0x209617c8a2d0d6e) (w 0x35b2413c019112e 0x5b413f89070cf2 0x14c422b84610222 0x152461e82990a66)) (q (w 0x182c45083a509fe 0x266c4138895187e 0x218444c80971046 0x224c00c8897020a) (w 0x19e6425889d1036 0xa2413f82450ad1 0x23e437b85cd1ada 0x5b448387410e86))) (q (q (w 0x14c422b84610222 0x152461e82990a66 0x22841d284ff0b62 0x30fc6a5860b1336) (w 0x224c08288611132 0x6444b884b1036 0x225a122c679113a 0x91444a8019072a)) (q (w 0x2fc44504395913a 0x14ac27b83950c16 0x6444b8245112a 0x91644e881b1126) (w 0x14b422c828b0e41 0x310424d80690302 0x1b54644860919f2 0x255432789b50dda))))) (q (q (q (q (w 0xf5435d86b10d6e 0x1d744508677015a 0x58c08c83c90f4a 0x212c430889902b6) (w 0x1f141d285a709ea 0x6444b84af02a6 0x266c61f889505f2 0x227c308810518fa)) (q (w 0x206c449889d048a 0xe944a3899e848b 0x164c3498019112e 0x1f1415e881b1126) (w 0x9144be884b02a6 0x832122c819113a 0x171c0c785c312f6 0x1fbc2d084f51032))) (q (q (w 0x1b6c646420d848a 0x1d741068727072b 0x9143dc889302c6 0x1e7414a8858841b) (w 0xd8e1b1844e88b3 0x170e54483391095 0x27922e3c18f006d 0x2f412a43398672)) (q (w 0x23cc48a896a8cf3 0x8b611680369033 0x23cc4da8ab707e5 0xfce22d854b0636) (w 0x206e22e85491031 0x258a2b1c45d0ac5 0x164c13d4823874a 0x209e1cb856684f7)))) (q (q (q (w 0x1244081c10310a9 0x1c7448a89b50a92 0xe02414c7250e16 0x161c20184ab0e2e) (w 0x2e640fe88548703 0x1c5e3b2827e83fb 0x15242b88b2f0bdd 0x15bc63385e08ecb)) (q (w 0x2e1c13d482b8b5e 0x6430182ed0fb6 0xdcc009427b8b2e 0x20b6220843504fe) (w 0xb7a418c06b0f71 0x89401b483395ee 0x20d64a6878c844b 0x32a41bc26b0f19))) (q (q (w 0x9ac3c0483984d6 0xecc326877e9077 0x9b44d788368767 0x9b413588348c9b) (w 0x19360b3864d1072 0x2bb444880970ced 0xc5427f83a906ba 0xdc0b4875b1752)) (q (w 0x193444087f901ce 0x1fda1aec1670efe 0xd7456d888d02ce 0x43c2e08b7e86bb) (w 0xce43c687d11ae2 0x1f5c44e433989e2 0x25c01682b30672 0x26bc335825105be)))))) (q (q (q (q (q (w 0x26f40b3897b02d2 0x16f42d785890d8e 0x184c326843d0ad6 0xdc008835d02b2) (w 0xb4403a82ea8673 0x6640eb840f0262 0x15f42c380110672 0x184c1ae843d0ad6)) (q (w 0xe020ccc64d0d8e 0x161c2be847b0496 0x37c26c872a83af 0x1d9c6b88d4505f2) (w 0xb4645b878d0fa2 0x1e1415e86e319c9 0xb4413788c90ede 0x14ec1b284ab08a6))) (q (q (w 0x5840b481590026 0x16bc0b381990b8a 0x1b1c30985e30ad6 0x2b6c2b581d70c9a) (w 0x75e30983af0c9a 0x33aa175c6c704a5 0x13d41288aed061e 0x37c1d4868f031e)) (q (w 0x1d9c6b88d4505a2 0xb461e5878d0fa2 0x1e1c04b8765079d 0x1e1407c85690d46) (w 0x255412d89b5122a 0x23242d0871f0e3a 0xdc168850904de 0x4c23d816902b2)))) (q (q (q (w 0xebc0eb84430882 0xf2c36386130b8a 0x59c0cc864d15b6 0x1bbc35c83d483af) (w 0x9bc3c282f9097e 0x37c17c8b0285a3 0x1ec43e88d71116e 0x70427a82d10f1a)) (q (w 0xa84033817f1472 0x1aac014825112f6 0x4042c485bd0a52 0x15ac2f186a7012e) (w 0x5a40ac84a90cd6 0x1b1c3098ca902c2 0x6643268adb0796 0xe42033c1d702ce))) (q (q (w 0x19c01b41d78a8e 0x184c340803680cf 0xf2c32688310d22 0x2c0a150c0670332) (w 0x5a40bf875d00ae 0x13ec3f3858904a2 0x1974150870105f2 0x225c0ac81610b86)) (q (w 0x32c41886910032 0x6641e5806b00ce 0x184c32686c702ce 0x177c098863880cf) (w 0xda065c43d06de 0x6363ac8131831a 0xbe427d881d0d6d 0x2d7c2ef42a1945a))))) (q (q (q (q (w 0x300c06b42d18bba 0x18402e88768673 0x117c533435d806e 0x16cc2e64365876e) (w 0xe0627d8c4086df 0x213442480231095 0x26004802e8723 0xbe1a1834d0895)) (q (w 0x30221a6c0671095 0x91441d43af87f6 0xba21fdc84b0b3e 0x14a446d42e9848a) (w 0x7442a384531242 0x16ec40085f91876 0xe9400c889709fe 0x19c44985a90846))) (q (q (w 0x91442585930c06 0xf74359443d8b3e 0x108c21e82c90da2 0xfec2d4884b00ce) (w 0x1fbc2dd85930c06 0x10f601b859f048a 0x67444a818f0851 0x7f42b38855069e)) (q (w 0x245438585eb1776 0x1b4c36c821d136a 0x258c5118c8b08ae 0x224c1b983a509fe) (w 0x152443089af03a2 0x6444b843d1142 0x108c2624373806e 0xacc1b9859f048a)))) (q (q (q (w 0x178a214c56b069a 0x1c2c2b385290d8e 0x224c1d285eb0e8a 0x22842a489af06e6) (w 0xacc00c8897087a 0x15f42d384f50b5e 0xd3421143738852 0x10a42be85a906e6)) (q (w 0x17aa1b9c59f048a 0x16f4168442992fe 0x30fc16f822912f6 0x1fbc1b986c71006) (w 0xdce1fd8611006e 0x1d721fdc047006d 0x140c4d6816310d2 0x10f6122820d112a))) (q (q (w 0x10ac2e486c7089d 0x59c02183c3172e 0x32407b811d02b6 0x168c25383670826) (w 0x110e0b383fa86cf 0x42c61785f11155 0x31412c86c705b6 0x129e44188a30262)) (q (w 0x12140dd85170011 0x17ec2ae82130ab6 0x70c01b40098bf2 0x22bc58884f50387) (w 0x42c61788ab0012 0xfc416b82d305b6 0x162412c82890d8e 0x129c27381970b06)))))))) (q (q (q (q (q (q (w 0xda003c0c5000e 0x10f400280070b0a 0x228a002c1670886 0x42c31680370a1e) (w 0x1c5405b823b05d6 0xda003c00502ce 0xb6c3cc40098312 0x1c5400388ab185e)) (q (w 0x1621e800502ce 0xda003c05f006d 0x1fa445180b78a22 0xaf4483874111f2) (w 0x2294457893b109a 0x1b3464e830718a6 0x11ac39044a78032 0x20a4147829708e6))) (q (q (w 0xea45888653117e 0x152427e85b10b42 0x1d7c49d88a706f2 0x129c4558ca502c6) (w 0x6ae0d5803688d7 0x10c42c581f309e6 0x22942ce8649064e 0x17940a980f708d6)) (q (w 0x10c638f8c3083e7 0x228c01b818f0d81 0xc9c021804d07fa 0x11ae1d4800d061e) (w 0x16dc39082f506c1 0x17b42a785510442 0x14a415e85670e12 0x2dec50085e1109a)))) (q (q (q (w 0x10145a984530346 0x245434e870b08d6 0x168438e87270e4a 0x220c45383a90a12) (w 0x42c36388ab0bca 0x129c07b837903e6 0x329449d815302b6 0x2e720f9c1630ebe)) (q (w 0xd86363853506d6 0x17e41098219009d 0x45c1f882db05a6 0x163c006874904a2) (w 0x93c003811c822f 0x25c43883ce880b 0xed408b840504a6 0x166c5a984090b1e))) (q (q (w 0x22ac07b81f3115e 0x11aa08bc883094e 0x229428085a11772 0x129c08b88ab064e) (w 0x110c441843d000a 0x10c208bc1630ebe 0x7ce17c8d2311d6 0x5fc44185691146)) (q (w 0x101601b82d304b2 0x44c03d858b0649 0x3dc0278147042a 0x101445281ab064e) (w 0xb4c2e4816302a6 0x228a0a3c4a71156 0x141c452803701f2 0x22ac16981470a02))))) (q (q (q (q (w 0x10f40028443094e 0x51e08b811b0232 0x9640bf850103e5 0x7cc2e388a283e7) (w 0x144c0e041f384b2 0xdc594818f034e 0x22940f983f105ae 0x63e25388ab001a)) (q (w 0x2c4410c8b2b115d 0xb6c08581ad009e 0x3414486c707e2 0x6b62c68252801b) (w 0xc94279821900f5 0x340d681ab009e 0xc9c284816302a6 0x46c0a3818f0b3a))) (q (q (w 0x22ac07b81170232 0x142218883094e 0x1fea002c167087a 0xa8c0c9400d827a) (w 0x1ee0cb8758809f 0x3242098367038d 0x46e64a8004822f 0x14ac1d68c3d110d)) (q (w 0x54c071413d874a 0x4f4458829908ca 0xe9424b80470b8a 0x13d42cb84190032) (w 0xeb445d40e3993a 0x165c61780e313a2 0x38e24b80470832 0x223446a80a3116d)))) (q (q (q (w 0x46c24b804701c6 0x352a071c43d000a 0x35aa09ec4190b2e 0x23542d888570eaa) (w 0x1408d80e3027a 0xf243e840e3887a 0xe940c588c102a6 0x22dc12d895a828f)) (q (w 0x23541d28857028e 0x42c36386cd111a 0x46c24b804701c6 0x9a2071c43d000a) (w 0x3dc43b414797ce 0x38c01b40f181e2 0x33ac615860081c7 0xc2cd84e70b12))) (q (q (w 0xb6c2fd418b818a 0xe240bf86e9031f 0x14ac2e987350dd6 0x166c062818b116e) (w 0xb14363810b0512 0x314c15188051182 0x24442c3818e8317 0xb142cd818b01e2)) (q (w 0x62e62988050546 0x174c2b78c891a39 0x1b4c47c89b50b9a 0x1d9c1bc8a2b0daa) (w 0xfc414481fb02c6 0x20143d886c70216 0xa9462984531182 0x6a401b418b8316)))))) (q (q (q (q (w 0xa8c16282db1656 0x20141f8818b0ab6 0x32e20c9c40118a6 0x47416d80250dd2) (w 0xa8c16280c50326 0x20141f8818b0ab6 0x161c65c402598a6 0x3c41a2864905b6)) (q (w 0xdfc0968095004a 0xa6c152848b090a 0x62c2ad82a3058a 0x96629880507e2) (w 0x156c01282db0bf9 0xa8c16283f10316 0x3462012cc53100a 0x3bc2b786d302f6))) (q (q (w 0x27aa0c5c9eb0946 0x166c1d2818f0b5e 0x201415182c50512 0x63e363810b18a6) (w 0x199417d809d0c39 0x16d42998a3714ce 0x279c07786d50ae2 0xde401883a50e62)) (q (w 0x27622981fb118e 0x14a4273858d0d09 0xe9433480ef116e 0x25404e8877018a) (w 0x122c242837f025a 0x104c446818f08a6 0xfc408587b1004a 0xa2436382a50536)))) (q (q (w 0x38c6298805000a 0xb42012c11b087a 0x253c2dd8b9d03ea 0x17940bf862b0216) (w 0x25408c8258812b 0x29c45494095916e 0xda04ec95511f2 0x15d464488c101f2)) (w 0x25544da8a9304fe 0x25c51186d50da6 0x1e6443b8031118e 0x3dc88d00f6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(2,84119082680372),(3,10268778631),(4,11611185204),(5,995412076083191943),(6,15436374040),(7,119860593524871),(8,163),(9,14631420108),(10,9798992004),(12,2040039),(17,123703179010133),(18,103914117185588),(19,139103053660317),(20,103366039478324),(22,139649050722388),(23,1008927826794635420),(27,168),(28,13208337187768711176199),(30,32039153918684608174850087),(35,1008923425862000692),(37,9076798002144061571207),(39,95118024548404),(45,314473646274736963223181254703),(49,10268778629),(50,53332153065494),(51,16980385847),(52,47189743978921096183509524786616369169),(53,16979255381),(54,1207024624592855044),(56,125352446558233),(57,389300641935207681905832873525591345864708),(58,74357239914028594649202823),(59,59847953106111429574983815),(60,7221379650167080335993451045363716),(61,5030604622323612073784547826475060),(62,131402243891334),(63,1148555360644874430),(66,4686035996358533095479),(67,1022563257273840241868556894227),(68,4612172460519565484112),(69,1477237856945774609),(70,519972560685230347577418159904106148741164),(71,124825649627337670324174870),(72,9408852905719624155286),(73,572025878931578974),(74,5172628536107439958445602586140724),(77,15089819494548301324294),(78,1878082966619258965),(79,314474552821496187610827604021),(81,69827377799253),(83,519972560624343499849060016147181626384428),(88,6235476935654773530676),(89,210565000339543),(90,70126147123832480853164084),(91,16712016101),(93,86321663098932),(94,117107988783156),(95,9372081021901787922486),(96,86321931657268),(100,117108257234996),(101,77380587534781988810170556),(102,117108525670452),(103,117107988668468),(104,1540298698364862486),(107,8322211925),(108,14647012062339038109700),(109,138555177050236),(113,139648245088308),(114,1711436585125765173),(116,14647106643980540108804),(118,1540282755446136839),(119,563009333559427132),(120,9150553418602596302968),(121,563017030409396318),(122,9335178527112722612397),(127,117658348617879),(128,954848893111279751),(129,911232072313289886909969596463),(131,563005484463005721),(132,139104932782293),(133,138548733771828),(134,69823657410009289765101700),(136,103065612158152291971088439),(137,9076798001593970114713),(138,63473212927221098099349964316182241324),(139,968391030490734644),(141,84120760401972),(143,31435650401713008331137047),(146,1148557008704381135),(147,3136315803644664659985),(148,463918596079878212),(149,1139513522008613011),(151,4612140928724499865629),(152,11074052148),(157,1612358492500017239),(158,1121522215726424217),(163,13245041498340280549398),(164,63477857651016838702289960075111202847),(165,14966268001),(167,8560320698774942154901),(170,125736550088388778593386521),(174,3969679664935341329451999059053977205815590958),(178,1148522919883980959),(182,2576128490155799620174094440783916),(183,32644834507279763107266628),(184,136349710483484),(185,140204444410069),(186,9445881518899099844731),(188,4612231011162609123348),(189,227056064151631),(190,207266465685605),(194,1315079681447600132),(195,1315106069726666756),(196,95119098552372),(197,37782732329129494626926638),(198,103364361756724),(200,15369281669),(202,125905692565556),(204,139103321096247),(205,1026915284114505781),(209,1144037465621373086),(210,69827377799265),(213,15503515783),(214,124807187431476),(215,136904768676053),(216,90718098727009),(217,572025879065829473),(218,1148555359034204319),(225,127555161325704),(226,69825901371479),(229,138546787590169),(231,70617752567242752958995143066976354370),(232,139103053717710),(233,69823657410009289765150852),(234,13577290084189959757871),(235,8191291231262276173935),(236,102266259734690),(238,1657381842846064677),(240,1657385142991847469),(241,88558502237201202464522306),(243,9335169515514951745656),(245,959348643239198744),(246,3726679203735935795280),(247,436900846740488214),(248,1148557003401363480),(251,138554371514557),(252,66527433515093),(254,945894393560854487196821233711),(256,140204712829085),(258,13208337187766832455727),(260,61147003097275227364555517762478899266),(262,1031441972680376372),(263,562167574183426718256319061290772257718327),(264,4686022490508124471376),(267,77380661434359819607441570),(269,8412688192241069621380),(274,1450159),(275,572024229395677246),(277,7822131125818600448055),(278,1450129),(279,69825901346903),(282,8377360631211311268886134110142508),(284,12550823988),(285,12013690932),(287,1139494275453984792),(288,959370085729984564),(289,1711436585125715997),(290,117658012811350),(291,1139547610023633044),(293,8523409190731657134287),(294,9408979015305484943522),(295,103914923008052),(296,103366039732276),(297,103366039601204),(298,97867541938228),(299,2150183033198864486649485104529412),(300,103365100077108),(301,1878104405485199412),(306,1540287703248216083),(307,1022571721747150195295640870967),(313,1477237857079992337),(317,5172640921854951772798665044017308),(318,124826092322162295106363431),(319,12544263398417475207174),(320,9187478468785342161058),(321,1130507421997170850),(322,4686035998007330529311),(323,1139536064412590180),(329,572010484828979222),(332,4686036001307006582864),(333,12685107252),(335,34897321348528111394905332454234348476499594002478),(336,463926292660912148),(337,12684992564),(338,12684861492),(339,1148557008502423604),(342,572010484829143110),(343,1531279404347662361),(344,139102516387892),(346,144295676237479092629783422816950273032236),(347,4686036001307275018300),(348,314468810017930061362114166815),(351,1135024762164027444),(352,519972560685161018099072178292426002579486),(353,4021673968383801278492),(354,140200551743650),(355,208915598254109),(358,77380661434359820144066734),(359,1153058409174204585),(360,9445872513899270996140),(362,1148555360443678942),(368,130305819648052),(369,15054128489496455077954),(370,881516675039932465394288345092),(372,117655797940277),(373,139100167503924),(374,9445881518899636953303),(375,1860091657988317287),(376,1135030266232430748),(384,572025878663061564),(385,8449622214436684669076),(387,138555176222816),(389,180875367579668),(390,125358017388676),(398,108211478896886720403791879),(399,14352026303792258015238),(400,9298194910891219886167),(402,609136323133350497794323972231),(404,999917878961823879),(405,21104030004188964360348868416266231852),(406,126457663250566),(407,14056914439506230026321),(408,454916894382858265),(410,68726389776469),(412,572010484829167671),(413,4685936913318305644566),(415,12101532530699741110277),(416,15053020595190753755202),(418,923326993851793540),(420,572025879065796695),(421,7859245309593845407878),(422,139103322161238),(423,32946955232168386186657838),(424,69219305198682468769243342),(425,14093884498193162887207),(426,1031444175731146949),(428,114860939934234693262360653),(429,13577299091389214728261),(430,1116972981668618360),(431,4686036000207293308959),(432,140204712763444),(433,9298167940976811319452),(434,3579060210201847390228),(439,208915598630972),(441,139104932773974),(442,108210962388052657274740804),(443,1711554783766814797),(444,67),(446,2251609936497299083896645445173292),(447,9408956492909435781240),(448,1603340847884836949),(449,131406673617100),(452,1603340847884836900),(453,5111783783781284830813735114940572),(454,1044961021926613044),(455,56826647010265992777517147403539652617),(456,963886876610789430),(457,4685909895568496910398),(458,28790497297),(460,1603350193733673028),(461,139648245415964),(463,15385147562957692182545),(464,23623114829),(465,13577299093589848596497),(470,74356907868082182910910549),(471,4685968444013859741716),(472,15034097808),(473,954848893110493205),(477,126035202730826948493983789),(481,999917878961578119),(482,436896998315253785),(484,4685936918815528378399),(488,1878069770868924468),(489,4612149944720048955421),(491,32039670540121858879045636),(493,38387453524886736060530736),(495,77380661434359820211380431),(500,13134644787616139747413),(503,139104932790487),(504,103915527094324),(505,15237479035876695269455),(508,886467830734173181430481453062),(509,123159597752372),(510,1477236208819634246),(511,77380661434343326463181007),(515,4990007617582793320964181610594312),(517,68726255444053),(523,14057162137485802512482),(526,5172638446579336084822732423004308),(532,38387896273773801046147134),(534,31435023104297871358459911),(535,8121024609),(539,1130522268021588116),(540,7464189208867978022722121358434310),(542,117658012532788),(543,103912238260321),(548,124832438029156795909070902),(550,1135030266232471708),(552,126458937524254),(556,1134992872098414645),(561,9335174023513430991036),(570,9408947489558740271319),(571,68726255525973),(576,591802740230241978953385951254),(577,59152755433121046056936128967443071012),(582,1589827849576562756),(583,1008928926440464542),(584,115465993148859566279753775),(586,1026939476591665204),(594,116556286443604),(600,9076798001594171441305),(602,15436906723),(606,15638257893),(608,4612122919274128310294),(613,32040334631918460121686022),(617,4058752123909970722864),(620,136354743648361),(621,8449599695888791535749),(623,1720444884026613847),(624,1878069771070382148),(625,97868145918004),(626,5111721883152247919017174500581509),(628,122603667521633),(629,124807187562548),(630,1148557009912176828),(631,124805576818740),(632,139102516093015),(636,15099936784),(645,9445872512250003554356),(646,126037453139026698543071284),(654,59485062437019035182294596832415137836),(655,8120885333),(656,139105000063196),(657,38387896242240905932324934),(658,4686036001307274756156),(659,9408979014206107541666),(666,140204712886324),(667,1010273924621897149609019056194),(668,1540281106178498585),(672,7159948112750666827515162131636233),(673,130307430383788),(674,138554371571884),(678,126454105686044),(681,14093884496543895789647),(683,311994441502579288907440308268),(684,103912170749980),(687,5172623584951930275257692554887330),(688,12102077479448792711193),(689,4686036011203081019479),(690,3800421139084684238868),(692,1031427680103465012),(693,1153060609606778932),(697,572023680109649951),(699,1157562008867946598),(700,77078356178959722744570018),(701,2576128491667288936085707345477676),(712,9408947487359112798260),(714,1139548159779504180),(722,126454105686112),(737,117658347577367),(739,15369281588),(740,135802303709236),(741,7859209280796557885492),(743,56825564738566216843952152),(746,135802303840308),(747,1585336894332993567),(755,33551491928950896100589612),(759,7261711771709979369254528056352851),(760,563016480653484084),(761,1148557008704086178),(762,9113736533434378256436),(766,1153061708313116862),(767,1148557008569884834),(772,13208337187768711438383),(779,1842008532686258180),(780,1135044009791570044),(781,193520556818511),(782,1787965337157812228),(783,9224493486494681063478),(784,193522570109007),(785,1819512527466643500),(786,14094852773211485429791),(787,436896998315450399),(788,8560320698775009263749),(790,666601472448569396),(791,3547445),(792,463918596079403028),(794,53332421566486),(795,8264825944947502260245),(797,68726255525948),(801,544992736026804241),(802,3547417),(803,68725986926652),(805,36875595197513759977611284),(807,3547421),(808,3547423),(809,4686036011203483730014),(810,7969952822022145908869),(811,3350821),(813,66498779337617298539855896),(815,103364630306868),(816,1540287703248683030),(817,74357424381469331744276617),(818,1783483730447679532),(819,1842030525603495980),(823,1841999188716781584),(824,574473397570477062181033656372),(825,2924873),(826,115465033918169381509677135),(828,959364588171845684),(829,138553766912067),(830,3252537),(831,1148555360644874399),(832,9445854487954815524916),(833,194072191590460),(835,1589900967972503632),(836,8449626711987856973876),(837,15906668685),(838,16644374633),(840,1139547059529613432),(841,1144031963700273247),(844,139098758209588),(845,3481929),(846,3514697),(848,14942340130748496445506),(850,14610298737421724516418),(852,15385147559110341443610),(854,1031427678694064180),(855,17114325164),(858,1026943868463816800),(860,3514709),(862,13208364209916567396390),(865,463924093771833369),(866,3514711),(867,16980090932),(868,1896082519909613618),(869,140202833731759),(870,139104932782233),(871,13134550210374361784388),(877,3514721),(878,117110606028852),(880,1143994578694602878),(882,80273342496822),(884,137999716352052),(886,3481957),(888,140754200477925),(889,4686036001307274739750),(891,3449191),(892,3481959),(894,115465624213968196417077318),(895,12618144958001673658393),(897,5645275696490196148279),(900,66527701630993),(901,3481969),(902,684627416702812184),(905,9408852906269715611783),(907,983027153798351774229889196038),(908,140204444491989),(909,544992186069606422),(912,262470492037476332793191841836),(913,1121517267924459716),(918,314474553006017673192249245754),(920,23623114846),(921,544992185599803414),(926,226507784929388),(927,1117012568181407864),(934,977398225181523992),(935,12617996332615759814681),(936,1720497661725876327),(937,990910679573217413),(938,572024229395357727),(952,1612358492500041798),(953,138546787024920),(954,9298118361792853803060),(955,1153061709319864372),(957,69825901232195),(958,959350843269759108),(965,881501563393400308432514744324),(969,689103525250506773),(970,8523368657784918974599),(971,524934334982823168692584087605),(972,103364361871412),(973,4612122914325856165917),(975,25233924197),(976,4686036000206823546911),(977,117655865049113),(982,15237582619218283315238),(983,138552828133500),(987,1130524467044843668),(988,123709420413014),(989,6442696728),(990,1148538315999994006),(992,42374254087526741196924571758930083988),(998,66527366406229),(999,108211479504873220928684119),(1004,9150598488138068492316),(1005,77380661434351023514378446),(1006,4686036011203081019423),(1007,1139533865389334624),(1008,1720444884026351671),(1009,1607840598012960793),(1010,117108995498036),(1011,42540427933773874799137803228567281689),(1012,208915733127269),(1013,1139497575264215070),(1014,13909417055807135875151),(1016,9335088446873300566118),(1017,9408839394920943370390),(1018,38388006895683749955411997),(1022,544992736160948244),(1023,116558434082900),(1024,9445881522749001294014),(1027,9371914347487110922366),(1028,8458074321772939509301886037884957),(1029,31133566534276586880155679),(1030,1139528361589792822),(1031,135800693096500),(1032,69825901289503),(1033,70126183832651601798267033),(1034,1144039658134085701),(1035,9187509991782435070116),(1036,15237582622516214161430),(1037,15237582618668124790806),(1039,1720444882952609847),(1040,3657466509564609364549745593785629328673931268),(1041,572017632325910590),(1042,563006585048834068),(1043,1657385143260479567),(1044,13909417045911195484207),(1045,881489780646695517812570234948),(1046,841875699574179399193472434182),(1047,15385147564608570490916),(1049,9445876983410548121758),(1054,10536878110),(1058,193520556761119),(1059,125352446599222),(1070,609136020754362200886062203014),(1071,5192923331761314540496532849467602),(1073,15385147566807795408932),(1076,66527433596945),(1077,1477237858892283912),(1079,3579051200253008257049),(1081,468427692929744904),(1083,1116972980930379896),(1093,1720444885033345118),(1101,563016480787832917),(1114,32040297616812779986280454),(1119,207266331443277),(1124,684616420914790424),(1126,1148548761964495038),(1132,1540287703718486098),(1133,4058770142156972343376),(1134,126451958226998),(1137,14093884498192558907423),(1141,3416421),(1142,33249445004552116728627268),(1145,3383639),(1146,2810185),(1147,14093884498192760234015),(1148,3416445),(1150,4612235516962065334352),(1152,4612235513113774637133),(1153,436896998114123807),(1154,74357498236005668642668679),(1155,1720444885033345086),(1156,1540282755446104086),(1158,1153061709319864540),(1159,186922815889428),(1160,9408839395470833500310),(1162,3383679),(1164,4686035992508430213151),(1166,12617964806318856790047),(1171,105014904504479),(1174,1148557008704340130),(1175,2150175607069896720337864199553028),(1176,463926292795531286),(1177,136347495694366),(1178,141303955308668),(1180,136349643374645),(1181,10268442654),(1184,202317321011297),(1186,3137889),(1188,228704928907344),(1190,139104932864215),(1191,141295700902008),(1192,968391028141875336),(1193,13134550210373355077668),(1194,3416405),(1195,2892117),(1196,226505905651792),(1199,436895898468384788),(1201,4685968444013859700798),(1206,3579091735399239286804),(1207,1153061709319864508),(1208,881479806750249125659288428580),(1209,10267901980),(1210,4686035991410395021332),(1213,102266461036706),(1214,136905774579798),(1216,3023207),(1217,9150274193224595308596),(1223,463924094242054226),(1225,9187514498681872752846),(1229,1121515609998917656),(1230,77380587498732848208527522),(1233,7969957318475283374213),(1234,1026904286045216792),(1235,140204713124072),(1237,116558500986964),(1239,139104932864213),(1242,3383655),(1243,1585336894332592145),(1245,17114800344),(1251,15237582613719651172374),(1252,13024261573393068515350),(1256,1157562007659987028),(1259,4686035992510107934751),(1260,9445881522749269713084),(1261,3449161),(1262,3837359668177857445896),(1263,468427692929761288),(1264,3837359668177857462280),(1269,563017030140821564),(1272,27649646686),(1273,114861087508177387602190381),(1274,140204444549336),(1280,8265145769249046364316),(1282,1589840495638200382),(1283,9924825742699498405954),(1284,671089676497059908),(1294,117653515968537),(1295,125352715067446),(1297,2883681),(1299,116553870123033),(1300,1148555905367113890),(1301,193520556818449),(1302,186923755413524),(1306,1878091761571389541),(1307,1878069769795043388),(1309,208919893876858),(1311,125350030385206),(1312,9335083949870810767524),(1316,3547447),(1317,9371648634557662142485),(1318,486445940870873136),(1322,2793569),(1323,3121249),(1325,436895897662955545),(1326,3579091736498750930966),(1331,3579091735399373602836),(1332,1477237858892300356),(1333,139104933036264),(1335,4612235516961259929620),(1340,463924094242054211),(1342,38388006945228844958466096),(1343,25692699239099677586669585),(1346,3136315801445440061448),(1349,7822131125819473125460),(1353,186926976639058),(1356,208915598884965),(1361,29319919505397767626743839),(1362,4686035998007800537108),(1363,123151745196057),(1367,972895731307806868),(1368,9445881522749001416894),(1370,12618144960200696913945),(1373,702645110458204181),(1374,1531271707766267929),(1375,140204444491991),(1378,1477237857079926792),(1381,13208364209916567281702),(1382,1657385142991986736),(1383,116556353404981),(1384,1031448570488528965),(1385,1153058410315129045),(1387,1535784652907249672),(1389,16711950551),(1392,9076811516241478590662),(1396,1062975421308764229),(1397,38388006841633956014825497),(1398,31435023104297871358459912),(1400,7674638247921714298889),(1405,1139547611432919193),(1406,14093884498192089145375),(1411,711652309847171095),(1420,76473782476075430529114247),(1421,4686036011203080994878),(1423,1035945576267300947),(1425,9076843046387410083975),(1432,13208337187768913027151),(1435,77380661420849018577494191),(1438,37782769240641938240618564),(1439,1612345298226176038),(1441,38388006850642804537008153),(1442,83572548050968),(1444,139100905914530),(1447,1135032458745126981),(1448,1139540462862303411),(1450,68626588210679803741823939762308300822),(1451,572025878663118910),(1452,193522570109019),(1453,136905774579814),(1456,38386973864499874327928857),(1458,633902378470284645573112332408),(1461,140204712845471),(1462,14093884489946423025695),(1464,633902378470284644474674446456),(1465,1153058410315030681),(1468,1148557009710989502),(1472,139648178307125),(1473,123153423269913),(1474,1711437685778587708),(1477,123155503644725),(1478,25502392427),(1480,208915598377019),(1481,208915598368797),(1482,9408965508355497582782),(1483,9076770979996407218326),(1492,954842291477094409),(1494,990910129817288852),(1497,9076770979996205965462),(1498,12101532540045589946385),(1501,1720444884026376251),(1502,623989487689483388551901184148),(1503,12618144951404268347417),(1505,38387896264764402701156432),(1506,208919893893245),(1508,186923084324932),(1509,7969952790685863182469),(1510,15385147564608570400813),(1511,12101532542244747419653),(1515,8412688192243149996164),(1516,9076870068535266394247),(1517,9372080983420290474079),(1518,74357461301979076927676551),(1519,609133602681357536391301628050),(1521,56221507733704562818883719),(1522,68916815471344631917691028),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1526,1121517267924459668),(1531,74357129229057799958372487),(1532,31434653966752764534071304),(1537,4686035998007800537143),(1539,208915598770267),(1540,436900846606368788),(1542,77380661420849021262217422),(1543,9150274177280133292119),(1545,572024230268117086),(1547,1531270608053313561),(1548,13134644787616005505101),(1549,130307430326404),(1551,1720444882952626235),(1556,66527433597022),(1558,131407277514886),(1559,140754200223897),(1560,25233924199),(1561,69827109330975),(1563,1711436585125765149),(1566,4686036004056255488080),(1567,1153058410315161769),(1569,140204444491992),(1570,202317321011280),(1572,77380661420850670529659086),(1573,10268098590),(1574,12987223983801670287384),(1575,972894631594926228),(1576,17114800360),(1577,140204444410009),(1578,136904768757976),(1579,136904768757913),(1580,140204444491929),(1582,124825428261900238379860023),(1583,436900846740586518),(1584,4686035998008270037021),(1586,4612235510914549940284),(1588,1116979577060253719),(1589,38387453493361538668879903),(1590,38387195238944505057239057),(1591,108202919607636519708975187),(1594,4686035996356855111709),(1595,3080313),(1596,8120967262),(1597,85765463965721),(1598,139104933036248),(1599,126450682732569),(1600,1035911485299957784),(1601,463924093771833366),(1602,609136020532996765652402487430),(1604,196819494387791),(1605,495453140125614128),(1606,23623114769),(1608,1148555360645005502),(1609,12618009843415648755743),(1610,991329),(1611,1612398076529270885),(1612,8191327264457945718919),(1613,8191327264457945768071),(1615,5608458783281478639640),(1617,9076770979996205637767),(1618,10268442652),(1619,1477237308465479748),(1621,8560081976655523029127),(1622,74357129229057803783684231),(1623,1153060607593439420),(1624,1130525566757953671),(1631,138554371571901),(1633,123703178731544),(1634,572025879401341022),(1635,79171347423286),(1637,208915598884941),(1638,572025879535558750),(1641,9187591054926460166291),(1642,1711437685778194461),(1644,16040902799),(1646,96768164659336),(1647,1720444883154100286),(1651,15237506058024618049574),(1652,126457663250599),(1654,57181114777608),(1659,139646433435673),(1660,13134550210374361849892),(1664,14093884498193163231319),(1672,3837359668177185939464),(1674,14093884498193632993367),(1675,10201538613),(1676,4612240021110173220910),(1679,463924094242054166),(1680,1540278906819895303),(1682,8412399899736201928725),(1683,1134990677303566391),(1684,138548666663033),(1685,10536878134),(1686,1139533859148005463),(1687,123153423269941),(1688,15099936798),(1690,86321863573528),(1694,6442893342),(1698,9150287705672744869909),(1701,1121531562515169449),(1702,8264843990133075779605),(1704,140204443902101),(1706,38388006927213894478315558),(1710,136349978918942),(1712,74959230527719588487643191),(1714,614086267171252616338778300438),(1717,136349710483486),(1718,13208364209916567019527),(1720,1116971880478351369),(1724,126454105686046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec062c569006d 0x314c08b888d012a 0x1408d80e3087a 0x13c086407b804a) (w 0xbc1bf82c50fb6 0x253c29a836116ca 0x314c40285e50216 0x282204ac15b022e)) (q (w 0x14fc12c84eb15d2 0xe941d688b7032a 0xdfc07cc117111a 0x326407c873e825b) (w 0x4b43cc804f10ee 0x166c02780f10f7a 0x38c629807b012a 0x1421e84970236))) (q (q (w 0x2824062404f804a 0x163c20340f9874a 0x15a412980510d1a 0xdc4294809d023a) (w 0xec403780f905e6 0x288c45b86d502c6 0xc07b83a5075a 0x2542e2844d0b36)) (q (w 0x56c1bf804f092e 0x9408b888d00f6 0x10f40718c53000a 0x6341a2404f8236) (w 0x314c402837f009e 0x1e6421e811b01c6 0x2554549404f804a 0xed4511811d0daa)))) (q (q (q (w 0x13c43b89110786 0x1ec0c680f10f32 0x140128117111a 0x10f408d80e318a6) (w 0x961fd888c800b 0x2212027c58904a5 0x18b43e4406f8c5a 0x7e435a88471206)) (q (w 0x215a037c06f076e 0x1ee1db88ab1ac2 0xb140ec8b3705bd 0x6540c48514812b) (w 0x64628860b012a 0x8e40a9807b013b 0x13c2e4800504a6 0x38e12c817702ce))) (q (q (w 0x9411c81770139 0x9640b3804f0b92 0x1ba012c25301c6 0x140b380470ad2) (w 0x960858037004a 0x276441845f0f85 0x172404a86070049 0x8e412c8177009e)) (q (w 0x964004815304a6 0xaf40758292804b 0x1f7c3f584f11092 0x220a071c00507d6) (w 0x1425280f9838a 0x9401680e307f6 0x42c00280d704b2 0x1f44471885681c7))))) (q (q (q (q (w 0x214457e87ca822f 0x71405981170032 0xda059c00508ba 0x8bc45241179a96) (w 0x22ac3e3801908e2 0x1f52059c0050166 0x216c01688af0c4e 0x9412c80050166)) (q (w 0xfec037402581c6 0x31400280e3004a 0x1f42012c15302ce 0x1be2d888570eaa) (w 0x2ce2d88693044d 0x11e01b80471105 0xec33280ab0c39 0x7a410582790586))) (q (q (w 0xab462f80830a32 0x2a946628ccd0602 0x1201dc3b716ae 0x59c0a9807b0a3e) (w 0xe9c4ac407b800a 0x102c459408391e6 0x13d401b86810162 0x42c002807b18a2)) (q (w 0x2ae1e580250d8e 0x2743e180eb0981 0xa2400288831092 0x54c1fd86c70216) (w 0x2ae01280ab02ce 0x141fd83011121 0x11c363810b0512 0x213448c87ba808f)))) (q (q (q (w 0xa240028105115e 0x1b1c08581670156 0x300c66340b1804a 0x3162d8845d18ca) (w 0x199422d80e918bd 0x3464299890f003e 0x3bc4aa8a370b6a 0x32341d586d513d6)) (q (w 0x314467885b0ed6 0xde402383b70162 0x1b1c0858289000a 0xfc40fd80ab02ce) (w 0x1f5200fc0250022 0x7a023c85b1206 0x8ac424401f82c6 0xfac349803b0166))) (q (q (w 0x1f540418c928077 0xec42d88910ed6 0x7a01dc3eb0d26 0x1d6a00fc02505b6) (w 0x59c441886902c6 0x7c4c185010192 0x20e0e28890804b 0x324002816701f1)) (q (w 0x354444840ab803e 0x7c06480250156 0x2454102808c804b 0x119c298857b136a) (w 0x29bc14b828f0d62 0x243c18a822f09fe 0x2a9445387a712ea 0x22bc06b83b70b62)))))) (q (q (q (q (q (w 0x58c08c89bb0076 0x30404b837902a6 0x35c0b3801f0192 0x243a01dc005004a) (w 0x7c04b802514aa 0x1f34455408d800a 0x59c012803b011a 0x1cb40884025800a)) (q (w 0x19d4537808508ce 0x245447983b71726 0x243c35c87390d62 0x27201dc0d70b62) (w 0x21a424c875b02a2 0x1b6c2848883074a 0x12940b38c770e4e 0x32403d8025000a))) (q (q (w 0xec462407b803e 0x25c1bc8c5910a2 0x643d580c9110e 0x9400f80c100f6) (w 0x300c428403b800a 0x3243f8810b110e 0x1400f859f07d6 0x64012803b114a)) (q (w 0x4642d4400580f6 0x64002857716b6 0x1600f802500f6 0x16bc229867f0f95) (w 0xe942e6873106ca 0x255436a82950032 0xedc1e786b90e72 0x229200fc005015a)))) (q (q (q (w 0x153400c801f18b2 0x3a4625401f8032 0x1adc38589410d4a 0xedc1bc83cf0c62) (w 0x9622d845508be 0xbec01280ad12e5 0x263c094845f05ea 0xedc00284ff074a)) (q (w 0x54c3e44025803e 0x26d461f8b3f0077 0x18c4358803704c2 0x182c1db80ad079e) (w 0x1ee002801f0b26 0x2132042c15b0f51 0x3ac03d408d98b2 0x140568631011a))) (q (q (w 0x946528025003e 0x1b143a3888a803f 0x1eac1a487b4804b 0x7c00c8ca502b6) (w 0xa541db897480f7 0x216c002807b015a 0xedc023407b803e 0x11e00f81c502a6)) (q (w 0x11c45e809f1189 0x7c00c800506f2 0xb3c09788ba808f 0x108400283b7006e) (w 0x7c02388af0c2a 0x23ac1f488ba811b 0x247401b86bf059e 0x2343da814d0faa))))) (q (q (q (q (w 0x108430a84f5062a 0x6445788c518ae 0x1c0c023807b003e 0x1eaa00fc07b008e) (w 0x1fd2023c7cb029a 0x4f401b407b88ca 0x165c20c83ad1176 0x16a2046c59f048a)) (q (w 0x165c20c808d0c16 0x2362cf801f048a 0x27e30a860b115d 0x7c122808d185e) (w 0x2ae051808d8b3e 0xdc01dc13d0075 0x2ac2cf801f048a 0xa1414c88508157))) (q (q (w 0x641d280ab08ca 0x2b6c45240ab811a 0x335465240b18032 0x14445874111f2) (w 0x91405580b1011a 0x2132059c59f003e 0x124403440c195b6 0x1cdc32789150e16)) (q (w 0x33541d4873b0e5e 0x1e4c453875f052a 0x11cc0b38163194a 0x16c400283790166) (w 0x91405580b109fe 0x24ec046859f003e 0x2b41d7401f8156 0x56c0a987b317b6)))) (q (q (q (w 0x230c00285e50a92 0x91436683070032 0x186400f859f01ae 0x35c12284190d9a) (w 0x216200fc59f003e 0x235c2a483a518d6 0x1f4c0b98bdb1186 0x7c447830702a6)) (q (w 0x912046c0190d9a 0x64461859f038a 0x107c4dd88d7060e 0x176a055c08d0f5e) (w 0x268c18640b190be 0x150c11488328167 0x66c5f140c58bb2 0x1774154829d1692))) (q (q (w 0xf94063834b018a 0x2c40e884450166 0x340028153059e 0x107c04681050032) (w 0x164c2c0857d0c22 0x2c601b80ab15f6 0x54c3e1809d1545 0x23412284a5062a)) (q (w 0x664441859f074a 0x7c05880ab1092 0x30fc2c98082811b 0x167c09e8245094a) (w 0x7c2888c571106 0x20c0e289d08107 0x14441228c571106 0x167c00f84a5027a))))))) (q (q (q (q (q (q (w 0x7c4d54083806e 0x56c0a98796813b 0x7c002808d013a 0x2746178244813b) (w 0x54c545409d8b3e 0x14ac27b83a51786 0x167c2528083110a 0x27442d886151106)) (q (w 0x20e046801f013a 0x1d0447c8cd50109 0x4f401d84651116 0x167c00281c5048a) (w 0x228a042c08d0a56 0x228a04ec13d15b6 0x2ae046852b02ce 0x137c0cf846d0569))) (q (q (w 0x245426e89071116 0x3292058c549136a 0x2c439785cd052a 0x185442684ff062a) (w 0x27412280ab059e 0x14ac2988533010a 0x167c00283790a32 0x2342d88083083e)) (q (w 0x27639e808c810b 0xec1e08c970805 0x24ec22e82450b2e 0x26d4041841f0b3e) (w 0x27448a888b08a6 0xee04685b1010a 0x11c415e80c10489 0x241c445803b08ca)))) (q (q (q (w 0x167c042809d122a 0xee01b808d0b62 0x1cbc48a88f71af1 0x2144046800519aa) (w 0x642a6803b0032 0x6401d85a50076 0x107c4dd885a8077 0x204a042c03b0106)) (q (w 0x13342a281c90452 0x352c40b857f060a 0x171400c80370a22 0x26ec01d802d011a) (w 0x27600f8083083e 0x1cdc00282430735 0xec04e88bb0a56 0x234041841f1376))) (q (q (w 0x1c842d9864a813b 0x17c0dd897b04ee 0x31c3da86e1052a 0x334c1f280970186) (w 0x12ec179819d0302 0x2cfc5988c190c12 0x22ec257852b0732 0xde45b982cf0b02)) (q (w 0x140468105001a 0x1bb4467801f005a 0x13fc01b809d0df2 0x26ec00c803b118a) (w 0x27a006c083083e 0x64462800d1906 0x107c4dd87d501d6 0x2140a9803b0106))))) (q (q (q (q (w 0x198c32a8806801b 0xb7466e405f8782 0x7c01686e11946 0x17c4a88c2f0782) (w 0x107c4dd803b12fa 0x167c00682450032 0xe2c227401f8106 0x31c3a98c4f02b6)) (q (w 0xf0456d808d0b8a 0x107c2cf800d048a 0x3600f80190106 0x114c42b8c791099) (w 0x1b9407b800d1222 0xee61987be803f 0x1d5c23288dd0c85 0x216c42b884d0f7e))) (q (q (w 0x340b18167003e 0x1b943ca815312a2 0x9b4002401f92a2 0x48c2b7851c80bf) (w 0x4cc1638b930b9a 0x1b4c32788f9136a 0x28ac27f86df0daa 0x1fd446a837f06ae)) (q (w 0x25c0028379052a 0x1f440ad87b1023a 0xe9c3ca88c102a6 0x343b381671156) (w 0xc3c22980f702c6 0x6ec2638caa8107 0x13fc01b83db043a 0xc3446a82bd0a92)))) (q (q (q (w 0x54c3e88347090a 0x1d9c0b388ab074e 0x2162298163001a 0x3c30383691219) (w 0x79c1f080850926 0xe14026808311a6 0x23040b3801f02a6 0x2352007c00d0f2a)) (q (w 0x3c5cb859b18da 0x1e54460801f08a6 0x59c45581530fa2 0x3dc0b1800d0ece) (w 0x20e0df8036801f 0x148460d84c30992 0x31d446981e707c2 0x326446a82bd08ca))) (q (q (w 0x3c4888cb10652 0x143d887d11156 0x56c00f8153001a 0x7c02f80f702ce) (w 0x7e1378782801f 0x5e2042c82311a9 0x14c461e408d814a 0x27e00c8896813b)) (q (w 0x2ae27f85091181 0x212a058c5bb13b1 0x325442b40b3901a 0x31600281f08183) (w 0x15da071c0051191 0x8f409540e98032 0x3e6303877681ef 0x35a085c4891935)))))) (q (q (q (q (q (w 0x644c9411993ae 0x47627b8b308237 0xf7a094c59b05d9 0x166c23a412b8b32) (w 0x4be5a180d6825b 0x15e209ec0191891 0x4408641518b76 0x5de28d8556821b)) (q (w 0x19c202dc55500b5 0x80c0fe41798022 0x6362828b3c8313 0x13a08ac2e70229) (w 0x63e2c484e30506 0xda0c9c229006d 0x18401b4195836e 0x17602e803680c3))) (q (q (w 0xda0cbc1a7006d 0x6f401b41998372 0xde0e080368337 0x1fca0cfc4fb0fcd) (w 0x171c26741a78916 0x231c00c88bc8353 0x640068786836f 0x1d1c37d86fc8373)) (q (w 0x1d9c6b88ac48377 0x151c16288cc837b 0x1d3c04788d508a6 0xc5440280e1156a) (w 0x152c413408f91e6 0x12cc25e84cc837f 0x1e3c278877e8383 0x7262198012838f)))) (q (q (q (w 0x6ba003c007001d 0x2dc4fa400f816e 0x18e0318bca83d3 0x18a20f8cc85172d) (w 0x64625e84b30322 0x1a0f9c309155d 0x3372003c0030782 0xf040f841f5832e)) (q (w 0x7f627f8d5483e3 0x34455805f1099 0xfdc1bd83f480bf 0x8565c18782840b) (w 0x1040ec80090385 0x4ac1264041832e 0x110421a80128433 0x8a6033884e844f))) (q (q (w 0x85a115c0671091 0x281c0364217844e 0x4cc09a8123003a 0x11f4389885c803b) (w 0x63c16a406d8b36 0x1c4c1c385cb0d96 0xf042078ae100da 0x722036c47d0b36)) (q (w 0x4ce2e583e3189e 0x2132020c0410335 0x33720c7c59f0182 0x7e442541c980ba) (w 0x171c28942279092 0x322201bccdd006e 0x15d4644423d8ffa 0x986217884c849b))))) (q (q (q (q (w 0x14141c26d031d 0xa4e13780e2850b 0xa140c7842f003d 0xe413f42858a12) (w 0x15c087823d0ffa 0x1ca432287571576 0x1c744da871f12aa 0x58442887791862)) (q (w 0x59c284885302d2 0x19c0b38d268073 0x3f46168090847b 0x8ec080814f0bee) (w 0x13ac12c85890b1e 0x24623e859b04a2 0xa8c2e686af02e9 0x16240da40fd8512))) (q (q (w 0x171c07e82510122 0x23e43c3889b0f0a 0x9b40b085a10e3e 0x18340b38039047a) (w 0xa142cd847d0a12 0xe6142803904de 0x143ff4091959e 0xe601c809101fb)) (q (w 0xe4284826d044d 0x1e0413782268123 0x1401c850903f2 0x332c1c740398122) (w 0xc541d283f3067a 0xe43ff417591e6 0x1b3a01cc091000a 0x332c2f3409185fe)))) (q (q (q (w 0xee42f78b93058e 0x4a0dacc170ae2 0x181c29381290162 0x8c3dc41298022) (w 0x89e2848226847b 0x302142c05f0f05 0xeb43c240c18b3e 0x1214013844a853b)) (q (w 0x17cc0a8892d0162 0x9e303812b0022 0x4ae14181671a2d 0x53c1b48cbf04b1) (w 0x12f42e384cd099e 0x109c14e42838966 0xa4e2f28292855b 0x96215ac12b031e))) (q (q (w 0x133c0a7836905c2 0x12cc25e85c7099a 0xb0c13782ac8587 0x16642cf818f056a) (w 0x85401c812b000a 0xa4a0c7c12b000a 0x14240fc88950be2 0xe409582270586)) (q (w 0x9bc059418f831e 0x18140928216844f 0x1da092c47d0b32 0xc9c0d5805d01f6) (w 0x85e1e8871e80ef 0x213a0e5c1cb01c5 0xa4e3bc879d020e 0x9bc2d082170f09)))))))) (q (q (q (q (q (q (q (w 0xb0c28481cb0526 0x140b0823d024a 0x442f2812b031e 0x49656780398072) (w 0xe6092803901f9 0x25545e48ad1180d 0x13ac0a740fd91f2 0xa9405d86ac824b)) (q (w 0x53e01381288257 0x1e120c7c0050ef1 0xa345c841cb800a 0x8f607d8cac842f) (w 0x18602e80610029 0x33a4146c0490819 0x12c4003832c8527 0x166c01c8d170826))) (q (q (w 0xbcc21b82d4855b 0xc3c1c3834b14d2 0x1de420984b1000e 0x9b4008859b109a) (w 0x1c9c34e8039055a 0xab666185090b42 0x64c11286af0abd 0x10c01b42b58022)) (q (w 0xda021c32d19d2 0x10c2068293007e 0x171c41781ca8527 0x1b7412a828902fe) (w 0xb6c60642c58476 0x5409886e904b2 0xad414981eb058a 0xe41e0859b0b3e)))) (q (q (q (w 0xa4e2f280e30a12 0x8b456683b103ad 0x11401f8037043a 0x167c191840d0092) (w 0x142401c83c10b36 0x136c31681ca806f 0x5409887e505e2 0xa4c01b81eb058a)) (q (w 0x1c7c06280390f06 0x142d087250e16 0x14242f282ad01c6 0x116008806c806f) (w 0xde01c82ad006e 0xf741ff404984e2 0xdc64a8b8280db 0xde01c8049008a))) (q (q (w 0x12600886070431 0x216450f845901dd 0x64402483a504da 0x104c01b810d02b6) (w 0x59c68b8d2f0072 0x14466e40499a2e 0x1e3c31d8784818b 0x10bc3c140e38f06)) (q (w 0x982086c049000a 0x4ca086c10d04de 0x103c3898ae10496 0x4ce00883c10b36) (w 0x4320ebc1ab1209 0xdc02481330a12 0xd545d640378072 0x11f4274884c8093))))) (q (q (q (q (w 0x4361368509006e 0xf0420980c9189d 0x4ce0a580368193 0x4c08680c90429) (w 0x11f401c8487090a 0x1f0a01bc133006e 0xdc42d40c9829a 0x4ce3bd886c821b)) (q (w 0x12820a5c4610725 0x1e1a10cc3a5091a 0x1e5400a421d89fe 0x45a05cc3c10172) (w 0x152421442618b2e 0xab630886f08527 0x6ea15ac1b30f09 0x17f201ec7ad007a))) (q (q (w 0x7fc01e42c599b2 0x1b4c36d85b90a5e 0x84446d84d312c6 0xf627b85490942) (w 0x34420ffc2071169 0x2f72103c7671ae2 0x19c42b42cf8b3a 0x11e423d835085b7)) (q (w 0xbb617d833e85cf 0x1df2180c41504c1 0x1d3432d8753000e 0x4141f5888d0782) (w 0x11941e4803c8613 0x179c0818720807b 0x14cc4da870b1912 0x1b642b785b30b6a)))) (q (q (q (w 0x191c4f580ef0da6 0x21d446383a51446 0xbec18582ec81df 0x76600881d88207) (w 0x28a2176c011124d 0x441f8430b8022 0xcfe008899c8647 0x24b21a2c0110bfd)) (q (w 0x440e943518022 0x596008816483a7 0xd2a0a8c01102a1 0x44140434b8022) (w 0xd5600885268503 0x25213dc01104f5 0x4402040958022 0x24542a48b6c8023))) (q (q (w 0x167436988c110ae 0x3c42328bb3093e 0xf041aa81f311aa 0x1061f581050e9a) (w 0x245403981810291 0x1b54369865111d6 0x119415e849f0dbe 0x23544a783fe80e7)) (q (w 0x215c0b1876700e6 0x2f5c00b806301aa 0x1f4402088b709b2 0x1c0e8834b02a6) (w 0x223418483c10e9a 0x41443a88c707d6 0x24e42e283a50f62 0x4540f18186802f)))))) (q (q (q (q (q (w 0x8cc124813503ca 0x45423080a68083 0xee402082910516 0x255448a83cf0ae2) (w 0x1b54369862f0c9e 0x128c17d82f50dbe 0x215c05683a512be 0x22ac3d88875118e)) (q (w 0x9340344041896e 0x25544da8767079e 0x1b5436981630c9e 0xa240fd849b0dbe) (w 0xb343e884531182 0x5441a28027029e 0x23544a7859b16d6 0xe9443a88c70082))) (q (q (w 0x1ec405683cb0b8a 0x9e49c88ab002e 0x144c31984d5063d 0x5fc0c181c300b2) (w 0xd3a01ac03500a2 0x12fc2b7828b0922 0x8b401a8cf90492 0x323431084570ece)) (q (w 0x41443a83eb0932 0x1aec31782331272 0x1c2c37686b1122a 0xe941fe89550daa) (w 0x28b435b869b10d6 0x22dc17c84d9015a 0x32bc058844a806b 0x1abc1548113078e)))) (q (q (q (w 0x166c24d845316f2 0xc3c01a88d5129e 0x255434d86d507fa 0x9c45b8a2d0d6e) (w 0x5c1e580ad10ae 0x22ac1d287b11272 0x139407840178b8a 0x1d341e081f1025a)) (q (w 0x9e2cd83eb020a 0x64407880b90f81 0x4143a683c1004e 0x107416a402787d6) (w 0x114c48880f1018e 0x1b6c2b3849f0a8e 0x90c39b87390e16 0x9c45b84d90a56))) (q (q (w 0x1f4403d88d50b36 0xf043a6800702a6 0x1ec449c810507d6 0x1e45588d3074a) (w 0xe94003879b1119 0x22ac00b88d30f62 0x5e0b38938800f 0xaf43e84007800e)) (q (w 0x24e40ad8006804f 0x154c4a28620800f 0x1060d58324806b 0x23e410b83770e41) (w 0x1f84311405992aa 0x26d448a86a10c12 0x1ac423084570a5a 0x28b40c0896d11da))))) (q (q (q (q (w 0x12bc15083a505f2 0x266c3c187850a92 0x6413587890f0e 0x18e5c083790766) (w 0x213c1d282f912bd 0xfac0318849109a 0x1bc420883b3082a 0x165c30885a709ea)) (q (w 0x1f0c1d2803c80c7 0xeba034c887110a 0x22c43e4854908ca 0x118422b81ce80e7) (w 0xebc17c82f50db2 0x1a6444806880f7 0x296a039cd2500e5 0xf243b740a785f2))) (q (q (w 0x2b61d280a70f0e 0x1cc05680a70ef1 0x1844378814d00d2 0x18c20885970032) (w 0x1daa034c4151716 0x1a6c5da807382be 0x22ec40a8a2d0d6e 0x224405484ff0de2)) (q (w 0x1e4446288af126a 0x165c00c806300d2 0x1c2e284150822 0x1a614a89ea80c7) (w 0x822053ca270efd 0x62462281e100b2 0xbd44da89150e16 0x1b64230845705f2)))) (q (q (q (w 0x257c64586d50da6 0x15241d28a23075e 0x6463f405989fe 0x2c60af8756815b) (w 0x16605480590159 0x1c5c18c81a103f9 0x14cc3bc811102da 0x30f401a845717d6)) (q (w 0x15242d88299013a 0x1e243c3821d0f1e 0x29c1d2813300b2 0x16600380190822) (w 0x162053c6f10f09 0x374216405980c6 0x1645c540638632 0x1665c08007082a))) (q (q (w 0xe94251807b12bd 0x2e617a83d680f7 0x213a063cad707a9 0x37630185970de2) (w 0x252422980b104f5 0x28b4063895500ae 0x269c27a80dd05f2 0x1c51383a504d6)) (q (w 0x16400384150822 0x213c23b885881bb 0x9ac2cb860b0de2 0x104402c8a27000e) (w 0x1bc206ec0dd000e 0x2a451340f18c16 0x2a6003841101ba 0x180c4af82f9014d))))))) (q (q (q (q (q (q (w 0x3761d280070b2e 0x1e3c19a80f10f09 0x1e1c2cb80dd0227 0x29a06ec0070032) (w 0x1e400386030b2e 0x128c36a895511d6 0x643c384ff0f12 0x165c08983a5000e)) (q (w 0x2bc00380190f0e 0xfac054899b01ba 0x2e2a02cc059000e 0x1660038059082a) (w 0x22c203cc53d02c9 0x6446288c3034a 0x216c0d9884e814f 0x45c63e826b10b2))) (q (q (w 0x31f408b80a70b2e 0x29e00380590b2e 0x1e1c3c882b50f1d 0x6463e8117014e) (w 0x29e02c80070b2e 0x29c02c89bb000d 0x13fc28288b0814f 0x1c02c83ee8153)) (q (w 0x1fa41978c3c815f 0x228c06ec5490a56 0x2a456d88a5115e 0x44e18382610032) (w 0x16405380af02e6 0x28c4434115800e 0x44a096c8c51162 0x1c05380af00b2)))) (q (q (q (w 0x228c31b882480b3 0x3c455f88a51106 0x45402c85970032 0x29c00380af060e) (w 0xb9c21d801280b3 0x34003401388f6 0x35c4087400780b2 0xc6c236852280b3)) (q (w 0x11c40128bbe814f 0xd6c6534025876e 0x1bec4da869d0e0a 0x13fc07740af873a) (w 0x215c3128d6a81df 0x128436988f3122a 0xe9449c88d508ba 0x10e2089c007113a))) (q (q (w 0x9a426c81db0242 0xacc1a286af027e 0x79c42b89091002 0x292432888f30e16) (w 0x1b4c36c83510b32 0x128446083170dbe 0x1f4422f8c8314ba 0x80430381530f62)) (q (w 0x1a4449c88c70226 0xe94003889d11a6 0x89416b833e822b 0x64c0ec412185ba) (w 0x1c607889c826b 0x130444e413f9272 0x45608a813f000e 0x35aa09fc15318d1))))) (q (q (q (q (w 0x1c49c889d01d6 0x263a08ac11510ae 0x5261d284990d06 0xacc13481ff0281) (w 0x166452486511002 0x127c18b88c10dbe 0x303c3e88a5d1a3e 0x215c4638153027e)) (q (w 0x227449c83a511a6 0x8043d882910516 0x253c5b888570466 0x1a4408a82890bca) (w 0x44e08988d3000e 0x454089829502e1 0x5c45541139272 0x48c35440178226))) (q (q (w 0xb6c469411388d2 0x13340c98544822b 0x31fc0dc41238386 0x7143da413f8032) (w 0x2a9c14241418f56 0x228463087a482a3 0x1f540708d1e82a7 0x31840a488c482b7)) (q (w 0x1c0a98141052a 0x1a20a0c0170032 0x11742d887a5074a 0x526450889f02a6) (w 0x6422e81410641 0x2e040038149002e 0x71463f823e8283 0x5c00383730032)))) (q (q (q (w 0x1a4c0ad41499702 0x5260a4815082a7 0x56e676856f0a81 0x5060a881490281) (w 0x5040a4c00d002d 0x19fc135876e8283 0x58e2dd845308be 0x23cc4da87cf1921)) (q (w 0x128458386d30596 0x4fc27f81631a3e 0x347a09fc3a50b76 0x187c18a84ff023e) (w 0x6409f877910a2 0x5c1b983a50b76 0x5440a48141000e 0x4fe00382e8823f))) (q (q (w 0x1e3c14a80f101c5 0x5c0a4859304d6 0x1a2071c11f0282 0xc541d284a302b6) (w 0x343bc406989fe 0x38c428885900d2 0x5c00c8379027e 0x15042514069823e)) (q (w 0x343b640e393be 0x5c0348c7b023f 0x343c8406982a2 0x5060068788827f) (w 0x1e120a4c00d0f1d 0x343bf4151801a 0x31ec08f801682b7 0x58e0038a1c823f)))))) (q (q (q (q (q (w 0x35c0b2c9af0455 0x1a424b830702c6 0x11c469e4171802e 0x106c4dd885b045e) (w 0x60600c8851092e 0x213c42d85930de1 0x60442483d3025e 0x6413588510c2a)) (q (w 0x58c00b8171052a 0x1ac0b2412f80d2 0x125c003830706e6 0x9143c0406b802e) (w 0x2dc06e815082cb 0x6e462185ad027e 0x2c1a0b8c0170836 0x18540b8418382b2))) (q (q (w 0x5c0068019043a 0xecc0c1863082e3 0x343bc81710efe 0x1c0b280170372) (w 0x1a6034812f00d6 0x152448a8267120d 0x24541a98aca80d7 0x47a097c549136a)) (q (w 0xdcc44f406980d2 0x175c4e482de823f 0x11743e5812101c2 0x80430888c5029a) (w 0x6e41d282ab088e 0x47c00c88a51186 0x8bc238883c8243 0x54a0b8c11f038a)))) (q (q (q (w 0x5c4457813f029a 0x1f4a0a9c121023e 0x53418381490d86 0x1a409081530402) (w 0x4860038017023e 0x35c0908a2702b5 0x4860038017023e 0x329c1df801b0001)) (q (w 0x11244ed88d90cb2 0xcc36986d711e6 0x13fc18a89e10942 0x4dc0654001874a) (w 0xcc09b84628067 0x1a4123841b0c1e 0xce090801701b6 0xcc090822b01b5))) (q (q (w 0x1c00b811f01ae 0x28ac13580b08067 0x117468a87470db6 0x1a40568aa70a92) (w 0x2b60b180170066 0x15b410189f302ed 0x23ac47c870b01ca 0x236c03286d50db2)) (q (w 0x38422f83a50942 0x22c43e584f50a56 0x3a4078814d0b4e 0x644528b5b118a) (w 0x1efc0a680688163 0x36e135816308be 0x9ac000c0011a3d 0x2b405880db14f2))))) (q (q (q (q (w 0x5c034803302c6 0x39c00040ad954e 0x26040df40019a3e 0x34d2058c4ff023a) (w 0xa1422f8017001a 0x1a4056800702ca 0x1de40758d1e81b7 0x643c3814d0ede)) (q (w 0x1a400b841f01c3 0x1c056828502ca 0xed44c740e581b6 0x12bc0c682f307ca) (w 0x4fc06181e902a2 0x6e418a81c501c2 0xcc0b28069002e 0x36c00380ad050a))) (q (q (w 0x30e034816101ca 0x3c2006c00d0edd 0x4fc0a880db8b26 0x56c0dc81c50816) (w 0x1c056828502ca 0x5840618033002e 0x2fa4336400780d2 0x9b400340178446)) (q (w 0x154010886a8067 0xc64029833c80ab 0x1de4138800680d3 0x122411e40ad8066) (w 0x3861878b968187 0x227a072c22b111d 0x89409a40eb869a 0x1de4033878e81e3)))) (q (q (q (w 0x436086884a823b 0x4864498037115d 0x216209acd2d1159 0x186c35040b38166) (w 0x4de1d08b5917d2 0x526390834f0745 0x220a0a9c0eb1125 0x15d4241416381ca)) (q (w 0x8c27880e482e3 0x22420c3c7df02a6 0x35c0e3418d8072 0x4e23c80128343) (w 0x1c69781670159 0x2b40608006815b 0x15cc3df40078066 0x2b600380048067))) (q (q (w 0x48c36e8b230029 0x6440d48369197e 0x167425984bd0382 0x34a20b3c0070b8e) (w 0x4dc31141a5815a 0x152441487e103c2 0x1c9c36d871d122a 0x4de1d287250e16)) (q (w 0x3120d9c4bd03ad 0x2c8c04140c5832e 0xf7408540838356 0x2f4067801503a2) (w 0x4dc2d0410b800e 0xde40e3c7870387 0x1de401b87910f12 0x17540f581b30a12))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c2e3825909d6 0x2b408e8783000e 0xfc5fb41b3834a 0x65c46d8cdd08a6) (w 0x2d440ec8529044a 0x8e42c485d501ea 0x1c2e386c704a2 0xfc0858032807f)) (q (w 0x1424278810d0782 0x1b7412c80cf002a 0x1c2e383a50d8e 0x214425e8bd88067) (w 0x213401985470a92 0x33c2c480151632 0x96427585d504a2 0x171c08686c70dba))) (q (q (w 0x13c405681b304de 0x2ca019c007034a 0x13c4019878104de 0x7ca019c0ad034a) (w 0x1e44b740f5819e 0x42c3e840799562 0x23542a483c9007e 0xf0446080ab0252)) (q (w 0x33c43b83a510ae 0x1b1c120800f04b2 0xcc46980070b8e 0x4a616d88aa807f) (w 0xfe01988d3007e 0x135401f81c51139 0xcc46981290066 0x17540418876834b)))) (q (q (q (w 0x64452082e10dba 0x12cc2e384bd0382 0x20e003803311a6 0x253c36385d500f1) (w 0x1f4400388d511a6 0x171c000845308be 0x227446081a510ea 0x2b4041803f0f1a)) (q (w 0x234c09480070066 0x71408f40018066 0x644618307001e 0x36c000400f8002) (w 0x29aa007c00f11ae 0xce00386c70baa 0x400785c7016e 0x8343c04001800e))) (q (q (w 0x2c8c2e7400f800e 0xda417081230baa 0x12cc25e81c10352 0x142b1878c807f) (w 0x7dc2674079800e 0x42e284bd0382 0x70a041c0070b8e 0x1d4386412986f2)) (q (w 0x9540f983030476 0x1c20783c1101e 0x3374112832280eb 0x12c1e183290baa) (w 0x4e0098191800e 0x1e0c207807503d6 0x59c28487870252 0x1e2400085c50782))))) (q (q (q (q (w 0xfa03ac0070b8e 0x1c2e380010b8a 0x1684097871c807f 0xfc3c38c810253) (w 0x2b43c680750f02 0xef408940758002 0x21140ab876e8227 0x168464f87270db6)) (q (w 0x95a0d2c0370f02 0x15c419e801b1996 0x1a740898ca708de 0x2d1438d873311f2) (w 0x60c38f87270ede 0xc542d0815902d2 0x32043b681a50f06 0xfc3c087e50f0e))) (q (q (w 0x1e343c880370b8e 0x12dc03a80ad0f12 0x1c1bc80010796 0xd0405086168037) (w 0x8ec33c403f8132 0x60e00387e480eb 0x3d20bac0d102e9 0x115c19540f5800e)) (q (w 0x8442a989070ace 0x6ce1bc85b10a92 0x69c18781570379 0x2ac06a80df0fa2) (w 0x69e15e893281ab 0x48a03ac00700e9 0x5e41b485d51646 0x12f40e080830352)))) (q (q (q (w 0x1d400085c50966 0x21da041c0070b8e 0x6ca009c0f50026 0x1d9c11089150e16) (w 0x55c64586d30db2 0x22ac03783a51446 0x4a091c549118e 0x41e08123081e)) (q (w 0x230405585c700ea 0x1c00d826f0106 0x8bc23889328027 0x2304009889d038a) (w 0x4e00d826f0106 0x96427782e109a1 0x21cc08782f3012e 0x84c5ca4179800e))) (q (q (w 0x96437483230592 0x13414641a9800e 0x33740d480cf10ee 0x5e40288d71045a) (w 0xf04055807506fe 0x1b7c32283a50b36 0x288c36b89db01aa 0x20c2e380451156)) (q (w 0x6c137801311aa 0xdac268404d800e 0xd1c1a184ef0092 0x762024c007060a) (w 0xc8c27585910d12 0x1441168cdd032e 0x33c087805910ee 0x1341828049012e)))))) (q (q (q (q (q (w 0x1b5c32289db01aa 0x166c4558a230dbe 0x1d404183c1008a 0x9bc00988d50b8e) (w 0x5d2009c0070036 0x1b5c47c88f313b6 0x18d451186d50da6 0xa8c12c4045862a)) (q (w 0x2bb434a8097011e 0x1d9c6b881bd0752 0x22ac0ac81690fa2 0x1c18a88c7008a) (w 0x4c44e80e70093 0x171c04180ab1182 0x41bc801b04de 0x2b43bc4013800e))) (q (q (w 0x642026c0130037 0x59c00a88510ea2 0x10bc426840f01ea 0xf042d0871d122a) (w 0x42e2810d1096 0x600385c700ea 0x214418a827309f1 0x1a74217884d0106)) (q (w 0x4c00085a10e4e 0x215a000c509009a 0x42000c0010026 0x16b42ea82d90536) (w 0x42009c0070b56 0x2d414d8323044a 0x1d41c680150026 0x1c00085c7016e)))) (q (q (q (w 0x1c00287908003 0x1c00287808027 0x142416181c6809b 0xe4009818f06f2) (w 0x1c00080ad0f12 0x20c002878c8107 0x20e1378005800e 0x302047c1dd0e41)) (q (w 0x26c13f40838106 0xc3c0af8206816b 0x3ec025840908a6 0x125c08284270256) (w 0x175444680d7113a 0x163c00082c30156 0x171c46986c704a2 0x1a1c268404b800e))) (q (q (w 0x12c069802b1446 0x8ec2a483c90fa2 0x94446080ab11aa 0xb0c0a7825909d6) (w 0x41424b85c70d8e 0x234c1d28857000a 0x444680d7113a 0xf5a015c0070106)) (q (w 0x1b4c17a857502f6 0x114c398896d14ce 0x1594081889d0322 0x964018858f012e) (w 0xe94152812b04a2 0x171c000888d118e 0x14a447e404b800e 0x6d4268857108a6))))) (q (q (q (q (w 0x23e44da84eb079e 0xa2444e859b12aa 0x235436a86d305e6 0x288c43780ef0aca) (w 0x12c3d88d450246 0xa0c2e388c10156 0x109c1d2802b0b8a 0x414041888d10ae)) (q (w 0x125c1bc8001000a 0x49412c4005800e 0x14000815a8057 0x1c000802a8097) (w 0xae00385c7016e 0x1c2cb82ad0ee5 0xac5e287908107 0x128c36a88f901b6))) (q (q (w 0x4fa041c3a50106 0x59421183391376 0x402580ad0106 0x63c002859f092e) (w 0x35c08f404b800e 0xe9414489ea8107 0x224444785b10056 0x171c05b80db0066)) (q (w 0xa92060c0070002 0x13fc03d40d5800e 0x1c2a48559014a 0x16c452b85cc80f7) (w 0xac14480c100f6 0x7ec1d2818a80f7 0x167c03d894f0646 0x17d4378802b0512)))) (q (q (q (w 0x1c00080b70b8e 0x230c2d889ea80f7 0x1ec0748033074a 0xac2fa82890de2) (w 0x6400085c7016e 0x1c0258379000a 0x1da40ab87d2800b 0x12e00382748067)) (q (w 0x94a03dc00704a1 0x1c15140c1800e 0x3be003825881d3 0x2f2066c0070199) (w 0x1c06740bd800e 0x3d60038184819f 0x93a091c0070471 0x1c3634125800e))) (q (q (w 0x5960038322829f 0x142a0b3c00709d5 0x1c2864175800e 0x5ee003849482f3) (w 0xa20c2c0070a69 0x1c2b54029800e 0x63e00385948317 0x17520c8c0070b91)) (q (w 0x1c31641a9800e 0x6d600388c88367 0x17d20e0c0070cbd 0x1c34c41c3800e) (w 0x73e00382b0838f 0x1e2a0ebc0070db9 0x1c0f541d9800e 0x77600386e883b7))))))) (q (q (q (q (q (q (w 0xafa0f0c0070ee5 0x1c3ba41e3800e 0x3e600380f883cb 0x96a0f3c007054d) (w 0x1c05d41e9800e 0x7ae00388088177 0x203a0f8c0070b21 0x1c2e341f3800e)) (q (w 0x7ee003836083ef 0x6b20fec00705d5 0x1c02741ad800e 0x4c60038130809f) (w 0x42004c0070011 0x1c1414011800e 0x80e00382c283ff 0x10a0e5c0070395))) (q (q (w 0x1c0954043800e 0x4ae06a80c0800f 0x22aa103c0050509 0x140a7802b04de) (w 0x82600288ad040e 0x1cba106c26f040d 0x17342ba819d19ce 0x1e9c16c8aeb0336)) (q (w 0xa2406a854909fe 0xac05b85a7114a 0x83445580190b2e 0x14441820703ee) (w 0xae10485b10002 0x45a0cdc26f0509 0x7dc00084230386 0x17c10688ab016e)))) (q (q (q (w 0x782015c02b000a 0x1eea02fc02b00ce 0x1c7448a8907057a 0x142405687870b42) (w 0x1e3208bc05f000a 0xc0408b8207815a 0x17c2e281ff0056 0x45e137805f8002)) (q (w 0x59a104c06711a5 0x23e41b780fd0512 0xc0408b820881fb 0x12b456842098056) (w 0xc4c64481bf066e 0x1d0c37b89db072e 0xf3a0dfc7450e16 0x69c2f5420d87f2))) (q (q (w 0x8242d88549000a 0x45c01583011182 0x84e0b087b0834f 0xddc6b680b50681) (w 0x255447c80fd0dee 0x69c3a08743037e 0x23042a480ab0412 0x408b888d118e)) (q (w 0xac18081f706f2 0x17140ff405f80be 0x17e000805f0412 0x1dfa07ec30711a5) (w 0x2b6c4464117815a 0x6fe56d88c0834f 0x227204fc09f1139 0x1bc2007c00f04de))))) (q (q (q (q (w 0x221a0e1c1c30c2a 0x4a6055888d0252 0xddc352867d0095 0x2ac097872f0d62) (w 0x29c1bc822f08ce 0x231c46085b1076e 0x1ebc0ff81290046 0x17c007800100ce)) (q (w 0x6740e4404b8056 0xcec11687d9000e 0x12c07381bd157a 0xc5409786950d62) (w 0x2ac09480231182 0x3c03387af03fe 0xac0fb805f0002 0x3e05b81c2800f))) (q (q (w 0x401581f7000e 0xae0c6888c800f 0x22ba025c1211155 0x4a011c0390046) (w 0x81c009c03904de 0x2bb202fc001000e 0x2a1403180c70996 0x2ac46081611a8a)) (q (w 0x37c1018d710752 0x5640b487d10ece 0x4c463805f020a 0x1c01580050096) (w 0x39c6b240138002 0x8c455805f020a 0x40158013076e 0x22ba009c007000a)))) (q (q (q (w 0x14009800701b6 0x7dc00980b70386 0x156c18540078002 0x4e35785fd0bf6) (w 0x34aa011c0070035 0xae2025c007000a 0x222c45f808d052e 0x1c7448a85b1120e)) (q (w 0x1ff418c84d680bf 0x1ec2c4818f105a 0x2aec02f8859029e 0x21442a4804b0f3a) (w 0x213442983790406 0x25540fb8105000a 0x168438e89b50e3e 0x1c00088490a12))) (q (q (w 0xc0442b810d1a62 0xfac0028007109a 0x7dc00740238046 0x8c1c88857109a) (w 0x600380050002 0x1605e80cf0029 0x1e2508945103d 0x3e00080ad1349)) (q (w 0x8e0c9800919b9 0x1dbc232800f1851 0x55c3a5400f815a 0x1b6c0568c4c8097) (w 0x3ba02fc5a10e4e 0x19e00a80638262 0x1e1a046c1d703b6 0x17c09b8453059e)))))) (q (q (q (q (q (w 0x6c00789a50b42 0xde40f0814f011a 0x405683c10f12 0x12e434804a801f) (w 0x6c3aa876f134a 0x2b43bf800f0b62 0x33c031400f8002 0x9bc0074015802a)) (q (w 0x3c423842e801f 0x2ec033400f8002 0x18e0be879e80bf 0x52033c0cd0255) (w 0x3c10a401583ae 0x53c0bc400f815a 0x1f7417c871f03c2 0x72c05689a50b42))) (q (q (w 0x12c3b740a78002 0x3c4d280ad014e 0x3e1378001015a 0x1b6c64681570ead) (w 0xec427879f0e4e 0x34a007c001001e 0x48c07b81fd0052 0x7a014c14f015a)) (q (w 0x3c42680ad001e 0x3c137804c801f 0x199a007c00f1096 0x1ce200fc297051e) (w 0x55c54c8767072a 0x234c2d888b700de 0xee00780011156 0x12e4db815f0ecd)))) (q (q (q (w 0xd040a6802719bd 0x255448a83cd05fe 0x302436a86d30136 0x1e344638875093a) (w 0x215c45b888d015a 0x71c02f8031039e 0x42db8571029e 0x1be2328d5c804f)) (q (w 0xec00788ab004e 0x1d1c36d804a804f 0x12e6ae82bd0bda 0x9c03788571156) (w 0x7b2013c00f1156 0xa7c0b3406f8ae2 0x13cc4758915095a 0x1b4c2ce83270356))) (q (q (w 0x151c2a888c10daa 0xf242eb814b000e 0xaf426c83a5010a 0x21d42f2801510ae) (w 0x1f44232814f116e 0x2d82042c0011156 0x2144468857057a 0x1e3445587d108ca)) (q (w 0x30a042c7b1015a 0xf0408581d10322 0x15442a7808e8137 0xbdc29488db0976) (w 0x15bc2db882b0bc2 0x1c2c36a88eb0b5e 0x23e1d284a10db2 0x6b412f809700b1))))) (q (q (q (q (w 0xc9c03b81ab09e6 0x17a446085470b3a 0x245404785ed0422 0x1c36f86d30c8a) (w 0x22dc46388750942 0x400a809b074a 0x1dc4199810e80ef 0x2fac32289b501b2)) (q (w 0xbf43888705012e 0x23b42b38bad05ee 0x16bc2f085291836 0x42a484af074a) (w 0x30c021840c811f 0x178413b857d01e2 0x3ec0a78529069e 0x97435e4043859e))) (q (q (w 0x159c1498705136a 0x1524047805b0086 0x115c23082cf1182 0xe9404d807708a6) (w 0xf0400a800309b2 0x53c45b88c710ea 0x442b80ad0f1a 0x10c198888c8087)) (q (w 0x227445588b7010a 0x1ec401d80ad0f1a 0x3e000800f004e 0x1e1a013c001109d) (w 0x644cd8785066a 0x28fc05f403b8002 0xa04178811a8087 0x10440668bd680ef)))) (q (q (q (w 0x322042c0010782 0x23e42484a50792 0x165c0f0803b0539 0x44405a409b8002) (w 0xa6401a84570682 0x22cc45c85b1013a 0x29e0008549074a 0x5b43048bbb0291)) (q (w 0x11844da89150e1e 0x277434a869d08ae 0x14bc3b480570116 0x1f4c47681570a5a) (w 0x12bc05182f91196 0x15241d283c9014e 0x41bc85e50086 0x22c405188c28087))) (q (q (w 0x214047809b0086 0xc01880a9074a 0x6406a81c100be 0x400780ad0b3e) (w 0x2e5c18782188007 0xbcc18681a301f6 0x2fb43a98723000a 0x10441e085e50b2e)) (q (w 0x10e000807708a6 0x1b6c07d80e10375 0x1cc42498bbd03ca 0x10c178842b0532) (w 0x10441e085e50b2e 0x10e1d2807708a6 0x10c45880931185 0x6bc03b84f508a6)))))))) (q (q (q (q (q (q (w 0x4001800f0032 0xec14e815a8087 0x42cb80ad03c2 0x2d3c43787b28077) (w 0x62203bc001111e 0x322c00f89b5122a 0x1ea451189eb0da6 0x27422b85190682)) (q (w 0xa6461e803501ba 0x42d883a50a92 0x4cc01d8077025a 0xc02180a9074a) (w 0x400780190bca 0x7e27d80dc8007 0xc45188a5060e 0xe000800f0032))) (q (q (w 0xa842c4817f00f5 0xf43b74035833e 0xee00081cb0282 0x442783c90f91) (w 0x21241e487c2807b 0x2b340c480168087 0x14b4297808b0e62 0x1bd438387410a32)) (q (w 0x7a447686970daa 0xf4257804305f2 0x53c05685490076 0x281200bc3a506f2) (w 0x119415e85d700de 0x22c444388510f96 0x41d28019002e 0x1034017832c802f)))) (q (q (q (w 0x16242c781010316 0x514004807b01de 0x3c416f82ed0286 0x2b400c814d0052) (w 0x424308814f0b2e 0xee339808a8053 0x1e0c0a781e902a9 0x445182f9015a)) (q (w 0x5fc3f18cf8807b 0x1e9c0cf858900f6 0x1e0c44184af007a 0xa400b88a3114a) (w 0x18440848a6b09ea 0x642cb8003029e 0xe00080ad001e 0x47c04f801f1129))) (q (q (w 0x4007859f0006 0x3e0d0878c8007 0x215a00bc1e311a5 0xa5c1be40298166) (w 0x2d5c60981ef04f2 0x117431a84c11202 0x4c410d403d8b62 0x40c180cd00ce)) (q (w 0x22dc14388b88087 0x1bfc1dd406f8002 0x307c1ac87210582 0x82c28d8b85180e) (w 0x23e447989150db6 0x1c9c3f68b1b0ca6 0x1e7c281871f0e3a 0x16c42e2845d0cf6))))) (q (q (q (q (w 0x1de42b80010a56 0x254a042c1c510a1 0xb941fa805505fa 0x1b5c47588f313b6) (w 0x136425086d50da6 0x231c22e80e7074a 0x5c014800109e2 0xc1f5800f00de)) (q (w 0x7140dc400f815a 0xaec02a81708053 0x271c4ed82e507ea 0x1b4c36b88eb11e6) (w 0x19425080070daa 0x29ac31a84f5074a 0x22f40a7861102ea 0x39c0e288c31162))) (q (q (w 0xa400c845d06f2 0x3c00c80850002 0x140c03c40078006 0x4056878d0396) (w 0xf402587b0801f 0x117413788c7116e 0x1c00780e70b62 0xf600083790006)) (q (w 0xf4025c077004d 0x3e0038003001e 0x1174458881b13e1 0x19ba01ec0010032) (w 0x1cbc1d5853703be 0x16c40d8bc314fa 0xf202ac2b709ee 0x39c2d8845d01e6)))) (q (q (q (w 0x3cc01340298052 0x3c01485b108ba 0x1eba003c003000e 0x35c3bf83eb044e) (w 0x714252400f815a 0x1c00180d7001e 0x1e3468081b8801f 0x25c39781b3122a)) (q (w 0x72c3bf8aa50fd2 0x2232013c001015a 0x9c025833904de 0xa60018007001e) (w 0xf600083491161 0xce44448055110d 0x16c422e80e706f2 0x3a01ec03d0a56))) (q (q (w 0xf442880030692 0x3c01380290032 0x185a003c003000e 0x1b141a08bcf04ca) (w 0x1bec05780310d3a 0xc5400a846d08ce 0x13dc0a7822f0276 0x6445284af0a92)) (q (w 0x228c09a88ad1156 0x229c4328003050a 0x66a007c001000e 0x9e003884d000e) (w 0x1af448383ed04f9 0x26d448a806b1032 0x1524257800f0b62 0x22ac00c88a509ee)))))) (q (q (w 0xa1407388a3004e 0x9e0008003000e 0x9c014c72f0fd1 0x400388a3001e) (w 0x7e2007c007109a 0xedc10740278a06 0x152425780d70b62 0x22ac00c88a509ee)) (q (w 0xc0078883004e 0xa400080071146 0xc007888301ae 0x213400080071146) (w 0x40e54003800e 0x2f7a003c00100e2 0x3e00083c102f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,1835135),(2,14295408774),(3,991332),(4,1417381),(5,995412076083191943),(6,136899801104408),(7,74357129233564152592842904),(8,1044937379943841927),(9,9445881518899704086700),(10,14295728262),(11,138555109851260),(12,2040039),(13,442392),(14,3166854198917179175554197633490801260889276432),(15,69827377815653),(17,11611193480),(18,38388006922701499764301849),(21,136353669955668),(22,139649050722388),(23,1008927826794635420),(25,138546786844688),(26,5192923313018020037026644219863060),(27,17114521721),(28,17114497145),(29,1607842246139518993),(31,2150158270771006118225883240243206),(32,74357461319989073363927175),(33,14497259677),(34,2535563675180659079768224775217174),(35,126450682544156),(36,41209394494028672367287739744314925078),(38,14362001432),(39,16845865108),(44,84633957606668920883953684),(46,9731907719),(47,103364630298758),(48,9799082121),(49,69827377963109),(51,14295646365),(52,12101532543344930136071),(54,5192928284427575692367601772126357),(57,139648513851408),(58,14295531667),(61,12617924772),(62,131402243891334),(63,1148555360644874430),(65,136903559970901),(67,1022563257273840241868556894227),(68,4612172460519565484112),(69,1477237856945774609),(70,117110605922328),(72,13134550210374361849933),(74,77380661420849018443350188),(79,117655798071382),(84,15436906601),(86,153),(88,486445391383552079),(92,32039670540121858409283588),(96,12617924756),(98,792729752691597321),(99,3837305617284941905928),(101,77380587534781988810170556),(102,14295474325),(104,1540298698364862486),(106,1548445),(107,8322211925),(113,17282053276058649830957142271230132249),(114,123709286219860),(116,1548461),(117,123709420437590),(118,1540282755446136839),(119,12617810068),(120,1523889),(122,160531650748420),(124,17114833132),(126,138546787582048),(127,117658348617879),(129,3837305617282056224773),(131,563005484463005721),(134,69277353426998),(137,15385147557460805148701),(138,136354542354552),(139,14227767320),(140,572004987136565279),(142,123705259687960),(145,1532083),(146,12684927125),(147,3136315803644664659985),(158,9445881521099935301838),(159,139654687866904),(163,13245041498340280549398),(167,2072765),(168,136904499298328),(169,117656066457686),(173,136903425425432),(174,3969679664935341329451999059053977205815590958),(177,116556554829908),(178,1548462),(179,15235252388),(183,32644834507279763107266628),(185,140204444410069),(186,1153060609405518012),(187,38085258954455229361668140),(189,125358822826131),(190,207266465685605),(192,1121520016568279094),(193,14295531677),(194,17114833116),(195,1139528361791397984),(197,140754468946140),(201,1450157),(202,15637815461),(203,11745419399),(204,15637717129),(210,9408524091262665236504),(211,1013428127886409812),(212,16577429668),(216,90718098727009),(217,81372250054757),(218,83571340443672),(219,8053940326),(220,16710942744),(222,99141067442044476282421273),(223,1035951623782727782),(224,12617752723),(229,15301640216),(233,8523395679932774604932),(234,13577290084189959757871),(236,107605171312670936087953412),(238,16845668500),(241,138552827412601),(243,140204712951956),(244,229260791685205),(245,1032479775607048279943675215901),(248,1148553160078016699),(249,16577233044),(250,792729752691605639),(253,17114833101),(256,140204712829085),(258,1540278906820091926),(259,16643981336),(262,108211405118917624685821958),(265,136354542321692),(274,1450159),(276,139103523577956),(278,1450129),(282,8377360631211311268886134110142508),(293,8523409190731657134287),(313,1477237857079992337),(329,38387896264764402701041726),(336,463926292660912148),(343,1531279404347662361),(347,4686036001307275018300),(354,9445881510103006822543),(355,208915598254109),(359,8523395679382683246727),(360,9445872513899270996140),(362,1148555360443678942),(369,15054128489496455077954),(370,881516675039932465394288345092),(375,1860091657988317287),(398,108211478896886720403791879),(410,68726389776469),(416,15053020595190753755202),(430,1116972981668618360),(431,4686036000207293308959),(433,9298167940976811319452),(442,108210962388052657274740804),(444,67),(447,9408956492909435781240),(448,1603340847884836949),(449,131406673617100),(452,1603340847884836900),(460,1603350193733673028),(463,15385147562957692182545),(470,74356907868082182910910549),(482,436896998315253785),(491,32039670540121858879045636),(523,14057162137485802512482),(543,103912238260321),(552,126458937524254),(571,68726255525973),(576,591802740230241978953385951254),(583,1008928926440464542),(602,15436906723),(620,136354743648361),(624,1878069771070382148),(630,1148557009912176828),(632,139102516093015),(658,4686036001307274756156),(668,1540281106178498585),(688,12102077479448792711193),(737,117658347577367),(772,13208337187768711438383),(779,1842008532686258180),(797,68726255525948),(802,3547417),(807,3547421),(811,3350821),(816,1540287703248683030),(837,15906668685),(845,3481929),(846,3514697),(855,17114325164),(868,1896082519909613618),(877,3514721),(886,3481957),(889,4686036001307274739750),(900,66527701630993),(901,3481969),(908,140204444491989),(937,990910679573217413),(975,25233924197),(976,4686036000206823546911),(977,117655865049113),(987,1130524467044843668),(989,6442696728),(1024,9445881522749001294014),(1029,31133566534276586880155679),(1032,69825901289503),(1034,1144039658134085701),(1040,3657466509564609364549745593785629328673931268),(1042,563006585048834068),(1058,193520556761119),(1073,15385147566807795408932),(1141,3416421),(1145,3383639),(1146,2810185),(1148,3416445),(1153,436896998114123807),(1159,186922815889428),(1175,2150175607069896720337864199553028),(1176,463926292795531286),(1177,136347495694366),(1178,141303955308668),(1190,139104932864215),(1191,141295700902008),(1194,3416405),(1195,2892117),(1199,436895898468384788),(1208,881479806750249125659288428580),(1234,1026904286045216792),(1239,139104932864213),(1242,3383655),(1245,17114800344),(1261,3449161),(1273,114861087508177387602190381),(1280,8265145769249046364316),(1297,2883681),(1306,1878091761571389541),(1309,208919893876858),(1311,125350030385206),(1317,9371648634557662142485),(1318,486445940870873136),(1332,1477237858892300356),(1343,25692699239099677586669585),(1346,3136315801445440061448),(1356,208915598884965),(1385,1153058410315129045),(1389,16711950551),(1398,31435023104297871358459912),(1400,7674638247921714298889),(1411,711652309847171095),(1423,1035945576267300947),(1439,1612345298226176038),(1450,68626588210679803741823939762308300822),(1461,140204712845471),(1464,633902378470284644474674446456),(1474,1711437685778587708),(1478,25502392427),(1492,954842291477094409),(1498,12101532540045589946385),(1510,15385147564608570400813),(1519,609133602681357536391301628050),(1522,68916815471344631917691028),(1532,31434653966752764534071304),(1539,208915598770267),(1563,1711436585125765149),(1576,17114800360),(1578,136904768757976),(1582,124825428261900238379860023),(1591,108202919607636519708975187),(1598,139104933036248),(1604,196819494387791),(1606,23623114769),(1608,1148555360645005502),(1646,96768164659336),(1654,57181114777608),(1659,139646433435673),(1680,1540278906819895303),(1694,6442893342),(1698,9150287705672744869909),(1702,8264843990133075779605),(1720,1116971880478351369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x143a9843317c9 0x11fc16781d30496 0x9e000840f0782 0x125c00bc187002d) (w 0x2b43b6402987d6 0x12e0568788807b 0x1563e189310f95 0x16e00082291171)) (q (w 0x125c0b1840f0195 0x2164309814f01d6 0x2b6c10340658002 0x2b6c45b406b8006) (w 0xc00f806f8002 0x1f44229835e803f 0x103c0bd802717be 0x215c08280030782))) (q (q (w 0x212a013c0010b3a 0x1c61d48293057a 0x1c9c34e8a3f0ac1 0x16c28180650b42) (w 0xc056811d04de 0x253408a405b8002 0xc24b805b01fa 0x16c031800680b7)) (q (w 0x69c083821280c7 0x2b6c00f81bf004e 0x16c031806f00d6 0x1e8c026401f8006) (w 0x1c43ae4027803e 0x13dc0ac87c502d2 0x14ac2d88027013e 0x125c00f889502a6)))) (q (q (q (w 0xa00fc0010006 0x5f42cf801f0052 0xa63d0801e804f 0x1c28180270b41) (w 0x4544d78162804f 0xc24b80d701fa 0x24ca02dc027003e 0x1b22031c4970052)) (q (w 0x1cd413189b518de 0x149415b86f30e5e 0x18c02d4065970a 0x9c00188b710ae) (w 0x19400f40278002 0x12bc27b85490b62 0x20440ac87c880c7 0x196000801f0006))) (q (q (w 0xe2416f82ef0dcd 0xa240d4817f032a 0x2b4c032852b00c6 0x106c02d861518aa) (w 0x1142031c0270006 0x16c03188b10052 0x400180270032 0x9c00f80030302)) (q (w 0x45c08c87ba80c7 0x1ae00f8003092e 0x1940ac802900a9 0xa600f80e70006) (w 0x221c0838119008d 0x7c03580291162 0xa6000801900b6 0x6c42880251a79))))) (q (q (q (q (w 0x6403180291092 0xc24b805b004e 0xdc3c84003803e 0x4f200fc0030f02) (w 0x177c276802f1402 0x2352012c6030b76 0xc056879119ee 0x434137801e804f)) (q (w 0x69200fc003015a 0xa600080ad134a 0x3d2017c0cd0365 0xb1c43186570042) (w 0x214c3ce82e309c2 0x23e436d802f04de 0x1e7c295871f0e4e 0x78c01480070a06))) (q (q (w 0x9c01b801f09e2 0x8600183790056 0x21143b381570fa1 0x2404a4029991a) (w 0x3540c18589008f 0x6c4469405580ce 0x22dc01382010306 0x1b45b8405b8002)) (q (w 0x234c0a781e7030a 0xc00083c1129e 0x1c2c0ea81ea80c7 0x293436a86d9179a) (w 0x1ae29580659446 0x9c02d87b100c6 0x136445b88c7074a 0xd74020405b8002)))) (q (q (q (w 0x4407f816b0a26 0x64c00482cb02ce 0x5d41688801039a 0x53c2dd8b71002a) (w 0x10c013894f11a6 0x81c082842502f6 0x1ec403580030002 0x41402d84250086)) (q (w 0x231c45b820709b2 0xac24b83a50042 0x7aa008c0030002 0x228a010c8f9058e) (w 0x8040b081e3005e 0xbe0008027006e 0x1d2c384821f0041 0x12c3c1803d02d2))) (q (q (w 0x1c295871f015a 0x5da01ec5090b42 0x27cc10f83150622 0xea438482730ace) (w 0x213461b81690eae 0x14ac01e826f0f3a 0x23e434e870b000e 0x1c7c393872511d6)) (q (w 0xbc00b801f0b42 0xac01380370a12 0x3a003c0030022 0x103c23e859b02b2) (w 0x1a5c51a8048801f 0x22dc2958315037a 0x43a00bc00109b2 0x23cc6908205007e)))))) (q (q (q (q (q (w 0x1a7c34a85750c8a 0x39c02b808b0972 0x8dc1df8086803f 0x1904188869b1042) (w 0x231c02c8aed0c7a 0x39c3b38057116e 0x3a4009402f8002 0xc4076801508a6)) (q (w 0xd0434a861711e6 0x6f2009c5991042 0x11bc18882e511ea 0xbf401780990026) (w 0x14ac4638113003e 0x230402b83a909b2 0x9c10380e7002e 0x1d9c45b839f11d6))) (q (q (w 0xc4400940158002 0x14e404c80a105ee 0x1afc087808b04e6 0x24cc00a863f0d2e) (w 0x227407380171182 0x13641d48057001e 0x4540b087670f62 0x22ac082860d02d2)) (q (w 0x231c45b820710ae 0x9c1bc8011000e 0x1e00180010056 0x2bc2007c6971769) (w 0x31c0b5838300fa 0x25c09c819305aa 0xb44345837f0016 0x3e40fd818503ce)))) (q (q (q (w 0x234c5b5814f0b76 0x13641d283ad129e 0x22dc2cd842705f2 0xe410388ab020a) (w 0x400380270796 0x255c014400b8006 0x1f440a68d45121e 0x22ac005889d078a)) (q (w 0xf2c01c8207020a 0x31a005c027000e 0x35c417c84d90752 0x5a40b087671a8a) (w 0x81c08288b70016 0x9c00383cb0072 0x15c67640078002 0xf742c4818a8017))) (q (q (w 0x5d4077807b18fa 0x1c49a88d7029e 0xc000802d1122 0x844da86088023) (w 0x4e51186d50da6 0x12bc467885b0022 0x6446288bb09f6 0x224401681830f6a)) (q (w 0x460008003000e 0x7a434b808b00e5 0x53c40a84fb027e 0x2314008833511ae) (w 0x22ec45780070032 0xd200ac0010006 0x4fc05687b51496 0x1c00c88c51176))))) (q (q (q (q (w 0x4001814f0022 0xcd449a88d7002a 0x22ec46288af0022 0x400180070032) (w 0x6141ee81e68023 0x5600080071376 0x164c033812300a9 0x11a00bc0070c16)) (q (w 0x304077804f0246 0x7e003860b0b26 0x13d403f84811921 0x112010c00718a2) (w 0x228c44a88b101ce 0x22cc0a8884f1172 0xde462884f50032 0x4400a800702e6))) (q (q (w 0xb2c00640278002 0xefc078890305be 0xc41ec861703e2 0x6425a808d003e) (w 0x1344dd860b0b26 0x10fc000800702e6 0x5bc17b82fd0682 0xc5425780b10112)) (q (w 0x12c00d81b90a56 0x13d405681b5009a 0x1c0b9837918a2 0x8a006c003074a) (w 0xb7c40586af033a 0x14402b80f10066 0x25c1ec8aed03e2 0x182c2c984b5003e)))) (q (q (q (w 0xc544dd8c5109ea 0x227c07380191186 0x400a800702e6 0x23cc4b886608053) (w 0x29a434b869511d6 0xf9c0ee82f302fe 0xc540038c5109ea 0x314576402b8b0e)) (q (w 0x13d404b8005024a 0x594112800718a2 0x317418e892e805f 0x26405088f3136a) (w 0x15c1398aed0d2a 0xd60738315074a 0x55c040848f0589 0xd5c1b680350ed2))) (q (q (w 0xac0cc844f06c6 0x842df802f03ba 0xa40b282c9044a 0x1ecc18a80e7095e) (w 0x216444f88c31196 0x314427a860b0032 0x54003817306f2 0x9c00683a5002e)) (q (w 0x4c3d240298022 0x314427a884b1132 0x2e32009c4af000e 0x288c02286d511f2) (w 0xae0038c5109ea 0xc5401580e701c5 0x314427a84af0026 0x5c003817306f2))))))) (q (q (q (q (q (w 0x1eaa006c00d074a 0x14ac00681b700ca 0x167c00c83a50052 0x5c0038c5109ea) (w 0x2cfa006c0270022 0x1ec0ce8231028e 0xacc35780090046 0x26003860b05be)) (q (w 0x240b2812503e9 0x2d52004c00500ba 0x1a5417980970f6e 0x15c139816f15da) (w 0x4e18a84af0752 0x23cc00f80d11475 0x1a5c34a83dd11f2 0x182c2c982730026))) (q (q (w 0x1c4dd8c5109ea 0x1742009c52b062a 0x842d781dd082e 0x13d400f828905a6) (w 0x24257800718a2 0x14ac009875f045a 0x224c07e80e7062a 0x3442688a50f06)) (q (w 0x640b98015004e 0x1c00880ad0b3e 0x79c09c80248013 0x1c008814f030a) (w 0x16d40ae400d8002 0x301c54c8c890c12 0x1b4c47588f9136a 0x14ac31d8a230daa)))) (q (q (q (w 0x220c257800d111e 0x221c4248889110a 0x13d400c83790012 0x4003801118a2) (w 0x72c19a81b88013 0x240568007036a 0x2e2009c0030002 0x40c4af8a850626)) (q (w 0x25c01880570016 0x7c02f876101be 0x3540e0815f0f92 0xe9462884f5029a) (w 0x22c442788b30026 0x4400480070032 0x1a4106400b8002 0x1b5c4aa89b513b6))) (q (q (w 0x29451186d50da6 0x22cc458800b0f52 0x1c62884f50032 0x4c1d280110012) (w 0x3c3b4400b8002 0x13d406a815f03d2 0xf2c006800718a2 0x2400582f90026)) (q (w 0x8d400e400f8022 0x2440ec83d70a5e 0xcc1ba86090702 0x193c4da869b0dda) (w 0x1ac435b805700a6 0xa8408180c70d76 0x3c3d980a5055e 0x6446188cb095e))))) (q (q (q (q (w 0xde40038c5109ea 0x4c1d283cb001a 0x44004800b05f2 0x34005847710b2) (w 0x2092005c0090796 0x22c3af815f1a9a 0xbe41cc86ef0d3a 0x228c452878301fa)) (q (w 0x241e5800d0016 0x640088c5109ea 0x405680070b3e 0x2c1c498815a8013) (w 0x6e40ac87190036 0x2b409f81cb009a 0x4003800915b6 0x2fe43b5400b8006))) (q (q (w 0x65c66e805100c2 0x25c0028165044a 0x216c0f981a901ce 0xb418a8ad300ea) (w 0x2b6c46288a11122 0x2a400580090c2a 0x400180070032 0xe240bf81dc8007)) (q (w 0x1a5404b88eb16aa 0x14ac19e8aed0d2e 0x220407283a9062a 0x1d6c2e18887110a) (w 0x5a40ac87191752 0x6405480030b26 0x1c004861515b6 0x49a001c0010016)))) (q (q (w 0x22543b087a9076e 0x170c0b081690006 0x1c0048adb02b2 0x1d72002c0010016) (w 0x20c49883990076 0x170c0b480190152 0x1c0048adb02b2 0xc00282f90016)) (q (w 0x29fc3d540018002 0xbe40008b1f0ec6 0x5640b085c3000a 0x2c00183cb02d2) (w 0x1c00c800915b6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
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
  intro h20 h28 h36 h44 h46 h56 h58 h59 h64 h80 h91 h96 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1132 21),Z2214,Z3263⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,(R u85 Z1475 85),Z2416,Z3587⟩,⟨(R Z563 u91 91),Z1732,(R u36 Z2655 36),Z3823⟩,⟨Z901,(R u101 Z1985 101),(R u121 Z2937 121),Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1198 56),Z2268,Z3325⟩,⟨⟨Z470,Z4132,Z470,Z470⟩,Z1533,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3661⟩,⟨Z621,Z1808,(R u101 (R u85 Z2736 85) 101),Z3860⟩,⟨Z956,(R u56 Z2025 56),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1293,Z2369,Z3436⟩,⟨⟨Z497,Z4151,Z497,Z497⟩,(R Z1574 u32 32),Z2577,Z3719⟩,⟨(R Z749 u16 16),(R u37 (R Z1888 u5 5) 37),Z2799,Z3882⟩,⟨(R Z1040 u92 92),(R u121 Z2093 121),(R u121 Z3144 121),Z3968⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,(R u28 Z1349 28),Z2390,Z3517⟩,⟨Z519,Z1659,Z2627,Z3769⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z1931 u46 46),(R Z2856 u120 120),Z3910⟩,⟨(R u21 Z1080 21),(R Z2164 u122 122),(R Z3209 u122 122),(R Z3986 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),Z2220,Z3296⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1500,Z2426,Z3611⟩,⟨(R u28 Z568 28),Z1758,(R u56 (R u36 Z2664 36) 56),Z3828⟩,⟨Z920,(R u101 Z1997 101),(R u121 Z2941 121),Z3934⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4033 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1219 96),(R Z2299 u46 46),Z3333⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,(R u96 Z1541 96),(R u80 Z2474 80),Z3668⟩,⟨Z647,(R Z1812 u100 100),Z2753,Z3864⟩,⟨Z969,(R u56 (R u36 Z2030 36) 56),(R (R Z3101 u92 92) u122 122),Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4054 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1313 u58 58),Z2375,Z3447⟩,⟨⟨Z501,Z4157,Z501,Z501⟩,(R u96 Z1588 96),Z2586,Z3735⟩,⟨Z776,(R u101 Z1892 101),(R u56 Z2811 56),Z3886⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),(R (R (R Z3179 u46 46) u58 58) u64 64),Z3973⟩⟩,⟨⟨⟨Z261,Z4087,Z261,Z261⟩,(R Z1367 u59 59),Z2395,Z3525⟩,⟨Z528,(R u37 (R u1 Z1678 1) 37),Z2641,Z3776⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1937 101),(R (R u56 Z2881 56) u64 64),Z3916⟩,⟨(R u21 Z1085 21),(R Z2169 u122 122),(R (R Z3232 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4018 u20 20) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),Z2252,(R u96 Z3303 96)⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1517,Z2431,Z3635⟩,⟨(R u80 Z592 80),(R u36 Z1770 36),Z2688,Z3832⟩,⟨Z925,Z2009,(R (R u121 Z2945 121) u122 122),Z3939⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1235,(R u101 Z2313 101),Z3341⟩,⟨⟨Z480,Z4141,Z480,Z480⟩,Z1545,Z2511,Z3707⟩,⟨Z677,(R u36 Z1821 36),(R u56 Z2767 56),Z3874⟩,⟨(R Z988 u91 91),(R (R Z2062 u100 100) u120 120),(R u57 Z3106 57),Z3958⟩⟩,⟨⟨⟨Z141,(R Z4058 u91 91),Z141,Z141⟩,(R (R Z1336 u92 92) u122 122),Z2381,Z3467⟩,⟨⟨Z506,Z4161,Z506,Z506⟩,(R Z1605 u91 91),(R Z2592 u122 122),Z3756⟩,⟨(R u80 Z808 80),(R u101 Z1898 101),(R u56 Z2815 56),Z3899⟩,⟨(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),(R (R Z3183 u46 46) u58 58),Z3978⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4092,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1410 28),Z2401,Z3569⟩,⟨Z542,(R u101 (R u65 Z1704 65) 101),Z2645,Z3783⟩,⟨(R u21 (R u1 Z842 1) 21),Z1957,(R u57 Z2924 57),Z3920⟩,⟨(R u85 Z1106 85),Z2185,(R Z3237 u59 59),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4024 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1171 85),Z2259,Z3318⟩,⟨⟨Z460,Z4127,Z460,Z460⟩,(R Z1521 u32 32),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3654⟩,⟨(R u80 Z604 80),(R u36 Z1775 36),(R u37 (R u21 Z2710 21) 37),Z3840⟩,⟨Z932,(R u56 Z2019 56),(R u121 Z3036 121),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1268 121),Z2365,Z3412⟩,⟨⟨Z489,Z4146,Z489,Z489⟩,Z1569,(R Z2562 u58 58),Z3713⟩,⟨(R u80 Z710 80),(R (R u36 Z1840 36) u44 44),Z2778,Z3878⟩,⟨Z1031,(R u57 Z2070 57),(R u57 Z3118 57),Z3962⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4063 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1340 u92 92) u122 122),Z2386,Z3500⟩,⟨Z515,(R u96 Z1647 96),(R Z2616 u59 59),Z3761⟩,⟨(R u96 (R u80 Z813 80) 96),(R u37 Z1908 37),Z2849,Z3905⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2147,Z3204,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4099,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1449 21),Z2409,Z3579⟩,⟨Z551,(R u36 Z1726 36),Z2649,Z3789⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),(R u57 Z2928 57),(R Z3924 u91 91)⟩,⟨(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3259,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z2217,Z3291⟩,⟨⟨(R u1 Z408 1),Z4115,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1482 85),Z2418,Z3598⟩,⟨(R Z564 u91 91),Z1737,(R u56 Z2658 56),Z3825⟩,⟨Z903,(R u101 Z1987 101),(R u121 Z2938 121),Z3931⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4029 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1203 u20 20) u32 32),(R Z2271 u100 100),Z3327⟩,⟨⟨Z471,Z4133,Z471,Z471⟩,(R u96 Z1537 96),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3663⟩,⟨Z622,Z1809,(R u101 (R u85 Z2742 85) 101),Z3861⟩,⟨(R Z957 u20 20),(R u56 Z2027 56),Z3095,Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1294,Z2371,Z3437⟩,⟨⟨Z498,Z4152,Z498,Z498⟩,(R u96 Z1582 96),Z2579,Z3721⟩,⟨(R u80 Z756 80),(R u101 Z1889 101),(R Z2802 u120 120),Z3883⟩,⟨(R Z1041 u92 92),(R u121 Z2096 121),Z3155,Z3970⟩⟩,⟨⟨⟨Z181,Z4084,Z181,Z181⟩,Z1352,Z2391,Z3519⟩,⟨Z520,(R u37 (R u1 Z1666 1) 37),Z2630,Z3773⟩,⟨(R u96 (R u80 Z820 80) 96),(R u101 Z1933 101),(R u56 Z2862 56),Z3911⟩,⟨(R u21 Z1081 21),(R Z2166 u122 122),(R Z3210 u122 122),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z2221,(R u96 Z3297 96)⟩,⟨⟨(R u65 Z437 65),Z4119,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1506,Z2427,Z3613⟩,⟨(R u28 Z573 28),(R Z1760 u100 100),Z2675,Z3829⟩,⟨Z922,(R u101 Z1998 101),(R u121 Z2942 121),Z3935⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4034 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1222 96),(R u101 Z2304 101),Z3335⟩,⟨⟨Z477,Z4138,Z477,Z477⟩,(R u96 Z1542 96),Z2482,Z3670⟩,⟨Z656,(R Z1813 u100 100),(R u56 Z2764 56),Z3866⟩,⟨Z972,(R u56 Z2031 56),(R (R Z3102 u92 92) u122 122),Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4055 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1319,Z2377,Z3451⟩,⟨⟨Z502,Z4158,Z502,Z502⟩,(R u96 Z1589 96),(R Z2588 u122 122),Z3737⟩,⟨(R u80 Z804 80),(R u101 Z1894 101),(R u56 Z2812 56),Z3895⟩,⟨(R u85 Z1061 85),Z2117,(R (R Z3180 u58 58) u64 64),Z3974⟩⟩,⟨⟨⟨Z262,Z4088,Z262,Z262⟩,(R u28 Z1397 28),Z2398,Z3546⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),Z2642,Z3778⟩,⟨(R u80 Z825 80),(R u101 Z1939 101),(R (R u56 Z2884 56) u64 64),Z3917⟩,⟨(R u21 Z1086 21),Z2170,(R (R Z3233 u59 59) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4020 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1168 85),Z2253,(R u96 Z3306 96)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1518,Z2432,Z3642⟩,⟨(R u80 Z598 80),(R u36 Z1771 36),(R (R Z2694 u100 100) u120 120),Z3833⟩,⟨Z926,Z2011,(R u121 Z3026 121),Z3940⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4040,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1239 57),Z2356,Z3351⟩,⟨⟨Z481,Z4142,Z481,Z481⟩,Z1553,(R u121 Z2516 121),Z3708⟩,⟨(R (R Z694 u16 16) u46 46),(R u36 Z1822 36),(R u56 Z2768 56),Z3875⟩,⟨Z1018,(R (R Z2063 u100 100) u120 120),(R u57 Z3111 57),Z3959⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4059 u91 91),(R u36 Z150 36),(R u36 Z150 36)⟩,(R (R Z1337 u92 92) u122 122),Z2382,Z3488⟩,⟨⟨Z507,Z4165,Z507,Z507⟩,(R u96 (R u80 Z1635 80) 96),(R Z2593 u122 122),Z3758⟩,⟨(R u96 (R u80 Z809 80) 96),(R u101 Z1901 101),Z2823,(R Z3900 u20 20)⟩,⟨(R u85 Z1068 85),(R (R Z2142 u46 46) u58 58),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3979⟩⟩,⟨⟨⟨Z305,Z4093,Z305,Z305⟩,(R (R u28 (R Z1416 u20 20) 28) u32 32),Z2402,Z3570⟩,⟨Z543,Z1712,Z2646,Z3784⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,(R u57 Z2925 57),Z3921⟩,⟨(R u85 Z1107 85),(R (R Z2191 u44 44) u59 59),Z3255,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4025 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,Z2261,Z3319⟩,⟨⟨Z463,Z4128,Z463,Z463⟩,(R u96 Z1527 96),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3656⟩,⟨(R u80 Z609 80),Z1782,(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨Z934,(R u36 Z2022 36),(R u121 Z3037 121),Z3944⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1271 121),Z2366,Z3415⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,Z1571,(R Z2563 u58 58),Z3715⟩,⟨Z724,(R (R u36 Z1842 36) u44 44),Z2796,Z3879⟩,⟨(R Z1036 u92 92),(R u57 Z2074 57),(R u121 Z3132 121),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z172,(R Z4064 u91 91),Z172,Z172⟩,(R u28 Z1344 28),Z2387,Z3501⟩,⟨Z516,(R u96 (R u80 Z1648 80) 96),(R Z2618 u59 59),Z3762⟩,⟨(R u96 (R u80 Z815 80) 96),(R u37 Z1911 37),Z2850,Z3907⟩,⟨Z1076,Z2154,(R Z3205 u122 122),Z3983⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4100,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1452 21),Z2413,Z3582⟩,⟨Z556,(R u36 Z1727 36),(R u36 Z2650 36),Z3791⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3926⟩,⟨Z1129,Z2198,Z3260,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),Z2218,Z3293⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1493 85),Z2420,Z3603⟩,⟨Z565,Z1755,(R u56 (R u36 Z2659 36) 56),Z3826⟩,⟨(R Z904 u20 20),(R u101 Z1995 101),(R u121 Z2939 121),Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4031 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1213 96),(R Z2274 u100 100),Z3328⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,(R u96 Z1538 96),Z2464,Z3665⟩,⟨(R Z639 u5 5),Z1810,(R u101 (R u85 Z2745 85) 101),Z3862⟩,⟨(R Z959 u20 20),(R u56 (R u36 Z2028 36) 56),(R Z3099 u122 122),Z3951⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4051 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 Z1300 28),Z2372,Z3439⟩,⟨⟨Z499,Z4153,Z499,Z499⟩,(R u96 Z1583 96),Z2580,Z3722⟩,⟨(R u80 Z760 80),(R u101 Z1890 101),(R Z2803 u120 120),Z3884⟩,⟨(R u21 Z1046 21),(R u121 Z2100 121),Z3158,Z3971⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,Z1353,Z2392,Z3521⟩,⟨Z521,(R u37 (R u1 Z1672 1) 37),Z2636,Z3774⟩,⟨(R u80 Z821 80),(R u101 Z1934 101),(R u56 Z2865 56),Z3913⟩,⟨(R u21 Z1082 21),(R Z2167 u122 122),Z3211,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),Z2222,(R u96 Z3300 96)⟩,⟨⟨(R u65 Z440 65),Z4121,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1507,Z2428,Z3620⟩,⟨(R u28 Z579 28),(R Z1761 u100 100),Z2677,Z3830⟩,⟨Z923,(R u101 Z1999 101),(R u121 Z2943 121),Z3937⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1225 96),(R u101 Z2310 101),Z3337⟩,⟨⟨Z478,Z4139,Z478,Z478⟩,Z1543,Z2488,Z3672⟩,⟨(R Z668 u69 69),(R Z1814 u100 100),(R u56 Z2765 56),Z3868⟩,⟨Z981,(R (R Z2058 u100 100) u120 120),(R (R Z3104 u92 92) u122 122),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4056 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1322,Z2378,Z3454⟩,⟨⟨Z504,Z4159,Z504,Z504⟩,Z1595,(R Z2589 u122 122),Z3739⟩,⟨(R u96 (R u80 Z806 80) 96),(R u101 Z1895 101),(R u56 Z2813 56),Z3897⟩,⟨(R u85 Z1062 85),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R Z3181 u46 46) u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4089,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1398 28),Z2399,Z3550⟩,⟨Z532,(R u101 (R u65 Z1698 65) 101),Z2643,Z3780⟩,⟨Z830,(R u101 Z1940 101),(R (R u56 Z2885 56) u64 64),Z3918⟩,⟨(R u85 Z1103 85),Z2181,(R (R Z3234 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4021 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1169 85),Z2255,(R u96 Z3309 96)⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,Z1519,Z2433,Z3652⟩,⟨Z600,(R u36 Z1773 36),(R (R Z2696 u100 100) u120 120),Z3835⟩,⟨Z927,(R u36 Z2016 36),(R u121 Z3027 121),Z3941⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1248 57),Z2358,Z3372⟩,⟨⟨Z486,Z4143,Z486,Z486⟩,Z1565,Z2537,Z3710⟩,⟨(R (R Z697 u16 16) u46 46),(R u36 Z1825 36),Z2770,Z3876⟩,⟨Z1019,Z2064,(R u57 Z3112 57),Z3960⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4060 u91 91),(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R Z1338 u92 92) u122 122),Z2383,Z3491⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,(R u96 (R u80 Z1642 80) 96),Z2594,Z3759⟩,⟨(R u80 Z810 80),(R u101 (R Z1904 u69 69) 101),Z2824,Z3901⟩,⟨(R u85 Z1069 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3199,Z3980⟩⟩,⟨⟨⟨Z308,Z4097,Z308,Z308⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2406,Z3577⟩,⟨Z545,(R u36 Z1723 36),Z2647,Z3786⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),(R u57 Z2926 57),(R Z3922 u20 20)⟩,⟨(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),Z3257,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4026 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,Z2262,Z3321⟩,⟨⟨Z466,Z4130,Z466,Z466⟩,(R u96 Z1530 96),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3658⟩,⟨(R Z615 u92 92),Z1785,(R u37 (R u21 Z2719 21) 37),Z3858⟩,⟨Z936,(R u56 (R u36 Z2023 36) 56),(R u121 Z3039 121),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1280 121),Z2367,Z3432⟩,⟨⟨Z495,Z4148,Z495,Z495⟩,Z1572,(R Z2565 u58 58),Z3716⟩,⟨Z737,(R (R u36 Z1843 36) u44 44),Z2797,Z3880⟩,⟨(R Z1037 u92 92),(R u57 Z2076 57),(R u121 Z3138 121),Z3964⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,(R u28 Z1346 28),Z2388,Z3505⟩,⟨Z517,(R u96 (R u80 Z1652 80) 96),(R Z2619 u59 59),Z3763⟩,⟨(R u80 Z816 80),(R u37 Z1912 37),Z2852,Z3908⟩,⟨(R u21 Z1077 21),Z2156,(R Z3206 u122 122),Z3984⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4101,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1456 21),Z2414,Z3583⟩,⟨(R Z559 u91 91),(R u36 Z1728 36),(R u56 Z2652 56),Z3792⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1970 37),(R u121 Z2935 121),Z3927⟩,⟨(R u21 Z1130 21),Z2201,Z3261,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1141 21),Z2219,(R u96 Z3294 96)⟩,⟨⟨Z429,Z4117,Z429,Z429⟩,Z1496,Z2425,Z3609⟩,⟨Z567,Z1757,(R u36 Z2661 36),Z3827⟩,⟨(R Z906 u20 20),(R u101 Z1996 101),(R u121 Z2940 121),Z3933⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4032 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1216 96),(R Z2275 u100 100),Z3331⟩,⟨⟨Z474,Z4135,Z474,Z474⟩,(R u96 Z1539 96),(R u80 Z2468 80),Z3666⟩,⟨(R Z644 u5 5),Z1811,(R u101 (R u85 Z2746 85) 101),Z3863⟩,⟨Z968,(R u36 Z2029 36),(R (R Z3100 u92 92) u122 122),Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4052 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1305,Z2374,Z3446⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,(R u96 Z1587 96),Z2583,Z3733⟩,⟨Z770,(R u101 Z1891 101),Z2806,Z3885⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),Z3167,Z3972⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4086,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1358,Z2394,Z3524⟩,⟨Z522,(R u37 (R u1 Z1677 1) 37),Z2639,Z3775⟩,⟨(R u96 (R u80 Z822 80) 96),(R u101 Z1936 101),(R (R u56 Z2880 56) u64 64),Z3915⟩,⟨(R u21 Z1083 21),(R Z2168 u122 122),Z3225,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4017 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),Z2250,Z3302⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1510,Z2430,Z3632⟩,⟨(R (R Z587 u16 16) u44 44),Z1765,Z2682,Z3831⟩,⟨Z924,(R u101 Z2000 101),(R u121 Z2944 121),Z3938⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,(R Z1231 u120 120),(R u101 Z2311 101),Z3339⟩,⟨⟨Z479,Z4140,Z479,Z479⟩,Z1544,(R u57 Z2490 57),Z3675⟩,⟨Z671,(R u36 Z1819 36),(R u56 Z2766 56),Z3873⟩,⟨(R Z983 u91 91),(R (R Z2060 u100 100) u120 120),Z3105,Z3956⟩⟩,⟨⟨⟨Z139,(R Z4057 u91 91),Z139,Z139⟩,Z1331,Z2379,Z3458⟩,⟨⟨Z505,Z4160,Z505,Z505⟩,Z1599,(R Z2591 u122 122),Z3752⟩,⟨(R u80 Z807 80),(R u101 Z1896 101),(R u56 Z2814 56),Z3898⟩,⟨(R u85 Z1065 85),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3182 u46 46) u64 64),Z3976⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4090,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u28 Z1404 28),Z2400,Z3551⟩,⟨Z539,(R u101 (R u65 Z1703 65) 101),Z2644,Z3782⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),(R u57 Z2923 57),Z3919⟩,⟨(R u85 Z1104 85),Z2183,(R (R Z3236 u59 59) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4023 u20 20),Z35,Z35⟩,(R u85 Z1170 85),Z2256,Z3317⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,Z1520,Z2435,Z3653⟩,⟨(R u80 Z602 80),(R u36 Z1774 36),(R (R Z2698 u100 100) u120 120),Z3837⟩,⟨Z929,(R u56 (R u36 Z2017 36) 56),(R u121 Z3028 121),Z3942⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1251 57),Z2361,Z3401⟩,⟨⟨Z488,Z4145,Z488,Z488⟩,Z1566,Z2541,Z3712⟩,⟨(R u80 Z709 80),(R (R u36 Z1839 36) u44 44),Z2771,Z3877⟩,⟨Z1028,(R u57 Z2067 57),(R u57 Z3117 57),Z3961⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4062 u91 91),(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1339 u122 122),Z2385,Z3496⟩,⟨⟨Z513,Z4167,Z513,Z513⟩,(R u96 (R u80 Z1646 80) 96),(R Z2615 u59 59),Z3760⟩,⟨(R u96 (R u80 Z811 80) 96),Z1905,Z2832,(R Z3902 u91 91)⟩,⟨(R u85 Z1073 85),Z2145,Z3200,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z331,Z4098,Z331,Z331⟩,Z1447,Z2408,Z3578⟩,⟨Z547,(R u36 Z1724 36),(R u56 Z2648 56),Z3787⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),(R u57 Z2927 57),Z3923⟩,⟨(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3258,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4027 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u56 Z1192 56),Z2265,Z3322⟩,⟨⟨Z469,Z4131,Z469,Z469⟩,Z1532,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3660⟩,⟨Z619,Z1791,(R u37 (R u21 Z2720 21) 37),Z3859⟩,⟨Z954,(R u36 Z2024 36),Z3052,Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,Z2368,Z3433⟩,⟨⟨Z496,Z4149,Z496,Z496⟩,Z1573,(R Z2567 u58 58),Z3718⟩,⟨(R Z747 u16 16),(R (R u36 Z1844 36) u44 44),Z2798,Z3881⟩,⟨(R Z1039 u92 92),(R u57 Z2080 57),(R u121 Z3143 121),(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z175,Z4082,Z175,Z175⟩,(R u28 Z1347 28),Z2389,Z3506⟩,⟨Z518,(R u96 (R Z1654 u92 92) 96),Z2626,Z3764⟩,⟨(R u96 (R u80 Z817 80) 96),(R u37 Z1915 37),(R Z2855 u120 120),Z3909⟩,⟨(R u21 Z1078 21),Z2158,(R Z3207 u122 122),(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z366,Z4102,Z366,Z366⟩,(R u21 Z1461 21),Z2415,Z3586⟩,⟨(R Z561 u91 91),Z1729,(R u56 (R u36 Z2653 36) 56),Z3816⟩,⟨Z883,(R u37 Z1972 37),(R u121 Z2936 121),Z3929⟩,⟨(R u21 Z1131 21),Z2205,Z3262,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
