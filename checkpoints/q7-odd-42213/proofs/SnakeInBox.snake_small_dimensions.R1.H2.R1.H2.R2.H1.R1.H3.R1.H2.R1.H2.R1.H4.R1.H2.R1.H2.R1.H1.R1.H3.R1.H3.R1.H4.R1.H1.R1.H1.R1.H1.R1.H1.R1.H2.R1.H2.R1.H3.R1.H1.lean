import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2742961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 57349) (lf 57349)) (lf 56628540153895) (lf 5369266184) (lf 9076870067985174806694)) (node (node (lf 92919001391241) (lf 139647641436176) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 132505178595473) (lf 1974385)) (node (node (lf 12147925125) (lf 138553766936676) (lf 12147925125) (lf 12147925125)) (lf 103916265447603) (lf 6241869907) (lf 8389615675)) (node (lf 990895282853200012) (lf 9224227824150620029082) (lf 53332690051153) (lf 1157563659344281824))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 6241755149) (lf 1941613)) (node (node (lf 11745239183) (lf 117659019165736) (lf 11745239183) (lf 11745239183)) (lf 16040468655) (lf 1794259) (lf 9445818464107210014928)) (node (lf 14429659287) (lf 34088551858198) (lf 1567305453124927564) (lf 68727664902204)) (node (lf 999887088542466190) (lf 69823216705591) (lf 9445746397716005191888) (lf 3326223))) (node (node (node (lf 4764917767) (lf 3211615) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 7449731143) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 1490998) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11216124826914795126800) (lf 118761350267028) (lf 2023603)) (node (lf 18143619751945) (lf 101717107974297) (lf 1810637) (lf 69827243532351)) (node (lf 15100813465) (lf 5167947781) (lf 59380406698052) (lf 3244321))) (node (node (node (lf 2751537159) (lf 3260783) (lf 2751537159) (lf 2751537159)) (lf 1532077) (lf 1712209) (lf 13503521126143398363182)) (node (node (lf 1243006692703223812) (lf 2080894) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 3691405331) (lf 9076798002144061571222) (lf 16577781943)) (node (lf 1269907) (lf 4094124083) (lf 15101321435) (lf 9445881518900173848766)) (node (lf 95119098552453) (lf 127008023109831) (lf 56631493189671) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 181425459019852) (lf 136905372803303)) (node (node (lf 1207006484530044932) (lf 1245208) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1433647) (lf 132506252353681) (lf 62129789599792)) (node (node (lf 30238247673863) (lf 138553901154406) (lf 30238247673863) (lf 30238247673863)) (lf 103916265447573) (lf 4501428942933745877018) (lf 17114833147)) (node (lf 14966595739) (lf 1423171021246464044) (lf 53332622934096) (lf 3227907))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 14027432077) (lf 68727060930637)) (node (node (lf 13892968591) (lf 131952670539816) (lf 13892968591) (lf 13892968591)) (lf 12819226767) (lf 14698569875) (lf 9445818464106941382832)) (node (lf 12282159251) (lf 101717107957911) (lf 139103322218715) (lf 141304224768189)) (node (lf 999903581216882830) (lf 1432213954964701230) (lf 9445746397715736690848) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (lf 128105521160329) (lf 4058707078566841466894) (lf 139104127393965)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 52232641470535) (lf 1859795)) (node (lf 17593863929864) (lf 136901614297241) (lf 53332690034775) (lf 69827176415294)) (node (lf 29140078370853) (lf 13758931077) (lf 130307766132933) (lf 3195173))) (node (node (node (lf 2751537157) (lf 3252619) (lf 2751537157) (lf 2751537157)) (lf 3288703013) (lf 53331750412305) (lf 132507192058063)) (node (node (lf 12147925139) (lf 131955757547606) (lf 12147925139) (lf 12147925139)) (lf 12148170899) (lf 15101272279) (lf 141303956185305)) (node (lf 14698373275) (lf 4228341787) (lf 140202833862863) (lf 141304359002337)) (node (lf 125905424130181) (lf 126458200178887) (lf 56631426072614) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (lf 10847144912193109417990) (lf 14631420108) (lf 132506789388457)) (node (node (lf 13758505101) (lf 126454038577176) (lf 13758505101) (lf 13758505101)) (lf 4228243495) (lf 1080987069898670224) (lf 132507192107217)) (node (node (lf 47832446984199) (lf 139654083887216) (lf 47832446984199) (lf 47832446984199)) (lf 828761849185206420) (lf 14832853147) (lf 17114816699)) (node (lf 14966841505) (lf 139100906021045) (lf 141302345490653) (lf 3318163))) (node (node (node (lf 13221798021) (lf 3277139) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 15906611405) (lf 13429734148748914294828)) (node (node (lf 44533509529617) (lf 100067638165556) (lf 44533509529617) (lf 44533509529617)) (lf 1450033) (lf 14832787653) (lf 1007667)) (node (lf 14429642887) (lf 105015642742935) (lf 16980353243) (lf 141304224522429)) (node (lf 158336117121040) (lf 17114325179) (lf 194620404039779) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (lf 8560118005452542083208) (lf 14027448463) (lf 1957999)) (node (node (lf 14161191059) (lf 139650191573046) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328744) (lf 51682885648454) (lf 17114800375)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 69825498701903) (lf 141304358887615)) (node (lf 55528088969221) (lf 5839118407) (lf 1062977070778040516) (lf 3211559))) (node (node (node (lf 2751668233) (lf 100065222246416) (lf 2751668233) (lf 2751668233)) (lf 7315234853) (lf 62128917192781) (lf 132507191861423)) (node (node (lf 12147957909) (lf 126458870415456) (lf 12147957909) (lf 12147957909)) (lf 1482805) (lf 123709622509721) (lf 1153058410315186392)) (node (lf 12684845197) (lf 12685107379) (lf 14967070935) (lf 141304224751857)) (node (lf 810742502202318980) (lf 5436399685) (lf 128108608413863) (lf 3326257)))) (node (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (lf 100616656707719) (lf 7315529805) (lf 1080992019110461608)) (node (node (lf 1216014783430656015) (lf 139648178307096) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 7449600047) (lf 5839151123) (lf 132507057856721)) (node (lf 100615582834835) (lf 34638307680279) (lf 9224371956933029675162) (lf 68727732019293)) (node (lf 12819062927) (lf 16980091061) (lf 141302345490641) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3244381) (lf 2617319431) (lf 2617319431)) (lf 22542538801160) (lf 5436465223) (lf 132507057823949)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 14564237461) (lf 67076786634802)) (node (lf 1253401) (lf 9076626847213796245654) (lf 139103322218701) (lf 1139548160517701820)) (node (lf 10805780625) (lf 17114325167) (lf 59930162520133) (lf 3244315))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 483373) (lf 16040845519) (lf 69826572574799)) (node (node (lf 7748434236364146507923) (lf 1884262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 122610110881991) (lf 17114783975)) (node (lf 7969822190145161576584) (lf 1116994424628641944) (lf 12913288357932669026382) (lf 9445881521099734106334)) (node (lf 10773132750418941878276) (lf 6912794631) (lf 1062977070777794724) (lf 3326247))) (node (node (node (lf 92919001325703) (lf 125353990062096) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 62128917192721) (lf 140203773255855)) (node (node (lf 12147957909) (lf 139653010145376) (lf 12147957909) (lf 12147957909)) (lf 32988906012708) (lf 16711884953) (lf 1153058409375531192)) (node (lf 14832607393) (lf 12819325083) (lf 17114587351) (lf 1157564759124410608)) (node (lf 30239724216359) (lf 5369282628) (lf 9076870068535266394278) (lf 3244349))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 647245) (lf 132506789404901)) (node (node (lf 756688309946753158) (lf 92369177608216) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906349229) (lf 132506252353741) (lf 62129789829200)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 101716973740197) (lf 8255152219) (lf 8523833435)) (node (lf 990895282450497676) (lf 1548349) (lf 53332690051105) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (lf 127005338427527) (lf 14027432133) (lf 68727060930661)) (node (node (lf 13892722831) (lf 123156577386536) (lf 13892722831) (lf 13892722831)) (lf 12819226791) (lf 1728659) (lf 9445818464107210014896)) (node (lf 100615582834823) (lf 30239925518358) (lf 1567320846287716428) (lf 68727664771132)) (node (lf 999903581619568790) (lf 69823216672815) (lf 8302034753247350751392) (lf 3178773))) (node (node (node (lf 4765048839) (lf 3293535) (lf 4765048839) (lf 4765048839)) (lf 101716705222821) (lf 5302181903) (lf 139104127590605)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 120960373522580) (lf 2056419)) (node (lf 17593863946260) (lf 136901614297269) (lf 2072797) (lf 69826438225983)) (node (lf 15100813457) (lf 6778560517) (lf 59380406698020) (lf 3293473))) (node (node (node (lf 1140924421) (lf 3285391) (lf 1140924421) (lf 1140924421)) (lf 1532079) (lf 6510223439) (lf 13503584177088541343790)) (node (node (lf 1243022085866012676) (lf 123159664394326) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 11289668611578937106450) (lf 9076770979996205891734) (lf 16577650871)) (node (lf 1532059) (lf 4094124059) (lf 123710025162959) (lf 9408965512754617893054)) (node (lf 125905692598437) (lf 118211393151111) (lf 61029808136231) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (lf 10846928735012546469894) (lf 1695949) (lf 132506789404841)) (node (node (lf 9731940485) (lf 117657945423896) (lf 9731940485) (lf 9731940485)) (lf 3288719399) (lf 1080987069898670284) (lf 62129655382064)) (node (node (lf 47830433718279) (lf 139653412798566) (lf 47830433718279) (lf 47830433718279)) (lf 101716973625493) (lf 14967087323) (lf 16980599003)) (node (lf 12819112087) (lf 1423205656064114740) (lf 53332622934048) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652230) (lf 14832738501) (lf 68727060930605)) (node (node (lf 927837190414786694) (lf 136350717116456) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 14832836819) (lf 9445818463007429755056)) (node (lf 14429642899) (lf 105015777091751) (lf 15101305051) (lf 139105067180253)) (node (lf 1318945) (lf 1432213954964668462) (lf 9445746396616225063072) (lf 3162391))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (lf 6789194545579406164104) (lf 14027448519) (lf 1080994217999302828)) (node (node (lf 3025491222364862709779) (lf 131953610063926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833321) (lf 52232641470487) (lf 1859763)) (node (lf 119307817394327) (lf 101716973658265) (lf 69825498701915) (lf 69826371108926)) (node (lf 55528357437477) (lf 15369543813) (lf 130307766132901) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 6510223437) (lf 132507192058031)) (node (node (lf 1220755) (lf 138552827412566) (lf 1220755) (lf 1220755)) (lf 12550856883) (lf 16711885015) (lf 141303956185273)) (node (lf 10805797013) (lf 8254906427) (lf 15101321423) (lf 141304358969585)) (node (lf 99517413499013) (lf 117661570228358) (lf 60480052314150) (lf 3244337)))) (node (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 1679437) (lf 136904835899561)) (node (node (lf 11610988677) (lf 131951596797976) (lf 11610988677) (lf 11610988677)) (lf 3154436111) (lf 1080987069898653840) (lf 141303419363537)) (node (node (lf 10256632912558071889926) (lf 138555109113976) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 846776247694688404) (lf 16846151899) (lf 16846119099)) (node (lf 10403111055) (lf 16980091067) (lf 123710025212065) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3342675) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 15906480269) (lf 13429788193594314162220)) (node (node (lf 2951623176328392572936) (lf 1474612) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 26941189333009) (lf 14161584277) (lf 811091)) (node (lf 14429905047) (lf 7010591510958326464662) (lf 15101305037) (lf 1153060609606910172)) (node (lf 1319065) (lf 12819292335) (lf 15504023779) (lf 3293463))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123400) (lf 14966972615) (lf 69826572574823)) (node (node (lf 10403111059) (lf 1753174) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 51682885648406) (lf 16712130791)) (node (lf 7969714099905612644488) (lf 833265998702641304) (lf 69825364451415) (lf 140204578824415)) (node (lf 29140078338053) (lf 6912860231) (lf 1062977070778040484) (lf 3227943))) (node (node (node (lf 79790579942186610048679940) (lf 1179664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 7584096337) (lf 140203773452495)) (node (node (lf 1253525) (lf 131956428636256) (lf 1253525) (lf 1253525)) (lf 33538661834789) (lf 136903762043033) (lf 1153058410315186360)) (node (lf 14832328845) (lf 12685107355) (lf 17114587355) (lf 141304224751841)) (node (lf 1026915284316102788) (lf 4765294601) (lf 127008828350631) (lf 3227955)))) (node (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 6241755205) (lf 1117020816129425576)) (node (node (lf 1216014783430647814) (lf 98967321215016) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4058562945784431820814) (lf 6107586579) (lf 141303419347153)) (node (lf 118207768879251) (lf 30239992635415) (lf 1810525) (lf 68727731888189)) (node (lf 14966841499) (lf 16980091053) (lf 141302345490593) (lf 3195149))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (lf 26391030841352) (lf 6376005711) (lf 132507057823917)) (node (node (lf 7674638247921714299016) (lf 131953475846196) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695672361) (lf 14832672917) (lf 2056439)) (node (lf 18143619768341) (lf 9076653869361651826838) (lf 15101305037) (lf 1153060608667254972)) (node (lf 15100813465) (lf 1144019321196298414) (lf 59930162520101) (lf 3326235))) (node (node (node (lf 1140924423) (lf 3162479) (lf 1140924423) (lf 1140924423)) (lf 483375) (lf 14966972559) (lf 69826572574767)) (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 119311441649815) (lf 17114783959)) (node (lf 7969822190145161560200) (lf 1116994424494424216) (lf 12913288357382577635406) (lf 9445881521099734106302)) (node (lf 10773348923201055662084) (lf 56630687948871) (lf 1892455) (lf 3162411))) (node (node (node (lf 84122371432581) (lf 126453501706256) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 101553901350691461298487312) (lf 1080995317645164718)) (node (node (lf 12147925125) (lf 126459138850916) (lf 12147925125) (lf 12147925125)) (lf 32988906012692) (lf 136904298930329) (lf 2056315)) (node (lf 846764701211852940) (lf 16845889723) (lf 17114587343) (lf 1157564759124410592)) (node (lf 25841275035655) (lf 43985163288584) (lf 8781695141208057757862) (lf 3277117))))) (node (node (node (node (node (lf 155655) (lf 3309887) (lf 155655) (lf 155655)) (lf 30239724199943) (lf 745549) (lf 136904835916005)) (node (node (lf 756688309946753156) (lf 98966247473176) (lf 756688309946753156) (lf 756688309946753156)) (lf 15906218125) (lf 123709085556881) (lf 62129789829168)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 101716973740181) (lf 6241869851) (lf 8523833403)) (node (lf 990895282853150860) (lf 68723570860085) (lf 53332689952801) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (lf 127005875298439) (lf 14832771277) (lf 62129722662989)) (node (node (lf 11745222791) (lf 125355600674856) (lf 11745222791) (lf 11745222791)) (lf 11745419407) (lf 14698602707) (lf 8892402629997261095088)) (node (lf 118207768879239) (lf 34088551759894) (lf 1567320846489067596) (lf 68726725247036)) (node (lf 999903581619568782) (lf 1432179320012849198) (lf 9445746397716005191840) (lf 3195157))) (node (node (node (lf 2582715319200744800263) (lf 3318163) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 128104447385737) (lf 7449862223) (lf 139104127590573)) (node (node (lf 5570207763) (lf 123157516910646) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 120960776175764) (lf 2056403)) (node (lf 13745371906056) (lf 101717107875993) (lf 16980353229) (lf 69827176546398)) (node (lf 123705863905425) (lf 1459221259950268420) (lf 55531914428452) (lf 3326241))) (node (node (node (lf 22541666164741) (lf 3309935) (lf 22541666164741) (lf 22541666164741)) (lf 12483674284) (lf 7583965263) (lf 13503584176538181550126)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 9076798002144061472918) (lf 2039929)) (node (lf 1794203) (lf 8254890043) (lf 140202833862871) (lf 141304359002361)) (node (lf 99517145063557) (lf 127007486173319) (lf 60480052543558) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (lf 10847144912193109426215) (lf 1794253) (lf 136904835915945)) (node (node (lf 95117487743109) (lf 123155503644696) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 1008921229322190992) (lf 132507192107241)) (node (node (lf 47832447000599) (lf 136355548954736) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 14832853203) (lf 16980598971)) (node (lf 14966595735) (lf 1423205656064114732) (lf 53332622835744) (lf 3260675))) (node (node (node (lf 11074183301) (lf 3162451) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 15906480325) (lf 68726792429645)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 14564352197) (lf 1007715)) (node (lf 118209782145171) (lf 105015777091735) (lf 16980353243) (lf 139105067180221)) (node (lf 53328528744465) (lf 12819325111) (lf 1859683) (lf 3211543))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123428) (lf 14966989007) (lf 1135039063399170220)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 47834326425623) (lf 1728691)) (node (lf 119307280507017) (lf 136901614280873) (lf 53332690001999) (lf 141304358985967)) (node (lf 29139809902597) (lf 125358017388676) (lf 128108474179749) (lf 3309861))) (node (node (node (lf 1677860873) (lf 3219847) (lf 1677860873) (lf 1677860873)) (lf 7315267629) (lf 7583965261) (lf 140203907735759)) (node (node (lf 12147925139) (lf 139652339056726) (lf 12147925139) (lf 12147925139)) (lf 12282388627) (lf 14564384921) (lf 141303956054201)) (node (lf 12684894363) (lf 4501284810151336230938) (lf 17114603743) (lf 141304358969569)) (node (lf 125906229502117) (lf 126457663250566) (lf 131407277777095) (lf 3260721)))) (node (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 5436448837) (lf 136905372803241)) (node (node (lf 13758734477) (lf 136349643374616) (lf 13758734477) (lf 13758734477)) (lf 7449468967) (lf 1728595) (lf 132507191877809)) (node (node (lf 10256777044238822162438) (lf 139654620758136) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 846777897163456660) (lf 14967070875) (lf 1144052860663316666)) (node (lf 12819062935) (lf 12685058221) (lf 141302345490649) (lf 3350935))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 8707854109071898083468) (lf 13429788191944442740780)) (node (node (lf 97316511015053) (lf 123157382692916) (lf 97316511015053) (lf 97316511015053)) (lf 62125695688745) (lf 14832836805) (lf 811059)) (node (lf 118209782145159) (lf 9076653869361651925158) (lf 16980386013) (lf 1153060609606910140)) (node (lf 1319057) (lf 140200551833775) (lf 15436906723) (lf 3326231))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034107016) (lf 16040714439) (lf 62129856897103)) (node (node (lf 12013723795) (lf 1835104) (lf 12013723795) (lf 12013723795)) (lf 1080961228892078224) (lf 47834259308566) (lf 16712130775)) (node (lf 7969822190145161576596) (lf 1116994424628740264) (lf 69825364418639) (lf 140204578824383)) (node (lf 55528894341157) (lf 6912925767) (lf 1044961022799544484) (lf 3260711))) (node (node (node (lf 84122371432583) (lf 117657408552976) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 6510223377) (lf 140203773452463)) (node (node (lf 99516071190661) (lf 136354475212896) (lf 99516071190661) (lf 99516071190661)) (lf 29140480991253) (lf 16711950553) (lf 1153058410315055288)) (node (lf 14832607387) (lf 16845873339) (lf 140202699579599) (lf 141304224686305)) (node (lf 1026919682631049348) (lf 5436399625) (lf 131407143297191) (lf 3178813)))) (node (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 7315497029) (lf 1117024664621465768)) (node (node (lf 9731956871) (lf 100066832859176) (lf 9731956871) (lf 9731956871)) (lf 11879702695) (lf 1522266157846519826) (lf 132507057660081)) (node (lf 10268893319) (lf 34638307581975) (lf 68725987057755) (lf 68726792364093)) (node (lf 12819030159) (lf 1135011022429913260) (lf 141302345474209) (lf 3260685))) (node (node (node (lf 1543626759) (lf 3293533) (lf 1543626759) (lf 1543626759)) (lf 26391030824968) (lf 7449747535) (lf 139104396091597)) (node (node (lf 7674638256168252850316) (lf 136351522422836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 120960776290500) (lf 2023651)) (node (lf 13745439023113) (lf 9076653868811560468630) (lf 16980386013) (lf 2089087)) (node (lf 15100813457) (lf 1613893) (lf 55531981545509) (lf 3178785))) (node (node (node (lf 22541666164743) (lf 3211631) (lf 22541666164743) (lf 22541666164743)) (lf 163831125229612) (lf 16040714383) (lf 69826438291535)) (node (node (lf 29138736029715) (lf 2031736) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 9076798002144061571270) (lf 17114783927)) (node (lf 155037179535378) (lf 1531963) (lf 123710025195735) (lf 9445881521099733975230)) (node (lf 10773348927599370608644) (lf 56630687883271) (lf 61029808365639) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 131951059927056) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 132506252353743) (lf 1144046262788145326)) (node (node (lf 1220741) (lf 131956697071716) (lf 1220741) (lf 1220741)) (lf 29140413874196) (lf 1117015867454570648) (lf 8523849851)) (node (lf 990879889287708812) (lf 12550824091) (lf 9371954918371161194702) (lf 1157564759124345056)) (node (lf 56628003282983) (lf 4698177544) (lf 9076843046387410583718) (lf 3309885))))) (node (node (node (node (node (lf 141838207991812) (lf 3326271) (lf 141838207991812) (lf 141838207991812)) (lf 56628540203047) (lf 745551) (lf 128108608659625)) (node (node (lf 1207006484530069517) (lf 100065759117336) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8707709976289488437388) (lf 132505178579089) (lf 508967238280806448)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447589) (lf 6376087635) (lf 8255135803)) (node (lf 12819112091) (lf 68723570810925) (lf 53332555735073) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (lf 819750800968704134) (lf 15906513101) (lf 62129722662957)) (node (node (lf 13892706439) (lf 126455112319016) (lf 13892706439) (lf 13892706439)) (lf 16040452263) (lf 14430134419) (lf 9445818464107209818288)) (node (lf 118209782161559) (lf 101717107957927) (lf 15101305051) (lf 141304224768237)) (node (lf 999903581619536014) (lf 1432213954964701238) (lf 9445746397716005126304) (lf 3227925))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (lf 128105521225897) (lf 7449731087) (lf 130307497500845)) (node (node (lf 3422740499) (lf 125356540198966) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 1761367) (lf 2056371)) (node (lf 17593863946248) (lf 136901614297257) (lf 1826911) (lf 69827176546366)) (node (lf 1351717) (lf 15369609413) (lf 59380406452260) (lf 3178789))) (node (node (node (lf 1677795333) (lf 3342703) (lf 1677795333) (lf 1677795333)) (lf 1417261) (lf 62128917192783) (lf 140203907735783)) (node (node (lf 10268876947) (lf 126458199326806) (lf 10268876947) (lf 10268876947)) (lf 12550840499) (lf 9076798001593970114710) (lf 136905775325369)) (node (lf 14698111123) (lf 4228341811) (lf 15101321431) (lf 141304359002353)) (node (lf 125906229469349) (lf 127008023044231) (lf 60480052543526) (lf 3178801)))) (node (node (node (node (lf 9798992004) (lf 3227973) (lf 9798992004) (lf 9798992004)) (lf 10847144907794660253702) (lf 1794255) (lf 136905372803301)) (node (node (lf 11611021453) (lf 125354526933016) (lf 11611021453) (lf 11611021453)) (lf 7449485359) (lf 1080978823360118928) (lf 141303419363565)) (node (node (lf 47832446984211) (lf 138554572243056) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571348) (lf 16846135515) (lf 17114816731)) (node (lf 14966595727) (lf 12685107381) (lf 53332488618016) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3227987) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 13758931085) (lf 68726792429613)) (node (node (lf 26940249612297) (lf 139649252048936) (lf 26940249612297) (lf 26940249612297)) (lf 8781505959783715618958) (lf 14564352149) (lf 1007699)) (node (lf 12282159239) (lf 101717107859607) (lf 1810651) (lf 141304224653501)) (node (lf 158331889188880) (lf 140200551866551) (lf 6913040483) (lf 3227927))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 16040730831) (lf 1135037413527748780)) (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 52232641372183) (lf 1126035161941164210)) (node (lf 101715631349909) (lf 136901614280857) (lf 69825498701911) (lf 141304358953199)) (node (lf 55528894308389) (lf 1630279) (lf 130307497435301) (lf 3326245))) (node (node (node (lf 2751602697) (lf 83572547584016) (lf 2751602697) (lf 2751602697)) (lf 4094009381) (lf 5436448785) (lf 140203907735727)) (node (node (lf 10268876933) (lf 125359358771296) (lf 10268876933) (lf 10268876933)) (lf 837769598330101906) (lf 136904298930391) (lf 136904835801273)) (node (lf 14832328853) (lf 12819341499) (lf 140202699612375) (lf 141304358904033)) (node (lf 125906229436549) (lf 126458200121478) (lf 131407277777063) (lf 3309873)))) (node (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 6241787981) (lf 1117024664621465828)) (node (node (lf 918828891648401540) (lf 138548666662936) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 6107619411) (lf 141303419347177)) (node (node (lf 10268893331) (lf 139654889193596) (lf 10268893331) (lf 10268893331)) (lf 1499191) (lf 16846119067) (lf 2072701)) (node (lf 14966546583) (lf 139100905971885) (lf 123710025179297) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3195229) (lf 1543577607) (lf 1543577607)) (lf 26391030841380) (lf 1695823) (lf 139104396091621)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688721) (lf 14832836757) (lf 679987)) (node (lf 7896026202252887867526) (lf 9076653869361651925142) (lf 1843421) (lf 1153060609606779068)) (node (lf 1843361) (lf 17114325175) (lf 1876069) (lf 3195163))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 13893165199) (lf 62129856897071)) (node (node (lf 12013756563) (lf 1867876) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 51682885550102) (lf 16712130743)) (node (lf 7969822186296669536392) (lf 1116994424628740248) (lf 12913153249393756520526) (lf 140203773386943)) (node (lf 55528894275589) (lf 5839052807) (lf 1062975421309026468) (lf 3309863))) (node (node (node (lf 92918464454791) (lf 123154966773776) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 7583965201) (lf 131407143362735)) (node (node (lf 10268876933) (lf 138553498501216) (lf 10268876933) (lf 10268876933)) (lf 33538661720085) (lf 15101272217) (lf 1121531562716496056)) (node (lf 12684894357) (lf 12819325107) (lf 14967038159) (lf 141303956250849)) (node (lf 1368103) (lf 5436383241) (lf 9076870068535266394310) (lf 3195197)))) (node (node (node (node (lf 2508919334607006007301) (lf 3162443) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 100617059360903) (lf 7315628109) (lf 1117024664621449384)) (node (node (lf 113809185431687) (lf 1376296) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 1761491) (lf 141303419314353)) (node (lf 12282175639) (lf 34088551858214) (lf 68725987057741) (lf 68727664902236)) (node (lf 855771900466610318) (lf 1564735) (lf 141302345441489) (lf 3211535))) (node (node (node (lf 2617434119) (lf 3342685) (lf 2617434119) (lf 2617434119)) (lf 97318121824421) (lf 6375989319) (lf 139104396091565)) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215841098488869093392) (lf 120960776290452) (lf 2023635)) (node (lf 18143619768329) (lf 101717107974313) (lf 16980353229) (lf 69827243663455)) (node (lf 10805780625) (lf 6778626117) (lf 59930162274341) (lf 3211553))) (node (node (node (lf 1677795335) (lf 3244399) (lf 1677795335) (lf 1677795335)) (lf 1433773) (lf 8781650092566125265038) (lf 69826438291503)) (node (node (lf 29138736029701) (lf 2064508) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 8191327264458147414166) (lf 16577781975)) (node (lf 155037179789339) (lf 4228358203) (lf 140202833862875) (lf 9445881521099197104318)) (node (lf 99517413531813) (lf 12027736550504854511622) (lf 61029808365607) (lf 3244331))) (node (node (node (lf 92919001325701) (lf 138548129792016) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 123709085573265) (lf 1144045712428351662)) (node (node (lf 1482901) (lf 136354743648356) (lf 1482901) (lf 1482901)) (lf 32988905898004) (lf 6376104027) (lf 8389615707)) (node (lf 990895282853200020) (lf 16845856923) (lf 1843297) (lf 1157564758855909600)) (node (lf 30239321546759) (lf 5369282568) (lf 9076870068535266164902) (lf 3211583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce248cc3d509a1 0x1ec007491b8a86 0xccc360833a923b 0x7ac1ca83148667) (w 0xb9419b433b81f6 0x3ec0f28314923f 0x248e37e87489243 0x25a492c6af0e91)) (q (w 0x15d426e4927885e 0x1ad419149298db6 0xf5426b492b8bd2 0xe8c0fc831e925b) (w 0x1f1c3ef81db04ba 0x1e0c3c487850f16 0x1b2c2fc492f800e 0x194c3a349318d82))) (q (q (w 0x79c0ef864a9267 0x1b34259842d0626 0x1afc3628758926b 0x18dc01783cc926f) (w 0x1c2c39984bd097e 0x1b40a349398942 0x24f635883209277 0x15ac49fc5610821)) (q (w 0x250e35b84d29283 0xbc4a2c0eb001d 0x12fa4a3c4bd097e 0x252e39989498d8a) (w 0x1cca4a6c2d90641 0x1b6c270494f8e12 0x3a4a9c12112a3 0x255e08b8955823a)))) (q (q (q (w 0x137e26f86bf09c9 0x227a272c8630fa9 0x256646e87d586a2 0x237c4adc77311a9) (w 0x257e35d873292bb 0x17924b0c34b113d 0x3e425f49638b5e 0x259e3b288de92cb)) (q (w 0x256437c496991c2 0x235c31b894e92d7 0x25b646f88e111b6 0x1cda4b7c86d1041) (w 0x6ec0a949718e12 0x25d61dc826492e7 0x23724bbc7650de1 0xedc199497992d2))) (q (q (w 0x1b741db833692f7 0x237430988d692fb 0xd14460497f913e 0x260e4448981913e) (w 0x2616470897d1181 0x13824acc9591111 0x1abc3a249878ace 0x22224c5c4d11313)) (q (w 0x1c2439a498d92c2 0x26463b48970931f 0x44a3dbc86d0f6d 0x6cc0cf47ad8f5a) (w 0x2656360830e9327 0xa4e14b8293063d 0xbf24cbc4330e71 0x188439c499985b2))))) (q (q (q (q (w 0x18dc39d499b8a36 0x1e463c887b2933b 0x209a3d9c9611165 0x97420487e3108a) (w 0x267e337826492c3 0x1bd24d0c6d50de9 0xba418749a38dae 0x3b400749a581da)) (q (w 0x110c223898a934f 0x111e1cf83368887 0x1f9612e87950fc9 0x12fa4d4c0f302a5) (w 0x1b7419b49ab893e 0x26be35a85c4935b 0x254a4d8c3990e6d 0x6cc0a949538af2))) (q (q (w 0x1ebe43487ae9367 0x10424dac543097d 0x26e629789b78a82 0x9923dac7950f69) (w 0x18f439d49bb84ea 0x58400749bd8a8a 0x150c38489b0937f 0x86c37085fe9383)) (q (w 0x27161cc830e9387 0xb944e249c781fe 0xebe1d78264938b 0x272636887650de5) (w 0x23524e5c34d0de5 0x188439d49cd8382 0x27462b384de939f 0xce24e9c7030e91)))) (q (q (q (w 0x16824eac6bf0d9a 0x1f8c12e49d78a72 0x276636886f48fc7 0x10424edc6530e95) (w 0x277e28589dd8856 0x59e25481670a31 0x251a254c6e30671 0x4044d349e19372)) (q (w 0x278e24f89e0934f 0xbea4f2c6230e49 0x39c00749e785b2 0x127c27049e981ee) (w 0x13044ef84be93d7 0x1bf439149df93d2 0x277e4ef84e093db 0x22164428343110d))) (q (q (w 0x22141a4834f1161 0x27be0e782f8910b 0x114c28ac5150af9 0x1c8a4f8c1a7033e) (w 0x1adc17d49f38d62 0x27de1cf831e93eb 0x16324fcc54f09a1 0x27f62a789fb88e6)) (q (w 0x27fe204896f10b9 0x146c2c44a018cc2 0x28161a986f69407 0x27e2503c3bd07f1) (w 0x6d40d34a09892a 0x283616c831e9417 0x1632507c7090eb1 0x1bc4374a118356)))))) (q (q (q (q (q (w 0x284e434878890df 0x193250ac0070fbe 0x285e2e885d504fe 0x130a50cc39704c9) (w 0xc4418a86cd0e62 0x28760e782369437 0x286250fc51b0985 0x6ac4f84a198722)) (q (w 0x288e1e783f89443 0x10240038a131045 0x28961bf87149427 0x285a513c1f70645) (w 0x188c3454a298796 0x28b616c82f89457 0x1c82517c6ad0b85 0xb941884a318706))) (q (q (w 0x59429885189467 0xe4c1cd82648a63 0x28de0e785c4946b 0x69c0d083790775) (w 0xeee3ca879286f3 0x207a3c9c2e901b1 0x224204879910d6 0xeb413d82648f2b)) (q (w 0xb9448f8311061e 0x28ee17586ce9473 0x992069c0d3026d 0x1c2c3674a3d85d6) (w 0x2906239858e947f 0x1a8c22586410821 0x4341924a438d52 0x1aa413c86a0948b)))) (q (q (q (w 0x1d8426c86f0948f 0x292627586f089b3 0x29144604a4b91a6 0x114c3b0839f0656) (w 0x131c02a81f707d6 0x17c42fa86f31496 0x992522c8890da6 0x11cc1ff4a4b8e22)) (q (w 0xffa527c071149b 0xf3c5274a5180e2 0x295608684d694a7 0x43452bc2d90645) (w 0x296e2a78a5494b3 0xfac22586a911b5 0x297e529889e94bb 0x89c14e8a5d94ba))) (q (q (w 0x15fc5104a6180aa 0x125451286ce9443 0x103c22981a909a2 0x115c38b83cf07d6) (w 0xcac197832707d6 0x17cc02a854f14c2 0x17c42fa86d311a6 0x29544604a2591c2)) (q (w 0x22fa532c54f14c7 0x22fe53288d114b2 0x234c512821b069a 0x1b4c52481f7079e) (w 0x289652288890be2 0x163252cc103028d 0x28943794a6588f2 0x1a512c5f10da6))))) (q (q (q (q (w 0x68a3c4c78b0f12 0x1ac0a3478b82c6 0x29a603883fc94cf 0x1c7a535c1030285) (w 0x28f419b4a6d883a 0xc32538c22114df 0xba40074a7385ca 0x29de10b826494eb)) (q (w 0x97253cc39f0e8d 0xd0c5194a15942a 0x1f7e3ef825c94f7 0x170253ec6b5063d) (w 0x6ac0a44a7f8d5a 0x208e41184089503 0x2a0e1ca838f04c9 0x2a1623980711151))) (q (q (w 0x994113870d1475 0x1aa4523829d0482 0x2a1e0b285188483 0x236a544c70f0ae6) (w 0x2a3644f8a8b949e 0xc3a547c02d061d 0x35c1774a9184f6 0x2a4e1a18a7281af)) (q (w 0x174a54ac343123d 0x1ac43a44a978c8a 0x1e143c180069533 0x1e1608684d48f07) (w 0x51a54dc10309ad 0x175446b4a9d8212 0x1d6a54fc1c7039e 0xe7c1924aa18e12)))) (q (q (q (w 0x29862758a609547 0x2982552ca4907d5 0x22242fa82170442 0x29862f886d30de2) (w 0x12ac553ca350e6d 0x37c0a444ab8d9e 0x131c52e88889553 0x29762fa85f100aa)) (q (w 0x235a52fca5f1111 0x22ec13a8a97143a 0x12aa45dc2b105a2 0x7dc45d82410d8a) (w 0x902255c227064e 0x12ac45788a91412 0x131c1e783eb0896 0x154113832b1542))) (q (q (w 0x89c1a186f10be6 0x17c4379805514c2 0x297c52e86d30bea 0x12ae22583ea8483) (w 0xfac2298a0f117d 0x86c1a684c7079e 0x17d402a81f70482 0x17c436986f31112)) (q (w 0x17ce27588d28483 0x17c436986f10482 0x22ee2a788d28483 0x22fe06d851b097d) (w 0x10ac504c52d0821 0x282252ec4c1097e 0xbc25e8a5f8a7e 0x138452e80cd001e))))))) (q (q (q (q (q (q (w 0x1b4c1f084eb093e 0x22ee2a388bb00aa 0x9041e787711519 0x236a530c21b1112) (w 0x127c4694aab93f6 0x298c02a8543128e 0x222453088bb079e 0x230452d88d29177)) (q (w 0xf3c53088bb09d6 0x90438b89691112 0x135435b83228483 0x251e08683cf1177) (w 0x1752530c10d1175 0x1adc26a4a638796 0x5b60b681a8955b 0x2abe1f084eb13c5))) (q (q (w 0xc40074ab180aa 0x2ad603881469567 0x8e255bc3b70ec5 0x1544f04ab9839e) (w 0xfaa4f0c49f09d6 0x5840bf4abb80aa 0x2afe04780bc957b 0x2aea4f9c9f305f5)) (q (w 0x7dc4a349e193c2 0x2abc46949479112 0x251e4608055128e 0x2a6a557c54f0b11) (w 0x1adc4fc4abb879e 0x2b0e16680bc9583 0x584132800f0126 0x282c562c1a1075a)))) (q (q (q (w 0x163423a8873036a 0x112c22981470206 0x1541f5807108ae 0x86c44f82211112) (w 0x15fc120877d128e 0x282e46988e10a9e 0x2882563c4750b19 0x21cc0d58055158a)) (q (w 0x2b0c1324a21835a 0x69400781630116 0x114c51083310252 0x21cc4f084570896) (w 0x1df450581ab035a 0x90444480550afe 0x2a32198c9470442 0x2224198876b079e))) (q (q (w 0xcc655889470436 0x5224a3c3cb0989 0x40c0d349e180e2 0x28860388ab89417) (w 0x2a36450854f115d 0x2ac625182ed0d9d 0x3ac562c16101b1 0x2b2e25182ed1593)) (q (w 0x1d8a069c0d3034d 0x86c44f4acd8762 0x237a568c8c1159f 0x9061208331144a) (w 0x22ca198c6b105f5 0x2442454a25869e 0x2b4e0df80b7017e 0x1bda56ac07b0171))))) (q (q (q (q (w 0x2b661a48ad789f2 0x2b5a56dc081017d 0x1dc43544add86a2 0x2b8625189b495bf) (w 0x5fa571c4f90de1 0x1641ff4ae582ca 0x2ba6311871e95cf 0x1b3a575c1b3034d)) (q (w 0x1c821bfc37f06fa 0x2102576c62b070e 0x156c4b7c40912de 0x2b560458ad48ab7) (w 0x2b321b9c3730739 0x40c45d4acd8e22 0xa8c1f5845315d6 0xd444608227054a))) (q (q (w 0x7dc4698ad70692 0x17c402a83cf0da6 0x114c1f54aef8482 0x13cc02a89e295e3) (w 0x90657783e10482 0x2b6a4f1c34f0ded 0x196c3a24adb859e 0x1364578876095df)) (q (w 0x23e427d86f089b3 0xd241a8822695e3 0x2bc426c82a30de6 0x1b4c378435180aa) (w 0x291447c84f509b3 0x17c42fa824106a2 0xd0c37943518da6 0x2bc627a86f0948b)))) (q (q (q (w 0x278a579c0710475 0xef42624af589f6 0x2be631085d295ef 0x23843b6824111a9) (w 0x1db446a435186a2 0x2bf624f84c095f7 0x2bfe1a4811f066d 0xbf4580c6b50b85)) (q (w 0x1aa421386a29607 0x2c1e27586f6960b 0x1792584c4f50de9 0x2c3626a8b0b8d66) (w 0xffa4d0c4ef1341 0x2a40d24b0f88ee 0x2c4e05080be9623 0x17f258ac6530e89))) (q (q (w 0x2c5e36986050b66 0x99258cc08f0309 0x158c26e4b1b8cea 0xb945478a92963b) (w 0x2c7e2748afc951f 0x1d72590c49f09c5 0x16bc2f34b238ada 0x2036436880c964b)) (q (w 0xc324c2c1031309 0x2c9e13082e703e6 0x2ca602980550671 0x19f2595c1c70629) (w 0x9f40c24b2d88aa 0x197432f8960965f 0x2cce35985e89663 0x17aa59ac5b30bf1)))))) (q (q (q (q (q (w 0x2ce63298b378402 0x3d40ad80250621 0x2cf635685e49677 0x1d1259fc0f90621) (w 0x11f42d44b418dfa 0x11f42b185a89687 0x2d1e29d85aa968b 0x1c82295c52b0b49)) (q (w 0xf3c3004b498c46 0xce25a6c6511697 0x13125a7c4e30be2 0x181437b4b518a36) (w 0x3e41874b538da6 0x2d5e23b840096ab 0x2841574b5980de 0x7dc1e785fc96b7))) (q (q (w 0x2d7e110833496bb 0xe025b0cb3309a9 0x14d439d438182c6 0x2d9627489ea96c7) (w 0x5fa5b3c3bd0b89 0x18dc39a4b6982c6 0x26ee14f89ba96d7 0x13025b6c04b0bf9)) (q (w 0x194c5a04b6f81f2 0x2dce361875a96e3 0xc325bac6d90c02 0x1b642fe4b778d96) (w 0x2dee1de840096f3 0x2dba5bec6cb0621 0xeec0034b7f893e 0x2e0637e871e8777)))) (q (q (q (w 0x16cc30186df0bf9 0x2e1603784009707 0x17aa5c3c2250671 0x2840d34b8987aa) (w 0xebe1da83ae9717 0xcd25c6c1ef0621 0xed43ad8b8f854e 0xce25c8c6dd0e12)) (q (w 0x2e4e172891f0546 0xc425cac6e116bd 0xe7c1994a919522 0x1a125ccc1f7172f) (w 0xe0c5954b9b8ca6 0x2e760e288729657 0x69a5cfc59d02b5 0x2e861d98333054a))) (q (q (w 0x247a5d1c4770d15 0x1224060491f875e 0x2e9e0148184974b 0xf545d4c5af0bd1) (w 0x188437d87389757 0xb4613a82d0975b 0x247a51ccb931471 0x28c22f491f8dba)) (q (w 0xb945c88a18975f 0x12402680b69763 0x2ed602883349767 0x2ede1ea86530bd5) (w 0x16925dcc535097d 0x16cc2fb4bbb8a8e 0x21cc15e88da977b 0x2f0608f8154977f))))) (q (q (q (q (w 0x1d1a5e1c5c90e65 0x19bc5254bc58dfa 0x25f25e3c7610eba 0x2f1a5e4c2e5023e) (w 0x1b643338acd12ea 0x1ccc36185d69797 0x9941d8875c979b 0x1aec3b04bcf9496)) (q (w 0x9f40f9475f8ebe 0xac49347618052 0x2a5636b8a94924f 0x35a524c6d51491) (w 0x1b5c52240d786fa 0x291636a8b0686fb 0x2dfa583c3411791 0xd0c5474b7f89da))) (q (q (w 0x2bfe36b8afe951f 0x25aa56ac1bf15a9 0x1b84538496b8dca 0x2616086898494e3) (w 0x1a221c5550885 0x1e1c003478f8f1e 0x1e3c680068f0f 0x9723c6c7db04b9)) (q (w 0x1f8412e47db8fba 0xb8e3f982e284bb 0x10223eec81f0811 0x209420447e19042) (w 0x207e41384088fe7 0x1272204c8290811 0x20c424e4821905e 0x209e419849c904b)))) (q (q (q (w 0x16c224ec82d0939 0x213c2d848299096 0x20be42485b0905b 0x16c2418c84d0b61) (w 0x21ac3d545b1908e 0x205643588148f57 0x1e32419c86b10b5 0x21ac3ee478d90d6)) (q (w 0x1276435849c8fbb 0x1e6a2d8c86b0b61 0x21b43d2479b90da 0x1f2643687c88f4b) (w 0x20da3fbc86d0fed 0x21b4429483790da 0x1e1e4368786908f 0x1f823edc86d0fb5))) (q (q (w 0x21b441747e190da 0x1e9e43487a6905f 0x1f4a3e5c8690f95 0x21a440747d390d2) (w 0x20664348818901f 0x2082171c86905c5 0x21a4414482190d2 0x212643188609053)) (q (w 0x1fb23cec8630f39 0x218c00347ed90c6 0x976431825c800f 0x1f0a3f9c8630fe5) (w 0x211440847c3908a 0x206e422881a9023 0x210a41ec8451079 0x21143c74843908a)))))))) (q (q (q (q (q (q (q (w 0x207e422881e8f1f 0x1e82403c809100d 0x20243e747a19012 0x1eee40487ba8f9f) (w 0x1f123ecc8090fb1 0x20243f847c59012 0x202653883328fe3 0xbf2422c40d1271)) (q (w 0x73c581484b8d6a 0x48c08c800e909b 0x1c9431085d6909f 0x1314260851b0d92) (w 0x216e0e785c690a7 0x21860e789af05f1 0x218e16e82db1429 0x21a617f82fb039a))) (q (q (w 0xc44548802503e5 0x21b658082f890d7 0x86c49cc6e10bf9 0x18e424186a094e3) (w 0x2c0e14187368d43 0x10b43628bc98c96 0x2f464a584bf098a 0xebc4d64bd38a6a)) (q (w 0x9b420e8960935b 0x1a8a5eac5c30b8a 0x1e225ebc60b0cce 0x135c24c8bd987ae) (w 0x7941884bdb89a6 0x2f265e4873297bb 0x15a45efc47d0b41 0x2f8e251800e97c3)))) (q (q (q (w 0x10b45e44be592ca 0x1ac11e4be7897a 0x150c39d4be9857a 0x2fb62a1873697d7) (w 0x27ba5f7c3bd0985 0x1d1a5f8cb490d62 0x1b0c37d86010ca2 0x2fd608184e297e7)) (q (w 0xb9c5fbc02d0619 0x1d840c24b27964e 0x170c356871e97f3 0x2ff6239840097f7) (w 0x1bd25ffc27f0c95 0x2852600c6d509d6 0x1d72601c1fd0406 0x2c9c1874c058e12))) (q (q (w 0x1640604b2785ce 0x8b40e38761047a 0x30260828788980f 0x16bc32982010bcd) (w 0x274e2a589d29817 0x119e23384710811 0x192c606c6c70e71 0x1d8404780910626)) (q (w 0x18943414c0f830a 0x304e36284e29823 0x1a2a60ac2011649 0xe024cdc58f1336) (w 0x4145094c1785ce 0x19442a387589833 0x15c425285309837 0x4ac06c45318e16))))) (q (q (q (q (w 0x3a40b082e9094e 0x45400387b081b3 0x207c42b86348f63 0x19402e83ba8c6b) (w 0xb7c0828320983b 0x7fc0fc87e50776 0x8f411d81d10396 0x30861708320983f)) (q (w 0x307460f4c23820a 0x146c4e74c1d9846 0xeaa60fc58f0d16 0x1ae21d3c3a704b6) (w 0x194434443ab8b7a 0x309e35b8320984b 0x249a614c0a30179 0x6142618c0f050a))) (q (q (w 0x249e2a180ff0e72 0x6ac340822d0d8e 0x1d841894c2b893e 0x30b62a180ff030a) (w 0x30ae0d5822d1856 0x30be2a180ff181d 0x249e49386c71859 0x30ac616cc2f10e9)) (q (w 0x1a0411681ab035a 0x249e24f89269857 0x148a617c22d0d02 0x13fc618c7dd106a) (w 0x30d60da88729867 0xc4c61bc0310799 0x1cec26186c7085a 0x127c2a180ff0e6e)))) (q (q (q (w 0x30e6340857f0efe 0x1c244cd84791869 0x30f610085e89877 0x30ba61fc8d90b5e) (w 0x30be6158c391876 0x11e461681b510e9 0x15fc3bf8c1f1873 0x30ac6178681045a)) (q (w 0x1c2461c899a983f 0x8b46158c2f183e 0x3fc25f4c1f8d02 0x1cda617c5431857) (w 0x40425f4c398862 0x16bc32985e49877 0x310e2df868a9883 0x1c42398401047a))) (q (q (w 0x307e1cc8c1e988b 0xc7a5d6cbad0e89 0x7fc1914c478d62 0x312e31086829893) (w 0x274626c08f016d 0x30260848c08989f 0x38c0a24c518646 0x744628831905c2)) (q (w 0x30b218cc7a70472 0x1a0411681ab124e 0x287a493cc1f057a 0x5242c783bd01b6) (w 0x287e03884730802 0x1a0a5facbf5028d 0x127c50f4c1f8ca6 0x249e1cc892711a6)))))) (q (q (q (q (q (w 0x2d22616c6230b81 0x1fd41c44c538dfa 0x315e1b28c558f1a 0x8bc3ef8319063d) (w 0x1ab438085c3046a 0x9744014c598d62 0x31761af8c5b8752 0x315e3928c570e3d)) (q (w 0xef42e382350801 0x188c24f80ff0986 0x10bc01583cc98bf 0x3fc0c284c318c3) (w 0x146c2c38c5e98c7 0xad415d862318ae 0x127c50f88df05e2 0x1c8c37f855a943f))) (q (q (w 0x287c46b4c5f93da 0xb7c35c4927924e 0x31962bb84de943f 0x1d8a633c7010e45) (w 0x311446b4c698db6 0x1b346314927924e 0x31160c287610626 0x1d1a493c92711a5)) (q (w 0x1d2a635c28d051e 0x522636c28d051e 0xb941ac4c6f81b6 0x8e2638c3150626) (w 0x31ce02e8147007e 0xb0431988470fd1 0x31d61368419108f 0x18ce3ee88510c65)))) (q (q (q (w 0x127c2a1839918c5 0x9b43194c778356 0x31ee0e3823898f3 0xa341458c4718d5) (w 0x16bc02183de988f 0x9641348bd50472 0x1fa440b8c470582 0x31f621f854b0fc2)) (q (w 0x16bc63fc6610e89 0x9641348bd50d5a 0x1f843f4885d0582 0x32063c687e697ab) (w 0x6c2e34c838582 0x31de63b88de990b 0xc7a415c7dd1055 0x38a643c2df0742))) (q (q (w 0x2d6a644c7830f46 0x1d9c5074b5b8766 0x32361db8c049917 0x323e0a382330645) (w 0x29a2648c01b0291 0x102463e83bb0786 0x5240a380c30212 0x31f62a5843b00e2)) (q (w 0x31cc08a87b50811 0x1f9c14482c08f6b 0xe5c1c887dd04ca 0x1ed40e3826918e2) (w 0x5240a380db0186 0x8b409c807108d6 0x324e2a5843b124e 0x249c649846b18f9))))) (q (q (q (q (w 0x1b3c33385b498fb 0x1b6c3b38a0f05ca 0x2304470849f0e12 0xb8c3ef4c9391b6) (w 0xa9c50c42e386ce 0x151c4938c92992b 0x2362649c47518fa 0x283c3288667182a)) (q (w 0x236c47087670db6 0x32661e18786992f 0x11d463e8c971925 0x163c2c58547124e) (w 0x19843a34c7798ee 0x4d4096800e98fb 0x31de63b88de9927 0xb0464dc7f10811))) (q (q (w 0x1c7c635826b0c5a 0x1bf44f6854b0aa2 0xa341458324993b 0x4cc36d84e6993f) (w 0x238446083cf093e 0x1e22650c07107fe 0x4fc09d8109003e 0xc8404385b90b76)) (q (w 0x1fac1b0879b0d72 0xb046418c230fd2 0x8e2651c26d18ba 0x4fc084800703a2) (w 0xe2461183250ff6 0x328c12d828d0516 0x156c62f86ff0a0e 0xc7a62fc26d0c5a)))) (q (q (q (w 0x31641178ca5851a 0x1c7c5fd826b0d62 0x308c24e4c598e4a 0x1c043918ca318ba) (w 0x9b41608c830fce 0x1e243fc4ca78c5a 0x8e439181d10712 0xc7c09f81090d62)) (q (w 0xa341458c23064a 0x101c65387f984b6 0x328462c826d18be 0xbc40d68585193a) (w 0x16bc35c4c598a8e 0x11d464e4c5f8cc2 0x1c9264ec58f124e 0xf7a650c62f04d6))) (q (q (w 0xf0c08a8a69182a 0x51c06180e30002 0x20cc33180710292 0x1f9c3d287ab102a) (w 0x10ec65082c10fd2 0x1045344ca78b1e 0x30c0e885bf0f62 0x32a60a481470472)) (q (w 0xeec40e83df14d1 0x7442df8109182a 0x51c11c8ca9020a 0x156c37f871f00e2) (w 0x1c7a60ac58f0876 0x32a6316841514fe 0x329c147828b1829 0x31642c78ca905e2))))))) (q (q (q (q (q (q (w 0x329e40887ee982b 0x3052655c5bb0d71 0x31642c78c9d08ea 0x320a60acc77124e) (w 0x27b44918c6d06be 0x32762bc88e098b3 0x8e454181c718e1 0xcf40d381f70142)) (q (w 0x1b6c2bc82e50266 0x238446080ff076e 0x8b409c807110e6 0x1fe2656c1ad0356) (w 0x32642e247f99942 0x126c18f822f03fe 0x328c3f08c5d0d66 0x1c0416f84630e46))) (q (q (w 0xb0462b8c830fd2 0x32a40d68ca10ff2 0x16240d68c59195a 0x31dc6508c150b16) (w 0x17a23fcc92705e2 0x325c46f4c158082 0x31de2d785c298b3 0x325e21f84450bc9)) (q (w 0x3052648c0651921 0x27044704c15807e 0x31d42e149c191be 0x323c64f82350d6a) (w 0x199c3544c99828e 0x328e03882389943 0x7446424caf8422 0x237c50c8312990b)))) (q (q (q (w 0x52406d82e51963 0x1fa43d280e29967 0x52414480c30582 0x8d40e88cb3028e) (w 0x1e9617881c704d2 0x32ce20d841f0b8d 0x96465ac3a50e8d 0x219463582c10cc2)) (q (w 0x207c35688030fe2 0x31dc2e187f30812 0x160c3d28cb318f2 0x1e523d2c55109fe) (w 0x1ec401e80b30842 0x1ed23cac0c303a2 0x52406187951966 0x1e9403582b9028e))) (q (q (w 0x160c2c084ff0aa2 0x1404062849c8573 0x100c20385228f2b 0x1e5435c85af0cc2) (w 0x9923d2c833028a 0x3c10f8bb3011e 0xe6406c8c7101f6 0x40c19e88df10e6)) (q (w 0x1d141cf83670f4a 0xd7438288370e92 0xb0464187e90fce 0x4e40e38269046a) (w 0xb9437182b1045a 0x9b4423421f98da 0x1b8c099833c8f4b 0x7dc65147b585ca))))) (q (q (q (q (w 0x1ab43a4839f0f6a 0x87c65987a50b86 0x31b449381ab035a 0xb8c21e8c5e843f) (w 0x20cc3ca87490e8a 0x5243f387050186 0x8d41608c83028e 0xb8e63682f104d2)) (q (w 0x198443387d9195d 0x170c3568745087a 0x31d41718c7318ee 0x163423a858d18da) (w 0x1fe446082b9043e 0x4143c3421f924e 0x51c3f482b98212 0x9a411a81d10582))) (q (q (w 0x324460c8c8e85c7 0x31e42e185c70d6a 0x22241bcc731966 0x1e6404d80b30842) (w 0x4143c387830f3e 0x74417181470212 0x154441b8269046a 0x26e2c1858109fe)) (q (w 0x8bc11a83190649 0xae413482c10fd6 0x9a40e882c10fd2 0x206c1ef83fe8633) (w 0xffa210c66110ca 0x8cc0ff84210882 0xc7411c44218646 0x1d243a28421027e)))) (q (q (q (w 0x31dc2e186b50d5a 0x161c18c8cb30f4a 0x198218ccc47035a 0x1e243a2885f087a) (w 0x31cc08286ad1922 0x326463b85c30b8e 0x11d46238c7505c6 0x311c04d83190b1a)) (q (w 0x1fe449382f1043e 0xc4c36387368137 0xb8e3828748843f 0x238418cc76711b5) (w 0x1fa415c83228843 0xae664182c105be 0x512210c42111bd 0x27023ccc3230466))) (q (q (w 0x26e493809b0842 0x31623cfc41f0b81 0x16bc60a47a5993a 0x20de24f84c29037) (w 0x512423c6210e65 0x1ae424e87950192 0xd9c1af87210b76 0xb0449187e71906)) (q (w 0x31ac28e81ad0b06 0x31fa1b3c2690dfa 0xb04059858108d2 0x20cc3ce87ed0112) (w 0xf440d87a30f52 0x5240618c8901c6 0x8d40e88367028e 0x1bf4635851f04d2)))))) (q (q (q (q (q (w 0x2f542208a50807b 0x6b42c385830e8a 0x1bf4635851d0a3e 0x1f5c3c881148113) (w 0x32442e285af0422 0x2ce0a480c31912 0x1bf46358239028e 0x10f43a2436798e6)) (q (w 0x1c82234c5510b1a 0x31f22ddc62f04d6 0x51c1b38201063a 0x2174160806b0472) (w 0x11a43ee87e10fce 0x147c178803d0112 0x1bf42dd8c6b0a3a 0x127c07f8bee807b))) (q (q (w 0x1c842df84008113 0x1c35887fb0712 0x327c611831f0212 0x32b415c825b051a) (w 0xf417881ad0b0e 0x744117823504d2 0xd9e38c8caa8573 0xffa1c4ca7f0e41)) (q (w 0x1043ee871988c6 0x30c0718c890f46 0xbc415c81470292 0x74411a851d0a3e) (w 0x8d60618c8881c7 0x1e7617882b993c2 0x84416087d30fd5 0x171c14585af04da)))) (q (q (q (w 0x19464882390b8a 0x2cc11c479d8f3a 0xbc43ce806b0566 0x2ce6568c73156a) (w 0xdb43f487b702b9 0x9b438e8c830582 0xa2c18d831d0d5a 0x324411c85c50b8e)) (q (w 0xae608282b900ca 0x32443cec4750801 0xae40358149046a 0x14741788c73156a) (w 0x18bc51785ba8573 0x21c1e1801e8b77 0xb043f4879b0f0e 0x41408482390516))) (q (q (w 0x100200fc13f0276 0x317435c87210b72 0x1e6419087950282 0xb0438082df0fce) (w 0x16ec00f8c9f1906 0x2cc15c81ad0b0e 0x26c28f803d01c6 0xcf200fc9270ff2)) (q (w 0x17454e403d8442 0x7e00f88d6810f 0x1e0204dc0190471 0x2ce3ae87630cce) (w 0x38e0e880650479 0x8d2118c2310645 0x8ec0a38149007e 0x31c40e3823c8573))))) (q (q (q (q (w 0x8b446f839901fe 0x1e662a389228f2b 0xbc407180710571 0x22420040e3803e) (w 0x3fc261408980e2 0x2223cdc49f0573 0x226071851b0b0e 0x1d223d4cbf918e1)) (q (w 0x3fc3d447b7873e 0xee437d87628fdb 0x327439186db0cde 0xe0c54189ed11c2) (w 0x236c3ca80ff0f52 0x6ac038822d0272 0x1c1c62e87228f2b 0x20743f087db183a))) (q (q (w 0x100423183df102e 0x315c2df862d07fa 0x8ec10081f903fe 0x1c1e038823d0396) (w 0x38a3d4c85f0cc1 0x249c00f80890f2a 0x1fe62a887488f2b 0x263a3fdc7050e8d)) (q (w 0xca4e0c3970c7e 0x104402c81c70856 0x5cc11d8237001e 0x134051851102de) (w 0x1ed40d381a303ee 0x238406c8133076e 0x1c1c3d2416f993a 0x6ac178816f1182)))) (q (q (q (w 0x301a0b7c1ad10e6 0x69c63883ad1376 0x15dc05184810706 0x150446f841113da) (w 0x8b42a180ff0a5e 0x236c0d581390266 0x992288c1ad10e6 0x301c13a8707858e)) (q (w 0x12041c18b2718e2 0x150446f841113da 0x8b42a180ff0a5e 0x4e40b7851106b2) (w 0x1e54044801f045a 0x21cc49388db0356 0x3a00fc0e3035a 0x120405e40898256))) (q (q (w 0x194453c40e38146 0x19a41f0845e82df 0x14462bb80a30902 0xcf23cac76712e1) (w 0x235a3d2c10303ee 0x215c318401f803e 0x219c33047b5903e 0x13fc2a88c30924f)) (q (w 0x19ac11085f894f3 0x27063b389c09767 0x100200fc01f11a5 0x2fe61de8bd580e2) (w 0x1d72603c6c30ec5 0x127c2734c19875e 0x31663868738983b 0xff262fc6c50979))))))))) (q (q (q (q (q (q (q (q (w 0x16bc2e24c738786 0x31e6100823898eb 0x1d1263ec4190e3d 0xa9c1324c7f8ca2) (w 0x1b0c38685fd0bee 0x323e39d87370c7e 0x12fc260842b0799 0x326600580ed1923)) (q (w 0x1cd2651c66b0bfd 0x1cd61328a190c7e 0x1382655c3bd07f9 0x1b5424f84eb14b2) (w 0x162a656c01f00e2 0x32de25e8caf8a36 0x277625f89dd0981 0x199c3ac86c30bf1))) (q (q (w 0x17da65cc6090ed6 0x90465dc7590d86 0x1dac3048cb90cce 0x15442a5881e9973) (w 0x15442a58822997b 0x33062358400997f 0x32da661c4630b19 0x12fa65bc49f09d6)) (q (w 0x2922662c49f09d6 0x1dac5244cc78c12 0x29a41e78bf49993 0x127c2758cb7077a) (w 0x1c42a3801f0daa 0x15dc2084bf5995a 0x25f265bc571195b 0x1d944c74ccb8266)))) (q (q (q (w 0x333e3328684999b 0x1d8a668c5470b19 0x112c2454cd388aa 0x335e363831099ab) (w 0x40c66cc3cf09cd 0x139c36485fc99b7 0x28c22580b899bb 0x104426e808b004e)) (q (w 0x10ac2978cb7079a 0x13ac07f84c1198a 0x6ac43986d5093e 0x7e5fa801f035a) (w 0x1d86189876102f5 0x1c7a5fac0ff0625 0xa9c1134cdf8dfe 0xc3a670c5fd0bee))) (q (q (w 0xaac33d4bf797ee 0x30e661c8ccc99c7 0x1c52672ccb709b9 0x129c0074ce78a1e) (w 0x33ae048818499d3 0x33b631e853f129d 0x33be16380a10179 0x33c633783b90eb5)) (q (w 0xc3a5afc3b316bd 0x234a679c0ff1506 0x27405b401f803e 0x1b443b586f099eb) (w 0x33e6227867c99ef 0x16323cec06d0f39 0x33ee23183f9087e 0x170267ec05f028d))))) (q (q (q (q (w 0xf3267fc3bf0c5a 0x10fc1fc4d01885a 0x34161e983f89a07 0x325c2c64d0788c6) (w 0x342e40888569a13 0x3024686c2090645 0x343e3f187df0f1e 0x344621e84390bc9)) (q (w 0x22c0074d099a12 0x344e05f80c1013a 0x345603b807d001d 0x2f268bc85d0cc5) (w 0xcd2010c0bf0042 0x15bc26e4d198426 0x347635787229a37 0x17dc1a8c3510bf1))) (q (q (w 0xfb268fc6d10e7a 0x348e2f68d2188aa 0x14cc692c5270821 0x34a61bd87149a4f) (w 0x130a563c1ad158d 0xaa40554d2b8b9e 0x1bd2055c1a30342 0x1db44ec42a98ee6)) (q (w 0x34b6311868493b3 0x1312697c6dd1541 0x1dd43994d318b3a 0x34d62a384d09a67) (w 0x1cca69bc5350989 0x17245e44d398c6e 0xc4401881f29a77 0x1b845c34d3d9522)))) (q (q (q (w 0x348e6918758970f 0x261a69fc04b07d9 0x2db24c3c4f10242 0x13ec4ec4b6d8092) (w 0xce402481569a83 0x351631085c09a87 0x1bd26a3c07b02b5 0x11e42c74d498ee2)) (q (w 0x138422983ec9a97 0x1b542538d4d89c6 0x6e408e81589a9f 0xf4c2f24d5180ea) (w 0x4940ac4d538caa 0xc42e681f29aab 0x554023815a9aaf 0x356e54881f29ab3))) (q (q (w 0x23c0604d5d8622 0x358625084c29abf 0x7dc599cb331231 0x24b41cf81030666) (w 0x35961ea89231ac7 0x174a6b3c6511599 0x1bca6b4c63b03da 0x188c5c04d6b8da6)) (q (w 0x35be30486f29adb 0x9042fc4d718da6 0x16cc2e94d738bee 0x35de30786f29aeb) (w 0x35e630285b30ba1 0x2c5a5c7c2ab171d 0x2ed454a4d7b844a 0x35da5dac2e50dae)))))) (q (q (q (q (q (w 0x16cc6b94d7d8ee2 0x134a6bfc6d30c0a 0x18143794d81821a 0xda41d24d838da6) (w 0x41c08583ba86d3 0x208c2048bdb1b0b 0x110e22184489b0f 0x35f26c4c65907a2)) (q (w 0x30b26bec63712be 0xef425e4d8b8b5e 0x363e1ea83fe9b1b 0x355a6c8c6d11809) (w 0x13a44d54d939522 0x365e0368b569b2b 0x2c3a6ccc4f513b1 0x3ec5c64d9b80da))) (q (q (w 0x367e09a8b209b3b 0x6360c6819702f9 0x65e28e85490b15 0x13826d0c5b30d9d) (w 0xbc25f4da389d6 0xba45594da5897a 0x369e2618315061e 0x1d7a6d4c4f90de9)) (q (w 0xab40d3466f8cde 0x36b627b89649b57 0xc526d7c1bd0b45 0x1d626d8c34b03ce) (w 0x287a6d9c6d90cce 0x13b44a94db586ca 0x1641fe4953893e 0x36e62b4875e9b6f)))) (q (q (q (w 0x36dc0a94dbb8cda 0x36f622881a69b6f 0x7c26dfc6df09c5 0x19cc3004dc184fe) (w 0x19b42bd875e9b87 0x33c63848cf09b8b 0x371e270845309c5 0xc3a6d1c6d51b45)) (q (w 0x13d45dc4dc9869e 0x37362a18cc49b97 0x13026c8c7651b21 0x24a26e7c4bf0856) (w 0x15d46d14dd187c2 0x261e24f89869ba7 0x375636986090de1 0x13126ebc60509b1))) (q (q (w 0x1b443784dd98a66 0x127c26e4ddb8eda 0x137402984e09bbb 0x4c41f184de9bbf) (w 0x127c2758dde9bc3 0x116433e4de38daa 0x37962fe85f70446 0x1bc26f3c13109cd)) (q (w 0x37a636a84ef0eee 0x138a6f5c6370ba5 0x191c0f84ded80a2 0x37c60db85a49bdf) (w 0x16826f9c6c31a3d 0x17243784df58ad6 0x37de4a58d370d7e 0x37e631b863d0799))))) (q (q (q (q (w 0x37ee3ac8ce30eb9 0x4341904dfd8da2 0x380608681469bff 0x139a701c1ad14c9) (w 0x3cc4da43e387c6 0x381e24f84ed1c0b 0x26a60d9811d1351 0x377a704c66d0ebd)) (q (w 0x12fa705c6bb0d8a 0x14dc2d34e0d8a6e 0x38462b285a09c1f 0x1932709c4a3097d) (w 0x16cc2ea4e15850a 0x38662b585a29c2f 0x109c25e86c50e65 0x6ec2d54e1b8846))) (q (q (w 0x387e0db85a29c3b 0x377a710c2830c99 0x183437b4e23894a 0x386e2128e1a9c4b) (w 0xc42713c0f31989 0x2440604e298972 0x1d9c6784e2b890e 0x38b633886a299e3)) (q (w 0x1372717c22d0c35 0x13b44d54e3187da 0xd2437b49ab81f2 0x38d625284e09c67) (w 0x38de371812713d5 0x38e60dd80f302a9 0x350a71dc21b04a1 0xedc19e4d438246)))) (q (q (q (w 0x38fe3ba899c9c7b 0x1cca720c6e30679 0x390e38486370ece 0x1bca722c2950cc5) (w 0x182456b4e478ee2 0x392e29a84bc9c93 0x393629a8769129d 0x552727c21b0671)) (q (w 0xbc0ab4e518376 0x1b5c56c4e53804e 0x39563048e4695b3 0x395e0f380e50621) (w 0x396636e86511541 0x7c272dc7d30421 0x1b7455b4e5d84fa 0x38f636e8e3c956f))) (q (q (w 0x397e19f81e71465 0xc8a25cc4b90ba9 0xec460b4e619286 0x305e1328a4b1506) (w 0x33a2731c2cd058e 0x1b7c26f84e107ce 0x3996150867c99d3 0x28d433582c50d45)) (q (w 0xb141294e678e76 0x1b8419a4e69842e 0x39b636c85f69cd7 0x17e42fd86df07d5) (w 0x107c27f84089cdf 0x28ee3708a3a9ce3 0x39ce33386d90bfd 0x39d61d083a312c1))))))) (q (q (q (q (q (q (w 0x9ec73bc03103e1 0x1b0c2e98e798ba2 0x1dc431b899d0e66 0x17a414a820a9cf7) (w 0x16cc5384e7d8bca 0x1c7c20d83f89cff 0x1632740c62908da 0xc42741c3ff027e)) (q (w 0x3a16172834301fe 0x31661328a3518b1 0x3a1e25180ed0f25 0xc82697c3af1a5d) (w 0x992744c10d1286 0x1cdc399828306de 0x641dd8e709d17 0xbe439182fb0e42))) (q (q (w 0x3a3e08f83329d1b 0x346a431c86305f5 0x26ca68dc6db094a 0xe1c39149b3823a) (w 0x3a4e32385d69d23 0x76a73fc6071cfd 0x1e3c3e581111892 0x1c9274ac7e30fbe)) (q (w 0x117433d4e9784e2 0x3a5c17c4e99855a 0x10c26a4e97870e 0x134a74dc1110646) (w 0x13e45b74e9d8a9e 0x3a8628d89ec9d3f 0x247a5eec10117b9 0xb944e3491f9522)))) (q (q (q (w 0x1b845af49c7867e 0x3a8e1d9833296bf 0x2f725b3cb670985 0x134a5eec33f05ca) (w 0x88459a4ea58a8e 0x3a9e31085c2966b 0xc424c4c98909a5 0x7b454b4ea98d9a)) (q (w 0x199c36c8aa09d57 0x3abe20e83f89d5b 0x1bca758c7f31049 0x1b142734eb38ed6) (w 0x276275bc7631d6b 0x153c58a4eb989de 0x1b0459f4ebb8dfa 0x153c3a24ebd95ae))) (q (q (w 0x5843c94ebf8dfa 0x1b6c5b24ec18946 0x85c6514ec38af2 0x17ec2258e6e9947) (w 0x3b164ff86629cdf 0x17e4763c45507d5 0x48c03c81509d93 0x3b367648a709d97)) (q (w 0x3982724c6d31c91 0x199c68f4ecf821a 0x1b5c1a386f69da3 0x273e1c189ce9da7) (w 0x3b5621982850c95 0x153c52ac3d514a9 0x3b661ea8a4e9daf 0x130a76dc4b51af1))))) (q (q (q (q (w 0x1b5c7194edd8d8a 0x3b7e1c182f89c67 0x2c4a5f6c70917d9 0x3b8e0408ee18586) (w 0x148a772c44d0b55 0x4bc0d34ee7882e 0x10e435789f89dd3 0x1b8459a4eeb88d2)) (q (w 0xe061758380966b 0x1b2c26b8b4d1311 0x1b8419983350206 0x1dac6b74b4d8a9e) (w 0x3b463048ed09adf 0x1aaa776c3cf15cd 0x2ee2355c63d0906 0x1b3a777c49f09d2))) (q (q (w 0x3852778c1650e2a 0xd0c5da4e158866 0x368e24f8da2976b 0x35ba756c7671d59) (w 0x1dbc5f04d6f8db2 0x32e636c8cb897c3 0x374a6b9c6d31ae5 0x1b4c6d04dd3893e)) (q (w 0x367e3718d9e9de7 0x39a26bec7711af9 0xd2c72b4e698c16 0x395e1a78ebc8697) (w 0x3b2a651c60b1945 0x14b44224ebd868a 0x353e0068d4e908b 0x25b261cc7091871)))) (q (q (q (w 0x1aec5f9496d8842 0x2d3e3708b4e97e7 0x344a2ddc2690b75 0x15546c44d13836a) (w 0x2ce36c80b29b13 0x212733c60b1ccd 0xb52041c0830012 0x1242042c2d304be)) (q (w 0x17fa169c4930816 0xd2a16ac5fb0d7a 0x128c64c434b85d2 0x124e3b28c388923) (w 0x32a22fdc60f1cf5 0x11946c445ff882e 0x32660e789989873 0x320a654c5af146d))) (q (q (w 0x34aa6c4c385070e 0x1cdc39d821f0d8a 0x34ae07f83990a86 0x1b1426180311a01) (w 0xe644d8821f0e76 0x21ba10fc54301fe 0x4cc460486f80e2 0x39ee76a81849363)) (q (w 0x305450a4ecb8e76 0xbe4146835f0186 0x2834191823705fa 0xbe276ac20105b2) (w 0xb6476a823704d6 0x4c17e4ed58402 0x80411c82d91daa 0x1ae276ac1cf0b5e)))))) (q (q (q (q (q (w 0x75c17e4ef5905a 0x80c02e82389def 0x3bee3b48a0e9df3 0x3bf636b83470de5) (w 0x391a77fc2010645 0x267410f4e478c2a 0x3c062a183990ee2 0xffa781c42d0e75)) (q (w 0x8045d54f0588c2 0x268e1a189a29e0f 0x1b045b78d93167d 0xd3c07c86f50d7e) (w 0x41c26a4d9389f2 0x3c2e1ea8f098932 0xc7a646c6dd1919 0x179a786c35f06c2))) (q (q (w 0x29f6147828d14fa 0x173601885cd0799 0x16bc787c3d50bc9 0xfe424a8bee9e23) (w 0x4340a24f1389a2 0x3c5e1508cf89e2b 0x3c6603c821904a1 0x3c6e3f088410ab1)) (q (w 0x170278ec3d509a9 0x3c7e35983bf0c4a 0x3c8608782e10645 0x772791c2950cc9) (w 0x3d46a341dd84d2 0x3e46ad8b3e9a8f 0x3c9633a82d49ab7 0x1d3e3a7874d0d9d)))) (q (q (q (w 0x2d22793c6750ec5 0x307a517c623145e 0x2c6c3004f298c46 0x3b942d24b1b8db2) (w 0x3cae3b28a0e9dcb 0x169a796c53d0e71 0x1622797c4830a76 0x1a22798c5010a0e)) (q (w 0x392a799c28b052a 0x9b431a4f3589d2 0x209279bc6830d12 0xee458848258a0e) (w 0x3ce63be8da89623 0x3cee38185530e89 0x1d1a79ec1bd0341 0x15544b0493d927a))) (q (q (w 0x11fc2084f3f8aa6 0x1da46464f41890a 0x2f2432287329e87 0x3d1e36484c29e8b) (w 0x3d262c684170b15 0x3b4a7a5c46312c1 0x1b546a44f4d8c26 0x3d3e27c88929a93)) (q (w 0x3d463c787d7041d 0x20ee77387f31075 0x17e2773c9310671 0x3d4e2d9821b0c0e) (w 0x3d5647281cf1141 0x3d5e13f82750d49 0x3d660ed878f0f99 0x3bf437986d111a1))))) (q (q (q (q (w 0x1f7c3e9820a9eb7 0x3cae3688f2a9ebb 0x242a7afc4730d11 0xfe27b0c6d10da6) (w 0x179a7b1c46307a2 0x28327b2c3230d6a 0x6127b3c2070746 0x3c0a0c4c1830312)) (q (w 0x73c17e442b8856 0x94c012824c9e07 0x3dae36387329ed3 0x3db614282830309) (w 0x14827b7ca7705a9 0x14147b8c7dd106a 0xbec00c8f588a0b 0x10ec3414f5985f2))) (q (q (w 0x13427b9c6590e8a 0x1eb27bac55507a2 0xcfc53947ad8f0e 0x8741f385fc9eef) (w 0x15244114f798dbe 0x84c51e4f7b8a9a 0x2e327bec333135a 0x1d8a5c6c0f50682)) (q (w 0x1b847274f7f875e 0x3e0637e89329c9f 0x37fa7c1c1f71695 0x73c11e4dff85b2) (w 0x3e1e3708f529f0b 0xfaa7c4c54f1245 0x180c2fc4f8b8096 0x17e402a85f69f1b)))) (q (q (q (w 0x3e460388f149f1f 0xc7a6f3c3e71bcd 0x8ea7c9c2d90402 0x127c7184f958402) (w 0x25827cbc6d51bc6 0x80452b4f998c56 0x28727cec10d1f37 0x364c37c4f9f8402)) (q (w 0x3e863a183249b27 0x1d6a7d1c3d507f1 0xf3c16a4fa58db2 0x2aee55d833c9f4f) (w 0x2b1a7d4c6e10c02 0x1adc3c24fab8a9e 0x1bc7c24fad8646 0x174c73b85d09f5f))) (q (q (w 0x3ec624c86b89cef 0x175a7d9c0ef02a1 0x43c2694fb58796 0x3ee609183ea9f6f) (w 0x3eee1728341167d 0x1e127deca99063d 0x3cd27dfc10d184e 0x127c6d24f35893e)) (q (w 0x9bc3ed4fc18a6a 0xd147474fc38fa2 0x9bc13985c29d1f 0x3f1e3b68af09f8b) (w 0x24627e4c3471489 0xb746014fcb924a 0xf545994fcd85b6 0xf740888b609667)))))))) (q (q (q (q (q (q (q (w 0x3f3e1008b3296c3 0x1f7a7e8c0ff0989 0x2e5c4924fd38f96 0x1c411e4b978206) (w 0x37b602a8dec9fab 0x198c7ebc7e510cd 0x3f6e02a83ec9fb3 0x36a27eec65712c1)) (q (w 0x31da7efc6d70692 0x3f8e3118fe1839e 0x135a7f2c6fd0e41 0x3a0e23983d51d06) (w 0x1f5a7f3c3d514a1 0x2cc27f4ce7d0f1e 0x71c17f4feb8a3a 0x31061ea8c409fdb))) (q (q (w 0x12f25dbc201176d 0x29427f7cda5079a 0x146c7134ff188c2 0x24643598f0e9c4f) (w 0x3fd62398aae9fe7 0x17127fbc6b71231 0x208c3c481d10786 0x3fee3298f5e9ff3)) (q (w 0x37fa7fec04f07d9 0x3746874fff873e 0xb40f8500181be 0x401628e8588a007) (w 0x209a6b2c54f1ac9 0x37450948278776 0x402616d82f8a00f 0xf7a6c4cd891906)))) (q (q (q (w 0x321c641500b9032 0x154432e8744990f 0x403e00d8234a01b 0x40462b384e90b45) (w 0x4042809c5bb1429 0x154c26850118a6e 0x214280ac3d5092e 0x20ac23d50178f1a)) (q (w 0xbb40948ac888f7 0xf745d4482b8946 0x106c2c74ac98406 0x163a80cc46b0802) (w 0x1e7e23583bf0f3e 0x8ea80dc7c30361 0x7fc3c4501d8522 0x13fc38f501f8fbe))) (q (q (w 0x147423350218dfe 0x1c82811c58b0b1a 0x2584812c701070a 0x4cc2b38b64a04f) (w 0x9ac4b050298dc6 0x40b602983eaa057 0x1a0a0ccc199016d 0x1d6a817c68904da)) (q (w 0xf5c1ff50318f02 0x40d61df83f8a067 0x43401d80391f59 0x40e63ed87d0a06f) (w 0x1a0a81dc6291ee1 0x40f6314871f082e 0x340e1de843b1a05 0x1a0a81cd039041d))))) (q (q (q (q (w 0x9c0ad503f8c52 0x410e23b8f32a083 0xc92822c0751365 0x14dc262504783ee) (w 0x412e28d8ff4a093 0x2c54826c6ad0bcd 0x1fd41c6504f8ca6 0x1bc1ff50518f1a)) (q (w 0x3ece03f8fb2a0a7 0x1e2282ac2990d11 0x1e8c07050578222 0x8245b047a38f06) (w 0xa4414c85e696c3 0x416e2768154a0b3 0x1a2a82ec0591955 0x11cc2c4505f84e6))) (q (q (w 0x1740858144a0c3 0x111421d8688a0c7 0x3d0e2b68f42a0cb 0x36141dd83dd09a9) (w 0x41a628186b8a0cf 0x1344835c4411681 0x1dbc3af506d8aaa 0x41be333856d076e)) (q (w 0x23544608f4311c1 0x8f41458210a0e3 0x10c11c50738472 0x1ce437d8744a0eb) (w 0x41e61728e3ca0ef 0x41ca83dc7010e41 0x41fe204907d8fb2 0x41e6460907911c1)))) (q (q (q (w 0x42064608c8d11c1 0x77611c81dd0475 0x1f8a841c26b20a1 0xd044e2508585be) (w 0xb9448f49c581e2 0x238446080f10682 0x2714460491f9166 0x396c3ef49c591be)) (q (w 0x421e1b286b89cb7 0x2e668278b9913b5 0xcda844c2250bf9 0x422e35d86fb0f6e) (w 0x8f204dc0130135 0x15a846c0130032 0x41ca847c09d00ea 0x110434150918fa2))) (q (q (w 0x1c0c20450938872 0x1d2c3a48441212b 0x4266136823ca12f 0x73c16c81c9125d) (w 0x426e04e8056925f 0x4276382835f0e91 0xad411d82950d0d 0x199c2d98e6c8d0f)) (q (w 0x207c418509f8c06 0x428e1e883d52143 0xcf2852c8310d71 0xad43ef50a78dba) (w 0xebc85350a98576 0x40261c29008a157 0xf5420487d90421 0x32c4459421187a2)))))) (q (q (q (q (q (w 0xe0c7f68bcc9963 0x41d25e6c637133a 0xdc11c4fed8076 0x3fb67f684d5007e) (w 0x1a2a83ac77511a9 0xa472e50ad883a 0x1022857c5d71cbb 0x18d2856c467215a)) (q (w 0x1da446a50b1883a 0x2adc46050b391c2 0x323446050b58e12 0x42e616e83baa16f) (w 0x3bd285dc10f09a9 0xc8c19082010e82 0x16cc3338f8c8e83 0x1841fe4ef58db2))) (q (q (w 0x194c8524f8d87ae 0x20443e6473f8e7e 0x42f636185d0a14b 0x42fe46287751195) (w 0x43064448b0711c1 0x286436c86751df5 0x430e30185d09df7 0x2362610c10f1841)) (q (w 0x7c277dc9911df6 0x16cc86150c58c8a 0x1a2c1478664a187 0x30c3d650c78d06) (w 0x199415a868aa193 0x45c00750cb8d06 0x287e3808a1ea19b 0x3c72860d0c11181)))) (q (q (q (w 0x4bc19950cf8206 0x2fec5958724a1a3 0xa541488bc49657 0x435673a8f1aa1a7) (w 0x1ce42198f6d0c95 0x43660c2879521af 0x436286bd0d70309 0x6cc86cc3990e12)) (q (w 0x188c59550db81e2 0x437616c8e9a9657 0x174a86fc2b70fc5 0x438630881e30c76) (w 0x6ba02dc05b07fd 0xedc7be50e3856e 0x1f0487187de9efb 0x43961dc866ea1c7))) (q (q (w 0x1b7460c50e79432 0xb9c4cf87629833 0x305473e499f8d8e 0x43ae0458032a1d3) (w 0x385a876c6b105f1 0xf5c26a4e178c0e 0x43c61dc8c04a1df 0x192a879ce99034d)) (q (w 0x61439c808f0122 0x1b641dc8f26a1eb 0x994049800e9e4f 0x6140bf816302c2) (w 0x43e6328875ea1ef 0x1e52877c11121dd 0x171a873c76721ce 0x79c70b50fb8c46))))) (q (q (q (q (w 0x34661d78d18a1fb 0x64c51a82c3016d 0x64e045817d030a 0x25c287fc0a1016d) (w 0x3a624b8c769146a 0xb2c13251018436 0x28d487b5103858a 0x23c0b18264a1ef)) (q (w 0x441651a818502fe 0x25ec0d391010ec5 0x47c0d983b70ece 0xd1438486dd191a) (w 0x441e73f88d8a203 0x9927bbc1e71eed 0x39f2884c3b3075a 0x39fc4854e7d8b5e))) (q (q (w 0x1b1c0f390f4a217 0x43d61cc830f062a 0x39f2886c1ad10e5 0x11e44394e7d8fa2) (w 0x6ac0df858d221f 0x444e3288962a223 0x44562b9857b0821 0x445e10a80a500ad)) (q (w 0x1cea88ccf6d0e71 0xb944c2511b84f6 0x1b1c59149859112 0x445e03c9116a23b) (w 0x182c33382cb0d45 0x448632b8688a23f 0x2da651a8b6904c9 0x448e72786cb14e1)))) (q (q (q (w 0x3084892c291041d 0x1b1c4cb51279e42 0xc3c87a81df012e 0x25e4908315030a) (w 0x3a490c0cd001d 0x43d609789978252 0xeea894c21921a1 0x4bc007512b8022)) (q (w 0x44be32d8746a25b 0xf5c26a803707f9 0x44ce20b8400a263 0x1b8473f8b2d1ea5) (w 0x85c10e90f69ea7 0x44d634882d4a1ef 0x169a89bc27105f1 0x44ee3ba913988fa))) (q (q (w 0x44f6884878b04c9 0x1a1289fc77511bd 0x28d488c51418cb6 0x1b2c19e83b32212) (w 0xecc6d551198d86 0x36ae53885f9165a 0x42f2891c60b2245 0x42f669c86110c6e)) (q (w 0xe928a1c27f04c9 0x76a8a2c80705b6 0x451e17e82fb04de 0x394220bc41707f1) (w 0x3b242fe4e51823e 0x2cb42fc4ec98c1a 0x452e70a8032a293 0x4536009801b17f9))))))) (q (q (q (q (q (q (w 0xa648a7c27318a9 0x454e049817aa2a3 0x94a75ec1b31d79 0x99416591559f16) (w 0x29c41558b2d08aa 0x1b2c199860d1262 0x455e36b833905d6 0x17e28acc1e3152d)) (q (w 0x4340a1515b8cd6 0x457e2b58410a2bb 0x169a8b0c56b2275 0x15b45e48733084e) (w 0x2d5a8b1c7090ed2 0x15cc208516580b2 0x45a620c83f8a2cf 0x34e2627c077189d))) (q (q (w 0x1914132516b8eea 0x286436090f0a2db 0x2ba2878c3150622 0x151c48c4a7f94fe) (w 0x183433a8d1ea2df 0x174c216864ca2e3 0x3c45418314a2e7 0x45d63c48f7a81e3)) (q (w 0x3872154c4fb0551 0x45de5e48733084e 0x38928a0cc6b2281 0x77c1324e258da6) (w 0x45e6187831505ce 0xb24627517b9506 0x45f610385e6989f 0x18a47cc517f8cae)))) (q (q (q (w 0x460600481f49f33 0x312a29dc53b0821 0x3ccc7a84c4b8ca2 0x19e633c8762a307) (w 0x456a8c2c06d07fd 0x45528c3c26514ee 0xbac49884552206 0x448e10d8e4f2246)) (q (w 0xb528c4c05f0289 0x19cc1f5518b8ca2 0x69c74c8762a31b 0x3e1c3a88332a31f) (w 0xf5c50951918436 0x465610d8ec8a327 0x24c28cbc6bd0ba9 0x86c72783330ea2))) (q (q (w 0x466e594800ea333 0x8aa8cec60d2331 0x184c37b422b853a 0xc8c1488c5ca33f) (w 0x18c28d1cdff2343 0x6b46a55017a02e 0x1e2e1d8878a9a97 0x3d4c8d2c3b30679)) (q (w 0x120c2d551a78436 0x465636b9194a353 0x250a8d5c28102f9 0x15b46f851ad8a8e) (w 0x46c60b2817ca35f 0x3dea57fc3b715fd 0x1b4c76451b38fa6 0x46d61048a149d93))))) (q (q (q (q (w 0x10228c5c3cf2315 0x3f4c0ed51b788da 0x469e37091a69fa7 0x46e629485390821) (w 0x18028ddca351d95 0xee455051bd87d6 0x25c28dfc6d90cea 0x456c13249718a7a)) (q (w 0x442419e86cb05d6 0x9bc82851c18dc2 0xffa8e2c35f2387 0x28d464751c788ea) (w 0xf745864c8f9946 0x31fc6b951c98216 0x3f0e7e1820ea397 0xde2497c1cd125d))) (q (q (w 0xde633b845908ba 0x473615689f1162d 0x2e6626981031731 0x23ea8e7c4751709) (w 0x30128e8c6090c1e 0x474e384875b08b2 0x14343ae83770d9d 0x191420882650a16)) (q (w 0x1c244c784930e6e 0x3b1c67043778da2 0xfac1538b169d8f 0x6b453351d58cfa) (w 0x8f43e990a894cf 0xa9c19951d7a0e6 0x476e58a88d8a3b3 0x19cc33a8a3506ed)))) (q (q (q (w 0x21321bbc5b31afe 0x44f24e7c2ff139e 0x8848e651dd88b2 0x47348ee867ca39b) (w 0x9ec0f851cda212 0x3c0678088b2a3bb 0x17528efc2ad13e1 0x17e2862c5d1218a)) (q (w 0x45242fe51e18cea 0x9948ef85fca3c7 0x477e17583271262 0x447a8f2c64b0e71) (w 0x29dc8f0511f8c7e 0x17e28f0c6d904ca 0x10441328a770cee 0x479e35d870b0e1a))) (q (q (w 0x9928f4c6690821 0x2ecc39d91eb8c7e 0x47b639b86c30e1a 0x47be31f82770d45) (w 0xfaa589c2c71625 0xb548e091f1825e 0x28d40db822122c2 0x31643618bb2a3e7)) (q (w 0x3b9a8fac6e10e72 0x5a428c4ee78dc2 0x47de14e86a28a33 0x10421c0c38104c9) (w 0xa9c8fb51f98c7a 0x1a363468d2ea3ef 0x174a8fdc00903e1 0x462a8fece7704ea)))))) (q (q (q (q (q (w 0x18fc346518b83ee 0x25d61d889748d1b 0x9928ffc1f705a9 0x4806361870d1766) (w 0x28d41cd866b23e5 0x480e88481a6a3e7 0x35d2902c11f02a5 0x442401e4d758c06)) (q (w 0x1b0c37d91caa40f 0x482633a8d2ea397 0x2022905c5471919 0x1b2c8ef520da212) (w 0x5628efd20d2212 0xd245e0520f823e 0x45b6386916c9783 0x1ce432291090701))) (q (q (w 0x190c2a287328703 0x484649782f88a8b 0x2c8a909c0412191 0x1740a34b23873e) (w 0x1cdc8df8a3480bb 0x485e2138bc8a42b 0x1cea90cc4fb1c39 0x45b651a873722da)) (q (w 0x469290bd2170e65 0x4bc8ea51a58442 0xecc59a833d0cee 0x486e30286d30442) (w 0xfaa90ec3bd1f19 0x19f42fc85f7044a 0x191488d8a96a43f 0x2eee0e08bba952f)))) (q (q (q (w 0x2cd288dc53d22d9 0x19cc55b52218cea 0x3f7632a8fdca447 0xedc08f90f3156d) (w 0x48960e482f8a1e7 0x2a5c8b691df240d 0x31628efc6e10b66 0xf63709109007a)) (q (w 0x4692903c673126d 0x489e36391a58dc2 0x3a914c0610475 0xab48de522b80ea) (w 0x38da052c0a9014a 0xb945c64e3789da 0x3f062748fc0971b 0x2c4278cc3451e31))) (q (q (w 0x1dd43554b118af6 0x40460db90108d57 0x3dfa5d9c6e11765 0x13ac7cb4f7f8dba) (w 0x337636f8cdc9f2f 0x1a328cec3472339 0x1b044cf468d8d2e 0x261639e89848d2f)) (q (w 0x2921bcc67306f1 0x81c53e40a5854a 0x29f6363908a933f 0x449a04bc399012d) (w 0x182c891508b800a 0x449e36191e6a247 0x2732108c3d70421 0x1af488c5111a222))))) (q (q (q (q (w 0x323e3058c8ea233 0x173c6d380091a01 0x1b1c39c86cd0986 0x3fc18a8543061e) (w 0x36941e64da78732 0x12f421686f90b92 0x14d439984f50d7e 0x46f63b98b090d76)) (q (w 0x313a10fcd2b043d 0x28d41c04c4f836a 0x64e0da81928703 0x1cd2695c6d31ca9) (w 0x1c241dc8e558762 0x48b622585f6a3cf 0x48be23680691425 0x1cdc39d870d23d5))) (q (q (w 0x1b40a451eb946a 0x86c3708daaa463 0x1aec363833c9b57 0x448c22a902ca467) (w 0x1a12816cf871cfe 0x2e2c89e523584e6 0x48bc1fe5237a212 0x2c9c8a1522f87f2)) (q (w 0x2e445d8830d131e 0x3f5c3324b278682 0x450e0b281a29723 0x2c9a91cc1cd05f9) (w 0xe646074b2785ca 0x15ec1dc8678981f 0x48ee2a38f268cf3 0x347a91ec07b02a5)))) (q (q (q (w 0x48fe2d986050ce6 0x169a920c1b70b4d 0x25045a1524388fe 0x250229cc5392372) (w 0x49162d585a50906 0x1dc46ea45398a72 0x25de3688976a48f 0xfaa8bcca1922f1)) (q (w 0x462c3a552498cee 0x3ef62a789f91f7a 0x492e29485610b49 0x39e62d98e791ae9) (w 0x1d9c756911f075d 0x3df61a28f7c9d5b 0x194419e839f0e95 0x40c2fe82d50d96))) (q (q (w 0x1b844fc84d3079e 0xd14891511f8a9e 0x3bd411f8bd6a247 0x8fe31b8d750ece) (w 0x1dd431b853d1ccd 0x39a47c58f6e97af 0x1cda734c2630cd6 0xaac7a94f6f8d86)) (q (w 0x1b842a191eca49b 0x49468f991eca49f 0x14d44e7c1cf139d 0x495616e82fca4a7) (w 0x134a562c4a31589 0x1dcc57852578216 0x496e47f88ef24b3 0x497645592591145)))))))))) (q (q (q (q (q (q (q (w 0x3b9470d924b0821 0x492e29a81ab0b56 0x497e38487652429 0x17ea930c6c51b19) (w 0x17ee92386371db6 0x486a76dc3cf1955 0x35ac8b691df0652 0x39e471f43298c0a)) (q (w 0x17f271fc6030c6e 0x2cd433b920d23e2 0x16cc88d8a970442 0x14fc20851f18dc2) (w 0x2b860758ae0a437 0xe0c48d854f2395 0x273c17f862112d2 0x235c0e78543109a))) (q (q (w 0x28da931c8b30e2e 0xe0c35a891b24c2 0xbfc17e86210dd2 0x73c2a1884d139e) (w 0x498693188b311ae 0x25743698af111a9 0x494c46b52638e2e 0x22cc38b895d11aa)) (q (w 0xddc1945253a4c2 0x131c0a481ab0a86 0x498c46086d324b2 0x47f461443298c0a) (w 0x1914047921f19f2 0x47521bbc5b304be 0x1c9c09783810cee 0x150c1bb8e77239a)))) (q (q (q (w 0x380c0a488730356 0xca44b389690a9e 0x131c46d88c100e2 0x16cc92c889f0e2e) (w 0x18149318d7f0da6 0x222444f92530bf6 0xdde01684c48653 0x2372614c3cb14c6)) (q (w 0x153c53e43298652 0x1c24581894e99f3 0x47364f0889e9607 0x46fc1d98b4d11c1) (w 0x273c46b916d0442 0x1b94459835b0a86 0x2d3619488c1113e 0x89400784fd1b49))) (q (q (w 0xcdc19986cd05da 0x46fe372835b0dc2 0x483451a863f0e71 0x3bac2c64cf999f2) (w 0x1dfc67c88e0a3ab 0x48348df825f076e 0x150c1ad857f098e 0x1c40a24cf98dca)) (q (w 0x33e667c8103237f 0x475e8eb82db05f9 0x227c1948cf91699 0x8841324b4d9182) (w 0x1eb67f687ac99f3 0x44ba5a6cb4d1111 0xcdc37d8869073e 0x2d8c7b587330706))))) (q (q (q (q (w 0x235c71f864511b6 0x14d490689cf04ce 0x1b941ad88d520e2 0x734839521f8dc2) (w 0x29f426783fca4a7 0x19142eb8739077a 0x71c0e788d70b66 0x44ba930c5350206)) (q (w 0x21a416b86b1088e 0x475c930838305f6 0x41d490688db04ce 0x2d3490f88d520e2) (w 0x473409f85db20c6 0xca4372835b0206 0x28d2194c8b30dc2 0x3f40c2444796be))) (q (q (w 0xca48df4b4d8116 0x69a194c8c1113e 0x113405f51bf8146 0x175a8e6c0a3034e) (w 0x1a2a90fc643078e 0x2222930c27104d2 0x183477e43298652 0xd1c8ce9156a4c7)) (q (w 0x498c46e51578436 0x46540298a70a4cb 0x9fc0fa51958c1a 0x44220fac24d1ed2) (w 0x1ce419a81f504f2 0x465436186cb0b66 0x131c306834722ae 0x499446e821b0dc2)))) (q (q (q (w 0x93a933c3290a86 0xa7c1324e659cca 0x1b2c735836f053f 0x455c126919504ee) (w 0x49a610d860d068e 0x2372535ca6b1c79 0xbfc0e3926524d2 0xca426392670706)) (q (w 0x2cb2932c8c11166 0x1b1c2fc8a71234a 0x86c37087371ede 0x86c3708ecca4cf) (w 0x49a607e84c29d9b 0x3b72935c46d0d05 0x39ec0c287390056 0x49b629a81b701fa))) (q (q (w 0x447a937c0fd0325 0x22cc46a88e113ea 0x3ab4927838313eb 0x280c7b7524f8436) (w 0x196c3f285f908ce 0xbf43a2826f0ca2 0x427435b86af092e 0x23844fa854f223e)) (q (w 0x2fb445988d50dc2 0x1d7408191ac9edf 0x150c58183af2156 0x27d417d870905ae) (w 0x22cc46d8f6f0706 0x27d610d86e1249e 0x1bec919816f0bf1 0x470431f87390d86)))))) (q (q (q (q (q (w 0x9e448d4f6f8dc2 0xbf48f081c7049e 0x86c16b86cb05d6 0x42ae10d8e3d0e12) (w 0x46b62d981e914c5 0x194416a89311575 0x1abc4928745073e 0x2aee370854f223e)) (q (w 0xac4164910f1335 0xbf48f081c7049e 0x38f416b86cb05d6 0x50c0a4810300b2) (w 0x238438487170842 0x42aa887c21b1576 0x49ba855cacb1a2a 0x4bc094800f1a2a))) (q (q (w 0x21cc2a190ab223f 0x2aec470910f035a 0xb0c5ad50ab8436 0x6b44398a350cea) (w 0xe0c17d82d714d6 0x235455d88e12156 0xca410d89f51166 0x71c22a8e6493eb)) (q (w 0x1b2c49882fd14e2 0x3c5a535c21b05ae 0x93c2d382d50d2a 0x135402c8547079e) (w 0x1a5635b81451286 0x17142e1841d1e7d 0x1ad41798a99225e 0x2db476642f38d62)))) (q (q (q (w 0x171637086cb14d6 0xcb488481e11c75 0x29ae0978129001e 0x47ba71dd24d1f0d) (w 0x1b848e0833d02de 0x50c0d5869482df 0x1ac40e3816f0206 0xe0c17d82ff05ae)) (q (w 0x86c370877523da 0x45245f9416f9e86 0xbf416d82f28d2b 0x1b0c34a42f385fe) (w 0x194423b86828d2b 0x49b4007804b05aa 0x15fc10d81b11596 0x42c3c387bf11b6))) (q (q (w 0x1640a48145020e 0x1ce43108279049e 0x218a5f9c5350436 0x16489781450216) (w 0x9dc17d824f0d62 0x75c34a8bf30706 0x442413382f3038e 0xcf48d288d7073e)) (q (w 0x236c10d86e1234e 0x3d0c29a816f0b8a 0x309416a42f3898e 0x93c1e783f50562) (w 0xbfc35b81c709aa 0x46b4936838305f6 0x4a40a2800f00b2 0x236c1798103025e))))) (q (q (q (q (w 0x15fc10d907102de 0x2c0c904416f8a6a 0xbce29a876912e2 0x27d4194816f1165) (w 0x1b345f38f6a82df 0x340439c45c58d8e 0x23c0cc81808d2b 0x44241238249146a)) (q (w 0x1b8419e8339234a 0x165491b41998436 0xe32431cc4f1c96 0x126413780cb06c6) (w 0x1fdc3c382fb05fa 0x6c40cc87bf05ae 0x19c02f806d10e6 0x15fc38b8143028a))) (q (q (w 0x3a4b8c1b70a6a 0x3cb439b8d0110c6 0x1b3417d838324da 0x182c0cc82d70d8e) (w 0x2b2c0db85350c0e 0xa641b4850890c7 0x425c29287031e76 0x133441f84090ffe)) (q (w 0xffc6c28787099e 0x2d5c23b83bf0786 0x42c431887300da 0x236c38b8971020e) (w 0x15fc30388d70c16 0x21ca1b4c2f311c2 0x16403680fd0326 0x4bc0948145001e)))) (q (q (q (w 0x30e429a83690206 0x182c46d82f311c2 0x1024312926a8327 0xf0c4d743699e76) (w 0x208a284c1d71dee 0x134c5ed84971e3e 0x218e2a78c390a4b 0x344c4b8c4230799)) (q (w 0x1b341238da5097a 0x181c10d819912f6 0x3a4d7cae10a86 0x23844d7812f24de) (w 0x6b402c887310c6 0x236c0a181450356 0x150c30388d70c16 0x66443949af95c2))) (q (q (w 0x27ec56385c50356 0x1b9439e854f0efe 0x235430588db0c0e 0xe0c34a41998a86) (w 0x1b3417d8da5097a 0x23843848e3d05ae 0x150c4d781030332 0x181c46b85090436)) (q (w 0x22cc0c984fd11aa 0x1b9419484c702de 0xcf20b7c8c124ca 0xbea0c9c3af05d6) (w 0x5bc444419985b6 0x18043658e6a82df 0x24941e78651073e 0x1b8426984d71312))))))) (q (q (w 0x17165a584d08653 0x1a563a589250ca2 0x24f43288fa71f7d 0x24f60869047021a) (w 0xd7c148805f1f85 0xc841918f1513ce 0x26be08682d91332 0x5bc11685db1166)) (w 0x13eb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,8412530502476195242009),(16,7674638256168252850309),(30,626468995025146336809359605910),(45,43985162870791),(46,184665178586136583),(65,92369178460297),(66,131953274978448),(67,247720521641435143),(68,118207634522244),(75,626470203544975451130223132820),(77,22542538678277),(82,9076838540038198648975),(85,67102983767830900373586054),(89,631425591586668718407550746814),(105,4503224827778176744072825418137734),(107,100067639189659),(108,14429888659),(113,8892262985418631422092),(120,828761848916770969),(179,1126021967399051411),(182,8191210156570895892622),(183,76473081297118850762326036),(196,1004423675800354956),(198,1004423673317326988),(201,77078097640790622163222678),(203,563003285842878496),(204,32989308690452),(238,88255274414892394825711620),(250,586853704731351957705168593062),(264,27204041017110589860069415),(271,17181941941),(277,1035927981732978822),(280,2029367050631890780169),(282,234199826416320516),(287,9408979020804251230377),(288,1121523314164293729),(302,220455974060076),(329,30239925592079),(335,105015844151468),(340,9335174032859279589529),(348,120960373522613),(360,1080961229026295973),(361,131956429430928),(362,1071984270166769830),(369,69825297104955),(377,1148557008704381111),(396,141304359002224),(404,571983915489803958286568579094),(408,67623992074260),(409,855785096552431766),(413,101167217877125),(421,1031423831812808851),(424,616568497283720817802066059390),(435,37782953708079925550268453),(436,123315119582654135857242190),(441,1135011022027194523),(443,990910678431998085),(444,8818584112558756855958),(446,1153058409375260853),(447,1108009767241474203),(448,9335178527112722571438),(452,563009333827764284),(467,174830805049398),(469,4501460462632102674469),(471,140200551833772),(477,224851335888900),(497,74357129229057803783684231),(516,224306412503116),(523,51132458647620),(528,141295700902000),(533,1153060606586691772),(545,38387453479846891496267846),(547,9335092936727154057394),(563,1837530776884428881),(564,572024229395554336),(573,33853465129440271045066768),(584,125358822563987),(585,1148557009912176828),(590,1751949738842415122),(596,7932928714643804045462),(597,117661771554950),(604,8560320698775277699221),(620,1153058409375654104),(623,999917878962077846),(626,3285287),(642,432396696753373211),(644,55528894136325),(648,1085494518219399313),(650,9371954918370892693659),(652,9224371956933029675195),(658,34155881069802362478182404),(661,9445746397715938082976),(664,16980336855),(668,9445872508951267573920),(669,123709890969806),(674,1153060609606852813),(685,4649007398023202455628),(728,213861857525859),(733,68726255132717),(738,609138438938087832521636765778),(742,128106796458149),(761,16711884886),(765,76473745654668521815572648),(767,68726255394893),(793,37480832969667857997201452),(794,37480722248671019093557292),(823,9445881516150320775343),(828,1148555360443424943),(835,4169450593401734242312),(838,9408979020804653916343),(842,609136323133165828765366542398),(843,77077913330979720920457388),(848,77380144857964065217847501),(853,9335137996365679403184),(899,1085469776657350801),(908,53331616120840),(922,77380587633869974691815598),(927,1000293939306824141793743487026),(928,8275537585286510760625446454632470),(935,9482775003198496850098),(943,1153061708313116862),(944,564557484106178380711456882836),(961,213856219611140),(962,391858252256043033),(963,216055242866692),(964,218254266122244),(965,1148539963320828054),(966,213858904293420),(967,222652312633348),(968,3318039),(969,7748447747163028619411),(970,1148557009375428796),(972,122604070346814),(973,120960709066933),(974,53330877554705),(975,454917444944371744),(976,3350799),(977,108097937136992260),(978,9076653868811559428119),(979,3252501),(980,14610325770565971460142),(981,3186967),(982,1764772674006149489202814628544516),(983,3252503),(984,3173083187703512612868),(985,101715093651496),(986,33853944789827131569438764),(987,105011884277854),(989,3350811),(993,3318049),(994,3350817),(996,3219749),(997,3252517),(999,3350821),(1001,3252519),(1002,136901614051368),(1004,3350823),(1005,216057927548972),(1006,213861052039244),(1007,217707194990636),(1008,216060075294796),(1009,222105241501740),(1010,224854020571180),(1014,614087176374680818892150145176),(1016,3350833),(1017,220458121805900),(1019,3219773),(1020,572024229395554366),(1021,69826370846779),(1027,3350847),(1028,8523251547150365327510),(1030,3219781),(1031,3252549),(1032,3318085),(1034,3187015),(1036,3252551),(1037,56631627014151),(1039,222657145061452),(1040,1787978535861379090),(1041,217709342736460),(1042,1801492083522560018),(1043,3320801288466613714948),(1044,218259904036963),(1045,1499283),(1046,224307217989731),(1047,216060880781411),(1048,222108194734179),(1049,3187055),(1051,120960709066900),(1053,4575211414528773963852),(1054,3318109),(1057,3318111),(1058,1153060609002791128),(1059,1153060609606778989),(1060,3285359),(1061,54429382639636),(1062,486444288650321940),(1063,100615582834820),(1065,69218973049173059629457468),(1069,486444289657053225),(1072,454900949786730537),(1073,38387564191842029172604932),(1076,18135842856281025699545094),(1077,68915560935102388437680265),(1078,486444289120182308),(1079,83572547723273),(1090,1121498015665127448),(1117,391851654179504150),(1119,118761349423125),(1164,56631157776466),(1165,139105000063164),(1166,689131017068421254),(1167,689133214815928372),(1168,83023128215684),(1169,69827377741886),(1170,69825297276990),(1171,15053047628335000698926),(1172,9408812373322977894598),(1173,463909248217432086),(1174,56631157776406),(1175,314454301432251563378183651334),(1176,1071984270166614182),(1177,572024230469492798),(1178,72544293883936524698296489),(1179,1153061708313116883),(1180,8560329705973257527462),(1181,17593863946257),(1182,70126220505415531538866201),(1183,123710025089228),(1184,15101321420),(1185,51682885394454),(1186,10000318596),(1187,1031445275443626117),(1188,138003475005588),(1189,9445872506202152960148),(1190,34088551882774),(1191,1153061709319864540),(1192,9408839395470833500310),(1193,17114521753),(1194,84122774159492),(1195,10268893316),(1196,101712878960664),(1197,141304224751712),(1198,141303955292256),(1199,1153060609405583580),(1200,3320765255823988736044),(1201,60480052568134),(1202,990910679371653273),(1203,141304358969468),(1204,141303955308668),(1205,9445854489604351270952),(1206,990861195576475748),(1207,192970331111500),(1208,125358352932996),(1209,8302007694811517321352),(1210,17114325164),(1211,1148557009912398040),(1212,141295700902008),(1213,1148519072331514006),(1214,1148519072331612310),(1215,128101158518824),(1216,101715093667880),(1217,101708449775640),(1218,77075810226509982814887959),(1219,135255031472281),(1220,572017632124526614),(1221,572017632124526662),(1222,101716972601368),(1223,1153061709319864508),(1224,1148557008301686972),(1225,855768601864618126),(1226,1112492474403037332),(1227,100615448477828),(1228,30240126828564),(1229,626473224678613065226743316512),(1230,9445872508951536042172),(1231,56628540219439),(1232,1153058408905760952),(1233,1153058408301519029),(1234,103366442524819),(1235,12147925126),(1236,118757524570247),(1237,120960708944025),(1238,9408668240540568223894),(1239,30830818381368988665061396),(1240,14429642806),(1241,972861642084778119),(1242,139102718148756),(1243,14832845006),(1244,1810638),(1245,105015844151461),(1246,1153060609002676412),(1247,10402971780),(1248,1148557009375109293),(1249,8781695141206178586793),(1250,99516070985782),(1251,139100503318697),(1252,1148557009912398008),(1253,9445854497302006636713),(1254,10805780576),(1255,77380587498685011130130452),(1256,1013428677844189334),(1257,69825498669118),(1258,950360688727212182),(1259,77380587521269540660576461),(1260,1148554809278398648),(1261,572019281996005438),(1262,981903480117117076),(1263,609131789255712106102624796806),(1264,22542136057876),(1265,9187586561773535666329),(1266,563012082607030332),(1267,32989040254996),(1268,10268876934),(1269,1108007568621101206),(1270,69827377725500),(1271,454896551270432809),(1272,628941247698974383220416757902),(1273,563000534983155732),(1274,626467481986074222374982721556),(1275,105007051849766),(1276,572010484829143110),(1277,62128917299232),(1278,572019281593294880),(1279,201766424133708),(1280,33854018585810625662386222),(1281,121502545199184),(1282,616568497062287804382391369880),(1283,13221101638),(1284,139103053660364),(1285,999903581619470359),(1286,34088551882790),(1287,9445881522749001547998),(1288,88517196365904),(1289,3320765255821304053764),(1290,2140029502323630850052),(1291,76171182117838041390874820),(1292,139100905971886),(1293,77682818845547915690410132),(1294,454892702644117542),(1295,563003834994483255),(1296,454892702174330905),(1297,13355319364),(1298,136901614051380),(1299,91812912316438),(1300,76171182117838041390874757),(1301,563012082606932016),(1302,32989040255012),(1303,563012082606768164),(1304,103912238432364),(1305,828762948898160788),(1306,16980091054),(1307,454917442998018089),(1308,9076626847213997441172),(1309,9224412492627606724791),(1310,100617327853740),(1311,9335160511064878760114),(1312,62128917282848),(1313,633898146676441616215547707565),(1314,136904768676024),(1315,9445818464106941382829),(1316,140754200363223),(1317,140204578291884),(1318,62128917102600),(1319,508960088904769561),(1320,43985163067417),(1321,896278454763593753),(1322,463922444504588313),(1323,30240126844950),(1324,83015275585544),(1325,4685909891719534927897),(1326,1139529467075084436),(1327,16980353230),(1328,391851654179504153),(1329,1044961022799282309),(1330,508960090515308561),(1331,436871705521209361),(1332,38487470710809),(1333,70126220793698691430146184),(1334,563017029805252677),(1335,74355948497810652302508182),(1336,8560329705973257527465),(1337,846777897297813668),(1338,99517815898244),(1339,1040433780048076967),(1340,4686031494408710103116),(1341,1121496924677243028),(1342,9261094287949012394078),(1343,4612194984565687418948),(1344,88512363921416),(1345,12685058222),(1346,8855193813449732988937),(1347,1126021967399051474),(1348,140202498285778),(1349,1080917241580822553),(1350,9371909852130196578344),(1351,1121499673590669445),(1352,828761849185280148),(1353,1121499673590669476),(1354,1121500773102297238),(1355,77380587552798587014054061),(1356,69825297104947),(1357,83019436843078),(1358,247715573369208839),(1359,8560307171472714309669),(1360,9445881522749001547966),(1361,105007051751446),(1362,77380440041898040045920390),(1363,1153060609606779054),(1364,238708374114467845),(1365,131947905663008),(1366,47833453846550),(1367,572010485164728400),(1368,1126035161940942995),(1369,108312969494662),(1370,22542136057878),(1371,1148555359906676919),(1372,454892702174330888),(1373,70126220757660545743331415),(1374,990895282853150867),(1375,7674638263316085088398),(1376,572010484829044787),(1377,72845455256526777146785932),(1378,97866602414227),(1379,53332622385169),(1380,463926292795170823),(1381,12282151059),(1382,1148553160883421371),(1383,127005875298344),(1384,127004800630824),(1385,594278926303732227210487120008),(1386,936832844864536709),(1387,1121531562716233881),(1388,136904768413849),(1389,72845455238512379174199438),(1390,1121531562716111001),(1391,76473745654672370307825840),(1392,16980312211),(1393,1153058410315186329),(1394,990912327162527892),(1395,9194569798),(1396,563017031214735452),(1397,999903581149773966),(1398,563017031214342189),(1399,572024230469419055),(1400,1153058410315186401),(1401,26391030841369),(1402,9187586561774139646105),(1403,120960775782469),(1404,1044961022799282285),(1405,141304358969440),(1406,118761685811348),(1407,1148554806459515033),(1408,59380406312996),(1409,1153061709319733421),(1410,9445818464106941358256),(1411,140200014946457),(1412,1153058410315129016),(1413,60480052420678),(1414,495452589698629654),(1415,62127104729096),(1416,1148531716178313370),(1417,8892267488468502978696),(1418,572024230469492830),(1419,1121523316177813670),(1420,8117414164280642797713),(1421,77077544414117043620905126),(1422,74357239914028594649227462),(1423,123709488136340),(1424,1108004270018969750),(1425,9445881521099733999679),(1426,60480052568102),(1427,633902378470194555987774734489),(1428,9076694401758298259591),(1429,55617266090229096805867612),(1430,1144046262788087982),(1431,8117414164280978440340),(1432,38387490413869084560539692),(1433,56631157776422),(1434,8781695141208258961583),(1435,495452588557656105),(1436,4685981958109665878057),(1437,65288783476258500376731781),(1438,67627347927110),(1439,828761849185206425),(1440,69827377872990),(1441,77380144799411771631329440),(1442,77380144799408473029337248),(1443,9445746394416664912032),(1444,563017031214735420),(1446,990895282853126277),(1447,4726373431238916359465472586301590),(1448,118760410349661),(1449,1121523316177961144),(1450,846777897163571353),(1451,62126970511368),(1452,62126970707985),(1453,8781474434586324025489),(1454,9076843046387409543207),(1455,1040432681274720431),(1456,56630687752199),(1457,1153060608667295932),(1458,1108009218291196054),(1459,8117513229724589768740),(1460,9335043388884110278804),(1461,9445872513900143747260),(1462,9076843046387410083975),(1463,972892981387763865),(1464,572025879736934494),(1465,9445881518900173889726),(1466,77380661366797577248817318),(1467,1022420481855627428),(1468,9408884439714182512806),(1469,13221101576),(1470,1022418282630906004),(1471,118210654806169),(1472,69827377856604),(1473,8892371100950437871782),(1474,43985028849681),(1475,8523224525002509566087),(1476,60480052453414),(1477,8191210148874247389329),(1478,1031424932129742981),(1479,9076874545743393079471),(1480,38085258954455229361668140),(1481,9076626847213997645974),(1482,8523251547150365376687),(1483,55617339958271283173154839),(1484,455617247499249268558897274962),(1485,572019282331623472),(1486,123705863905296),(1487,636369190424472543453699539080),(1488,8191183131675536392342),(1489,62129655119889),(1490,72846082459336082153635976),(1491,8117414159882596286597),(1492,56631627399206),(1493,56631627538470),(1494,76472675504764283819761758),(1495,8781650092566125265041),(1496,77380661434328480975610037),(1497,8892375605650314944687),(1498,1121500773102297223),(1499,4685981958110806728745),(1500,1139534415280095380),(1501,9445746396616224612447),(1502,9076870068535266418886),(1503,131951059410985),(1504,9187451426842921345172),(1505,77380587633865579531305157),(1506,69827377872958),(1507,77380661402831873436532908),(1508,77380587633869427754893516),(1509,9445881516150925017260),(1510,633901773564567414845756317716),(1511,9445881518899099713708),(1512,77380587588826833874518164),(1513,77380587588826834210062484),(1514,43985028849689),(1515,9335137995816192188585),(1516,1787976885586771972),(1517,1787980734951243780),(1518,100617462030469),(1519,77380144799411771899838671),(1520,9408924968811891458255),(1521,14161068164),(1522,8117540269467785805956),(1524,508929300297359377),(1525,140754468831420),(1526,140754603188412),(1527,120960373129285),(1528,4612194980714644938793),(1530,103366241173668),(1531,846777897163571333),(1532,108307264380953),(1533,563009333827960868),(1534,62128917086216),(1535,1080994217999302821),(1536,140754200223928),(1537,31131979875570177766735876),(1538,9445881522749001416894),(1539,9408947493957323702462),(1540,1787959290313760772),(1541,4685981958111746252841),(1542,1139540462862303411),(1543,5132043909859618700460803585376401),(1544,508967237811044429),(1545,9261373529272213880982),(1546,56631425687559),(1547,140199880671404),(1548,9445881521098123042988),(1549,9445881521099733065823),(1550,1108007568553853078),(1551,572019282331623504),(1552,47832917008403),(1553,34088551653395),(1555,45633893752854),(1556,8560320698775479451781),(1557,120960776290485),(1558,563012082607079492),(1559,139102718148789),(1560,558497487125069900),(1561,558498586838024268),(1562,1318928),(1563,125358017388709),(1564,69826572378191),(1565,990910679371653253),(1566,463924642386993193),(1567,1035883444330487849),(1568,572019281996062807),(1569,4169419068205819101221),(1570,68916889132202542184530068),(1571,69822679752751),(1572,247725470047715335),(1573,131407545245776),(1574,6494033124651959435400),(1575,95119098388615),(1576,14646962519995230396420),(1577,572025879736918076),(1578,274751466596843564),(1579,4612172457768168833068),(1580,1139540462862188716),(1581,567488191557648428),(1582,567488191758975020),(1583,138003475005636),(1584,15302434957),(1585,8412706204990915911840),(1586,972895730905170070),(1587,68725651243067),(1588,9408965508355497582782),(1589,69827176046639),(1590,69825296998447),(1591,81915763957768),(1592,74960337607122626161082516),(1593,55530034888709),(1594,56631627382820),(1595,59380540940324),(1596,463901000940683272),(1597,90712461066248),(1598,563017029805285453),(1599,131400163344478),(1600,167679415926828),(1601,4132331908230449299472),(1602,486444287844851717),(1603,314470621930798349222781698064),(1604,234198726703366148),(1605,9408979023553701462238),(1606,1153061709319749815),(1607,633901773749088904827306033321),(1608,1026939476390346884),(1609,118209782145156),(1610,1139542110049312935),(1611,56631426277455),(1612,454893802491289620),(1613,167681563672652),(1614,14967038078),(1615,30239858483222),(1616,77380661380308928101482672),(1617,9076883578782177681577),(1618,247725470584791078),(1619,2662705),(1620,463926291520200745),(1621,13221019656),(1622,122610177990860),(1623,121502545199136),(1624,6567824606745649446964),(1625,55531578957860),(1626,96114288681857373186736174),(1627,14967038156),(1628,9408961006405741690977),(1629,633902378211985201893505482950),(1630,1824027674583752780),(1631,1783495277937418316),(1632,53331481886728),(1633,53332622827552),(1634,136903963369620),(1635,1153058409979633879),(1636,1148554810352271575),(1637,1148536114828992690),(1638,1148557009912430780),(1639,906210194089666827543604756526),(1640,122602056712224),(1641,77078245480477032680317118),(1642,1080987069898653895),(1643,1130504673687797908),(1644,9076798001593969721415),(1645,9076798001593969074199),(1646,70126220933327874010955926),(1647,68726725247067),(1648,609136625549358428175966994566),(1649,1080995317645164735),(1650,9076770979996205940934),(1651,1144052860663341242),(1652,8523395679932774531204),(1653,8117490733720645304465),(1654,1153061709319905485),(1655,8892267488468502978700),(1656,1148557009711145135),(1657,101167217918126),(1658,6493974569610130817159),(1659,1148554810352271576),(1660,1040433780786299047),(1661,53331616104480),(1662,17593863946247),(1663,68726255534157),(1664,130307430326404),(1665,13221224527),(1666,56630218186820),(1667,56631359037508),(1668,463924644199129120),(1669,2990405),(1670,463901001544548359),(1671,2089231806845254059076751080964100),(1672,56631426162767),(1673,936845489315389576),(1674,92918531629193),(1675,14462814868921438027822),(1676,631423775762676315618001911977),(1677,1148538315999994054),(1678,68725651431484),(1679,9408961004756541432034),(1680,131407076188294),(1681,633902378359595183829352505478),(1682,123709890871500),(1683,15101305038),(1684,1144052860663316671),(1685,1139547611097522360),(1686,563012083211083824),(1687,9445881522748464226476),(1688,9482639882563278348436),(1689,9335178533710866424028),(1690,122601385640006),(1691,1139534415279980692),(1692,9445872513900143747292),(1693,5192923331761425261500518847054021),(1694,68916040563960753706827924),(1695,126457663250569),(1696,1148554809278136473),(1697,609131788111892360949530787975),(1698,130298906689604),(1699,65288783476248604302254213),(1700,9335174030109896794296),(1701,508960090381033489),(1702,74357424381469331744276614),(1703,9187514495383337353363),(1704,972878684850626695),(1705,62129319985231),(1706,65289927187891973176492167),(1707,1049447026616762533),(1708,7969822190145161560199),(1709,68915560935102388437721220),(1710,68915560935102388437680260),(1711,7674638263316085088392),(1712,120960977502356),(1713,55617339674526364237086783),(1714,55617339782629798798172247),(1715,1148553159809392751),(1716,8892375604550803300525),(1717,1153058409375654072),(1718,572025879736918108),(1719,1148554810352263352),(1720,1153058409979633848),(1721,9187550532977523703905),(1722,1085497268072390820),(1723,9445854497302611009720),(1724,1121526065091354820),(1725,9187519006128649724039),(1726,9335174030110769250488),(1727,1121527164602982497),(1728,423386199232012313),(1729,1153058409308528824),(1730,1842020078028251140),(1731,28413077566733106960080900),(1732,309518861699869851828346978320),(1733,563012082741321796),(1734,120960776290373),(1735,56630687957000),(1736,1148557009912316094),(1737,77380439906763661267763353),(1738,123709823836308),(1739,62126970576913),(1740,140204444491960),(1741,62127104794641),(1742,1031425481885761669),(1743,972895730301067399),(1744,9224480049372071608498),(1745,136904097587350),(1746,120960776290437),(1747,16980050101),(1748,1153058410314793113),(1749,42207857218949957399025034942892736662),(1750,1013430876531761305),(1751,8302034753247350751377),(1752,8449455562006065258644),(1753,9445881521099398504670),(1754,441397847553171511),(1755,65287897906426778783105092),(1756,9445881514501254799550),(1757,9445881516150522241214),(1758,8191295734861366821014),(1759,8523368657784919343254),(1760,1067452079008948356),(1761,77078097838972647616594086),(1762,1153061708514320574),(1763,9076770979996205965462),(1764,9187325324955051303060),(1765,1139547610023608468),(1766,139104932782228),(1767,118761350340756),(1768,9408879927867479834831),(1769,1148554808607236246),(1770,1153058409979633880),(1771,1153058409308528856),(1772,1013428677173084308),(1773,1148554809748234456),(1774,1108007568621101254),(1775,9076798002144061571207),(1776,999917878962151559),(1777,136904097587335),(1778,5152341178370962201361577613508743),(1779,9076838537839242788999),(1780,1121528813937500375),(1781,9335137996365948010660),(1782,9076770979996205637767),(1783,71637304344289428509073540),(1784,1153045214564942040),(1785,9408970018003512787175),(1786,9445746396616225063119),(1787,5192923331458787924176897320837268),(1788,1139543212782297220),(1789,633902378359595187678180262094),(1790,633902378359608698477062373582),(1791,391847256133115929),(1792,391843406298685448),(1793,508960090515251217),(1794,139102718148761),(1795,16980304025),(1796,9445881516150320914622),(1797,1130525566757953671),(1798,123709555359892),(1799,1153045214564843680),(1800,77380661308244735987212496),(1801,120960775782547),(1802,138554573168781),(1803,1040457421158686884),(1804,8302025743848535875744),(1805,1153060607324987597),(1806,9445746396616225063065),(1807,1013431976714764496),(1808,1135039063399170237),(1809,9076798003793396162695),(1810,1121523315305283753),(1811,136903627317341),(1812,8006774238283755307172),(1813,8892253978219376681096),(1814,77380144848956864486310063),(1815,1117020816129425449),(1816,609136020754362200886062203014),(1817,1121523865061089433),(1818,9076798003793396162710),(1819,122060220588185),(1820,1013428675763445910),(1821,76775645023141754001875113),(1822,1148518522240155798),(1823,626470506182461410585037144232),(1824,7932955736241568268438),(1825,1148557009375502556),(1826,13503584177088541343783),(1827,9335174032860353331369),(1828,1121528813870055577),(1829,1139534415280095428),(1830,140204713017569),(1831,8523224525002509721750),(1832,8302007711856162185364),(1833,7969880750134456926341),(1834,633902378470293667066085286062),(1835,1121523862712123545),(1836,9445881522745243000943),(1837,30829748465705265861550086),(1838,98967322140813),(1839,1031424932129874068),(1840,423386197419933718),(1841,1148550408278778001),(1843,77380587593334832286630057),(1844,4888635188481643205669913334481065),(1845,8523251547150365376678),(1846,9408911461862038323398),(1847,71939646596776409890603142),(1848,1837528577726980174),(1849,9408924972660920205478),(1850,38386715538020300621275180),(1851,71335183677961894102401192),(1852,596758434119240263244606505128),(1853,72544293960510362747142292),(1854,118478530806414892184436742),(1855,1040457421293019305),(1856,563017031214538822),(1857,4169428084752600719385),(1858,136901480063140),(1859,99516138307731),(1860,423386197889835033),(1861,9445872513898734149806),(1862,2535603286540910613948541442342918),(1863,855784545857093785),(1864,563017029805056045),(1865,8449626711987856973988),(1866,16617114660564635238629881849370001412),(1867,563000534513369133),(1868,131957436235919),(1869,391858251249369095),(1870,572010484829143062),(1871,1121511769090990233),(1872,121504558719036),(1873,828762948495523990),(1874,122601385639958),(1875,130298906689572),(1876,950360688592978068),(1877,9335097462319832539309),(1878,9408979020804250853545),(1879,59928753053766),(1880,3320801288470640820242),(1881,9408961009155191931064),(1882,9261373532570748764310),(1883,631423777755100336306609701014),(1884,1148554809278390456),(1885,4686036006804967399511),(1886,824251650810216583),(1887,572025879535558743),(1888,99515869855891),(1889,140202833797270),(1890,38085295888482371839295534),(1891,4990064567963310287404147288637574),(1892,75264155684703894810968198),(1893,633901773527669423098173849748),(1894,70126220951341721758015622),(1895,423386197419933721),(1896,1148554810352263394),(1897,1121523865061089449),(1898,463926290647785513),(1899,4685936918815998140441),(1900,4169428084752130580505),(1901,13356277768),(1902,138003474841748),(1903,103907406004260),(1904,7674633757517434462344),(1905,7674633757517434527889),(1906,9445746396616225054880),(1907,71939646596753318401589398),(1908,8191210153272293834887),(1909,4685909891720273322016),(1910,13355786320),(1911,139103322169492),(1912,628949711360424914528851345563),(1913,9224493560170953719986),(1914,1148550411634647206),(1915,454892702778163205),(1916,463893304023654407),(1917,77078356066365883635114086),(1918,1153058409375260841),(1919,463901001544704022),(1920,139104932995124),(1921,454892702778335252),(1922,14026326024),(1923,463926292795285545),(1924,47833453633555),(1925,56630687506451),(1926,33539064520742),(1927,60480052543575),(1928,60480052568151),(1929,8117233976859939176518),(1930,391843405828882440),(1932,8560113501852780404871),(1933,4649011904371877331020),(1934,56630687973398),(1935,62129185644621),(1936,47832447107091),(1937,13503584176538181550119),(1938,9408884439712303276198),(1939,1148555359436914863),(1940,4686036006804967432272),(1941,1148557009912447198),(1942,1139548160517742780),(1943,9445818456959444689056),(1944,53332421533776),(1945,62127776063527),(1946,139103322169540),(1947,307043285955912527111399260236),(1948,628949711471195467458880667801),(1949,69826371084375),(1950,8302034716959037333646),(1951,38386900045993434027507756),(1952,123709689569425),(1953,140204712927415),(1954,77380587633869427217891501),(1955,124809335308436),(1956,53332622811168),(1957,29319771904421380357472300),(1958,1121522215793647785),(1959,1121528263174127640),(1960,30829305680793252013326340),(1961,76775645023141753464930473),(1962,8412679160296561352741),(1963,8892402627796626940069),(1964,247606143699950350403966746630),(1965,77380439978821254500040758),(1966,17531416839961858464342022),(1967,62129789739056),(1968,136905774579814),(1969,53332153065540),(1970,495452587550883862),(1971,572013781216305199),(1972,8560118009301034123397),(1973,1153060608667254963),(1974,1067474069577007252),(1975,42041724001886446345068431735562354815),(1976,432396697558696012),(1977,572024230469533775),(1978,69824827506767),(1979,1031427681043259561),(1980,8560329705974398263431),(1981,1783478785128718412),(1982,9408663730893022765206),(1983,9408965508355497320620),(1984,572025879736934462),(1985,9076870067985173766183),(1986,454892702644117512),(1987,1071983720276615337),(1988,572025878663061566),(1989,117661570228361),(1990,47833319546887),(1991,9076870068535266394247),(1992,391843406902665236),(1993,463904850171043881),(1994,463901001410486280),(1995,1121522765952377038),(1996,37783101318059662709833774),(1997,463901001746030614),(1998,3800421122591875735577),(1999,3800484172986658979881),(2000,4685972946511357853718),(2001,56630687957060),(2002,9445881521099197178046),(2004,4827785482278566801817606686490711),(2005,572010484828676113),(2006,3210048751038498021398),(2007,454892702644117521),(2008,549493036447842323),(2009,6789163015433339715717),(2010,1062975421308764293),(2011,423386199232012307),(2012,7896134314484615553175),(2013,100617461989529),(2014,574473998380409084108373213239),(2015,391851654649405465),(2016,139103322169477),(2018,55531914371117),(2019,1148554810687815905),(2020,1121523864993980585),(2021,572013783833829438),(2022,31131795439656287464644612),(2023,463922444504588329),(2024,120960776175797),(2025,30225285519868054475153412),(2026,26391030824985),(2027,201764276387884),(2028,38085295888475773427105836),(2029,126457663250599),(2030,34156250045217882449068076),(2031,140754199961753),(2032,486445391383273513),(2033,4612194981816908029993),(2034,69827377856572),(2035,463918595744014361),(2036,255045269358156281734655688708),(2037,2576175538225075449395465706487852),(2038,391858250309730311),(2039,1026941675816763596),(2040,114903663058969),(2041,60480052510807),(2042,572019281593335895),(2043,56631157776435),(2044,250093509938992629767251050502),(2045,572019281996030000),(2046,126457663250575),(2047,860235361274994713),(2048,2089231806845364757556692634509333),(2049,810742502202318997),(2050,563003286044237904),(2051,222852783928994738480156295172),(2052,68723436593188),(2053,14647174208971610841094),(2054,572024229798355023),(2055,310776963134562310),(2056,15101255888),(2057,309515537338333352333466976260),(2058,69825901322327),(2059,33853944789819433645621292),(2060,53331481591816),(2061,222657547345936),(2062,283753167957860360),(2063,143617668984422448746939432964),(2064,68726725271643),(2065,15053106176229332729888),(2066,68726724976693),(2067,309517654139239919536151314476),(2068,15101255863),(2069,27203708975711765798461486),(2070,72846304058985436350439593),(2071,62129789599789),(2072,5172638446277990208757447295500478),(2073,47834124582919),(2074,55530706542662),(2075,391843405828792327),(2076,30829748429675369062522886),(2077,37783101318062962251612238),(2078,563017031214809165),(2079,563012083210911821),(2080,65289263105105319632732293),(2081,62125561405457),(2082,972861642084851847),(2084,123709555245204),(2085,995365344221339735),(2086,67627347927078),(2087,572019281996005414),(2088,558479892791279660),(2089,43985163067409),(2090,508950742586228783),(2091,14647106637931078631428),(2092,56631426015279),(2093,7932928701997742473364),(2094,13221568582),(2095,508950742452011053),(2096,62128917299292),(2097,391835709247488007),(2098,62128782958640),(2099,123616465476733266517180420),(2100,441403896880578610),(2101,572025878461669447),(2102,572025877991931983),(2103,1148550411634614455),(2104,139096677417014),(2105,88859811120683203371794438),(2106,141304224686176),(2107,76473265944723366846775390),(2108,815242802086527030),(2109,68726724984891),(2110,123616428434603792144596998),(2111,2069028632356399382493496514510854),(2112,1153060607726960694),(2113,558479892791304238),(2114,1819484489450373164),(2115,441397847553171506),(2116,74357498236005667501957255),(2117,10847144930335655264275),(2118,26391030702085),(2119,7305658334849832984711),(2120,118478493701241618152095750),(2121,62129655373895),(2122,1837538475210555468),(2123,15053115172981817532478),(2124,490917101146767368),(2125,7305658333200229924999),(2126,69825297096763),(2127,1148550411634647238),(2128,3763586205431351590988),(2129,3689794720588882346055),(2130,2662693),(2131,9408695262138332397718),(2132,1783487578738401321),(2134,123314603001751481291939888),(2135,71335072983970160288530573),(2136,37480722248671019093499948),(2137,141304223744096),(2138,1148557009174118454),(2139,1153061709319749686),(2140,1842001388075270148),(2141,391858252256043027),(2142,77380587593330983257538729),(2143,9482765964655509372982),(2144,99514258472984),(2145,1085497268072390852),(2146,626467786025566774630070681732),(2147,110621361583211282659147854),(2148,1992356458997481521156),(2149,906210194089666827543739220009),(2150,84122774061188),(2151,83020040822866),(2152,855785096552431751),(2153,69827377356839),(2154,237713202851774116047855476780),(2155,626473226597592430476898074772),(2156,77078356079875580388180116),(2157,9408979013656687059097),(2158,391858251249393671),(2159,14905478150204336472081),(2160,1085493419445690537),(2161,119687825367244666030006296),(2162,1153061708514443439),(2163,9408979020803647176885),(2164,88859848212345678522023959),(2165,7231862348606625349765),(2166,67623992074276),(2167,47834259185671),(2168,633902378470167534939766292628),(2169,631424986754742959874925396121),(2170,12282159236),(2171,76473081477272187075559572),(2172,1153061707239112815),(2173,563012082606833700),(2174,1040457421158785193),(2175,6494042131851214160008),(2176,9408979010355669049497),(2177,132503634845865),(2178,9335043388883304874129),(2179,1031433178601300070),(2180,12819292332),(2181,76775239046128054444212326),(2182,79171347030041),(2184,88520954617950),(2185,131398552559686),(2186,17114587340),(2187,7305698876042773708935),(2188,626466274536057191738836697236),(2189,1153060608197533870),(2190,9445881518899301171379),(2191,9335043393831711203473),(2192,508963388110798895),(2193,72846303991414398502772886),(2194,10847144917140509089798),(2195,76473819401112418329657513),(2196,855785096552456327),(2197,224859053506566),(2198,100615448576132),(2199,572024230469156911),(2200,47834259292167),(2201,51132458631176),(2202,72846525433434467273851046),(2203,490925348289396781),(2204,77380144799411771899764896),(2205,76473450434700800018735264),(2206,8191178623127905370262),(2207,141303419248764),(2208,572024230469533743),(2209,999919526551486614),(2210,15089720408761308700718),(2211,88255274419400942389723140),(2213,623994324093648022934819766405),(2214,62128916701189),(2215,490925898380771374),(2216,4095668111361614233652),(2217,6936754982421592703109),(2218,574468863360720706075104714918),(2219,77682671429237805780639894),(2220,9335097462319832473769),(2221,74357830281905344559308966),(2222,391843406298685460),(2223,123710025187532),(2224,9335137992517053178016),(2225,77078356133923176916418720),(2226,75324130361361),(2227,140202699505868),(2228,59928551669828),(2229,9335178533710396661980),(2230,1153060608197492910),(2231,122602459422802),(2232,9408961000907847622825),(2233,623994323909329235073576566948),(2234,29319956398883712532529156),(2235,5192923331761425220963724154306713),(2236,9334881263145949929620),(2237,828761848916811924),(2238,495452590436704303),(2239,508963389318815791),(2240,1026919682631049351),(2241,279805279438555332391464910852),(2242,43985162936337),(2243,609139345669368582630597296297),(2244,13745371906055),(2245,1044962114592628775),(2246,9408915964910768808070),(2247,5172633493308612027649046307143830),(2248,636378257737113081443870122134),(2249,27204041026120539034501124),(2250,75264155684703895750516887),(2251,1112516666678870180),(2252,636378257774015576790543966358),(2253,74356280539203979342659716),(2254,77682892871240829436764310),(2255,9187586560124268249257),(2256,38083487882363923601915926),(2257,2555799030065094259274660068925462),(2258,1040432131183337622),(2260,77380144799410672119685280),(2261,8117418667880270217364),(2262,1044962122512277637),(2263,1153061707440685272),(2264,990912325283381388),(2265,1328615222764298316),(2266,255033179546521786635035754500),(2267,1837530776414593102),(2268,139103322218702),(2269,633901773527669423097234325652),(2270,139104932864184),(2271,8191286718314249896081),(2272,72846340961463739788607638),(2273,558479892791279653),(2274,558480992504234021),(2275,53331011706888),(2276,495452589698260999),(2277,75869282704328803736100958),(2278,62568921720526574835605640),(2279,53330877685777),(2280,1121528814003601508),(2281,9445881522749001294014),(2282,4685909895568966672416),(2283,2292164841303107079818803161399302),(2284,8818399452329718177942),(2285,1035897741471785054),(2286,851279296895164548),(2287,2854841154338252893318979813772274116506943638),(2288,77077581330138582339649705),(2289,628947897750361596845895303334),(2290,626473226597592430477972045996),(2291,9445881522748665618613),(2292,1085498917339742412),(2293,1153060609002799278),(2294,5192923330552536312854939442839735),(2295,77380587593335931865112749),(2296,42540427889221033949660493607354171575),(2297,5132046386949029117392578699305143),(2298,5132046388157991857516951312457900),(2299,9445818463007429484711),(2300,1139543212782469326),(2301,810742502202318983),(2302,71335183677961894102442152),(2303,1071984270166769703),(2304,626473529050466816413817823404),(2305,8191178622027588354190),(2306,7969817686545534189704),(2307,9445881510652762808527),(2309,1153061709319430239),(2310,1040432681274671254),(2311,7969822202790015082632),(2312,2576014589999930154452790685089798),(2313,2619680866042317545476),(2314,9445881522749269926108),(2315,77380587633869427754893521),(2316,9445854485756329459865),(2317,139103053758670),(2318,108307734142983),(2319,1139536614974398628),(2320,9408884439714383716527),(2321,9408965504507206820023),(2322,270245118056177705),(2323,1130530512345358486),(2324,26391030841351),(2325,689131017068421252),(2326,74357719601440902302277839),(2327,279801652587444636142385905670),(2328,17593863929873),(2329,1130507972356915350),(2330,508967235126427693),(2331,8191178622027588354193),(2332,238718270792957957),(2333,1148555359436529759),(2334,65287897906426778783719557),(2335,1148554809681158351),(2336,1153045214564942032),(2337,77379554490089513927573649),(2338,9445818456959310561440),(2339,1139547611097522392),(2340,8818584116408188526726),(2341,1153060607929024545),(2344,42540427923886377474907666666669916343),(2345,727939572700690847966047551493),(2346,29139474219027),(2347,423386199231766535),(2348,1139547611433074913),(2349,76473634933670026328965216),(2350,76473634933637040980099112),(2351,1148557009912389852),(2352,62127776047141),(2353,1153058409308151977),(2355,348491351847951068734410817980731047092374),(2356,120960373522565),(2358,9335133490567028637829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742961,get4 s2742961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26225a5c4991ea1 0x296c7308be7a316 0x266411889ae97e7 0x226a118c10d05b2) (w 0x27d478a82311f22 0x2af20b7c16f0bb6 0x1b4c92c423181d6 0x134c1d18b4a93eb)) (q (w 0x2af60868e891cc2 0x48525a5c54324bd 0x4345f94c258a86 0x5bc4444bf38a9e) (w 0x196c799829a82df 0x1e341d18293188e 0x4274239838d0fea 0x24947de4e658a9e))) (q (q (w 0x10c26b4f178a9e 0x3ef608883231f4f 0x3f0e2e185ad1ae5 0x123a553c543154d) (w 0x411e211844b1e82 0x1ccc5e484272481 0x104433b8600a157 0x1c2c2618423208e)) (q (w 0x28d490b86c30d8a 0x1b840db8ecb0b4e 0x8b406d88c115a2 0x443e2db85350a8e) (w 0xb528a4c21723d5 0x1a74348824f1f16 0x1a4630585a72276 0x19a420891030d55)))) (q (q (q (w 0x1b0c386870b0bf2 0x1a4234ec60b0d76 0xe0c17c81c7036e 0x452434e87370e66) (w 0x14d42a384c7221e 0x36c3628b66a21f 0x113c300518b8a6a 0x411c53b8411234f)) (q (w 0x3b2c2d3839b0846 0x151c8c590aaa08f 0xfaa8c5c5b70a6a 0x44d489d86912302) (w 0x6dc348c60b0b4e 0x1a7439b87330506 0x1ad417a918b2292 0x14d42a384c7221e))) (q (q (w 0x411c261510f8b6e 0xe4c36186c50e16 0x14d42d38ecb242e 0x231c3709047836e) (w 0x46062258410a26b 0x130c53b83c70bfa 0x1aec362870d0e16 0x36aa8c5c6070b66)) (q (w 0x16cc73f8ecd00a6 0x48264658dab8c0e 0x39bc1ab804b04a5 0x19441588f8705aa) (w 0x29dc90486830d16 0x1cdc39986210726 0x1cf42d384612316 0x181c29a85b3152e))))) (q (q (q (q (w 0x17e422a84109cdf 0x130c53b83c70bfa 0x1aec362870d0e16 0x39ba8c5c6070b66) (w 0x4942737d135036e 0x2f5c89ac8c70dc2 0x36c2638e6f0c16 0x443c29a854702de)) (q (w 0x150c5e8510f82de 0x482626384fd17a3 0x4704354812f0955 0x47ac1cd82c50cd6) (w 0x1b8430591ed191e 0x477a255c5430436 0x43d4156926702da 0x46b47c38f531c76))) (q (q (w 0x150c25592090c0e 0x131c2a3910f118a 0x5b60b7873d01b6 0x1b1c37d8c7f1f51) (w 0x1aec82342ad8d86 0xab263fc5352156 0x1712156c6fb0f6e 0x1d146c38651092e)) (q (w 0x15ac2088c390826 0x1bec38582ad1196 0x23022e2c6bb0d86 0x1afc366819b067a) (w 0x10cc261818d02fa 0x17143998bc9085a 0x3b2c1cd839314ee 0x14d406f8c7f0b2e)))) (q (q (q (w 0x16dc2e2c0db17a6 0xf3c328898a8f6f 0x25024c5ce7f1f0e 0x2a5c737918b0a8a) (w 0x171430385350b66 0x131c0b780db0f6e 0x458449f86908b8b 0x18f439b839b036e)) (q (w 0x131c29a869d0e66 0x14d42e2914917ae 0x12ac4c592088b8b 0x36c26385c5118a) (w 0x3b2a0b6c16d02de 0x2272255c535036e 0x12ac1c18861088e 0x2d7c0db91ba888f))) (q (q (w 0x130c1de8447118e 0x14d485586c50d8e 0x22745af911a8957 0x169c2308bd50b8b) (w 0x1b1c26183bd036e 0x28d234ec5350d8a 0x1ae438287df0512 0x20c483982f50392)) (q (w 0x1e1c3c787890fa2 0x1714528807107ae 0x37c2ed86cd092a 0x22722e2c5b701ba) (w 0xef42e48bd523e2 0x1cdc26385c50986 0x118406d869d0e66 0x14d42a381b70b4e)))))) (q (q (q (q (q (w 0x17162a380db0956 0x22723dbc70b0821 0x73c436493fa3e6 0x1a6489a893f10db) (w 0x1cdc39983830c42 0x3cbc8b085a70f6e 0x14d471f8535036e 0x131c2a385c5127f)) (q (w 0xca22e2c35b02de 0x28d490682210206 0x231a4a0c39b113a 0x10bc223818d007a) (w 0x1edc39684c3077a 0x3b2c1cd86c50d8e 0x15ac29a8bd30b2e 0x111e90688c0807b))) (q (q (w 0x1ccc5e48433031a 0x165c765839b007a 0x12ac06d853517a6 0x40c223403d81b6) (w 0xef4261849509a6 0x169c23080db17aa 0x3d1429a81b71282 0x36c34e87370a8a)) (q (w 0xf1c20844478a6a 0x1b142a284108957 0x158425584c30b2f 0x36c22385350ad6) (w 0x25044de403d807a 0x10bc0c644478822 0x1b143db8a7d0986 0x231c1de88608d3b)))) (q (q (q (w 0xe0c362869d0986 0x104431e89bd0e66 0x14d42b58561088e 0x5bc06d84c7127e) (w 0x47aa223c5351c7e 0x111c01e469d8442 0x23540b7835b0b8a 0x181c904403d82da)) (q (w 0x23042bf821b1576 0x111e10d8aba82db 0x452431b82c503e9 0xd5c2a18e6723d6) (w 0x5b430584470c16 0x5b601e816f01b6 0x7d62bf80db2411 0x1b143668b5f0701))) (q (q (w 0x7d427e8543136a 0x23042bf80db098e 0x17161cd920c83eb 0xab419487370206) (w 0x231a34ec54f0d3a 0xef4310863710b6 0x227427e84c51296 0x15fc26385430d3a)) (q (w 0x36c0b6835b03ea 0x111a01ec03d02de 0x2bdc200416d8c16 0x29c20fac4610b3e) (w 0xffc1de83cf1e8e 0xef47a3469d8802 0xd41eb8ecd07fa 0x1a7423684090776))))) (q (q (q (q (w 0xefc8c9469d898e 0x3b72396c40107fe 0x61404a8f2d079a 0x28d45b4926d1cf6) (w 0xf5c022489d836e 0x1f641dd8099041a 0x1cb423684090f42 0x8b41448ee110f2)) (q (w 0x1a74124889d0133 0x8360fa81b70bb6 0x50410684770e59 0x37406f80db0276) (w 0x19441b4420d8a6a 0x21cc1dd82c316b6 0x46da124c06d00be 0x9240a3872d1b0a))) (q (q (w 0x236c46b889d041a 0x1cf406d84c71b56 0x86c29a80dd01be 0x15542a98547036e) (w 0x2f6c22087a8841b 0x2ee21b4c4d71312 0x29436681a70b2a 0x14940819119234a)) (q (w 0x262c44e88d70766 0x131c10688db1872 0x86c370853501be 0x3a106c0db036e) (w 0x1b3417684c3004e 0xecc5af80992252 0x11dc0db85db113a 0x92408181f50e5a)))) (q (q (q (w 0x236c46b889d1742 0x151c2a985551b56 0x14d406e80df098e 0x36c39e81b70436) (w 0x38ec44e4099841a 0x40c906833304be 0x36c10680990652 0x26610d85350e7a)) (q (w 0x23020fac0530665 0xf439e877f0132 0x49242fe409982de 0x2e843658931025e) (w 0x836370822116be 0x29c112812f00ad 0x12ac007808307ca 0x8c42618093011e))) (q (q (w 0x2da4362870b030a 0x3a02bc381146a 0xbb409784c30796 0x15c5af8ba10d9a) (w 0x187c106889c80af 0x227202bc1b700ae 0x131436684ab16be 0x16542b58561136a)) (q (w 0x14d406d84c700ae 0xd6c0b7873d0efe 0x15e04c803d1182 0x3b3451a812f1edd) (w 0x13f44da86c922b6 0x86c30585430dc2 0x73c8394083898e 0x1e1c1c087d111de))))))) (q (q (q (q (q (q (w 0x1b3424a913116be 0x13144da83bd0d8a 0x176c26384fd00e2 0x20c1ad88a30a86) (w 0x15c3408775217e 0x5bc06e80df01b6 0x1a3c39c4057807a 0x1b248ad85f9146a)) (q (w 0x6d487b40838d8a 0x2b1c35f808310e2 0x182c2bf84fd136a 0x36c263816d0a86) (w 0x1cf42bf877f0a9e 0x3d241cf90968107 0x40c09d8d85066e 0x1b3424a89f909a6))) (q (q (w 0x36c26384fd136a 0x1b842a7857f01be 0x15c041835b1182 0x2fe201ec16f007a) (w 0x125c41184c308da 0x15e2698bdb092a 0x44ea041c7872121 0x5042004093836e)) (q (w 0x29e40583c48133 0x1c45fe84fd15ed 0x92620a83fc841b 0x17219bc6cd2349) (w 0x42c67e405d8216 0xf601e88b28703 0x2492156c2210559 0xda44c484d30532)))) (q (q (q (w 0x125465584c28b2b 0x150c81b8e9b0086 0x37fc19183a31ea2 0x2a1a34ec2d9021a) (w 0x1e862a1870b0942 0x42a411e81411569 0x236c0ff892f0f12 0x1a746ff83230742)) (q (w 0x37c16c810d01b6 0x1a4234ec5db01ba 0x47ac733854704be 0x41d426b8bd7036e) (w 0x3d445f9804311aa 0x176c263822d0c16 0x1a462a181f7021a 0x1cdc4de91610f6d))) (q (q (w 0x150c46a9075036e 0x1ea42a783688f53 0x7fc49782f90706 0xe8c1d08691113e) (w 0x4342ed8dff0646 0x37434e868105b2 0xf40b788b301be 0x73c0e48e94807b)) (q (w 0x2af40218a5a8d23 0x1a762a7810d1cc2 0x4347308fa71579 0x39ac0138a6a8f53) (w 0x4bc76486cb1e8e 0x455c1a3821b21ea 0x27d426388c51dfa 0x111c46048718c1a))))) (q (q (q (q (w 0x3bf2223c60d10e2 0x111a438c60d22ae 0x111e01e816f01b6 0x112c1e680091549) (w 0x18f431b8adf1e8e 0x111a43cc2c522b6 0x375c5e944478a86 0x235444ec77309ea)) (q (w 0x24fe01e816f01b6 0x1ccc4a0c3bd1a89 0x2ecc90085ad1e8e 0x150c8f5925b04be) (w 0x1dc430483530bf6 0x1b9406d893f1a56 0x111c0b7803d0da6 0x236c2a180568bf7))) (q (q (w 0x110406f80db113e 0x15e2a784d71312 0x15c09d854f1555 0x262e2fd844702de) (w 0x2aec8e58221154d 0x1dc430483530a9e 0xf42fd898b1a56 0x8b434e4447888e)) (q (w 0x15a2fdc0df0bb6 0x5bc49f85fb021a 0x85c43c4057888e 0x18243698e67191e) (w 0x1dc42a191eb0cd6 0x36c02b8d2b06a6 0x111c18b816f007a 0x13d4923889c807b)))) (q (q (q (w 0xf601e88b280af 0x230446a82f311c1 0xb6434842f3807a 0x1da45918dfe888f) (w 0x235447086d90e12 0x3092179c2f3007a 0x59c20845fb8e12 0x1a462af841082cf)) (q (w 0x290442e8e71218d 0x5043c383bb09a6 0x2ff47b19131027a 0x26d42628495077a) (w 0x36c263847309fa 0x150c2bf80dd01be 0xf417985db11b6 0xf4470416f82de))) (q (q (w 0x1a763b385fa85e7 0xbca0b7c16f05e6 0x22cc0b7c16f1696 0xac01380b885e7) (w 0x16a44ec3cd10f3 0x125c269405b88ee 0x22224c5c553127f 0x484c26842f385e6)) (q (w 0x26f62a984970b2a 0x27d63d1801905f1 0x441254bc4991f6d 0x12642694aa5836a) (w 0x1e8a55ec7a32192 0x7e45064adf8186 0x3cc1794af78746 0x12ac22c85a29647)))))) (q (q (q (q (q (w 0x100430f860108c2 0x54c02c8b6d0096 0xef43708123044a 0x48125a5c4f7098a) (w 0xecc9194b69804e 0x2e86765873722da 0x18040b284590af9 0x2944f88993034e)) (q (w 0x2e841cd8a352212 0x2d2a4c9c6e12232 0x260446d8b59173a 0x1b8418b8d43068a) (w 0x2d644394b4b89ee 0x54c4c081c511b6 0x2d2c00780271ca6 0x1b243668535062e))) (q (q (w 0xef45dc84a10946 0x2c8c08f84f71a6e 0x2e25a5c8d505e6 0x1fc4b94b9d813a) (w 0x1e44b94ba189ee 0x2ee42518ba1001e 0xd5459182f309ee 0xbcc27b8e391696)) (q (w 0x39c07b89549647 0x10440fb91a692ab 0x230421182d90646 0x13542a383cf0b46) (w 0x14d40dd810309a6 0x1b2424a86bf1a6e 0x255427b8bb90942 0x22cc59182f31696)))) (q (q (q (w 0x1d0414887e492ab 0x43c7908c21152e 0xb6464c892f0932 0x1d064cc89e704de) (w 0x1d04591c1111891 0x1e3c39f474185b2 0xc8461081ff0996 0xe8478687fb213a)) (q (w 0x266464c81cd0e82 0x255446a473f85b2 0x2d2e1c1886092ab 0x14e25d0c4830821) (w 0x2ee60dd877509ee 0x47aa4aac2f312aa 0x27ba5ebc737244e 0x18844364c259602))) (q (q (w 0x312669c873311de 0x21845f7c0db17dd 0x3fb45094c7f939e 0x6c1df89bd1eea) (w 0x218417f86b705ba 0x249a4dec1cf13de 0x27d44f349278fca 0x35d2647c2d913eb)) (q (w 0x34ae4778cfd8c6e 0x392a6a2c95511a9 0x386c3628dab879a 0x53c30285ab22ee) (w 0x496429a877301ee 0x491c3698057237a 0xbcc6a288d509f2 0x264e110899280af))))) (q (q (q (q (w 0x12f26a2c2d913dd 0x38ee2968e398942 0x2a9a71fc11f12f5 0x33b488a8aa7a1ca) (w 0x180c73c4e6b8e12 0x1b3419a4e6f8c6e 0x1acc2684e718d7e 0x2fbe5f7885a9cf3)) (q (w 0x2d9a73dc46b2069 0x69a5b3c4950d66 0x2848e6819f0a2a 0x3a6e23a90528a2b) (w 0x1b3a1d8c3b11b89 0x37148b34ecb8942 0x33b43848e8b1b22 0x33c62a186d119e2))) (q (q (w 0x1ccc6d28d010979 0xcd40fb8baa9b23 0x3cb61458c829d9b 0x48cc16b8edf0e6d) (w 0x12d42e84edf867a 0x36426bec6371afa 0x1b9e35d86bf0dce 0x34e485e870b0955)) (q (w 0x12ac3858d389b23 0x35fc6bc8669096a 0x17f27a2d2470c6e 0x1b48e34f53944e) (w 0xc8c35b8f1c9edf 0xd3c6c94f878402 0x10b42624d9389f2 0x3e9e384894f1792)))) (q (q (q (w 0x228c4778fe111e1 0x1b146244fa9916a 0xef442d4c4998fe 0x1b1431084c31f6f) (w 0xe0c39b873b206b 0x31264e780db1892 0x1b1435a8ea71a65 0x73c29a8c7f13de)) (q (w 0x2d8c81a8736a06f 0x273c06d90370706 0x36c5e650358a6a 0x400c2614bcd8986) (w 0x157c6d950038bae 0x411e0bb894aa06f 0x45648818e2d04c9 0x184431b86c30e1a))) (q (q (w 0x21148fc894a9c5b 0x12842b08a86a0a7 0xc8a848c5350e16 0x3c4446c50979ea2) (w 0x1a9c30586512157 0x34cc38691030d56 0x4244208863d0906 0x3a353c8d70a6a)) (q (w 0x24a355d1092252 0x36aa049c5350ad6 0x3642699c5351b4a 0xb7c50a4d919c5a) (w 0xc8c7908b6122fe 0x8042d78c7703a2 0x12847024dab821a 0xf545304e2d89ee)))))))) (q (q (q (q (q (q (q (w 0x70477250918402 0xf9430050bd89ee 0x284a85fc6770446 0x3c747858d53092e) (w 0x12547528c049427 0xe7c06d84c30d7e 0x30160868dff13ce 0x134c78e85471df5)) (q (w 0x2f2421684c3092a 0x3a9672687090a6a 0x36c0a181ab22c5 0x41c2752c5351d4a) (w 0xe7c87c4efb8e7a 0x4347df90c7961a 0x440e30391e0a193 0x34ca887d0351165))) (q (q (w 0x1b147254d338d8a 0x2d8c39b8d012233 0xc5c5dc83529a03 0x250469b5129a37a) (w 0x10424a0c5351296 0x14d431e86991bea 0x5dc5b14699908a 0x16bc29c89410d32)) (q (w 0x46f429a86e70de2 0x40d4453453989ea 0x14e627a92470a72 0x125423e916f0b41) (w 0x13d429a8dcb20a6 0x229e24a8d8c8d33 0x1a624a0c4951231 0x1a66925807118de)))) (q (q (q (w 0x1bc48e88bb9111e 0x13d48de85350dce 0x386c6994c6f914a 0x49626fac535242e) (w 0x37dc6e550538d76 0x38ea6e5c4f50a6a 0x44625e1c70b1786 0x14d45b187370b92)) (q (w 0x12ac2cb8e4a8b93 0x1cdc2e490528b2f 0x26422e4c4f50a6a 0x18ca6fbc53502ee) (w 0x27bc63b83bf1f8a 0x18ce2d781cf1952 0x434864854709ad 0x392e1d087e29c77))) (q (q (w 0x34ba45ac21f1169 0x1884328898f23de 0x31dc788861b1182 0x73c37285db1daa) (w 0x36ca4c7c89f11ae 0x1c244c788d9222a 0x3964788498f99da 0x87c44d4d2f876e)) (q (w 0x1d7c8728e549cb3 0x39667838e589cab 0x14b439a83b10821 0x22e488a90e721ca) (w 0xec634e8ced0e12 0x15cc87347359cb2 0x479c6e284110a5a 0x1cd66768735116e))))) (q (q (q (q (w 0x3952458cd2f1161 0x3c42697c709222a 0x22c46978e558ca2 0xec44c7873519da) (w 0x474c20848b1931e 0x270427e83af108a 0x231c45b86dd164e 0x33b44c787351162)) (q (w 0x249239ac6e5098e 0x2ccc4968919063a 0x131c4578a8d1163 0x4232457ced51146) (w 0x427454b87a32106 0xb64591854f15ee 0x32644f788e1116f 0x23641798139113e))) (q (q (w 0x263e16c82f10e2e 0x22bc4c7805711e1 0x197431948af85e2 0x246478886b7092e) (w 0x1c5c470854f131f 0x2f5a4e0c89f0d02 0x47c4de83830a86 0x236446082f30272)) (q (w 0xbc4470889f0d02 0x42e431949bd9382 0x10741e185530812 0x3ea46548ac9131e) (w 0x23e402b843711e2 0x26f44518c4914be 0x1cd43408717115e 0x22ca02bc8d705e2)))) (q (q (q (w 0x15e02b8633843e 0x253c1c186211849 0x1cd638481cf0e6e 0x16dc340871712d9) (w 0xe8490848af8a86 0x263e16c8b23152e 0x236459987a51259 0xbc4737898f1182)) (q (w 0xe0c35d86371ed6 0x1bec3a4839f133a 0x18cc457854f1a72 0x2c8c171892e8f4b) (w 0xb6454b898f05f2 0x227c2a187a485c7 0x9dc38347a580ae 0x21dc05181b9017e))) (q (q (w 0x164038806f111a 0xf541fc83fd08c2 0x23c45e683bd0956 0x1e9445182f11cde) (w 0x34e4385870d0d8a 0x150c3d288b500ae 0x1e942a1899c8f4b 0x21b446b405780ae)) (q (w 0x227c45986210706 0xe0c63f88d68f4b 0x1ccc362889f1166 0x1eb23d2c21f0f4a) (w 0xb744a1813b0036 0x73c4f782ff0d6e 0x1e923d6c2e310c2 0x2fbc4e747a58a86)))))) (q (q (q (q (q (w 0x1cdc31086c50c66 0x227c2a188d70e76 0x445460c47a58f4a 0x3c843d1486d9182) (w 0xb645918f9d0402 0x17ee2fd88d890ef 0x8044f3809b10ed 0x22361cc88b290ef)) (q (w 0x1e8a2fdc8770bf5 0xe0c2fd4877952e 0x190c581870910da 0x150c470888d129e) (w 0x23845f6889f0f4a 0x2c541b583a48bf7 0x1bec423436b93b6 0x2c543578b98908f))) (q (q (w 0x2304179835b11b2 0x21b637282f105c6 0x3c4c1ea899311b1 0x131c2a180f308e6) (w 0x230451a811f11b6 0x153c39e82e310da 0x236c4fe81ab0706 0x223402b85fb113e)) (q (w 0x2c54357891890db 0x21f623a887c915f 0x153c17188b70e7d 0x22d610f82f28e7f) (w 0xb8c84e88b70e81 0x317c39b42e38a9e 0x22de100904e8e83 0xab4460873f0c65)))) (q (q (q (w 0x1c3458a826511b2 0x1cec39b86450df6 0x412c09c854f0e2e 0xbcc37d91da855b) (w 0xab42a1821f0e6e 0x21b444f88db0a9e 0x15e3d280570bf6 0x130a156c2011ec9)) (q (w 0x211c5cd45fb81f2 0x15c46a473f962a 0x1e967d08ece80af 0x4362156c6530559) (w 0x31d2423c54301fe 0x311445941d183a2 0x21840df886d911a 0x235c23a83f110e6))) (q (q (w 0x41ca1f8c0f30a86 0x1f641c581d505c6 0x217443387f70fb6 0x10448c83f50cc2) (w 0x153c84e84d313f2 0x3cec4fc829907e2 0x3bac41d849713a6 0x153c7a4858b0b1a)) (q (w 0x227c38b86810842 0x15fc02b813911ae 0x3cc2a1886c8717 0xe94403886687e3) (w 0x274c79d82990cc2 0x21b66598c308fef 0x162423583f520fd 0x24647ba87f710da))))) (q (q (q (q (w 0x2d9c7f6909d13f2 0xfc40e782e30f5a 0x150c079838b0356 0x1a04210854f0272) (w 0x15c46b889f0e2e 0xcdc88242e38afe 0x30d406d88d9136a 0x278448c84fd10e6)) (q (w 0x15fc37284c7158e 0x43446081030a86 0x30c424b888909a6 0x3d242c5858d1dd6) (w 0x1c5c21082e30a9e 0x15fc02b889f0d02 0x22343f688b2866f 0x29f448d438b8a86))) (q (q (w 0x3c4608621025e 0x8c45a68ed518ee 0xf41ad838311b2 0xe2c17881cf0f5a) (w 0xcdc0d581ad10e6 0x153c17188890a86 0x1c5c340842111ae 0x227c2bf80570dca)) (q (w 0x1a41e18bfc807b 0xcde43b8c9885c7 0x435a1f8c2211e49 0xcdc46083f1146a) (w 0xf5c1ea88d905c6 0x22cc2398f13079e 0x3cc88888470c3e 0x236c3bf87090a86)))) (q (q (q (w 0x227c2bf80570dca 0x435a19bc139007a 0xb743d147ad8a86 0x1eb41c189ef05fe) (w 0x73c1718b671fda 0x3cc0d990db1166 0x10843bf87090a86 0x4e446b83370a9e)) (q (w 0x15fc02b86e50e2e 0x361219bc03d113e 0x19455447ed80ca 0x19541ed896280cb) (w 0x150c07f8c0e8fef 0xbcc74188d890db 0x299461a49439112 0x1dfc4a188470356))) (q (q (w 0x236c2bf80570dca 0x3ba2423c03d066e 0x395485a4943813a 0xe2c17988d91daa) (w 0x352c4398c3510da 0x15242a685471862 0x153c210877f1112 0x227c19b88470e2e)) (q (w 0x15fc02b86e5007a 0x253e17988d88717 0x21cc61a8dab10da 0x194415d82bd216a) (w 0x11c431286830d16 0x1b943bf88890716 0x151c44f803d066e 0x1c5c423854f0842))))))) (q (q (q (q (q (q (w 0xf646b857f00ae 0x135219bc6b713dd 0xa441b5438b8932 0x1a921b5d04f13b6) (w 0x39bc8fe90770ca2 0x211e31b86030b66 0x1a947ab82c718b1 0x21cc46c86031aea)) (q (w 0x3cec32884751232 0xf431b883b092e 0x11842c5851b23aa 0x1a04210854f0b1a) (w 0x20ee2bf80570e2e 0x21b63a282990cc1 0xf124c7c6af124a 0x11cc52683f900d2))) (q (q (w 0x199412b86349327 0x21744c983d52196 0x3cdc3ee87e11016 0x27ec210499388e6) (w 0x1cf43bf499d8e2e 0x15c41d86e5133a 0x264c210483b8afe 0x20ec2a7854d0a92)) (q (w 0x16dc2bf80570e2e 0x238241dc89f007a 0x21743c38f21216a 0x1a411983d52196) (w 0x100c80c83f91f1a 0x1944345841b0a8e 0x11c42c7841f0d06 0x1c5c7a4854f0842)))) (q (q (q (w 0x227c2bf80571076 0x1a45ed885e9077 0xef420f8bfd2196 0x125c26684c31326) (w 0x3c4c1ea83d1092a 0x267623985890a36 0x26f63c487c1035d 0x175c2ec85b30c39)) (q (w 0x8f41de8621038e 0xaf40378b850d16 0x8cc2f490ca8bb3 0x10743c3868b10ba) (w 0x29341fc806900c2 0x153c35984990992 0x21944c740618a9a 0x13341b44233903e))) (q (q (w 0x1004789806907aa 0x249435787450532 0xda624a84c3077a 0x21963ee87bd035d) (w 0x3d8c8e7836908d6 0x125424b84c3077a 0x24963c487c086d3 0x17da4deca971379)) (q (w 0x271437088470d26 0x180c38b84211182 0x8e2349c5b311b6 0x3c5c18e89bd00d2) (w 0x71c1de91cf0d26 0x180c2d98d750ba2 0x134c1e783d711b2 0x3cc1b484d11232))))) (q (q (q (q (w 0x108446d86370a86 0xf42bf80570e2e 0xda644f81391076 0x2c6c0088223001d) (w 0x1efc12f82630f0e 0x21cc54b81af154a 0x16c406386b88d27 0x31e1e2880b0f06)) (q (w 0x31c00d801d23ad 0x128c2818693123e 0xef420d84c31862 0xf5c1e883cf17fa) (w 0x11cc2c4851b1e26 0x134c081891911b2 0x4e439e80f3133a 0x3b041aa40c78e2e))) (q (q (w 0x40c37283170d26 0x219c3e281ae8a07 0x28d41108b1a8d27 0x188439c839b0726) (w 0x140c46086932196 0x16cc063805902a2 0xf441eb88d90206 0x3c4c48c84d3079e)) (q (w 0x1c2428d80f3133a 0x1dfc2c485d90e7a 0x1c5c1b4868108e6 0x16dc2bf80570dca) (w 0x4e441d81ab007a 0x359c13240c7913e 0x1b6431086450d06 0x23621b4c7091e4e)))) (q (q (q (w 0x2a479381a7219e 0x1e8455284110772 0x1764439854301e6 0x1a04384841300c2) (w 0x161421088e11326 0x151c2a7854d0a92 0x1b9438b889f018e 0xf42db857f00ae)) (q (w 0xff2030c83b0356 0x24641ea84951b1a 0xe648fa88c0818f 0x16cc1798bf31d56) (w 0x18dc06388d90c06 0x1c5c21088db0a9e 0x253a1c9c5431112 0x293c10683d501fe))) (q (q (w 0x222403885430726 0x131c03084fd113e 0xf42bf80570dca 0x1acc87484d6807b) (w 0x2baa030c91907aa 0xb1c28a420d8146 0x140e24084108727 0x3c3a28ac1f71545)) (q (w 0x81c35984971d8a 0x1022349cb331232 0x75473247a188d6 0x20ee16c899913ce) (w 0xb6439b838313e9 0x2a5c09c85430e12 0x23843b382d91f7a 0x11ac2318692908f)))))) (q (q (q (q (q (w 0x3cc1d883d51e26 0x211c34088e10a86 0xec43b388e08763 0x3cc77191048763) (w 0x11d428d81b310e6 0x1634230858b007a 0x284054848c8d27 0x19ac31e82af0d52)) (q (w 0x47ac73382c5042e 0x182c78b839f0a86 0x22c401e857f11b2 0x1aa62a190f6891b) (w 0x1a3c3358a3520ed 0x125c11948478ca2 0x3c4c268846b08c6 0x1aa442382d5079e))) (q (q (w 0x1234305854301e6 0x1a0401e88b111b2 0x8ce34981ab0762 0x44a1d8cda71165) (w 0xfc24c87d70f22 0x2ccc48c8061125a 0x23844608ead11b2 0x8cc09c803d045a)) (q (w 0x24b40fb8b968227 0x5b446c8b331232 0x123611689811182 0x125c3e9900d1045) (w 0x18648c80610d5e 0x8cc01e848d0225 0x23842108e6a8227 0x1492246c6810e2e)))) (q (q (q (w 0x1c2486b452587a2 0x20ec17d88e10706 0x1aa616c88d70e2e 0x22ca3c8d14d0f45) (w 0x1e4435487b3012e 0x8b40798f1307ae 0x146c54b81ab0272 0x1a4c46d84730b12)) (q (w 0x3a04bc03d0226 0x3af408f8fb31596 0x8b44c088c101e6 0x1a4c0d5803d012e) (w 0x3b84051867e812f 0x1a940dc808115b6 0x181c8ac91e08d53 0x23640b188e10b66))) (q (q (w 0x9bc1ea817f1cca 0x279c4cc8f130706 0x11cc3c8854301e6 0x1c5c16c8fbd11b6) (w 0x8cc0d58a970272 0x8ce01e80970d26 0x3cc4468db11165 0x8ce01e80970466)) (q (w 0x1a4e46891231215 0x2302089c11311b5 0x442c4684791a20e 0xf3c1ea87908faf) (w 0x162428d80f31e26 0x8cc04b811308e6 0xb3c3544097807a 0x8ce08790568227))))) (q (q (q (q (w 0x2362354c0390f11 0x28d42d787919e4e 0x1c5c61887ad0f3e 0x11cc2c7870911ae) (w 0x20ee07981b311b6 0x20ec04b854f0919 0x15342a7854711c2 0xc8a246c0970a92)) (q (w 0xa5468b483ba3fe 0x211e7888bab0fc2 0x153c38b854312d9 0x25c458c6810b6e) (w 0x5c1e2491f891a 0xc8a4b6c3ff07f2 0x25b426783d51e46 0x1f84407885d1e6e))) (q (q (w 0x15242a6854f1ef6 0x181c5bc499388e6 0xc8c46c81f70b66 0xfe41e784cf07aa) (w 0x11cc2c789930836 0x23842db871711b6 0xf416c891f0a9e 0x445a48fc48d012e)) (q (w 0xf2c00783e912ae 0x1b0450d8f270cf2 0x1c2418890f122f2 0x23840f380f90696) (w 0xd2e11687b31166 0x151c2a7848d123e 0xfa601e8097098e 0x247e2a38767216d)))) (q (q (q (w 0x3a3c3288ad12155 0x235c46083b7156e 0xf4470822d0e12 0x267604b854f0a8e) (w 0x3dea4dec767154d 0x106c4e0c96d101e 0x440446049c587f2 0xf41f480970a8e)) (q (w 0x27164e2858e93eb 0x118423a81131101 0x40b434983d5138a 0xd142db86110c6e) (w 0x131c2a788d1023e 0xf3c1ea87d68227 0x271423989108d27 0x153c34985b70226))) (q (q (w 0xf41f4848d13ea 0x151c4de4113812e 0xe2a1f4c709012e 0xefc7bd87890466) (w 0xf545b083f90786 0x194460887e08717 0xe7c10787630fa2 0xf5c19183210522)) (q (w 0xc8a246c547099e 0x1f4c119908b0d52 0xffc1e183bf1ef6 0x236436c848d07f2) (w 0x153411688db0716 0x161401e87090a92 0xfa416c80970226 0x1e448bc43e991ae))))))))) (q (q (q (q (q (q (q (q (w 0x235c45980f90716 0x16142a3822d0f66 0x25c08983e90e12 0x126485d438b807a) (w 0x1ce03987970f0e 0x264c20e868b015e 0xffc00b88b111b6 0x1c5c1ea8b6107f2)) (q (w 0x161409c803d045a 0xe2c2db80970226 0x133c7a940af85b2 0xda42e843e9879e) (w 0x236c1f483f9077a 0x16cc303823f0db2 0x151c01e80af11b2 0xe2c04b81130b0a))) (q (q (w 0x5c03940af85b2 0xf545b083f907fe 0xe2c057834a802f 0x153c2a3803d098e) (w 0x25c2a788e1012e 0x2be361860080e7 0x43cc646811f2321 0x26044ce891f1182)) (q (w 0x25c2a3803d045a 0x1c2403981130356 0x1ce04b854f11c2 0x1c5c2108e6b11b5) (w 0xf5471d40978e7a 0x3c7445383f88227 0x236408683d50a86 0x13f404b84731112)))) (q (q (q (w 0xbcc2bf86e5098e 0x30c211fc07305e2 0xeea1a5c683083e 0x33021b4c0df01ba) (w 0x1f4478a87e10036 0xf447a8820f00ce 0x13121c5c04307aa 0x3fc2a18c2f126a)) (q (w 0x150c48d879509fa 0x131c11f888d1166 0x1cc01e857f0dca 0xd2c2c7423f8e12) (w 0xfa62a788e08697 0xe2a246c0731111 0x135c2698291092e 0x8b47448e61152e))) (q (q (w 0xfa4246810d007a 0x346450c423f847e 0x1b74172833f072e 0x1acc26485e48717) (w 0x13264fd809687d3 0xf4116806111c1 0x1862648f49047e 0x1860308073129d)) (q (w 0xc6618c920b1195 0x361400a884b21d1 0x13260a18149099e 0x17962a4854d0695) (w 0x419a264c7d90991 0x132626480df01ba 0x13242a484670bc9 0xc6485a865107d2))))) (q (q (q (q (w 0xf41168717123e 0x23842468547047e 0xc66030854f1166 0x194448284730695) (w 0x323438487630ece 0x232448586dd076e 0x153c2a685490632 0x1c5c17980610a8e)) (q (w 0x2302030c23f00e6 0x271c0304319847e 0x2a92030c319007a 0x25a1a5c54301fe) (w 0x31a04bc48d1d06 0x194427e8989027e 0xb3c263821316b6 0x313c34d8c58818f))) (q (q (w 0x3ac0078d151a26 0x31c88291eb01fa 0x21cc46d8543059e 0xf42bf86e511c2) (w 0x1840d681ab00e6 0x31e04b8319091a 0x200c01f84e50415 0xdac827898918da)) (q (w 0x1dfc2a186530e7e 0x25c063868111c2 0xf4116857f0dca 0x10848404097847e) (w 0x447c8c740c78e2e 0x1b741db854310e6 0x1a0447081ab0e12 0x31e2a3854f018e)))) (q (q (q (w 0xbcc063809711b1 0x6b411f8073007a 0x271c18c848d00c2 0x174201ec03d0632) (w 0x18624584270846 0x235a039cbb91111 0x424446c4097a21e 0x223a11fc8c1018f)) (q (w 0x87a18cc883206a 0x41d402b436b8eea 0x42444444057807a 0xf5453443e991b2) (w 0x227c3ba8096891b 0x32ac5e6409780ae 0x1b1445983d500e2 0x222444f809722d6))) (q (q (w 0x15c3ba85351772 0x15e46c805706d6 0x238204bc03d11a9 0x235c4598c410e6a) (w 0x15c46c853511b6 0x4312264c89f012e 0x16b410184092256 0x105461c8f0f0bd6)) (q (w 0x12347858a51077a 0x13963298f3b07aa 0x190c85e8e2d0821 0x22ba2f2c5351c9a) (w 0x13dc2f288e11776 0x139483846938a6a 0x236c34988892122 0x187426488d9007a)))))) (q (q (q (q (q (w 0x227c04b86e500ae 0x118450390c48993 0x13dc0dd85a31852 0x235c2d684e51112) (w 0x22bc2a38c411e1e 0x236446d865307aa 0xf444f84c92166 0x14d437280570c3a)) (q (w 0x139610f84c9812e 0xef42ea830b0985 0xd0435f8889091a 0x1d1c1cf8333067a) (w 0x235c35685ad03ee 0x310478785eb0206 0x2cdc46082e5161a 0x236446d865307aa))) (q (q (w 0x132427290b3113e 0x1b9402b861d007a 0x387202bc0970a6a 0x132629a84f71bea) (w 0x16aa272c0f3097d 0x1da47d392171bee 0x2a22349c5350e12 0x1794444469b8942)) (q (w 0x1aa6097833c8bcb 0x1a9a39ac0490679 0x24e01e90750126 0x2382039c073012d) (w 0x235c34986a79882 0x25c27b807311b6 0x24c02b40739112 0x301477d4093812e)))) (q (q (q (w 0x235429a89910706 0x434752473f807a 0x1cfc459838b1182 0x39344c88bc9085a) (w 0xf446a85350e12 0x1cfe46b88db0d4e 0x235c39f8c412165 0xf4039809311b6)) (q (w 0x309c78e407380ae 0x1cfe1348b9a8127 0xff23c8c06718e5 0xf7426b47958036) (w 0x3c2c7f447978216 0x36448b547d787aa 0x179447047d98a6a 0x1cc01e90b3012e))) (q (q (w 0x2c3418e85ea8bcb 0x1f62441c6531097 0x220c46d48a7a0ea 0x15c03988a707aa) (w 0x220e04b85e5007a 0x194c2f581f71d1d 0x229c1ea88db1182 0x222401e805700e6)) (q (w 0x25c2f2839f1106 0x1d1c3568f0e9107 0x1cc45388db0ca6 0x25c441803d00ae) (w 0x1dd43ec45e58bca 0xe2e1c58f768fb3 0x41c2441ce3b11c1 0xf48598883007a))))) (q (q (q (q (w 0x24b43a18b0c914f 0xf540868dff1163 0x11b403383fe923f 0x82c3e887e10f0e) (w 0x17ac35687470522 0x30e48e48f3b1e1e 0x229c48f88db0ca6 0x1f6411683d51e16)) (q (w 0xf54441420b812e 0x22cc470838b1182 0x1794105803d2166 0x3efa1c5c05700e6) (w 0x1aaa3ecc10d1162 0x3ddc19f80ed072e 0x22cc4608e5f17ba 0xe2c10583d50fb2))) (q (q (w 0x15e02b80730bca 0x1e1c1e0806707f9 0x11142ac8f1b1082 0x1e1458684d7092e) (w 0x3c2c1ea810d16c2 0x15e02b88d880e7 0x6dc3d686c518c5 0xe2e1ac8da68417)) (q (w 0x2552292c52509ad 0x25c02b803d0dca 0x1ce45ff8312807b 0x25c1b5803c8ab3) (w 0x1564216873886d7 0x179611286a88ab3 0x25c1cc85350415 0xf407f836b007a)))) (q (q (q (w 0xdae2e783128417 0x173c39c46a98e72 0x104485f8a191962 0x12841e383cb001e) (w 0x1afc36286cd0946 0x13dc07c8dad1a6e 0xbc429a85b30e2e 0x1aac372838a8d57)) (q (w 0x15c1058097007a 0x87c01e438b862e 0xc1c7da800e9083 0x2ac48d28b5f025e) (w 0x16cc39787291432 0xb9402b86e10416 0x8c489691a48e53 0x2fa443981c30696))) (q (q (w 0x1ca418981c703de 0x227c46088db05ca 0x14d444488410eea 0x82c04b803d0d56) (w 0xf407f838b00ae 0xe2e0f78fb48697 0x2db449882a1049d 0xb9c0078a7704ca)) (q (w 0x1aa2150c6c105d2 0xa8407f90fd0732 0x14d48ac91ad224e 0x181c2d981e7243e) (w 0x82c04b834b007a 0x1dc446e403d80ae 0x25e45788da80af 0x23fc4558f07120d))))))) (q (q (q (q (q (q (w 0x3c1c46b420b807a 0x25ac1a5c8d90543 0x2362105c20b09f2 0x256c04bc54f012e) (w 0x15c38b897911ba 0x82e01e820b00af 0x2374354cfdf1181 0x82e01e80570416)) (q (w 0x1aa21a5c34b113d 0x186c30c834b0ee2 0xfa444f420b8416 0xf446e434b8416) (w 0x33c4545888887d3 0xf402b820b07d2 0x235446c83d5113e 0xecc54d8ede8417))) (q (q (w 0x2eac0fb854323d6 0x23840e786d70a9e 0x186e1ea88d71182 0x236c354c54f115d) (w 0x15c1f4861b11c2 0x82c1a5889f007a 0x82e45988d911aa 0xc663ba8bb90631)) (q (w 0x23fc48a8c411219 0x1a4c26487730697 0x1bc2264c03d09ee 0x186e27a91bd0dce) (w 0x186426488950ee6 0x82c29a803d0632 0x22ac29c88a48633 0x23fa264c775007a)))) (q (q (q (w 0x1a4e3ba803d206a 0x1a4c3ba903518dd 0x46f2264c20b0992 0x15fc455925d0dce) (w 0x310448a46938a6a 0xf484888cd1e86 0x186c01e88ff121a 0x186e29a803d0d26)) (q (w 0x186c3b987690695 0xf418c84c90c32 0x14e430c43198416 0x1dcc8de86e724b2) (w 0xf418c890711f6 0x221218cc20b0a6a 0x496430c91290d32 0x1dcc27a91bd0dce))) (q (q (w 0xc6445e88b91136 0x87c01e820b0a6a 0x265439884be8417 0x13e41a789e30d7e) (w 0x15c105431981f2 0x2b8c45a4057807a 0x82e36987710c12 0x2f421a5c0711c01)) (q (w 0x87c17984f901e6 0x2dbc6e78c368993 0x13e418a8dc90d9a 0x355c59f453981f2) (w 0x1cc44b284c50d9a 0x13e407c8539072e 0x1b1436685588a73 0xe643768c2f098a))))) (q (q (q (q (w 0xbcc2a180ff1b4e 0xd3c29c83188ab3 0x6cc5a587ac8633 0x131436283bd01e6) (w 0x235c2a180f31c0a 0x227c18c88b309f2 0xfa402b855907d2 0x82c02b83e90992)) (q (w 0x1d2202bc05707d2 0x19ea105c7050742 0x139c15385f508aa 0x1d743af86c52466) (w 0x46747ad43198dba 0x35aa264c60d068e 0x14e649883330ea2 0xcca2acc60919ed))) (q (q (w 0x1a34325461b9fb6 0x333424985cb04fe 0x124e1be8bb11526 0x172e24f84e909b9) (w 0x3d12325c6691779 0x37c3c4467b8ee2 0x1a4e0fc901e8d1b 0x1a6609085671b45)) (q (w 0x1aae2b58dbd0b45 0x39e2373c41d0c61 0xfaa394cd110876 0xce433484db1652) (w 0x3142397c5f90bfa 0xb6406e80df0d26 0x1da61038b248e63 0x17e42fb8055044d)))) (q (q (q (w 0x103c422848e8f5b 0x16940de85a1081a 0xf446945298a52 0x51c66d83fe9083) (w 0x220e0818144908b 0x8f2442c0550679 0x73c0388ab90516 0x16cc67c8600912b)) (q (w 0x229636486009137 0x304a294c55d0a51 0x19643a548a78d76 0x14bc34d474b8aa2) (w 0x33542278e6c8d37 0x39b2455c4230916 0x50a458c67307c2 0x298245ac1470026))) (q (q (w 0x23521eec20907ba 0x1c243bf48b99556 0x17da39dc73b0e72 0x22f636985b30c0a) (w 0x23ee84f80551de9 0x2af2483c3872449 0x2df4531487790ee 0x1474204490d83de)) (q (w 0xe401d85e8922b 0x365240dc81b028e 0x11dc2ec491f81fe 0x11c62388c108bb3) (w 0x3b9a49ac6050ba9 0x97c11088090556 0x1c0437f8f989013 0x2c3460d84d6929f)))))) (q (q (q (q (q (w 0x259632786a492ab 0x37524b5c01f1141 0x14dc25e49818eee 0x125c27f84d09323) (w 0x105e20d84169327 0x155a4cac41f1ee1 0x146c392496f92de 0x1647ca499d898a)) (q (w 0xef42df899c937b 0x27166888d04933b 0x2daa4e3cdcf0799 0x25824fac7090ece) (w 0x117475b49fd887e 0x11760d386db08ae 0x82610483d90bd5 0x682503c547116d))) (q (q (w 0x2ae26f80ab08ae 0x471a50dc457034d 0x112c1f64a6580b2 0x29f61e884d694ef) (w 0x36c0a08b7b106d 0x2a6e64082be9517 0x134a551c3a10ff5 0x147466f4aa79ef6)) (q (w 0x2af61c187249557 0x37c0eb8b011ded 0x17e46ed8b2c9597 0x2b6e3698605162e) (w 0x46ba571c10d12a9 0x2bae3b684f50a6e 0x165e2cb81771dc9 0x37d42d581771a01)))) (q (q (q (w 0x38f2580c53517a6 0x14dc48f4b258266 0x130c90e8c88923f 0x495a593c4950932) (w 0x14843c784970aa6 0x2d2e41e80df01ba 0x2c024c3c6df130d 0x4cc91b4b0189d2)) (q (w 0x13c409089d096cf 0x17dc153867c89e3 0x13ac26042a78bfa 0x2dae047817a93a3) (w 0x1a2a5a8c0db16a1 0x2fea23cc479057a 0x43b25bcc623039e 0x2dee576838703aa))) (q (q (w 0x284a15cc51b0571 0xf0c1df810d07ba 0xf7631185af0b82 0x3db42eb827b165d) (w 0x264627a89908b83 0x284e24b902109a1 0x2cbe23985490b11 0x13525c2c4f72091)) (q (w 0x145c2084b978d5e 0x2e662d983e10d9e 0x31c42ea86031c41 0x397c1e581ef0716) (w 0x128c1bf4bb18b66 0x1c3c7654bb99d0e 0x2ef606e87869777 0x13025e4d09111a1))))) (q (q (q (q (w 0xc542e6cdcf0b9a 0x422c8d98a96979b 0x1e240868aa697a3 0x372c5e94aa78f46) (w 0x34ec3784bd389ea 0x252c35f86c5085a 0x3a7a4a5c4bf098a 0x1f5a4e3c4f9138e)) (q (w 0x2ad23ebc06700be 0xf4440f4bd78206 0x2f7628f858e97b7 0xf843254bed88d6) (w 0xdde018837697df 0x11460608451016d 0x183c5ffc6390ba1 0x303e2b88e34980b))) (q (q (w 0x3dc0128b9f06ed 0x30462a684d6973f 0x2742609c49f13a1 0xb624f8031005a) (w 0x138c28584530955 0x274636f849f19d2 0x1b7c2fb845909b9 0x115422c84de9833)) (q (w 0x30960388c789837 0x309e02f803f028d 0x2112346c0dd0d19 0x2c7261bc54700e2) (w 0x30258ec6df07c2 0x226205dc0bb031e 0xa547ec418f81e6 0x31162d785e912c6)))) (q (q (q (w 0x130a624c5332351 0x17c54e4c4f8a86 0x31462d98938953b 0x37c62cc3850d25) (w 0x2664516890701ba 0x61262fc2d90646 0xc821b9c17d06e6 0x10541e24c6fa342)) (q (w 0x31ce2ae8e3498e3 0x31d623e87770b41 0x12fa49ac5b31269 0x3cc5c24c798a5e) (w 0x128c07684be970b 0x9ac13482fe98ff 0x3d841a888bc9903 0x167482043518b66))) (q (q (w 0x2f8a646cda50982 0x35640ad84bf004e 0x32ae0e08537170a 0x173459f4cb181e6) (w 0x5546ac800f01aa 0x34c2660c4bf0b3a 0x2a4459f8d591aae 0x330436684a3001e)) (q (w 0x2e7c7548c8c967f 0x1dbc6504b3f967e 0x323608d84e2973f 0x4347678b5d09ad) (w 0x32861e38dd896bb 0x31da660c5372431 0x1db49034ccd838e 0x485c70d87b699e3)))))))) (q (q (q (q (q (q (w 0x1a0a3dbc5ab1dca 0x121c6774cf98c46 0x19fe071867e9a03 0x136c4048b2d1dcd) (w 0x22609880889a0b 0x4cc1a94d1199d2 0x11f45d04d158242 0x1dcc7e08b009a2f)) (q (w 0x16ac2ae8d169603 0x2d1429d4d198b4a 0x13a468c85271a32 0x2e6c1348c76968b) (w 0xf9c6cf46278c4e 0x27fe4ff90ca9a33 0x2dce3688b731ae5 0x3152697c2df0d25))) (q (q (w 0x39d2698c3a10746 0xaec3454d378c5e 0x352e23986829a77 0x3bc26accc39103d) (w 0x144c3674d6786fe 0x33e06680cf09c2 0x143c4e880d50d9d 0x127c06784bf0982)) (q (w 0x2fba067c5b30dbe 0x18e486140d58dbe 0x6b40a445138956 0x2e00580ce93a3) (w 0xfb25f7c5410979 0x139a68dcd1b1c46 0x1e226c6c1330dc6 0xfaa6c8c06700be)))) (q (q (q (w 0x44926cad09f11f6 0x36ae19183210fa2 0x24a26d8c1211c69 0x24a6227844b126e) (w 0x36c636a84f31b61 0x36f636a84eb1bb9 0x36f2212c42519aa 0x203c4b64cd58896)) (q (w 0x103c2ae8f969b93 0x139627b84e49bb3 0x322a686cc151a19 0x322e33685750db6) (w 0x1d2206ac60301a9 0x11041fc486d90da 0x37762a884630e8a 0xf7a676c76719d9))) (q (q (w 0x37d61fc84010076 0x2d025b3c1b516cd 0x27b41af871f22a2 0x3de26fbc6fd1246) (w 0x36fa70dc5b30c0e 0x4b419c4dbf87ce 0x138270ec6e305da 0x3cc4b94cd199a2)) (q (w 0x251607e894492e7 0x24866f189211b45 0x32da716cde31289 0x4c46df4e35878e) (w 0x171a72ac49f1c77 0x42741d24e5984de 0x1bf43a48b410532 0x2a1a402c81f100a))))) (q (q (q (q (w 0x14bc8d84a878a5e 0x24ee0d6893a9cbf 0x37ea05ec09d0179 0xf2c41b4e658e1e) (w 0x39ae16984349ccf 0x18e625586390869 0x1d7474582ab141d 0x24846624a0f8e12)) (q (w 0x248624f84eb1b4a 0xf8a736c767141d 0x364441143e38262 0x39e6155867c9cdf) (w 0x3a2e2d9860722b1 0x1ca25dec0df1779 0x9dc14f47298872 0x34fc271429f86de))) (q (q (w 0x544cc4d3f9b8e 0x10d2554caa901be 0x284c7b84e8fa15e 0x1b9c6858c709d3f) (w 0x342e00e82710b7e 0x21b484e82991fad 0x1bf42a98f3b1246 0x102c22589649d4b)) (q (w 0x33cc1628ca31cd2 0x18545228d730d96 0x334a4b2c6d3069a 0x1e4a651c3eb08a6) (w 0x1e4e172830f065e 0x2cd4669c2ab0679 0xfaa59ac6e10442 0xcf422a8e69825a)))) (q (q (q (w 0xdec00689390bf2 0x16cc17284a30d9e 0x3b43c94eab8dc2 0x1b3c1bf83751d56) (w 0xb942d986e10946 0x3aae07683128f27 0x9940f685d30506 0x1e4c17285b30442)) (q (w 0x174c31d8e789d5b 0x1b3c132830b0eaa 0x34459a833d0672 0x11543c982e5019a) (w 0x16cc75685f91272 0xa0c18940cd8dc2 0x2cd2068c1ed0ba6 0x33406882651cd2))) (q (q (w 0x3ab449c85f908aa 0x16cc370800d0f26 0x2ffc20840cd85ca 0xdec36784a10956) (w 0x17d41f58053067a 0x2ecc6b4826505ca 0xa0e33486e10b66 0x8943c9c1ef001d)) (q (w 0x39a6531800e97ff 0x17f45ffc22517fe 0x1b842d980cd0506 0x3c0f78e688507) (w 0x16cc5ff85f89cd3 0x17525ffc6e1019a 0x1b3c0f680d10966 0xcf45968755075e)))))) (q (q (q (q (q (w 0x89449c8053166a 0x33417285b31cd2 0x2ffc1418bff0dc2 0x16cc0668e688507) (w 0x1b841f39088819b 0x16cc14180cd1273 0x190c1d78714819b 0xa0e206837b0c8e)) (q (w 0x175a51fc4a5147d 0x2a042d34b359c42 0x2cd2540c46107ee 0x3cf259ac3070732) (w 0x265a5ffc1650ac2 0x7b4884833d00a6 0x2cd2756c2e503de 0x102c094800f0796))) (q (q (w 0xcd419e805307d6 0x1b8417285b30766 0x2a0c06686030be2 0xb947568bf4966b) (w 0x2cd437080cd0be2 0x2fd675685d6966b 0xe2c28784310821 0xa0c5fa450f9cce)) (q (w 0x3a1c7208b99078e 0x1b3c287800f025a 0xf9c1f0849f134e 0x16cc37085f1166a) (w 0x1c52141c0cd05ca 0xf1c261853f0af2 0x145c6568517093e 0x4b47438bb909ce)))) (q (q (q (w 0xb9424f86cf0506 0x3882287c6e10b66 0xe2c189872b0862 0x39e228bce6703de) (w 0x180472084590ea6 0x1b8409a822509ce 0x145e08085168be3 0x145c00780ed0a1d)) (q (w 0x1b8424f86cf0be2 0x33430182e50b66 0xe5c189450f8506 0x884669451783da) (w 0xb9437082651136 0xe5418945f18506 0x2ee42f8872b83da 0x16cc37080ed05ca))) (q (q (w 0x9945c7889a81db 0x4a4076475386ea 0x2cd63888b1a81db 0x2e6638a840f0cf9) (w 0x44b2395c2e50e55 0x17c438a840d1762 0x16cc17286cf01da 0x2ee606686050dc2)) (q (w 0xcf45fac1ef2259 0x2ee41ba837b0626 0x1b3c0768283166a 0x2cd637085b305ca) (w 0x226c1ba87930625 0x1cac59a85ef044a 0x1b3c0768283019a 0xd0437085b305ca))))) (q (q (q (w 0x104429f84c286eb 0x226c13286770956 0xdd4385870d0a2e 0x16cc17286cf0506) (w 0x1d4c18743758dc2 0x1b8436783751522 0xdd614182e50b66 0x13f40c681b71c1d)) (q (w 0x38542a08427098a 0x10422f7c7791c42 0xc1c2eb85ef243e 0x1ce2183c4a10956) (w 0x2fd418945ef8a7e 0x2e3c33b8341060e 0x226c2f882650cea 0x181417285b30dc2))) (q (q (w 0x143c14180cd0c06 0xc4a183c37501da 0x1b842f24375871e 0x1c2e0f68e928bcb) (w 0x1c3633e83af0bc9 0xb9437082250c02 0x102c14180cd0c06 0xf1c385830704c6)) (w 0x7bc1ba472b8b66 0xb94183872b001e 0x16cc1e3870b01da 0x6eb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,8523427206779501207699),(11,31133049948863736154619920),(15,8412530502476195242009),(16,7674638256168252850309),(22,136903627415685),(30,16979533911),(43,139103523110999),(45,62127104729095),(46,391835709717291015),(48,72544109497576526230200526),(50,238713322386694149),(57,4649043430118823223321),(65,252556090025577527100190015492),(66,131953274978448),(67,247720521641435143),(68,14429642884),(73,463918594536169494),(75,1080990362929733719),(76,360325355799781397),(77,22542538678277),(82,9076838540038198648975),(83,1747451636101980164),(85,549710667369788644338594611334),(87,9261373541367915528358),(89,631425591586668718407550746814),(93,8228184702363708260488),(94,7674638256168252833927),(99,1035875746742345753),(102,1044962122512392373),(103,69823915677937673893470340),(104,70126147164347284642439316),(105,4503224827778176744072825418137734),(106,1085494519158989007),(107,100067639189659),(108,14429888659),(113,8892262985418631422092),(118,1040457420286369939),(120,828761848916770969),(137,9445881440274957656089),(179,9224371956932157210771),(182,72846303851795110653861975),(183,76473081297118850762317849),(196,1004423675800354956),(198,1004423673317326988),(199,139647976980504),(201,77078097640790622163222678),(203,563003285842878496),(204,32989308690452),(232,463926291520102405),(238,88255274414892394825711620),(250,7342659926432953974919),(260,60480052191239),(261,69825297080375),(262,8191286718313780134033),(264,27204041017110589860069415),(271,17181941941),(277,1035927981732978822),(280,120958896832659),(281,1787976884513071108),(282,234199826416320516),(287,1035927975692148761),(288,1121523314164293729),(292,44535388880904),(302,220455974060076),(321,1040457421360128181),(329,30239925592079),(335,12819341489),(336,1026877345728225321),(339,628947897750361596845895565510),(340,9335174032859279589529),(342,4685981958108659130390),(348,115461875736669),(360,1080961229026295973),(361,131956429430928),(362,1071984270166769830),(369,508962289739964421),(377,1139537711398584407),(387,69823915529300741966889108),(396,633902377990552206066352316566),(404,571983915489803958286568579094),(408,67623992074260),(409,855785096552431766),(411,454909196123938857),(413,101167217877125),(421,391843406902722585),(424,75264413966151874383954022),(435,37782953708079925550268453),(436,1842001386330562566),(437,71637304308265030409142420),(441,76170444013856571874508940),(442,8523427199080704942228),(443,120960775921797),(444,8818584112558756855958),(446,1153058409375260853),(447,1108009767241474203),(448,47830903496711),(452,563009333827764284),(453,1062975421308903557),(457,42207877481547381159018757182532493448),(467,174830805049398),(469,4501460462632102674469),(471,140200551833772),(472,16980049972),(477,224851335888900),(494,37783101291044112863518745),(497,9076798001593970188423),(500,16980574295),(504,9408884439712303341743),(516,224306412503116),(523,6241755206),(528,141295700902000),(530,75264487717094423864729809),(533,1153060606586691772),(545,38387453479846891496267846),(547,1764713253186938012756388855562244),(552,7637744768020833730696),(558,77077212323189069018562710),(563,1837530776884428881),(564,572024229395554336),(568,508967237811183693),(572,508966138030661649),(573,33853465129440271045066768),(582,463918594938707993),(584,125358822563987),(585,77380661434361466324443317),(590,1751949738842415122),(596,7932928714643804045462),(597,125908712800453),(604,8560320698775277699221),(612,631424684191034964569100369974),(620,1153058409375654104),(623,999917878962077846),(626,123709823795353),(632,123709488152729),(641,1085487370991141009),(642,432396696753373211),(644,55528894136325),(647,1040457422433870005),(648,1085494518219399313),(649,8892371100950639263949),(650,105014568083478),(651,9335083925129450070164),(652,9224371956933029675195),(658,4169419075903608242180),(660,9445872500154771898583),(661,9445746397715938082976),(664,16980336855),(668,5172631013196960839656943551561878),(669,123709890969806),(674,1153060609606852813),(684,1148554810352263384),(685,4649007398023202455628),(714,38387527302855832113430532),(715,5192923325414011229632064122232981),(728,213861857525859),(733,68726255132717),(736,69219342092158518741434516),(738,9335092936727154057366),(740,9445872513349582594236),(741,1108009218291196102),(742,1049457474527338644),(748,74962256284679070644772881),(754,1040435979809603719),(759,1139548160517578940),(760,69823915529300741966889110),(761,16711884886),(765,990907379897245849),(767,68726255394893),(781,69520835582720337681768598),(787,572019281996062765),(793,17181941812),(794,37480722248671019093557292),(796,596756318056275521535634677900),(805,74357830281905344760897734),(823,9445881516150320775343),(828,1148555360443424943),(829,9335174030110903541857),(831,5152328798668263857952305454391436),(835,4169450593401734242312),(838,1787958190802116614),(840,1148541615004565708),(841,17531453724441157293981700),(842,609136323133165828765366542398),(843,77077913330979720920457388),(844,136904298913945),(845,2089179),(846,140204713058535),(848,77380144857964065217847501),(851,1143976434672115799),(852,572019281996030039),(853,68010194893606654997430422),(883,13429734148748914237484),(899,1085469776657350801),(901,8449626711987857039533),(902,4868370110038246279078545286594695),(908,53331616120840),(916,56630687965263),(918,250091091976681944363867111428),(919,40878649505574645177769134382422311078),(920,982941922646356913473246666773),(922,74355948493304302285168775),(925,76473708756679523212951740),(927,4685981960860659458085),(928,9445872497405791338684),(933,572019281593229374),(935,9482775003198496850098),(943,1153061708313116862),(944,564557484106178380711456882836),(948,495452590638030895),(961,213856219611140),(962,391858252256043033),(963,216055242866692),(964,218254266122244),(965,1148539963320828054),(966,213858904293420),(967,222652312633348),(968,55530035027973),(970,38484316323845),(971,463922444504342535),(972,122604070346814),(973,120960709066933),(974,53330877554705),(975,454917444944371744),(976,1837521980321570894),(977,108097937136992260),(978,38387490341792246518718486),(979,3252501),(980,314467601055266492132563820548),(981,3186967),(982,609138438975003871658447847592),(983,3252503),(984,3173083187703512612868),(985,101715093651496),(986,33853944789827131569438764),(987,633901773527669425849100861600),(989,3350811),(993,3318049),(994,3350817),(996,3219749),(997,3252517),(999,3350821),(1001,3252519),(1002,136901614051368),(1003,31133455808758005400543241),(1004,4685936913317299150873),(1005,216057927548972),(1006,213861052039244),(1007,217707194990636),(1008,216060075294796),(1009,222105241501740),(1010,224854020571180),(1014,15089828488003660734473),(1016,3350833),(1017,220458121805900),(1019,508963389520404559),(1020,572024229395554366),(1021,69826370846779),(1026,314474552378742799696000426038),(1027,3350847),(1028,8560329682882506645654),(1030,3219781),(1031,3252549),(1032,3318085),(1034,3187015),(1036,3252551),(1037,3800484196624749502471),(1039,222657145061452),(1040,1787978535861379090),(1041,217709342736460),(1042,1801492083522560018),(1043,3320801288466613714948),(1044,218259904036963),(1045,1499283),(1046,224307217989731),(1047,216060880781411),(1048,222108194734179),(1049,3187055),(1051,120960709066900),(1053,71939646596761006392098838),(1054,3318109),(1056,16980295801),(1057,3318111),(1058,609133602644441458769033109512),(1059,311994743623349231121865490508),(1060,3285359),(1061,4058747614811174461495),(1062,486444288650321940),(1063,100615582834820),(1065,69218973049173059629457468),(1069,486444289657053225),(1072,454900949786730537),(1073,38387564191842029172604932),(1074,3320765255822310834192),(1076,18135842856281025699545094),(1077,68915560935102388437680265),(1078,110621398517234025747955790),(1079,83572547723273),(1080,9187518997881305768086),(1083,3468379712220525805572),(1084,7674732831760427630725),(1086,1080943082923106385),(1089,83014805782536),(1090,74356280566225577106915463),(1094,16980090932),(1098,454892702577008665),(1102,68916446482411162749247630),(1106,9076870067984168173734),(1107,1130522268155822230),(1109,631421964145050523924038295749),(1111,572019281996005463),(1112,9408884439714182652111),(1114,17593863946245),(1115,4685981958111276490793),(1116,131956428488736),(1117,391851654179504150),(1118,1121527164602982598),(1119,118761349423125),(1149,1148550411634647175),(1155,562979093835259945),(1158,8560320675683117465733),(1162,15053106167432971141196),(1164,56631157776466),(1165,139105000063164),(1166,689131017068421254),(1167,15101255861),(1168,136904097628375),(1169,69827377741886),(1170,158880638222340),(1171,33854018585804027250196524),(1172,77380661294731738014687439),(1173,463909248217432086),(1174,56631157776406),(1175,314454301432251563378183651334),(1176,1071984270166614182),(1177,572024230469492798),(1178,1121523316177797284),(1179,1153061708313116883),(1180,8560329705974398378119),(1181,53327991848977),(1182,70126220505415531538866201),(1183,51683154124822),(1184,116005389713495),(1185,8191210153272293859463),(1186,1220742),(1187,1031445275443626117),(1188,138003475005588),(1189,77380587629365827590619284),(1190,34088551882774),(1191,4612240023311276949550),(1192,9408839395470833500310),(1193,17114521753),(1194,633902378359595112352035946518),(1195,10268893316),(1196,101712878960664),(1197,141304224751712),(1198,141303955292256),(1199,1153060609405583580),(1200,3320765255823988736044),(1201,60480052568134),(1202,41875732783975197807648530487873708129),(1203,141304358969468),(1204,141303955308668),(1205,68916667739741308687400985),(1206,1459221260218761286),(1207,3542202753600629358668),(1208,125358352932996),(1209,1013428673683046536),(1210,17114325164),(1211,1148557009912398040),(1212,141295700902008),(1213,1148519072331514006),(1214,1148519072331612310),(1215,128101158518824),(1216,1121528813870391512),(1217,101708449775640),(1218,77075810226509982814887959),(1219,127008694263961),(1220,572017632124526614),(1221,69825095983126),(1222,101716972601368),(1223,110621398472192531379150926),(1224,136904298873028),(1225,51133398310982),(1226,490945142183379022),(1227,100615448477828),(1228,30240126828564),(1229,626473224678613065226743316512),(1230,65287455058441276850929701),(1231,56628540219439),(1232,1153058408905760952),(1233,1153058408301519029),(1234,103366442524819),(1235,12147925126),(1236,118757524570247),(1237,120960708944025),(1238,9408668240540568223894),(1239,30830818381368988665061396),(1240,14429642806),(1241,972861642084778119),(1242,139102718148756),(1243,14832845006),(1244,1810638),(1245,105015844151461),(1246,617049777489969193),(1247,10402971780),(1248,30226724586605827746005062),(1249,8781695141206178586793),(1250,56631426146372),(1251,75264044932163715499982980),(1252,1148557009912398008),(1253,9445854497302006636713),(1254,10805780576),(1255,77380587498685011130130452),(1256,436862909092601864),(1257,69825498669118),(1258,950360688727212182),(1259,77380587521269540660576461),(1260,1148554809278398648),(1261,572019281996005438),(1262,981903480117117076),(1263,609131789255712106102624796806),(1264,22542136057876),(1265,9187586561773535666329),(1266,563012082607030332),(1267,32989040254996),(1268,10268876934),(1269,1108007568621101206),(1270,69827377725500),(1271,454896551270432809),(1272,628941247698974383220416757902),(1273,563000534983155732),(1274,1148557009375502524),(1275,105007051849766),(1276,572010484829143110),(1277,62128917299232),(1278,28715308972093318854197292),(1279,2555863417153749640113457493278761),(1280,33854018585810625662386222),(1281,121502545199184),(1282,616568497062287804382391369880),(1283,8227819876156455706665),(1284,139103053660364),(1285,999903581619470359),(1286,34088551882790),(1287,9445881522749001416924),(1288,88517196365904),(1289,563009333156831302),(1290,2140029502323630850052),(1291,76171182117838041390874820),(1292,139100905971886),(1293,8191286723264065568918),(1294,454892702644117542),(1295,563003834994483255),(1296,454892702174330905),(1297,13355319364),(1298,136901614051380),(1299,91812912316438),(1300,76171182117838041390874757),(1301,563012082606932016),(1302,32989040255012),(1303,563012082606768164),(1304,103912238432364),(1305,828762948898160788),(1306,16980091054),(1307,454917442998018089),(1308,9076626847213997441172),(1309,9224412492627606724791),(1310,100617327853740),(1311,9335160511064878801074),(1312,62128917282848),(1313,633898146676441616215547707565),(1314,136904768676024),(1315,9445818464106941382829),(1316,140754200363223),(1317,140204578291884),(1318,62128917102600),(1319,508960088904769561),(1320,43985163067417),(1321,896278454763593753),(1322,463922444504588313),(1323,30240126844950),(1324,83015275585544),(1325,4685909891719534927897),(1326,1139529467075084436),(1327,16980353230),(1328,391851654179504153),(1329,1044961022799282309),(1330,75323056635921),(1331,436871705521209361),(1332,38487470710809),(1333,70126220793698691430146184),(1334,563017029805252677),(1335,74355948497810652302508182),(1336,8560329705973257527465),(1337,846777897297813668),(1338,99517815898244),(1339,126457864577158),(1340,4686031494408710103116),(1341,1121496924677243028),(1342,51682885623830),(1343,4612194984565687418948),(1344,633893310382813228819342893076),(1345,12685058222),(1346,8855193813449732988937),(1347,137453853434066),(1348,140202498285778),(1349,8117535710334767276053),(1350,9371909852130196578344),(1351,1121499673590669445),(1352,828761849185280148),(1353,1121499673590669476),(1354,1121500773102297238),(1355,51682885427219),(1356,69825297104947),(1357,2140043014223769698320),(1358,30238717452295),(1359,8560307171472714309669),(1360,9445881522749001547966),(1361,69826370822199),(1362,1139531663681945745),(1363,1967609157906831142199343341158404),(1364,247727118711201797),(1365,68726725288027),(1366,47833453846550),(1367,572010485164728400),(1368,1126035161940942995),(1369,108312969494662),(1370,22542136057878),(1371,1148555359906676919),(1372,454892702174330888),(1373,70126220757660545743331415),(1374,103912238317660),(1375,7674638263316085088398),(1376,572010484829044787),(1377,72845455256526777146785932),(1378,97866602414227),(1379,53332622385169),(1380,463926292795170823),(1381,486444288650190853),(1382,1148553160883421371),(1383,127005875298344),(1384,127004800630824),(1385,594278926303732227210487120008),(1386,936832844864536709),(1387,1121531562716233881),(1388,136904768413849),(1389,5050914272352038627562636304564390),(1390,1121531562716111001),(1391,108099036849946628),(1392,16980312211),(1393,5192928283521803160387878474145817),(1394,990912327162527892),(1395,9194569798),(1396,563017031214735452),(1397,17114800353),(1398,563017031214342189),(1399,572024230469419055),(1400,1153058410315186401),(1401,26391030841369),(1402,9187586561774139646105),(1403,571987392802971689),(1404,1044961022799282285),(1405,141304358969440),(1406,118761685811348),(1407,1148554806459515033),(1408,9335174029560946368727),(1409,1153061709319733421),(1410,9445818464106941358256),(1411,140200014946457),(1412,1153058410315129016),(1413,60480052420678),(1414,495452589698629654),(1415,62127104729096),(1416,1148531716178313370),(1417,8892267488468502978696),(1418,572024230469492830),(1419,1121523316177813670),(1420,8117414164280642797713),(1421,77077544414117043620905126),(1422,8523409190731657134287),(1423,123709488136340),(1424,1108004270018969750),(1425,391843407506776071),(1426,1148536114761842854),(1427,544738350751000358419666477060),(1428,9076694401758298259591),(1429,55617266090229096805867612),(1430,1144046262788087982),(1431,508960090381574231),(1432,38387490413869084560539692),(1433,56631157776422),(1435,495452588557656105),(1436,4685981958109665878057),(1437,65288783476258500376731781),(1438,67627347927110),(1439,5213156216206833461687128689942676),(1440,69827377872990),(1441,77380144799411771631329440),(1442,1153054010859249824),(1443,9445746394416664912032),(1444,563017031214735420),(1445,8214690355266556165292223898001429),(1446,990895282853126277),(1447,4726373431238916359465472586301590),(1448,118760409899029),(1449,1121523316177961144),(1450,846777897163571353),(1451,62126970511368),(1452,62126970707985),(1453,8781474434586324025489),(1454,609136625549358370994986082329),(1455,1040432681274720431),(1456,56630687752199),(1457,1153060608667295932),(1458,1108009218291196054),(1459,999917327058567313),(1460,65289263100601720005361797),(1461,6936754982421592703121),(1462,9076843046387410083975),(1463,972892981387763865),(1464,572025879736934494),(1465,633902378322665666335762530401),(1466,77380661366797577248817318),(1467,1022420481855627428),(1468,4612194980716792422441),(1469,563012082606710829),(1470,1022418282630906004),(1471,118210654806169),(1472,69827377856604),(1473,8892371100950437871782),(1474,15101100185),(1475,8523224525002509566087),(1476,60480052453414),(1477,8191210148874247389329),(1478,1031424932129742981),(1480,38085258954455229361668140),(1481,9076626847213997645974),(1482,8523251547150365376687),(1483,67625804152854),(1484,76776087835077566113726638),(1485,572019282331623472),(1486,7674566190327542120583),(1487,77077913376038260135559344),(1488,1085491219885859022),(1489,62129655119889),(1490,72846082459336082153635976),(1491,8117414159882596286597),(1492,56631627399206),(1493,56631627538470),(1494,76472675504764283819761758),(1495,8781650092566125265041),(1496,41875712476804072290849526162107039877),(1497,8892375605650314944687),(1498,1121500773102297223),(1499,4685981958110806728745),(1501,1148553160078090418),(1502,1769943792292634630),(1503,131951059410985),(1504,9187451426842921345172),(1505,77380587557302186238763224),(1506,69827377872958),(1507,77380661402831873436532908),(1508,76773504727881966606950425),(1509,9445881516150925017260),(1510,70427898931851280143261844),(1511,9445881518899099713708),(1512,30831187460378296322424851),(1513,9445872513350320791700),(1514,43985028849689),(1515,83015879622681),(1516,1787976885586771972),(1517,1824007332947394631),(1518,563003285104599072),(1519,77380144799411771899838671),(1520,9408924968811891458255),(1521,14161068164),(1522,8117540269467785805956),(1523,574473998380395573308752715798),(1524,508929300297359377),(1525,140754468831420),(1526,68725986926624),(1527,118761350340804),(1528,4612194980714644938793),(1529,70126220505421030774726681),(1531,846777897163571333),(1532,108307264380953),(1533,563009333827960868),(1534,62128917086216),(1535,1013430322749120654),(1536,140754200223928),(1537,31131979875570177766735876),(1538,9187564042126802657476),(1539,9408947493957323702462),(1540,1787959290313760772),(1541,4685981958111746252841),(1542,1139540462862303411),(1543,1108005919353659542),(1544,436896997912920086),(1545,136903627669652),(1546,56631425687559),(1547,140199880671404),(1548,574474002033400409435856822470),(1549,1076479072627450006),(1550,1108007568553853078),(1551,572019282331623504),(1552,47832917008403),(1553,34088551653395),(1554,463901000940683289),(1555,21442624430087),(1556,8560320698775479451781),(1557,120960776290485),(1558,563012082607079492),(1559,139102718148789),(1560,558497487125069900),(1561,558498586838024268),(1562,1318928),(1563,609131486839271778474338287641),(1564,69826572378191),(1565,990910679371653253),(1566,463924642386993193),(1567,1035883444330487849),(1568,572019281996062807),(1569,4169419068205819101221),(1570,311994743623349224523654709292),(1571,69822679752751),(1572,9445818456959042035872),(1573,131407545245776),(1574,6494033124651959435400),(1575,139102315380884),(1576,8560329707622524969126),(1577,572025879736918076),(1578,274751466596843564),(1579,4612172457768168833068),(1580,2535452245765937192140834678652932),(1581,567488191557648428),(1582,567488191758975020),(1583,37780961243518592415375382),(1584,15302434957),(1585,8412706204990915911840),(1586,972895730905170070),(1587,68725651243067),(1588,9408965508355497582782),(1589,69827176046639),(1590,69825296998447),(1591,4648854256392002174998),(1592,1459221260285812740),(1593,9076811514592278274198),(1594,75264524615086170844102863),(1595,59380540940324),(1596,120411020476564),(1597,90712461066248),(1598,563017029805285453),(1599,120960776052883),(1600,29140346839060),(1601,4132331908230449299472),(1602,486444287844851717),(1603,314470621930798349222781698064),(1604,234198726703366148),(1605,1148557009375387855),(1606,74356907868128918665109651),(1607,2213857015963320467462),(1608,1026939476390346884),(1609,118209782145156),(1610,1139542110049312935),(1611,56631426277455),(1612,454893802491289620),(1613,167681563672652),(1614,14967038078),(1615,30239858483222),(1616,1031448024223162516),(1617,77078245480472634096861318),(1618,247725470584791078),(1619,2662705),(1620,463926291520200745),(1621,1013428675763445908),(1623,121502545199136),(1624,123709555146905),(1625,55531578957860),(1626,96114288681857373186736174),(1627,14967038156),(1628,9408961006405741690977),(1629,633902378211985201893505482950),(1630,1824027674583752780),(1631,1783495277937418316),(1632,1153058408905703577),(1633,53332622827552),(1634,136903963369620),(1635,1153058409979633879),(1636,1148554810352271575),(1637,1148536114828992690),(1638,90716957892709),(1639,906210194089666827543604756526),(1640,609131789255712075312540549152),(1642,1121518367436054735),(1643,1130504673687797908),(1644,9076798001593969721415),(1645,9076798001593969074199),(1646,70126220933327874010955926),(1647,68726725247067),(1648,609136625549358428175966994566),(1649,1080995317645164735),(1650,9076770979996205940934),(1651,1144052860663341242),(1652,8523395679932774531204),(1653,8117490733720645304465),(1654,140204713058509),(1655,8892267488468502978700),(1656,77078208519436541124829391),(1657,101167217918126),(1658,6493974569610130817159),(1659,1148554810352271576),(1660,563012083211083856),(1661,53331616104480),(1662,1139543212379906212),(1663,68726255534157),(1664,8892253977669620867212),(1665,13221224527),(1666,42207857218949957066952125215829057702),(1667,56631359037508),(1668,463924644199129120),(1669,504463087085592613),(1670,463924641380319239),(1671,2089231806845254059076751080964100),(1672,1040453574210543748),(1673,936845489315389576),(1674,968375636791197847),(1675,132506252427473),(1676,1040450275608289415),(1677,631423777459952433327488295118),(1678,68725651431484),(1679,9408961004756541432034),(1680,131407076188294),(1681,633902378359595183829352505478),(1682,123709890871500),(1683,15101305038),(1684,1144052860663316671),(1685,76473450461723493535613024),(1686,563012083211083824),(1687,16624611785777595736539140),(1688,4685756755037546512428),(1689,9335183030162929942732),(1690,122601385640006),(1691,2576175537620538721078412552167479),(1692,9445872513900143747292),(1693,508966136889843753),(1694,68916040563960753706827924),(1695,74357424381469331744276617),(1696,1148554809278136473),(1697,609131788111892360949530787975),(1698,454896551404675113),(1699,65288783476248604302254213),(1700,9335174030109896794296),(1701,62129789829217),(1702,74357424381469331744276614),(1703,9187514495383337353363),(1704,972878684850626695),(1705,62129319985231),(1706,65289927187891973176492167),(1707,1049447026616762533),(1708,14942434718985860341836),(1709,68915560935102388437721220),(1710,68915560935102388437680260),(1711,7674638263316085088392),(1712,120960977502356),(1713,55617339674526364237086783),(1714,55617339782629798798172247),(1715,76776087812551869449257115),(1716,8892375604550803300525),(1717,1153058409375654072),(1718,572025879736918108),(1719,1148554810352263352),(1720,1153058409979633848),(1721,9187550532977523703905),(1722,1085497268072390820),(1723,9445854497302611009720),(1724,1121526065091354820),(1725,9187519006128649724039),(1726,626472924403049034315885912248),(1727,1121527164602982497),(1728,423386199232012313),(1729,1153058409308528824),(1730,1842020078028251140),(1731,28413077566733106960080900),(1732,309518861699869851828346978320),(1733,563012082741321796),(1734,999917328870719671),(1735,56630687957000),(1736,218254735982601),(1737,1153058405952585881),(1738,9408924972111030304974),(1739,62126970576913),(1740,140204444491960),(1741,62127104794641),(1742,1031425481885761669),(1743,972895730301067399),(1744,9224480049372071608498),(1745,136904097587350),(1746,120960776290437),(1747,16980050101),(1748,1153058410314793113),(1749,118478493705750165850341382),(1750,1013430876531761305),(1751,8302034753247350751377),(1752,1121518367704539289),(1753,9445881521099398504670),(1754,441397847553171511),(1755,65287897906426778783105092),(1756,9445881514501254799550),(1757,9445881516150522241214),(1758,136904097587398),(1759,8523368657784918950023),(1760,1067452079008948356),(1761,77078097838972647616594086),(1762,1153061708514320574),(1763,9076770979996205965462),(1764,1787984033016807494),(1765,9445872513349582594196),(1766,139104932782228),(1767,118761350340756),(1768,9408879927867479834831),(1769,1148554808607236246),(1770,1153058409979633880),(1771,1153058409308528856),(1772,1121522766153736407),(1773,1148554809748234456),(1774,572024229395554372),(1775,9076798002144061571207),(1776,999917878962151559),(1777,136904097587335),(1778,5152341178370962201361577613508743),(1779,9076838537839242788999),(1780,1121528813937500375),(1781,9335137996365948010660),(1782,9076770979996205637767),(1783,71637304344289428509073540),(1784,1153045214564942040),(1785,9408970018003512787175),(1786,12027736550504988786756),(1787,572025878461775924),(1788,1139543212782297220),(1789,633902378359595187678180262094),(1790,633902378359608698477062373582),(1791,391847256133115929),(1792,391843406298685448),(1793,508960090515251217),(1794,139102718148761),(1795,16980304025),(1796,9445881516150320914622),(1797,1130525566757953671),(1798,123709555359892),(1799,1153045214564843680),(1800,77380661308244735987212496),(1801,120960775782547),(1802,138554573168781),(1803,1040457421158686884),(1804,8302025743848535875744),(1805,1040457422433755271),(1806,968375087236694163),(1807,1013431976714764496),(1808,1135039063399170237),(1809,9076798003793396162695),(1810,1121523315305283753),(1811,136903627317341),(1812,8006774238283755307172),(1813,8892253978219376681096),(1814,136904097587349),(1815,1117020816129425449),(1816,609136020754362200886062203014),(1817,1121523865061089433),(1818,125909048418501),(1819,122060220588185),(1820,120960977666244),(1821,1040450275608510599),(1822,1148518522240155798),(1823,1148519072331514009),(1824,7932955736241568268438),(1825,1148557009375502556),(1826,13503584177088541343783),(1827,9335174032860353331369),(1828,1121528813870055577),(1829,14905541203348301398060),(1830,140204713017569),(1831,8523224525002509721750),(1832,8302007711856162185364),(1833,7969880750134456926341),(1834,127008090284167),(1835,1121523862712123545),(1836,486444289657118765),(1837,30829748465705265861550086),(1838,98967322140813),(1839,120407261872268),(1840,423386197419933718),(1841,1148550408278778001),(1842,633902378211994207992644591822),(1843,1031445275376517253),(1844,8560320698772861632646),(1845,594282553745472044725884289164),(1846,9408979023553701331164),(1847,3320765255821773914121),(1848,950363987329343654),(1849,9408924972660920205478),(1850,38386715538020300621275180),(1851,71335183677961894102401192),(1852,1144046262788145343),(1853,55531847393350),(1854,118478530806414892184436742),(1855,1040457421293019305),(1856,563017031214538822),(1857,4169428084752600719385),(1858,136901480063140),(1860,423386197889835033),(1861,1139537714687090857),(1862,2535603286540910613948541442342918),(1863,4787215711312213236697871265726632),(1864,563017029805056045),(1866,16617114660564635238629881849370001412),(1867,563000534513369133),(1868,131957436235919),(1869,53331011903505),(1870,572010484829143062),(1871,309517654360668408464068411462),(1872,121504558719036),(1873,828762948495523990),(1874,2576175538527269983786079416197164),(1875,130298906689572),(1876,950360688592978068),(1877,846776247694688403),(1879,59928753053766),(1880,3320801288470640820242),(1881,9408961009155191931064),(1882,9261373532570748764310),(1884,1148554809278390456),(1885,4686036006804967399511),(1887,572025879535558743),(1889,140202833797270),(1891,4990064567963310287404147288637574),(1892,75264155684703894810968198),(1893,1126035161941237938),(1894,609123930094064865856539369559),(1895,423386197419933721),(1896,1148554810352263394),(1897,1121523865061089449),(1899,4685936918815998140441),(1900,4169428084752130580505),(1901,13356277768),(1902,138003474841748),(1906,9445746396616225054880),(1907,71939646596753318401589398),(1910,13355786320),(1911,139103322169492),(1913,9224493560170953719986),(1914,1148550411634647206),(1915,454892702778163205),(1916,463893304023654407),(1918,1153058409375260841),(1919,463901001544704022),(1920,139104932995124),(1921,454892702778335252),(1922,14026326024),(1923,463926292795285545),(1924,47833453633555),(1925,56630687506451),(1926,33539064520742),(1927,60480052543575),(1928,60480052568151),(1929,8117233976859939176518),(1930,391843405828882440),(1932,8560113501852780404871),(1933,4649011904371877331020),(1934,56630687973398),(1935,62129185644621),(1936,47832447107091),(1938,9408884439712303276198),(1939,1148555359436914863),(1940,4686036006804967432272),(1941,1148557009912447198),(1942,4132331908230315040784),(1943,9445818456959444689056),(1944,53332421533776),(1945,62127776063527),(1946,139103322169540),(1948,628949711471195467458880667801),(1949,69826371084375),(1951,38386900045993434027507756),(1952,123709689569425),(1955,124809335308436),(1956,53332622811168),(1957,29319771904421380357472300),(1958,1121522215793647785),(1959,1121528263174127640),(1960,30829305680793252013326340),(1962,8412679160296561352741),(1964,247606143699950350403966746630),(1966,17531416839961858464342022),(1967,62129789739056),(1970,495452587550883862),(1971,572013781216305199),(1972,8560118009301034123397),(1974,1067474069577007252),(1975,53331011772433),(1976,432396697558696012),(1977,572024230469533775),(1978,69824827506767),(1979,1031427681043259561),(1981,1783478785128718412),(1982,9408663730893022765206),(1983,9408965508355497320620),(1984,572025879736934462),(1985,9076870067985173766183),(1986,454892702644117512),(1987,463918594066292758),(1988,572025878663061566),(1989,117661570228361),(1990,47833319546887),(1991,9076870068535266394247),(1992,391843406902665236),(1993,463904850171043881),(1994,463901001410486280),(1995,1121522765952377038),(1996,37783101318059662709833774),(1997,463901001746030614),(1999,3800484172986658979881),(2001,56630687957060),(2002,9445881521099197178046),(2005,572010484828676113),(2006,3210048751038498021398),(2007,454892702644117521),(2008,549493036447842323),(2011,887268506998317097),(2012,7896134314484615553175),(2013,100617461989529),(2014,423386197420032007),(2015,391851654649405465),(2016,139103322169477),(2017,616566079210716088431220105252),(2018,55531914371117),(2019,1148554810687815905),(2020,1121523864993980585),(2021,572013783833829438),(2022,31131795439656287464644612),(2023,463922444504588329),(2024,120960776175797),(2025,30225285519868054475153412),(2026,26391030824985),(2030,34156250045217882449068076),(2031,140754199961753),(2032,486445391383273513),(2033,4612194981816908029993),(2034,69827377856572),(2035,463918595744014361),(2037,2576175538225075449395465706487852),(2038,391858250309730311),(2039,1026941675816763596),(2040,114903663058969),(2041,60480052510807),(2042,572019281593335895),(2043,56631157776435),(2044,250093509938992629767251050502),(2045,572019281996030000),(2046,126457663250575),(2047,860235361274994713),(2048,2089231806845364757556692634509333),(2049,4787215711312213245700121644335272),(2050,563003286044237904),(2051,222852783928994738480156295172),(2052,68723436593188),(2053,14647174208971610841094),(2054,572024229798355023),(2055,310776963134562310),(2056,15101255888),(2057,309515537338333352333466976260),(2058,69825901322327),(2059,33853944789819433645621292),(2060,53331481591816),(2061,222657547345936),(2062,283753167957860360),(2064,68726725271643),(2065,15053106176229332729888),(2066,68726724976693),(2067,309517654139239919536151314476),(2068,15101255863),(2069,27203708975711765798461486),(2071,62129789599789),(2072,5172638446277990208757447295500478),(2073,47834124582919),(2075,77380661420846272550281435),(2076,30829748429675369062522886),(2077,37783101318062962251612238),(2078,563017031214809165),(2079,563012083210911821),(2081,62125561405457),(2082,972861642084851847),(2083,77380587570808037049868449),(2085,995365344221339735),(2086,67627347927078),(2088,558479892791279660),(2090,508950742586228783),(2092,56631426015279),(2093,7932928701997742473364),(2094,13221568582),(2095,508950742452011053),(2096,62128917299292),(2097,391835709247488007),(2098,62128782958640),(2099,123616465476733266517180420),(2100,441403896880578610),(2101,572025878461669447),(2102,572025877991931983),(2103,1148550411634614455),(2108,815242802086527030),(2109,68726724984891),(2110,123616428434603792144596998),(2113,558479892791304238),(2114,1819484489450373164),(2115,441397847553171506),(2117,10847144930335655264275),(2118,26391030702085),(2119,7305658334849832984711),(2120,463918594066292761),(2121,62129655373895),(2122,1837538475210555468),(2123,2068941968090061800866585428148228),(2124,490917101146767368),(2125,7305658333200229924999),(2126,69825297096763),(2127,1148550411634647238),(2128,3763586205431351590988),(2129,3689794720588882346055),(2130,2662693),(2131,9408695262138332397718),(2132,1783487578738401321),(2134,123314603001751481291939888),(2136,37480722248671019093499948),(2143,9076838540037728886919),(2144,99514258472984),(2145,1085497268072390852),(2147,633902377325933420680353144854),(2149,906210194089666827543739220009),(2150,84122774061188),(2152,855785096552431751),(2153,69827377356839),(2154,237713202851774116047855476780),(2158,391858251249393671),(2159,14905478150204336472081),(2160,1085493419445690537),(2161,119687825367244666030006296),(2165,7231862348606625349765),(2167,47834259185671),(2170,12282159236),(2172,1153061707239112815),(2173,563012082606833700),(2174,1040457421158785193),(2175,6494042131851214160008),(2177,77077544427643235665805481),(2180,12819292332),(2182,79171347030041),(2185,131398552559686),(2186,17114587340),(2189,1153060608197533870),(2190,9445881518899301171379),(2192,508963388110798895),(2194,10847144917140509089798),(2198,100615448576132),(2199,572024230469156911),(2201,51132458631176),(2203,490925348289396781),(2204,77380144799411771899764896),(2206,8191178623127905370262),(2207,141303419248764),(2208,572024230469533743),(2209,999919526551486614),(2210,15089720408761308700718),(2211,88255274419400942389723140),(2213,623994324093648022934819766405),(2215,490925898380771374),(2217,6936754982421592703109),(2218,574468863360720706075104714918),(2221,74357830281905344559308966),(2222,391843406298685460),(2223,123710025187532),(2226,75324130361361),(2228,59928551669828),(2230,1153060608197492910),(2232,9408961000907847622825),(2233,623994323909329235073576566948),(2234,29319956398883712532529156),(2236,9334881263145949929620),(2237,828761848916811924),(2238,495452590436704303),(2240,119860794851527),(2241,279805279438555332391464910852),(2242,43985162936337),(2243,609139345669368582630597296297),(2244,13745371906055),(2246,9408915964910768808070),(2247,5172633493308612027649046307143830),(2250,75264155684703895750516887),(2251,1112516666678870180),(2252,636378257774015576790543966358),(2253,74356280539203979342659716),(2255,9187586560124268249257),(2256,38083487882363923601915926),(2257,2555799030065094259274660068925462),(2258,1040432131183337622),(2261,8117418667880270217364),(2262,1044962122512277637),(2266,255033179546521786635035754500),(2268,139103322218702),(2270,139104932864184),(2271,8191286718314249896081),(2272,72846340961463739788607638),(2273,558479892791279653),(2274,558480992504234021),(2275,53331011706888),(2279,53330877685777),(2284,8818399452329718177942),(2286,851279296895164548),(2288,77077581330138582339649705),(2289,628947897750361596845895303334),(2290,626473226597592430477972045996),(2292,1085498917339742412),(2293,1153060609002799278),(2299,9445818463007429484711),(2301,810742502202318983),(2304,626473529050466816413817823404),(2305,8191178622027588354190),(2310,1040432681274671254),(2311,7969822202790015082632),(2317,139103053758670),(2319,1139536614974398628),(2320,9408884439714383716527),(2321,9408965504507206820023),(2324,26391030841351),(2325,689131017068421252),(2326,74357719601440902302277839),(2327,279801652587444636142385905670),(2328,17593863929873),(2329,1130507972356915350),(2330,508967235126427693),(2331,8191178622027588354193),(2332,238718270792957957),(2333,1148555359436529759),(2334,65287897906426778783719557),(2335,1148554809681158351),(2337,77379554490089513927573649),(2338,9445818456959310561440),(2339,1139547611097522392),(2345,727939572700690847966047551493),(2346,29139474219027),(2348,1139547611433074913),(2352,62127776047141),(2353,1153058409308151977),(2356,120960373522565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3617282630e19 0x1804386812f0be1 0xdd4080800f044a 0xa0c06686030dc2) (w 0xf1c385840b01da 0x3b2c20843758b66 0x2f1447086730eaa 0x194446e884111be)) (q (w 0x18041ba82e5073e 0xa0c2d986e1044a 0x179406686050a1e 0x2eec208428385ca) (w 0xe44183450f8ce6 0xe2c5d883130c8a 0x3c0808b8d03de 0xb942d983750506))) (q (q (w 0x33607680cd0c0a 0x3b64378bbf0475 0xa0e90f91dd0bdd 0x1b8419e83af1d16) (w 0x1c2411280cd0b66 0x16cc90f43078c86 0x17be38485ee86eb 0x17bc8ee827b2205)) (q (w 0x190c06685b306ea 0x9ee208830705d6 0x4d458b8e4d09f9 0x190c13d80530246) (w 0x447213dc411044a 0x10d42cf8e3d076e 0xd6c19943078a66 0x13f424f84e70eae)))) (q (q (q (w 0x1b843008b17060e 0x16cc2eb8e5d044a 0xb4a183ce7f019a 0x13dc4db8435211e) (w 0x12ac2eb8e5d060e 0x16cc73f8411019a 0xc1e007812f044a 0x9941d782eb0bc9)) (q (w 0x180433a83070c8e 0x104411285b30dc2 0x12ac2e84307801e 0x9922cfc64706eb) (w 0x48840f181938326 0x17be37086071c2e 0x12ac2f7835b12f5 0x13d41128053019a))) (q (q (w 0x35e22f8c00f060e 0x190e25589351b82 0x3342f884fd10e2 0x3c183805307ce) (w 0x15045698e6a8be3 0x39740f882750c8e 0x13c0258411019a 0x13dc255800f060e)) (q (w 0x48cc81846458be2 0x175432385ed075e 0x13e427b86450bae 0x8942d986e10956) (w 0xc1c029827b0822 0x2ca213dc5f1001e 0x1b841a486050a72 0x3c6229cc053044a))))) (q (q (q (q (w 0x175e3038f7d03c6 0xc1c02985f104f6 0x167c208427b801e 0x48840c985b3060f) (w 0x3c02982250dc2 0x10cc21790028327 0x166c2cc85910172 0x2e490f87808173)) (q (w 0xbac13282af010a 0xcf43b1875b0d9a 0x1b840f883af2466 0x12c20880cd0b66) (w 0x14c2eb8539009e 0x64c2f6800f044a 0x3342d982828173 0x104405c86470bae))) (q (q (w 0x3c02982252466 0x16441e38e8e8507 0x1d6c14187810b32 0x16cc37092330ec6) (w 0x14c29c85d7019a 0x191c0c985ed044a 0xedc00784110172 0x64e3668bee8173)) (q (w 0xebc1ad86471af1 0x12ac0c9833d2336 0x104411280cd0dc2 0x2e4007805304f6) (w 0x2e425585ee8173 0x2e6007822500a6 0x89437083e51b85 0xdd46f7893484f7)))) (q (q (q (w 0xa0e30285b30956 0x14e6219842f1af1 0x453a2ccc2eb1375 0xe445d459f86be) (w 0x10342be40398076 0x1ddc6eb45d78816 0x1b0c38891e08bdb 0xd4630283508bdf)) (q (w 0xc540f78a75061d 0x1c3635b90ee8c8b 0x1cae5d48e4512c5 0x162c2c6851d1e95) (w 0x449419147539e92 0xf048b447558642 0x1f8c20b878f1702 0xc7a1e0c65f1662))) (q (q (w 0x132c16f8a1f0bbe 0x308404985530782 0x1d5e5b083d51246 0x2a5c48c84970781) (w 0x2d843ab83a10e86 0x106475743c187aa 0x2d0220cc4171702 0x6923abc9230532)) (q (w 0x181c8d6479382c6 0xd462ed835090df 0x372a44dc5711b61 0x1dcc2e448bb8ee6) (w 0x2436080890c8b93 0x2f4a325c6030c95 0x129c64649bb8ee6 0x2b4e2b48cf094eb)))))) (q (q (q (q (q (w 0x25ca494c5751251 0x1284543497389ee 0x2ca62968bc2950f 0x1172249c7650925) (w 0xf8460c445d8af6 0x2e3e2268cd4966b 0x48da5d4c6bb2401 0x16cc56d4bb1836a)) (q (w 0x271e07c89c695b7 0x49525dcc3d11821 0xbc5b44bbb81ba 0x1cbe370872e805f) (w 0x17623ebc0710fad 0x3db41b945d9845a 0xa743d64b699c2a 0x40da5e1c6a50bf2))) (q (q (w 0x2f1a5e9c76f0e1e 0x17e25e3c6dd075e 0x1b643618a4b053a 0x1d7c28a85f8853b) (w 0x428435c45158db2 0x10242a9886c97df 0x28b25fad09510ce 0x30461c38fe504e2)) (q (w 0x20d47cc85211701 0x13fc39148358fba 0x190421a4c198dfe 0x329411b4435812a) (w 0xd841af8320991b 0x238c84888f0994b 0xf2c0808c13126a 0xf943254cad83de)))) (q (q (q (w 0x1b4c2d98c050822 0x1b6c2b28dde8c97 0x2d8e3ba8b6299a7 0x37a266ac0eb1c25) (w 0xd347124cf18c1e 0x102c7058e309b63 0x41aa6e0c6c50d76 0x10ec5a04dc3887e)) (q (w 0x4384132443b887a 0x372e09a8e40887b 0x10f636582eb0879 0x17aa6f7ca351235) (w 0xff22f5c2910532 0x450a709c3ff18e2 0x1bd270bc5730366 0x1584295434f869e))) (q (q (w 0x158681488ce8a57 0x26ca71ec5371241 0xef451b49b396da 0x2db60978b86946f) (w 0x24aa5c3c0a310f1 0x6b443f492b8402 0x26262f189889c83 0x391608687d90a9e)) (q (w 0x3382726c6c70eb1 0x397636486bf0c0a 0x27c2397c21b0e5d 0x29415583eb00a6) (w 0x3382052cb2d08aa 0x199c5b949f187d6 0x15cc3ae4e6b8ed6 0xd0c37b4e878e1e))))) (q (q (q (q (w 0xb5402782ae9d17 0xe2747c6030446 0x1b346ad4037806e 0xe2a01ccb53138e) (w 0x36b20f7c1ef2296 0x30ca1c5c4a10a4e 0x11224e3d019087e 0x358c7e5444987a2)) (q (w 0x12a26adc3d50a9e 0x150c3cd44a985ca 0x188c66683109ac7 0x50c3f68148999b) (w 0x10242338bdc8fdb 0x119e811854d0a92 0xa1614284330c9d 0x10ce3178fc51fc9))) (q (q (w 0xffa5eec54f0ead 0x217c3f08d910492 0x1342124c66310ba 0xef487d4e93a126) (w 0x3abe3bb8af09d5b 0x17fe1df85ff0801 0x3aba38cc3d10e31 0x2ab41904eb78c12)) (q (w 0x3af61e484c4955b 0x2d1a383c2cd0e0d 0x1bac6914ec1836e 0x8e0118afc9a47) (w 0x30f267bc60f19ed 0x392479c4ec58d6a 0x194475f4ecb8da6 0x39fa76fcd731dab)))) (q (q (q (w 0x1cf418b84c909b6 0xe061c083ba8993 0x1c8a661c54d1985 0x3b8637e8b810b3e) (w 0x2b0a771c9310679 0x26547f24ac3811e 0x125469a87629dd3 0x292c51d4d358d8a)) (q (w 0x17d43b14a3b84ca 0x1c243c045f589ce 0x3be077923c9dd7 0x1622778c7290811) (w 0x34ea63ec51f18fa 0x34ee73a862b8c56 0x2f42722ce451cc1 0x8cc1dd84991e3a))) (q (q (w 0x3bee084918897a3 0x425a6d7c5371b5d 0x327c35b803700ce 0x13547848a5107fe) (w 0x3c2608683d120ca 0x2a6a732c40f1cc9 0x2a6e341868904da 0x46e23d2c10d0f49)) (q (w 0x3ff250dc1211436 0x7e46464f1788ae 0x2d0e2b48b42991b 0x29b278cc5692271) (w 0xe841b64a6d8836 0x21b2791c70505be 0x180c6b44f378e06 0x1c3c3ae4d698b66))))))) (q (q (q (q (q (q (w 0x1c345914f398db2 0x2ddc25c83148e1b 0x275e3ba89d68973 0x2dde35f83411471) (w 0x54c0aa808106a9 0x3d0e7de88769e7b 0x692572c52f15c9 0x25827a2c9750af6)) (q (w 0x144c2084f4b94da 0x3d4e6df800e8a27 0x36fa7abc5331d79 0x16cc0f74dbf824a) (w 0x146c55e830e83df 0x52c26084c50d9a 0x237c311895701ea 0x48ec470414b91b6))) (q (q (w 0x1b34431852519e6 0x235459582b90d8a 0x40c0a5815b09ee 0x236c09088d30022) (w 0x255c07a81ef11ae 0xb84697414b91be 0x31fc6d2800e83df 0x1ae0358c8290c7)) (q (w 0x299c11e89071b11 0x2bdc786806a94cf 0x3e7c6a2823904da 0x1ae10081cf1fc2) (w 0x32fa1a8c66706a1 0x4f411c4abd9812 0x414084892f1332 0x8045068f9b0742)))) (q (q (q (w 0x81c4cf829a9a5f 0x36261d182930cbe 0x319a7adcaa91811 0xea428f8c67870a) (w 0x317e0e78c5e8753 0xc8465282912385 0x3edc2624f618646 0x1d8a7b1c51b0e3a)) (q (w 0xa448da40af815e 0x3dae16c894d0646 0x116e0d1845b033d 0x193a7b6c2dd1f61) (w 0x1ffc1d2464f8862 0x3df613882fe9ef3 0x239a7cec3871fca 0xf44714f9f807a))) (q (q (w 0x3e9e01e88e49f43 0x3de27d4c51f1fd5 0x3ec64918f798fb6 0x18142d991731269) (w 0x401a7dac1f11f67 0x10f43974fb781be 0x16cc3028bb3068e 0x8940fa8d7a887b)) (q (w 0xf2c2188d7883eb 0x18142d98c291452 0x3d62397c00f0863 0x2e2614c2fb01ba) (w 0x1cba7accd7b0d36 0x1cbe2d986d31562 0x190a438d19510e1 0x2ac45cc870f247e))))) (q (q (q (q (w 0x98412f85b30da6 0x3ce2321c0cd1f6a 0xedc4bd85730dda 0x3f663268e769faf) (w 0x34127edc44f0915 0x3d3473f88710992 0x18142d983470436 0xbb42538ef28993)) (q (w 0x18142d989391566 0x10f621e8f4c9a0b 0x19442758ebf11a5 0x19ec46f86051ae6) (w 0x39fe2d98ed111c2 0x234c49c80cf1565 0x17442e983cb1d7e 0x237c73f8dd70d1e))) (q (q (w 0x19a4328867b0a26 0x16cc6b98ed111c2 0x138a33dc8c10c0a 0x3d64397432f865e) (w 0x375c218874d0c86 0x33409c82f30992 0x48fc30285b31ae6 0x7dc54f823889c7)) (q (w 0xfac00785fd0796 0x1d343768ab103ea 0x18142d986d30ea2 0x7d691f80cd1166) (w 0x2ec321cbe910e5 0x9454f853905a2 0x3c2568a2914c6 0x48845588ef30eba)))) (q (q (q (w 0x17f4195832700c2 0x360c369923f07d6 0x334459807103ea 0x236c2bf84c9113e) (w 0x9630285b31ae6 0x2ee525870f060d 0x35ec2f880531fad 0x2ac40128009044a)) (q (w 0x48fc91084e30176 0x4e417984c70da6 0x238430285b3019a 0x16cc6b986511d7e) (w 0x4e417988df0c0a 0x2b644444025819a 0x352a012c605004a 0x16cc12f8e770c42))) (q (q (w 0x1cba0fac8db0ca2 0x7d433e80bb12ee 0x13ac24f8f4d166a 0x33401288d31272) (w 0x18142d98d731182 0xb40f840258cf6 0x3346bc893504fe 0xb41e58c92805b)) (q (w 0x28fc639877c83eb 0x375c5a983270956 0x347c2fc81f5005a 0x181436985f707c2) (w 0x13bc46a42d18b66 0x1d3459642d185a2 0x39dc682825f114e 0x33430285b30ba6)))))) (q (q (q (q (q (w 0x303c20843079bae 0x306c183842d064f 0xb40fa82d109d6 0xb646080250da6) (w 0x2cb45cc8d7b0e5d 0x3f640fac25f04c2 0x33430285b30ee6 0xbcc3be42d19bae)) (q (w 0x10b4168430791c6 0xb440fa8e7685a3 0x375c2d983070ee6 0x2bec06686051c66) (w 0x10c40f841f59bae 0x24d40668d7904fe 0xbcc3b988e285a3 0x98438a872e895b))) (q (q (w 0xfac205840f1fb2 0x89430280cd0b66 0x7d42fc85f71a3e 0x38cc6eb84ad05a2) (w 0x33430285b30da6 0xb462af8f3883eb 0x7d4256c4f511a9 0xb64608025005a)) (q (w 0x7d6389850d1de5 0x138e256898111a9 0x1322012c025005a 0x964608025087a) (w 0x1b2c53884db10e1 0x46643a88335005b 0x3b4c10d83470da6 0xcca21ec60d1dfa)))) (q (q (q (w 0xd1c3698335005a 0xb63068ed30436 0x23a2264c60d1f91 0x1df418382f31ebe) (w 0x12dc13a91e4860f 0x1df41839179061a 0xd1c14f84f50562 0x102c3288ed31dfa)) (q (w 0x29c436586c31cf2 0x10f401682ab165a 0x9d6264860d004a 0x3da41298047132d) (w 0x1b2c727821b04ea 0xb41558b2d14e2 0x47c1a3860d087a 0x2cb453886cb1c9e))) (q (q (w 0x18341a3843d0556 0x2c3c4394275805a 0x466c02c807d11b6 0xb41e7812914d6) (w 0x24c4369860d068e 0x86c13a89c31dce 0x3c92016c60d068e 0x8c4007421b842e)) (q (w 0x3741c04231969a 0xb4460427581be 0x213406d8f62805b 0x3f6a183c1cf17f6) (w 0x2bbc4b0430d8852 0x2fc21c0cc390a9e 0x12142d5443d860e 0x132607c8b3e896f))))) (q (q (q (q (w 0x222226dccb11111 0x230426d850d8692 0x188c21e44db89ea 0x9427a88d70be3) (w 0x357233dc02d113e 0x3a1429b80ff06ee 0x22cc172834309ea 0xb446080250cf6)) (q (w 0x22844e788e48cf7 0x268c06d88b31602 0x13d44dd853500ae 0x9433d88df0ee6) (w 0x3a33dc02d1182 0x2a0c54789a516da 0x1cbe172834316be 0x1fb233dc67b11b5))) (q (q (w 0x118c204827584ea 0x162c2c68f490a3a 0x1d466498f528e9b 0x127c2a18ae11b4a) (w 0xbb45a747ed89d6 0x3242438cc930ea2 0x114c16a48a781d6 0x2dcc361832b0eb2)) (q (w 0x24e636986731a3e 0x10440488c350309 0x130c47084a11272 0x147c38d83bd0702) (w 0x1bbc37680db0a36 0x21345fd90fb1556 0xe1c5f48873060e 0x2fc43118383070a)))) (q (q (q (w 0x234c0e7816f11be 0x22cc1a488db11ae 0x143401288c10686 0x1c6439643079182) (w 0x36445dc88228703 0x227a38dc0dd027a 0x1fb4183c02d060e 0x3ac3a847ed9182)) (q (w 0x237a426ccc51b4a 0x213249cc8d716f2 0x13ac24f89390a36 0x22cc18387ed113e) (w 0xb446088db0686 0x2f5c6684307804a 0x21363be8c008fdb 0x1d44007822513a9))) (q (q (w 0x1d4425388708ea3 0x36946e3921a8ea3 0x1b4c37b8751093e 0x368c2bc877c8ea3) (w 0x7c45948719802 0x303c3a888709273 0xc1c33d88c10da6 0x10c72d475189d6)) (q (w 0xffc510823d0516 0x21c60e7847300e2 0x1d4646081330ea1 0x21c24d1c02511ad) (w 0x176c5f88385070e 0x5bc46f487191b6 0x21c409c82f111a6 0x234a438c7511346)))))))) (q (q (q (q (q (q (q (w 0x1b3457f405780ae 0x12fc28d89e49347 0x268e27c80f31346 0x3cc0e78f6317f5) (w 0x13e476586231346 0x1d4402b888911be 0x94016867b060e 0x235c460887111b6)) (q (w 0x14746ac4307804a 0x2bbc2c487e30a3e 0x227a3a8c4730dfa 0x22ca016c02d060e) (w 0xb6460802d0e5e 0xb6016867b11a9 0x3b4433386c31f49 0x1b4c75788d4860f))) (q (q (w 0x138e271802c8cf7 0x2302397c66b12c9 0x9041974871a4c6 0x90646084e30da6) (w 0x1cca197ccc70059 0x2ecc5d485ad1d4e 0x3d542a191eb04be 0x22cc01282f311ca)) (q (w 0xd24438860906fa 0x237c460802d1ae2 0xedc735432f865e 0x268e61380828e67) (w 0x270e01685f31ba9 0xb4460850d1ae1 0x446c28594939f 0x21b41128867001e)))) (q (q (q (w 0x27562a785db1576 0x1c44f2c82b0e32 0x270c4e786fd0d02 0x182427188c1065e) (w 0x21c444f432f805a 0x1ccc470432f865e 0x2304271802d0c12 0x2752197c32f0e67)) (q (w 0x26e46d248719056 0x19a41f082d49387 0x270c453800e939f 0x346455d88d2914f) (w 0x1bb430488a7044a 0xb419788c1004a 0x3b54469402589c6 0x1824364849f1ae6))) (q (q (w 0xcbc271877111be 0x9044e749d5805a 0x9421b887111a6 0x182434086ed13aa) (w 0x1dc446f86fd1182 0x96271802d065e 0x1a0452289e511a5 0x237c37e88c10c12)) (q (w 0xcbc03884e30ee2 0x234a012c025005a 0x138c3048a4502da 0xb4012889f068e) (w 0x392444440259182 0xb446080250a1a 0xb607f8a38804b 0xa9a012c0250e65))))) (q (q (q (q (w 0x1dcc26c40a5814a 0x9061748eaa82db 0x48aa197c059028d 0x24fa271c15301de) (w 0x188c42d450d8a92 0xb646468a668e67 0x216e0868071039e 0x36f2438c54716b9)) (q (w 0x29fa49fc3e10aee 0x1a3c2e949cf8c46 0x127c27584bc93ab 0x45ec5be917093cb) (w 0xb0c8aa4a2981fe 0x17bc10b821b0cf2 0x28a407f81df22f6 0x1d8a10dc60d0da6))) (q (q (w 0x36441c045ef9be6 0x10243dd815f0196 0x1abc269854d1ef6 0x2ba439282f7077e) (w 0x2fec4e790251556 0x22cc16c815f9596 0x236c23986230436 0x9408684c71ade)) (q (w 0x57a1c0c1ad10e6 0xb6408684730c46 0x2c1488a415f804a 0x1eee3338cb9059e) (w 0xd34459815f11b6 0x21cc30683810dda 0xdc40c04381835a 0x99425781630d9e)))) (q (q (q (w 0x14e42a0827f16d2 0x10441ba893521fa 0x48fc8b880bb0956 0x183436985b306a2) (w 0x2d720c0c8e10d36 0x361a13fc0250da6 0x188c56584af94fa 0x18343b587ba8a73)) (q (w 0x86e1a6821a8f77 0x147c28e85830a71 0x237c0c088d70702 0x236c10d88b305e6) (w 0x6ac0d688730f76 0x131c4708025021a 0x1c6c0a142f38272 0xefc4e74381821a))) (q (q (w 0x65c70083810a3e 0x30d40c04381804a 0x5bc46f838111ae 0x236c179813905e2) (w 0x60647088730f76 0x23840c0821b1165 0x43449d8873098e 0x90c0604181804a)) (q (w 0xdd42558e15126a 0x235c2d9923f00c2 0x21cc61a815f00b2 0x15fc306893b028a) (w 0x9446d869b021a 0x36c44598e2511be 0x6042ac860d12ee 0x19c257406191c2)))))) (q (q (q (q (q (w 0x147c0a181450b06 0x237c08680610a3a 0x604012860d12ee 0x43bc553406191c2) (w 0x146c28f84bf092a 0x15045b4421b81b6 0x1a6c61a83750822 0x57c46b85b3247e)) (q (w 0x236c086893b0436 0x944bb855911be 0x22cc06f80dd01b6 0x18340c08db100c2) (w 0x270c648406191c2 0x10444dc8ebc8303 0x19cc2bd85ee8437 0x61c0c142438da6))) (q (q (w 0x61e2a08095030a 0x552179c0a31899 0xf5c26b4381a19a 0x422c07044af8222) (w 0x17be0f384b88a73 0x373457080fd001d 0x344238dc49f1c76 0x2b7444447bb8af2)) (q (w 0x409a514c60d0da6 0x196c32c8a3f95da 0x162428e851f1d7e 0x188c2a786fd08e6) (w 0x29ae092800e94cf 0x1692538c0ff1165 0x6ec27885671436 0x13ec4ad8dd700ae)))) (q (q (q (w 0x108c20844f191aa 0x14dc5c28cc11dca 0x286e0dd84fb0a56 0x29f60e78ead1709) (w 0x22cc51284c913c5 0x19f43d64a7f89f6 0x255c7da86ab04be 0x235c2d986050862)) (q (w 0x9418b86d314fa 0x227c17881bb09f6 0x29fc29b877711b6 0x13c446f8a1b0da6) (w 0x22ca278c39f11aa 0xaf40378d931f0a 0x235c3b6848510e6 0x375c2088b47113e))) (q (q (w 0x13ec2ac88db0eda 0x286e3398db88d57 0x1b4c37a8faf1449 0xaf43b68dd711ae) (w 0x21cc27d855911b6 0xb4444f86ab038a 0x23541cf876d1436 0x7164448a2909e2)) (q (w 0x1eda0a7c14f1375 0xaa40a782d18a6a 0x33a20a7cdd7248e 0x13241a742a994d6) (w 0x29f444f44c995ea 0x13c644488d51452 0x1b4c2788eb711b5 0x7dc50644f191aa))))) (q (q (q (q (w 0x10c47da825f15b6 0x9427888d70bda 0xbc438b84fb038a 0x71644488d51452) (w 0x7144598a250991 0x222446a84fb0da6 0x25740a741c59452 0x235427d81c511be)) (q (w 0x371a0a7c6d31112 0x14b429f84111a2a 0x71624f8a290da6 0x36940738dbf001d) (w 0x15c264c49f198a 0x237c2a188df1452 0x28441bc80a480af 0x3b1c239800912ae))) (q (q (w 0xc5c36988d30a9e 0x236c514857f004a 0x53c6bf86050b66 0x2940e284c8814b) (w 0x2d4c4bb89e312f2 0x237c02b86051bae 0x60202bc6d30dca 0x484079849f1b8e)) (q (w 0x1c5c39e877d1bae 0x53c02b86d30afe 0x234c2a78750814b 0x2fc41c38385014a) (w 0x375c1a788d71166 0x15fc369873d0efa 0x15c38b8a29113e 0x3162052c14f11b6)))) (q (q (q (w 0xde617c81c5870e 0x289443981b91a8d 0x1ccc264cb591166 0x102c91f83cd11ae) (w 0xf32278c3bd11c2 0xef42db87330992 0x3413082ee8993 0x36844f889e31f6a)) (q (w 0x235c2d986050862 0x104438784a10992 0x1c5c01283170da6 0x15c05284f111c2) (w 0x10c6514889f11b6 0x1ccc4598a250071 0x10c41e383c911ae 0x236c02b8a29113e))) (q (q (w 0x191c8fd4039877a 0x24d450b89f113c6 0x16cc302923f1af2 0x10c601283170da6) (w 0x10f6311843d113d 0x1b34435814b02ad 0x22cc5128b6f01f2 0xe421888d7087a)) (q (w 0x236c02b87171452 0x238201cc0a511c2 0xe601c80a512a6 0x15e154811b19d1) (w 0x26ca01cc4f90071 0x12fc10d800f0d92 0x13e42a080f319aa 0x103420586090da6))))))) (q (q (q (q (q (q (w 0x28dc26040a58072 0x16b42d988d701e6 0x237c4708edf0d92 0x39249238559144a) (w 0x28a444f814f09f2 0x52e46980390c12 0x13cc1f083e7114d 0x1b4c36485b319ca)) (q (w 0xaa60a584f3014a 0x35cc334889b0821 0x1824052814b0552 0x229201cc14f0072) (w 0x48463240a58092 0x1034141414b87c2 0x53e13082ef0a1e 0x31e201cc0391111))) (q (q (w 0x19e454142618942 0xe244ce8a2e8507 0x19cc0c042a98c46 0xbbe36586cd1a3e) (w 0x6e46a88d470701 0x3e607c88b28703 0x1632218c2231635 0xee40d2443d9866)) (q (w 0x2a0c5b544c98142 0x3a40b084c9182e 0x5ec0478c1689e3 0x6ac3b0417b8992) (w 0x14b653488a289f7 0x348c4708a5b12d5 0x114c22a852d1ae6 0x3aa41f583bd0796)))) (q (q (q (w 0x1b14364849f098a 0x3c61d810106ee 0xe401286d3079e 0x89a29fcc7f1b62) (w 0x19cc3ad86010546 0x7c0868e9c8ab3 0x237a2f6c89f003f 0x17b447788f318a6)) (q (w 0x10444a5855911c2 0xf241c186090dd6 0x13141898ea919c2 0x125436484a11cba) (w 0x4041bb86c50d9a 0x9418b86d31876 0x3c29f8db10072 0x2a346c0453f98fe))) (q (q (w 0x127c46a801f1142 0x18146d88039092a 0x6a200fc02511c2 0x37b4028804d0bae) (w 0xdfc1bd867d0c02 0x1034215871504c6 0xc241e686cf0816 0x7c64884bd060a)) (q (w 0x1814304853f0012 0x324200fc6d30dea 0x14fc004804d81fe 0xe3c21840518c0a) (w 0x1d721bdca83072a 0xc4c6ab81870312 0x13141e6842f06f6 0x1b14366800901fe))))) (q (q (q (q (w 0x36c4369801f00a2 0x357200fc6050a7e 0x3fc028cc910d9a 0x36c400f86eb0313) (w 0x7e302853f0012 0x181400f86c90099 0x227a00fc53f0012 0x2a0c0c281ab156a)) (q (w 0xf3421785fd0446 0x3fc64884c50d92 0x9446a896b021a 0x14fc0048db10072) (w 0x14fc72a801f0da6 0x1c9c347877c809b 0xc2c3a78ef30ba6 0x1bdc26c84bf060a))) (q (q (w 0x192a182c5b30da6 0xdaa1bfc6690956 0x24d21b5c6cd0966 0x1ce2218c4c50616) (w 0x9943be839106d6 0x12cc1e380d10a1e 0x1b34250837f0862 0x2c5c11183050d8a)) (q (w 0x136402685b3117a 0x14fc369801f0dee 0x2d4c2558430803f 0x14b43c2896a809b) (w 0x36c401c8025077a 0x13424a83e7079e 0x14fc00f83e50942 0x3eca00fcc2b1fa2)))) (q (q (q (w 0x128412f84bf0616 0xf9402a84ab15b6 0x260463f85b31cd2 0x18140b68b530862) (w 0x37942278e1e809b 0x376c02682a7117a 0x1b4c2d986051cd2 0x13600f898118fe)) (q (w 0xa9c1e78a69113d 0x3b0401c86d30dd6 0xef41e6840b0846 0x3fc64884c50d92) (w 0x7c6d8804d1302 0x37c2068c8b30012 0x113422785f70dd6 0x2e1a0b6c6d30896))) (q (q (w 0x236c5ac8873037a 0xef4208816d113e 0x1b2425084c51eae 0x3440078c3b0202) (w 0x7c6d8898118fe 0x2b4c7f740d19166 0x5b6026801f0816 0x109c0428287179d)) (q (w 0xc2433a84850852 0x131449b84110616 0x16844b884bd1c72 0x1db40268db10da6) (w 0x15b400f898102da 0x3d5c2084085803e 0x21461d81010942 0x22cc00f80d102da)))))) (q (q (q (q (q (w 0x4041bb8ea8803f 0x7c0c480859876 0x7e4598db1009a 0x13625884bb1799) (w 0x7d2068c96b11c5 0x35d41ba82650606 0x16cc304866b0d1e 0x193c5e141019ad2)) (q (w 0x17dc3d6844b04be 0xc4260416d8cd2 0x1b2c36483131922 0x10444f6838302da) (w 0xc5c6d8851b11be 0x23843698609004a 0x3bca0b6cdd50ed6 0x98c17484a319ce))) (q (q (w 0x19a47c787ad001e 0x1b4c4518cad0822 0x182401c8025062e 0x19a408041898b66) (w 0x1bdc0b681891afe 0x1b4c3048dd50ed6 0x12aa080c5371b62 0x375c50b877d247e)) (q (w 0xc4a0b6c5b30c0a 0x324426080310506 0x19cc68f86c30d92 0x1b4c26c877d05de) (w 0x335c141418981fe 0x1443698031009a 0x5b420881890dd6 0x1504080877d1b62)))) (q (q (q (w 0x14dc2a180ff0a5e 0x1b3433c8cf2809b 0x1df402684c10d8a 0x10440c486d30dd6) (w 0x14bc2a0810102da 0x13629b854301fe 0xc4c0ba81791621 0x19e436286c70b9a)) (q (w 0x5b420881890da6 0x14bc2a080ff0202 0xc4a028c5370a86 0x1d6449b86c70b9a) (w 0x1b4c0288a830af6 0x104402686730312 0x150407f810102da 0x13629b85430a5e))) (q (q (w 0x23cc4778d6d11bd 0x1447fa88da80a3 0x24fc028c03901a2 0x5b4208804d11c2) (w 0x3fc29785410202 0x7c28d85370a86 0x12da00fc8b31b62 0x1c0c4b7404d8386)) (q (w 0x235427788d28203 0xb848778c8882db 0xdc471441898d6e 0x17bc87e81e7230e) (w 0x22ca0fac5b31ad2 0x1bb410f42239506 0xa0e256801e84c7 0xa1e15d81cb1fa9))))) (q (q (q (q (w 0x188c75f86511f85 0x2fcc47042a78506 0xe4700802485c3 0x147c5e88f7a85df) (w 0xc0e2c7858d08ce 0x17c4548305915a 0xbbc0388a8500ce 0x9401c82831ae2)) (q (w 0x19c02f830485df 0x4340a3847300e2 0x22a2182c8b3043e 0x434182830b956a) (w 0xc161418039004a 0xc141b5ce6b05c1 0x9410f82ef0dde 0x22cc141801f0072))) (q (q (w 0x22d402f8302843f 0x4342398ab5028e 0x2384735810d0616 0xa0c01c802517e6) (w 0x237c00f821f0dd2 0x22cc10f86ed1b4e 0x1bb469e421f803e 0x35cc5b986cb1e8e)) (q (w 0x61454186751afe 0x1a6c20885410122 0x3fc141801f0486 0x6ac01282e11166) (w 0xa0c10f81ad10e6 0xa1c73a421f8072 0x30e428f851d1246 0x15fc45980510a9e)))) (q (q (q (w 0xe401284c70506 0x4452028c6050e2e 0x19443f0875f0826 0x176c865868310ba) (w 0x238446d862308e6 0x152480242438506 0x235c0288243050f 0x11cc10f86050dd2)) (q (w 0x227c03888db0e32 0x14600f82830072 0xdaa10fc2631b4d 0x237c01280510c12) (w 0xa0c459801f043e 0x7d439740518072 0x45ec39e825f0efa 0x18341a689cb00c2))) (q (q (w 0xe410f80ff0da6 0x22cc00f82830afe 0x17cc00f405180a2 0x90e07f917a83eb) (w 0x16cc0f389d51afd 0x1b4c45989cb0506 0x1440fa42638c1a 0x1b2c548896480a3)) (q (w 0x18341418d7314e2 0x22cc1a686d31c8e 0x19ac121426384c6 0x98e459834d04c6) (w 0x1df2121c2ab0485 0xc3c1cc82e18772 0x35cc53886cb22f6 0xd344e582630486))))))))) (q (q (q (q (q (q (q (q (w 0x15fc45986d30c1a 0x2a0a121c0510506 0x15fc187839905c2 0xa0c6b986cb00a2) (w 0x2382131c8b31ad6 0x71c0cd82a70eb2 0x22cc369831309f6 0x1b0c6bf824300a2)) (q (w 0x66e1418d730d96 0x2a0c1dc8f8911c1 0x237c0388e010336 0x1bb444f88db11ae) (w 0x3fc10f896b04c6 0x7c4598d7f09d6 0x90c028839f0506 0x33e20cdc0250072))) (q (q (w 0x236c46b88df08e6 0xa9e0c3841084c7 0x98a170c9750d36 0x1944141801f043e) (w 0x3fc17042639166 0x19cc45982ab1506 0x7d2170c19b00a2 0x478c0fb8325021a)) (q (w 0xaac13185b305c2 0x1441cf86d30336 0x237a0cdc0250072 0x3932170c54f1246) (w 0xe540c38a91222a 0xb8447080ff12ea 0x98c275821f12d6 0x66c30286e90dde)))) (q (q (q (w 0xa0c00f88b30da6 0xe41218051073e 0x3a242bc80d0803f 0x1441cf857f1166) (w 0xd4401280390486 0xa0c65c85470e7a 0x153c744401f803e 0xe7c00f88e103ea)) (q (w 0xa0c01c802500a2 0xbc40b788d2803f 0x14601c8139003e 0x16cc004886f13e1) (w 0x146275805081a3 0xbc40b7871b11a5 0x14401c8139003e 0x40e414491e280a3))) (q (q (w 0x82a07fc5db03ee 0x37c781416f997e 0xb641bc8322830f 0x13ac49f89c28337) (w 0x38ec00741f5893e 0x127c2758c9101d6 0x26dc66a421f83ea 0xd4c70d800f019e)) (q (w 0x16cc3028b53166a 0x13ac24f81f5043e 0xe409c8025062e 0x39ca067c01f05e2) (w 0x33c46941f583ee 0x17c5de8daa819f 0x43416c81470286 0x33c2ed834b043f))))) (q (q (q (q (w 0x90e00f80250072 0x7e43ef87311f21 0x98e16c810d0646 0x2d64345841d0789) (w 0xa0e0d882bd08ee 0x1c64332903f1045 0x287c24b828308e6 0x1efc42e88311016)) (q (w 0x2ef43c4878f0f06 0xb646ff8b230742 0x3e4406f80dd00e2 0x1f74053428384b6) (w 0x241c1418262814f 0xe401285db05b2 0xa0e121801f019e 0x18145f98061113d))) (q (q (w 0xe406780250506 0x3f1c47042e191ae 0xc0e01a8ec885df 0x69a177c6d305dd) (w 0x14c02782ab10e2 0x2c5c8f185f91d92 0x227c177873d144e 0x131c16c86d311aa)) (q (w 0x33c00f8025021a 0x235c30285b30072 0x6ac340828305c2 0x299c030404f8486) (w 0xa0e067801f0072 0x376c4708c53009d 0xc0c07f42ab89ea 0x33c26386d303ee)))) (q (q (q (w 0xaac1c383850646 0xa0c46a84f51bb6 0x94086801f05b2 0x13c01c80cf0d02) (w 0x1b4c27a8a0481ff 0xe409c8025062e 0xaae07f801f05e2 0x228c13f858302bd)) (q (w 0xe400f80ff0556 0x3fe0278243019e 0x13c61683bd1321 0x235407f85ad0d92) (w 0x3fe027889f0506 0x1342d28ee50d21 0x57e306889e809b 0x37434940ff81fe))) (q (q (w 0x241c0c38f03070a 0x13c07f8bf11442 0x7c012803905b2 0x73c06e819a809f) (w 0x53a07fcf03030e 0x3444f88fb5001a 0x13c46f40d1a47e 0x14446f404f80a2)) (q (w 0x23f40c38594829f 0x176c5f986090c0a 0x153c027810d05b2 0x9401c801f019e) (w 0xe1c89b8720830f 0x61c0af8bf28487 0x61e0678039004a 0x98e16c890704c5)))))) (q (q (q (q (q (w 0x241c4f387310fbd 0x61c33d427f85b2 0x61e02788db11c2 0x18140af80ff11f9) (w 0xb640c380ff8c12 0xe4067810d003e 0x57e0a7804f004a 0x43400f82d901fd)) (q (w 0x33c0a7804f004a 0x216c45440ff8072 0x7c0af873d00c2 0x53c0678039004a) (w 0x3446bf414f809e 0x1b4c0a788fd0b66 0x131c02882f1062e 0x9400f80ff009e))) (q (q (w 0x57c39e803900c2 0xd4c6b74051819e 0x4e418b806100a2 0x1cf4012801f05e2) (w 0x14601c80cf02be 0x7c3b58fff060d 0xe4067815f004a 0x7c7e388f2803f)) (q (w 0x13c36980ff00a2 0xd34459401f82be 0xe629b8cd4804b 0x13e253812b09c1) (w 0x14625285710a31 0x3992030c4ab0979 0x33e00f86d10abe 0x346311862912d9)))) (q (q (q (w 0x22ca07fc54113c9 0x327c82a414f8572 0x61e079905a82bf 0x46fa141cbf71165) (w 0x1b1426042ab8af6 0x19c06f81448573 0xbbe4c688b285c3 0x20d2181cf711ad9)) (q (w 0x2a8c81e85550746 0x1bf479d8b41178a 0x196c6368688860b 0x2dc0258a76860f) (w 0xc2e78b808f157e 0x20dc1e48e5f0821 0xd360da89b90116 0x22ca1a8c7011ed9))) (q (q (w 0x158c63a436b923e 0xdd624189d686e3 0x39ba1bccccd1165 0x2a54459437f9e16) (w 0x6a40b581a68723 0x103c2b78d1a82d7 0xba617488b28733 0x90a1f2c3491a85)) (q (w 0x3c2c6c8440f8d6e 0x10a63b58dc4884f 0x3a1a218c63d16c5 0x31ac344444d876e) (w 0x314c61444678cb6 0x1bf4576838505b6 0x129e1ea87d8890b 0x18aa258c2711735))))) (q (q (q (q (w 0x11b420044b388e6 0xe5445944b794da 0x7ae0f588b2872b 0x22ca0efc1df1165) (w 0xcec45943118622 0xc3e18788b28677 0x22ca1a1c3431165 0xc5445943138626)) (q (w 0x3ee07d88b2862b 0x22ca074c0e91165 0x3d445940e581ca 0xc2618488b281eb) (w 0x22ca0f2c1e51165 0xd04459433f867e 0xb9617288b28683 0x22ca180c3011165))) (q (q (w 0xe3c45942e785ce 0x79e0f388b2871f 0xd6a0f6c1ed1165 0xbc41a9435b85e2) (w 0xd5e178835686a7 0x7c21aac2f106a9 0xbc41ce41f185e2 0xe5e1cb88b2873b)) (q (w 0x22ca25dca731165 0x28e445944d99526 0x13ee53d88b289c3 0x22ca06bc2f101ad) (w 0x2c1c459437d86fa 0x14665bf88b28a1f 0x22ca296ca911165 0x2e4c459452f9432)))) (q (q (q (w 0x156659d88b28a7f 0x22ca2b7cb7d1165 0x36445945a5985e 0x175e5f288b281b3) (w 0x22ca2f6c79b1165 0x124445945ef98c6 0x17ce64a88b28923 0x22ca300ccf31165)) (q (w 0x36b44594605976a 0x18366ce88b28c13 0x22ca323ca331165 0x3a14459464b9356) (w 0x199673188b28c9f 0x22ca33dce571165 0x2e34459467d934e 0x1a4683c88b28d1f))) (q (q (w 0x22ca349cb2b1165 0x1a5c45946aba182 0x1b4e4c288b28d2f 0x22ca375cc171165) (w 0x3ddc45946ef934a 0x3c607888b28deb 0x22ca38ac90d1165 0x2d5445944938926)) (q (w 0xdce17883728e37 0x22ca393cbcd1165 0x33445945fb8bf6 0x1cbe73488b2819b) (w 0x22ca385c70b1165 0x191445945178a2e 0xe2e1c588b28c8b 0x22ca254c4a91165))))))) (q (q (q (q (q (q (w 0x358c459473199ae 0x1ce675488b28e67 0x22ca3a7cfbb1165 0x218c45947519d16) (w 0xb601688b28eb7 0x3cf23b0cb771165 0x12e445942f185e2 0x90612088b28973)) (q (w 0x22ca3cdcd691165 0xe04459434f869e 0x13c627888b28703 0x22ca0bdc17b1165) (w 0x214459437b86f6 0x1eb661588b2810b 0x25ba3dbc4870181 0x1bf43a38923088a))) (q (q (w 0x10ec6e183fe8fb3 0x216e60481448fbb 0x24ba431c1c905fd 0x37c91c486b8742) (w 0xd7c635902a90df 0x3f947b986852042 0x1bf481e8b41178a 0x1d8c775875e90e3)) (q (w 0xb9c36748a18db2 0x2c6437548a38e22 0xe3c18948a58446 0x127c030438f85ce) (w 0x15bc2ea406189d2 0x22b627b8caa9153 0x88a459c6db1839 0x251a0bdc17b0992)))) (q (q (q (w 0x6dc79744c981ee 0x39845f384d6916b 0x8043d28f64917b 0xc1675f83048f4b) (w 0x2f12486cec5063d 0x9b47f2491f9cea 0x9b60e48387046e 0x2d8c7e08df91e69)) (q (w 0x1e247a48822925f 0x23aa49ac0df0276 0x21022b0c8f70ac2 0x158446a88c12052) (w 0x251e01e88de927f 0x24e249fc3a3127e 0xc5c4d84965819a 0x3f4544821a92d7))) (q (q (w 0x127c58e85371a22 0x13a4688497189d2 0x404402f8f0492ef 0x295c1d183a12072) (w 0x3f0446f8c11129a 0x8b42ed88c112ee 0x172c1e78b650206 0x25ac4b888e10dbe)) (q (w 0x168a4b5c6df16ca 0x51c0d589719fe2 0x1d6c4b5889f00e2 0x377c08183cf1a4e) (w 0x2c742b38b650b96 0x1d6e36f849f09d2 0x24324b5c6c10621 0x43e459b490d8402))))) (q (q (q (q (w 0x42624bbc90d073e 0x18846ba49818392 0x263620f8630930b 0xd3a4ceccbd0ea5) (w 0x17324d2ca2512d6 0x32424d2c9a50d7e 0xa7c35149a78946 0x1dac1a749ab9542)) (q (w 0xa5414c8a0c9367 0x270e15a8689136f 0x26324e5c2e91589 0x9648049025039e) (w 0x27563588720931b 0x10424ebc2b52241 0x390444b49e39512 0x222c0d6887493e3))) (q (q (w 0x104243ac9f1007a 0x14c442488b8942 0x296c4c487a8910b 0x1ea62a7810d1d9e) (w 0x4343d2498981be 0x281635e8c068f4b 0xc4a402cc7d1009 0x2c2c2684a1194e2)) (q (w 0x13462a6865507b6 0x36ea249c3430925 0xe0c1544a198ede 0x134c08683a4944f) (w 0x28045fa8497100e 0xe540f58312900f 0x28a60f6831283d7 0x38e332808b01c5)))) (q (q (q (w 0xb2519c9b70e8d 0xb63718341024e 0x211251bc54119d5 0x29e251ccac70a8e) (w 0x14dc3d64a67a032 0x29ce3b2863294d7 0x13623a8c6d70ea1 0x14fc297826503da)) (q (w 0x205c6fa44d98686 0x119c799904c8a7f 0x37048c04a778ca6 0x29e636284dd0b42) (w 0xa2e635828b2099 0x315253dc01f1bb1 0x4246528325040a 0x283401f894c840b))) (q (q (w 0x14fe3f0853e94fb 0x396253fcddd1045 0x15ac9214a8384e6 0x2a26227922c950b) (w 0x1d0439b842b1a65 0xf544bb442b8a6a 0xddc42787608e6f 0xdde3a780f90c12)) (q (w 0xd323a0c3a31465 0x11ec6e4434d81fa 0x1554221447b9046 0x18ca221c43b0cba) (w 0x29c477787618efe 0x22fe45f87229467 0x254237ac6f5113d 0x3ae42b2832d126e)))))) (q (q (q (q (q (w 0x338a49bc76d09de 0x3ae449b832d1836 0xe7249bc01f09de 0x4243c1436f86de) (w 0x30447254109820a 0x46342fe49518746 0x1043d84a8d8bf2 0x18144cb8390951f)) (q (w 0x95612a889e8c0b 0xc420f3c1e7113d 0x21f24cbc0e505d2 0x357c375487d88e6) (w 0xc3a548cb130cca 0x467c44f4a938d8e 0x155421d8f12952b 0x1e603c889e953f))) (q (q (w 0x13cc00f811b1a9d 0x8042a78b328237 0x22fe45f89e69543 0x227a456c0f31159) (w 0x1334917425184a2 0x202c52b846518e2 0x111c3c181c51386 0xb6459181cd039e)) (q (w 0x7161c284970932 0x6c25b8bdb07f9 0x32343d187e300d2 0x323c1c281c51332) (w 0x2c8c3578499092e 0x333a034c2d9120e 0x8bc35c86fd129e 0x1f94790882910ce)))) (q (q (q (w 0x73416c84470fbe 0x13fc85141c5839e 0x279c39188770c52 0xe143809025143e) (w 0x8ea50fc2d91646 0x270c0fc82b507ea 0x241c1ea8a1f038a 0x73c0e6806905b2)) (q (w 0xf3c0fb8fac838b 0x17de08685f70bf2 0xc940fac3cf03e9 0x17dc502839f1f7e) (w 0x287e36c8667021a 0x249a3fdc35f0ff5 0x24fc8974aa7888a 0x2ace2398f289563))) (q (q (w 0x2b7a562c629183d 0x2b2e53e8ac78032 0x6362bd89b90319 0x3942569c3431b31) (w 0x2b661a080f909ee 0x67a56dc0911739 0xf4454f4add813a 0x2b7e01e88c2953f)) (q (w 0x3842574c3cf1219 0x36c6274aef8ede 0x146389805095eb 0x3782067c76d019d) (w 0x1b742264afb8aee 0x2bfe00f8f96889b 0x3c62077c1bf01dd 0x3f410d4b058ede))))) (q (q (q (q (w 0xe6636d83988437 0x37f2542c1bd1509 0x19ac7474b07803e 0xf9636b83e49617) (w 0x1da2059c01f0165 0x6d411847698cbe 0x1360e1804c8463 0x2282145c28f0515)) (q (w 0x1b6454648a1803e 0x63607e818c951b 0x34d22fac6d90be9 0x6fc2714b0f8d7e) (w 0x5ee0da817a89c7 0x26aa452c1b51149 0xf6c22147678ece 0x110e0e6844687b7))) (q (q (w 0x206a223c6bb14f1 0x101c752481b8b5e 0x185630a889e9357 0x227a164c2c9113d) (w 0x78444f42cb8596 0x77e0ef889e83c3 0x227a309c613113d 0x181c44f46118c22)) (q (w 0x182e305889e8c0f 0x227a1a3c347113d 0xb1444f42cf859e 0xb0e161889e858b) (w 0x227a123c247113d 0x1fc44f40818102 0x1f603e889e80ff 0x227a03bc077113d)))) (q (q (q (w 0xd1444f41e583ca 0xcfe19f889e868b 0x227a109c213113d 0x85c44f4215842a) (w 0x87610e889e842f 0x227a0f1c1e3113d 0x91444f41e983d2 0x86610c889e848b)) (q (w 0x227a012c025113d 0x92c44f424d849a 0x94e129889e8497 0x89a127c24f113d) (w 0x8b41144227845a 0x7ce11681f28453 0xd620f8c22d03e1 0x8b430f4359845a))) (q (q (w 0x1876116861c8c3f 0xd6a30cc22d0c31 0x8b41a9435b845a 0x8b6116835486a7) (w 0x2c9a1aac6810bb1 0x26047f245d981b6 0x79c2ea489f870e 0x2c4607989dc94f3)) (q (w 0x230458bc219001d 0x31606287a29633 0x3a3258dc9b722f9 0x3c844db854d18ba) (w 0x3f3c7c989070d5a 0xf5461e8201166e 0x1e8a593c2d916c2 0xa8c1134b2b9fda)))))))) (q (q (q (q (q (q (q (w 0xb941a0871a844f 0x26ce36889b2965b 0x3e14804803f2025 0x1c40e78a21112a) (w 0x326409d8c5e9677 0x8e42dd8f2c967f 0x1b447594b47847a 0x125c8338866969b)) (q (w 0x3c2c1ea88470e56 0x2d3e80a8ff88e57 0x31f41058441100d 0x3e245ee8ebf14b6) (w 0x2e92220c6fd0a9e 0x3d42403c2cf0386 0x2d4e02183d505c2 0x2d56567860b049d))) (q (q (w 0x3a5acc1e3049d 0x2d761a2807f1c3a 0x3025afc63b1ae9 0x2d8e04682c900fa) (w 0x27aa3dbc2cf0f6d 0x3ec0f549eb8dbe 0x19d445041eb8d8e 0xe548a94b658772)) (q (w 0x3ec0c58975032a 0x1cc433c86ea832b 0x1a925b4c0fb0676 0x7c46c4b6b8c22) (w 0xb2c162826496db 0xdc6277837096df 0x25b25b9c8131c25 0xeec411881308ca)))) (q (q (q (w 0x2dde033805f1b22 0x4343c285e114ad 0x16dc4144b798d66 0xac24a83cd0d72) (w 0x61425f87df085e 0x3a1e6c383070a 0x119441141238246 0x3e34200878908da)) (q (w 0x36c06e84c5077a 0x10be1708071028a 0x406f88690909 0x1b2c34a4b7d870a) (w 0x40c1998339073e 0xca63708acf0652 0x402417d801903b5 0x1f243ed838505b6))) (q (q (w 0x2c846e3861a8d2b 0x236230dc6e3093e 0xfc0414b7f8eb6 0x14240a282dd1f9a) (w 0x288403881cf1e06 0xec02081448107 0x15041e384c48077 0x186e093861a970f)) (q (w 0x1b3425183e5001d 0x1ad44fb8c6887cb 0x80459b8c3d0ca2 0x36c19880f88947) (w 0xaa2198c2a91692 0x298a4fbc9e701b6 0x7a630385b303d2 0x3fa531c3cb15f9))))) (q (q (q (q (w 0x69a07fccb7078e 0x146259bc4df1e2e 0x107c79f4b8d8796 0x3e44d286f89727) (w 0x19ea4d2ca25069e 0x79418a4b9983ce 0x184c5cc40f581ea 0x1d3c1f285cc9733)) (q (w 0x2b6a1f2c75101f2 0x127c6a64751890e 0x2e960258b209737 0x1b5400f849f1a7d) (w 0x8e01380229753 0x2d72013c0471749 0x79c1884047959e 0x2d763d9849105d2))) (q (q (w 0x8ae12a822b04a1 0xccc19c859904a5 0xccc10982648b33 0xbae4d683af05d6) (w 0x2c5a5d2c2cb04a9 0x25f64be897b05da 0x2872323c1e70c8d 0x287615a8d2d052a)) (q (w 0x2ed600e801b1331 0x188c5bd902518b5 0x279c1c284429787 0xe140cc44439332) (w 0x135421f84d28333 0x18ac5c88682887f 0x2f4674090d4979b 0x1fc1228997001d)))) (q (q (q (w 0x340c78d424580f2 0x7dc63d85d497af 0x2f6e77a85b30c06 0x2f96567860718a1) (w 0x23c5f3c07719e9 0x16641284be98592 0x2d3630a8b4c97eb 0xa7e19a829f0499)) (q (w 0x258c5a0905913f9 0x1bf42d78b310e8e 0x18bc0ea85c292c7 0x1e5e2a7879693fb) (w 0x9525fbc3ed1165 0x854024826503be 0x25dc2a38fce8093 0x12ac2a08836980f))) (q (q (w 0x301e1ea8c06981f 0x305e305821722b5 0x7c25efc56317bd 0x334c71841f18062) (w 0x1caa60dc6db0aca 0x33fc3c883ff0e52 0x1e462d783d50fae 0xa72350c6030d41)) (q (w 0x2e7e3338b9f148e 0x30764849091119d 0x172c3af84551835 0x11562b2849f09d2) (w 0x19f425f8dcf1a49 0x126024824c8cfb 0x149e293855f0b4d 0x1adc24b886f1b0d)))))) (q (q (q (q (q (w 0x14ac8af455f9232 0x78e0f18b5e8a57 0xac405f830d016d 0x169e3288e990d12) (w 0x1e45afc07f001d 0x16640f08b169857 0x2c5e1768c2a8b33 0x138225dc1df0975)) (q (w 0x12a2072c11901ca 0x46619f8219026a 0x4d619f83970975 0x15e41db81330631) (w 0xe5e135905e8633 0x92c12981e70c2d 0x12ee0ef80f08953 0x463c2d38103065d))) (q (q (w 0xc2c4ba432f8ec6 0x30be03e80888c2f 0x236c3b1918f0b4e 0x348426e47638db6) (w 0x1d743af86c51c16 0x38ac20844dd8db6 0x140628090689867 0xb140248b5f04a9)) (q (w 0x184407980f1071e 0x1260f387b3132e 0x2fc048809f0821 0x3a1c208409f817a) (w 0x104205ec76f1432 0xa547ae40f18146 0x1ecc25d86ea96bf 0x30ee0fb824c8977)))) (q (q (q (w 0x2662626c06316ad 0x2ed45fe80150026 0xffc536837e989f 0xf5423984d11f46) (w 0xb240fb824a86ff 0x92e1cf8975141a 0x104262ccf5b0285 0x318e0dc8e170556)) (q (w 0x2be25d2c1df1749 0x267c3424af98b5a 0xe1c38e8d0f1fba 0x2eec80482f901be) (w 0x3f4a342c2d91332 0x279c4cc8199070e 0x2e7c4588ba08e3b 0x1dbc2b28db30d86))) (q (q (w 0x11cc8c14c6597a6 0x45c6154c6d989e 0xb24060411782b6 0x32ea639c1b5011e) (w 0x1b0c7934c798db2 0x94a63dc6d9182e 0x31fe30582c5042e 0x16cc06685f71189)) (q (w 0x1dc098909a991f 0xbca64ac3e7043a 0xf5c02d42f38592 0x1f4c8458788993f) (w 0x2fb47bd89fa9957 0x76c8718a2a995b 0x279c0cc87cd04de 0x2a5c43b878f1332))))) (q (q (q (q (w 0x57c5e1871c90ef 0x8cc845894d01c2 0x2fd2070c7a70fa6 0x3144546804b00a6) (w 0x2b3c36c85b30c0e 0x31e45b78a429787 0x1b642b68acd1796 0x1dbc5e9860b0cce)) (q (w 0x28416182ae9487 0x2f2e33a82170772 0x3dfa628c42d1c41 0x31e612f83b523b2) (w 0x1d72658c2032451 0xe7c08183cf1d6a 0x1b6c7c98f9b12ee 0x32e61cb8c5c92ef))) (q (q (w 0x17d64bd86cd0be9 0x230418cc7810631 0x4cc36385f49977 0x228c13245f59996) (w 0x3ec5d383129147 0xe561ca8a28974f 0x42409e87c703b9 0x424c51f409b8136)) (q (w 0x842514ca1d0c46 0x33062398f33050e 0x1e342d883510f05 0xad40e683c51016) (w 0x33045108af30472 0xf54239862b00e2 0x1a1c5e6435187ae 0xd4431490250d0f)))) (q (q (q (w 0x293c5ea871907aa 0x110a660c47300e2 0x110e16c8b230f46 0x2fba117c22f1459) (w 0x7bc20e894f0932 0x4234644871903f2 0x2f543158a2b0d16 0x3e44038870d15e6)) (q (w 0x7be086850d08e6 0x12668498f710e3d 0xfdc03781af0b1d 0x253e1db88ce87ef) (w 0x89e77a88fb044d 0x241a591c3b91149 0x9cc38f4bef85b2 0x1c3c20842738e46))) (q (q (w 0x1b6c3b78a190eba 0x216c3ef470f8aca 0x58448e80c090b7 0x2542438707013a) (w 0x1e2c0d38bb10346 0x2560da811f18c6 0x30ca060c11f18c5 0x104203dc0e300f6)) (q (w 0x199c3b78bd30d42 0x28d41f182308347 0x1c2424f86db0cf2 0x30d419746a18a86) (w 0x148a383c473073e 0x139c41c83cf082e 0x1c1c4a681031812 0x211427f806d10e6))))))) (q (q (q (q (q (w 0x1c5c24f88b91482 0x236c46a8c4f08e6 0x37ba383c6db0e12 0x10441dc89750c92) (w 0x21cc34d86a10ec6 0x1c2438381ab035a 0x235446d84731112 0x1cf464e89531182)) (q (w 0x16b418086ce8d43 0x156c2f98d530952 0xac4310841f0e76 0x1b943288f5f0d06) (w 0xac627f851b08e6 0xf3c1fa8a591165 0x1fac4cf82be8603 0x14bc1338d911336))) (q (q (w 0xe7c1dc89751846 0x16403682b118d2 0x27ec5208547108a 0x127c36d84c70e7a) (w 0x1e0446086a10e12 0x236c23988d90dca 0xac64a9888911aa 0x29c42a18b230ec5)) (q (w 0x6ac0d68c9d10e6 0x235444484730562 0x1e0438486a111b6 0xac64a9873d0dca) (w 0x156c67d83bd0bd9 0x25d41648abe8953 0x1d743ac80a3089e 0x1f4007444f9bf6)))) (q (q (q (w 0x92c3af45f380ee 0x30d434285a7038e 0xd5c35088df17da 0x230446c82b10dca) (w 0x21cc02c8a4109fe 0x27ec2a3884500da 0x236c23986db093e 0x92e4a9888911aa)) (q (w 0x283c46f8bed0951 0x151c27f851b0496 0x131c39e89fb1482 0x235446d82b10db6) (w 0x169c61781a68497 0x236c239875f1d32 0x25340ca44a991aa 0xc2c45981030112))) (q (q (w 0x12a41cf89750592 0x6ac0d68c9d10e6 0x235446088890496 0x6564a9873d0562) (w 0x92e27683450c35 0x21cc1db81b5065d 0x127c36d884500da 0x222446a88db08e6)) (q (w 0xedc3b142b19c6e 0xac40d581ad10e6 0x235446d84730e12 0x32ec0ca8e371112) (w 0x32740ca83170dca 0x282473641958e7a 0xac636d8ced1916 0x1dc03e89bf02f9))))) (q (q (q (q (w 0xb3c71585410122 0x3c0488be682fb 0x2222197c34d0822 0x184412744a992a6) (w 0xc043ca45a783ce 0x51c0a48845046a 0xcba11ac49f0db6 0x112c8084301836a)) (q (w 0x127c60d86db0b96 0x36920cac19509d2 0x13b402b8dd114be 0x1b6c6f34057893e) (w 0x6b4918461b893e 0x10b44398af50d0b 0x3c9c51a8def0462 0x186c384849f13c6))) (q (q (w 0x230230dca5f032a 0x139c1cf8103129a 0x186c33983e11142 0x15c444849f0db6) (w 0x31b202bc8d5032a 0x186e6118a0d14fa 0x188c46b86070175 0x1b0c32886730d06)) (q (w 0x186c1cf80b31142 0x176c23988df16ca 0x23040ca88db0177 0x235402b89531112) (w 0xe7c0fb80ae80af 0x139c081894d14ae 0x127c36d867307c2 0x3dc474b89608d43)))) (q (q (w 0x1eec34d821a8e0f 0x65424f84e9163a 0xbb4007405780ae 0x324c27390a707ce) (w 0x1042176cacf0db6 0x3f441b83c90d36 0x3c32481668e77 0xed41d783e71bde)) (q (w 0x1b6c64982ed09ce 0x59e52f8709093e 0x59a176cd9107f9 0x15c0ca8a5f0e76) (w 0x59e02b86e50632 0x363218cc43d0b1d 0x65424f816707c2 0x15e02b902900ae))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,8523427206779501207699),(11,31133049948863736154619920),(15,2040039),(16,7674638256168252850309),(17,118761685328005),(18,136901613223976),(19,1108004270018470023),(22,118209782161460),(23,7969880749585170899077),(27,47832446869511),(28,15101264019),(29,39034340671495),(30,16979533911),(35,69823399006939383589814312),(36,1085493414545752104),(38,9445881507354093748369),(39,1108007568621101203),(40,120960977658043),(43,77077876437505313369137192),(45,62127104729095),(46,391835709717291015),(48,8449622216636043550926),(50,238713322386694149),(52,309519165185856479833627107352),(53,314470623701919972427928248345),(57,4649043430118823223321),(59,79723788034088),(60,84121834545192),(61,5172611201923062654970348990144564),(62,79723788017704),(63,84121834528808),(64,84122371432488),(65,30527369432344319551021076),(66,990910677626429492),(67,247720521641435143),(68,14429642884),(73,463918594536169494),(74,77077913330979721054462097),(75,1080990362929733719),(76,360325355799781397),(77,247604632505741808273891450901),(79,65894131807253458274287751),(82,74357719596926305678991495),(83,3689754181594427990020),(85,549710667369788644338594611334),(87,631423777755140872551546732710),(89,77078319285472674971369662),(92,42374010715946587046437488984683856004),(93,2843688057320036421347132036589116074171367449),(94,9408947495606456778942),(96,9408758316381741719697),(98,373811964620619780),(99,1035875746742345753),(102,127008962437172),(103,1148554810285105371),(104,11954053171846933250118),(105,4503224827778176744072825418137734),(106,1085494519158989007),(107,100067571884085),(108,14429610036),(112,4426869444992736445571013873323709903138914308),(113,77077913263409231419187252),(114,9076626847212118368308),(116,10000425012),(118,1080947483116642342),(119,972861642219069573),(120,119860458823823),(122,6936804518167793008680),(124,10268876852),(125,10000310324),(127,136904567414999),(128,38387933104204405648506956),(132,1751930493294796804),(137,9445881440274957656089),(139,65288783381669163702583336),(140,968374534258720808),(141,136903627317395),(145,824242854582960260),(154,1139511322648936488),(165,1040450275608486041),(167,115461875015732),(175,4169324483266855952406),(181,999903580948439182),(182,136903761068118),(183,14610393316862055637047),(189,9408839361381476212788),(190,8892253969422478352424),(192,1026939476390822036),(195,968375085693083798),(196,3209981195395692404740),(198,1148540510660558981),(199,139647976980504),(201,118761014722739),(202,77077876473537964987588648),(203,563003285842878496),(204,68723436593172),(205,309501634506904309066553769988),(209,9408924972111030395086),(226,20771479561849666661703930043701698584),(232,463926291520102405),(238,88255274414892394825711620),(239,95118829191208),(240,95118829854760),(241,1085494519158644776),(242,90718635196456),(243,125905154768936),(244,127008962027560),(245,138000320208948),(246,125905692565556),(247,20771479598993610828204317588674912281),(248,887303695665373225),(249,1026915284114505769),(250,9408924972660919164967),(258,18740600954530314533937159),(260,60480052191239),(261,69825297080375),(262,8191286718313780134033),(264,27204041017110589860069415),(265,100617059360808),(266,96218475716648),(267,127005338427432),(268,100616522227752),(269,119861264629893),(270,127004801294376),(271,30830818381368988665118745),(273,12685000756),(275,77077913371533558714646569),(276,1035923583015108649),(277,574473698252265853157117050920),(278,1116994424627699753),(279,2213857015964998377511),(280,120958896709766),(281,1787976884513071108),(282,631416523350866708587343839238),(287,1035927975692148761),(288,103365100068916),(289,563017027187785773),(290,8597011484801921089576),(291,128105521225768),(292,2555860942179922658157415312334866),(293,8486470652292165214248),(294,8560118009300832780328),(295,8560081975006121230376),(296,8560118003803140194344),(297,8560118009300832550952),(298,8560118009300698333224),(302,220455974060076),(304,14698610836),(305,37782141857665005685907481),(310,4686035973815725793318),(313,68727664771117),(314,15089828494601804316697),(317,9408879933364500881543),(319,309503145848709327832360493081),(321,846777896961876020),(322,138554371768461),(323,563003285842878544),(325,69825900978223),(329,30239925592079),(334,77078282337941882249027756),(335,4990047223805073543605530114949160),(336,1026877345728225321),(339,8043708262676581163156),(340,7969660041314437996604),(341,9408771827179080302737),(342,4685981958108659130390),(344,1148557009375445207),(348,138003206406292),(353,97318524297256),(354,132503030849576),(356,97318390079528),(357,132503030833192),(359,132503030603816),(360,77380587588826834210062496),(361,131956429430928),(362,1071984270166769830),(368,29138736037893),(369,508962289739964421),(370,12282388532),(371,12550823988),(372,12013690932),(373,9408668240540165390376),(374,1787967539536666642),(375,101708315557912),(376,5030572426814613989120105539313717),(377,7637731257221951586344),(384,65894390196787275189329960),(385,314474553079768623989408776268),(386,4686036006805437079607),(387,572019281391910959),(388,103916265185332),(389,8486398587000874860689),(390,1080995317242536077),(391,846777896961998900),(392,828760198978109492),(393,846774597487591476),(394,846777896022474804),(396,4575229423429523963936),(403,9076770979995937505430),(404,69822255308792517060386856),(407,539806844492081366047640395816),(408,7969682559312574849084),(409,855785096552431766),(411,454909196123938857),(413,101166680678452),(415,101717106917416),(416,101717107744820),(417,136901614297140),(418,101717107744808),(419,136901614297128),(421,391843406902722585),(422,118211325599877),(423,9445854497300932665396),(424,170159960773518849761650078395812123320345),(425,833265996822650921),(426,1117018609252900881),(427,1116994424628510773),(428,1116994424628510761),(429,1116994422614433833),(435,37782953708079925550268453),(436,1842001386330562566),(437,15101255732),(439,1135012122142801973),(440,9187564039927376830671),(441,76170443977821176980406325),(442,9335137992517187469517),(443,8302025743846857711668),(444,455615737116792050061920739380),(445,77077544414117043821928500),(446,1153058409375260724),(447,309521886228271399666941878297),(448,7969822186296535294004),(452,563009333827764284),(453,123709756219444),(455,102815344263220),(456,1121500773102043188),(457,42207877481547381159018757182532493448),(458,1031422182813761588),(459,62127776178221),(460,1148544363515281623),(462,1135011022429847605),(467,174830805049398),(468,787367950760942625581515055150),(469,4501460462632102674469),(471,140200551833772),(472,16980049972),(477,224851335888900),(480,38388006958739093010702380),(486,20098056261950449128321303060289080939612907880492),(493,572025879065714767),(494,37783101291044112863518745),(497,9076798001593970188423),(498,9187451426842451410996),(500,16980574295),(504,9408884439712303341743),(507,87046238094972701852762121),(516,224306412503116),(519,563017029201076269),(523,6241755206),(524,69827377602630),(528,141295700902000),(530,75264487717094423864729809),(531,1787985682753593353),(532,1148554810352066750),(533,9445872501804441993404),(535,4462664937055813987436001000366102),(536,1139543211977056444),(537,572025878931587117),(538,8892321549808993599661),(541,69827377635407),(543,47834259382294),(544,314474553042879639991171342361),(545,2535516618647980040922327681220612),(547,5192918373956085552022920720220375),(548,4058707082415199346702),(550,140754602909879),(551,42540468498610616544949474973264781352),(552,7637744768020833730696),(554,77380661402825826324111550),(557,932349587209011350),(558,9408807865323961450646),(563,572024230469304367),(564,572024229395554336),(568,508967237811183693),(572,508966138030661649),(573,277328795487595776311523065872),(578,314474553079579449162203340806),(582,463918594938707993),(584,125358822285364),(585,1148557009911996468),(588,309521886228293917115322826823),(590,1751949738842415122),(593,631424986090592553798444965929),(595,572013783363805209),(596,17114521624),(597,125908712800453),(598,16711884896),(599,51682885427207),(600,4685981958108189401125),(601,563012082338209833),(603,563017031214538760),(604,70126147123818736689381428),(605,1148513572759175208),(612,1031445275443667077),(616,508963389251969103),(620,626472924587502940611713089588),(621,136904297594904),(622,77380661330763833635692734),(623,999917878962077846),(624,9076626847211917049908),(625,7969682573058819375249),(626,123709823795353),(632,9408839364679943987252),(637,1121496923536261172),(640,53882311630898),(641,1085487370991141009),(642,432396696753373211),(644,55528894136325),(646,53332421566486),(647,140200014716980),(648,1085494518219399313),(649,1085494519159013582),(650,5192928279894509769247105644683286),(651,9335083923479846879284),(652,118210654576692),(658,4169419075903608242180),(659,9445881507354026573984),(660,9445872500154771898583),(661,9445746398265492471968),(662,828760199582089268),(663,139100905914420),(664,16980336855),(668,5963711797206095015914076960366596),(669,123709890969806),(671,30830929201459865328386116),(674,1153060609606852813),(684,65288783462737805420044340),(685,4649007398023202455628),(687,255044061059634071796221026329),(688,1134975282261442614),(695,1022418281489924148),(714,38387527302855832113430532),(715,5192923325414011229632064122232981),(716,40878466845031459475914359228731555880),(719,490926998093725742),(722,139102718148660),(723,72846230033291969760231464),(728,213861857525859),(733,68726255132717),(736,69219342092158518741434516),(738,9335092936727154057366),(740,1139547610292166844),(741,1108009218291196102),(742,1049457474527338644),(747,8117540254073347932212),(748,66494130186100789196529668),(754,1040435979809603719),(757,56629546967087),(758,120960709066804),(759,8412706204990915739700),(760,7969556451925133008937),(761,80274080735272),(762,77077544396111991228793015),(763,609138438975003871652071530521),(765,990907379897016372),(767,68726255362056),(768,101167016558644),(770,1121500773101895732),(771,128108608659496),(772,1013430876531531828),(773,132506789404712),(774,1031425481684066356),(776,132506789388328),(777,136904835899432),(778,136905372803112),(779,77077507399027857300914321),(780,1080992019110461481),(781,279805280065843718887833927705),(782,1117024664621465641),(783,1117024664621449257),(787,572019281996062765),(789,563012081197359145),(793,17181941812),(794,37480722248671019093557292),(796,596756318056275521535634677900),(801,648580471500079129),(802,8449455563653923258420),(803,8449437548705657290792),(805,120960708714548),(807,136901479923764),(818,1148550408010080308),(823,9445881516150320775343),(828,1148555360443424943),(829,1121523861571182644),(830,8302007726151356694580),(831,5152328798668263857952305454391436),(834,53327991832593),(835,20937876514619975096159613612529623048),(838,1787958190802116614),(839,1031424930250530868),(840,747680009971744820),(841,55616048501530842670792756),(842,118781573913544846685339688),(843,77077913330979720786182196),(844,136904298913945),(845,2089179),(846,140204713058535),(848,77077544396111992368586805),(851,1143976434672115799),(852,572019281996030039),(853,69272856854552),(873,77075810226494035533922327),(883,13429734148748914237484),(885,140199410892852),(887,103366442246196),(890,1031427681042202664),(899,2535538912147710571716303238086702),(901,8449626711987856973876),(902,47832447131655),(903,9408924968811555815614),(906,1044961019980455988),(908,53332153065480),(909,846777896962039860),(910,309515234996215998633901981700),(915,70427898931851280142991412),(916,56630687965263),(917,2555860939762476887834575279169540),(918,250091091976681944363867111428),(919,8560320698770512724020),(920,1130504672546816052),(921,139102650925108),(922,74355948493304302285168775),(923,77380661294669607016521769),(924,950360687451996212),(927,4685981960860659458085),(928,572024226576769071),(933,572019281593229374),(934,309514329740850451647054479385),(935,100616321048628),(936,8892253969422276952199),(937,37782510954677715259981856),(938,88859811125191751070040070),(939,69827377741871),(941,127008694263833),(943,1153061708313116862),(944,9372085536505726763060),(947,631425893670518148126872502461),(948,572013784303329327),(961,213856219611140),(962,391858252256043033),(963,216055242866692),(964,218254266122244),(965,1148539963320828054),(966,213858904293420),(967,222652312633348),(968,311998672964313385240023711769),(969,999903583431557262),(971,4685936918815997894663),(972,122604070346814),(973,1085494519158644788),(974,53330877554705),(975,454917444944371744),(976,1837521980321570894),(977,108097937136992260),(978,4685936913316292403225),(979,3252501),(980,38386973832958182785490948),(981,3186967),(982,120960776290356),(983,3252503),(984,3173083187703512612868),(985,101715093651496),(986,33853944789827131569438764),(987,72845344517507293060857896),(993,3318049),(994,3350817),(996,3219749),(997,3252517),(999,3350821),(1001,3252519),(1002,136901614051368),(1003,3800470679780029833225),(1004,38388006891177951707627582),(1005,216057927548972),(1006,69827377618952),(1007,217707194990636),(1008,216060075294796),(1009,222105241501740),(1010,224854020571180),(1014,4990007617582793082260203461935129),(1016,3350833),(1017,220458121805900),(1019,508963389520404559),(1020,572024229395554366),(1021,69826370838587),(1026,2576175541549400078894363406999606),(1027,8892344033168151609384),(1028,8560329682882506645654),(1030,3219781),(1031,3252549),(1032,3318085),(1034,3187015),(1036,3252551),(1037,463926289104052231),(1039,222657145061452),(1040,1787978535861379090),(1041,217709342736460),(1042,1801492083522560018),(1043,3320801288466613714948),(1044,218259904036963),(1045,1499283),(1046,224307217989731),(1047,216060880781411),(1048,222108194734179),(1049,3187055),(1050,2576175538829280073252304631316526),(1051,120960709066900),(1053,71939646596761006392098838),(1054,3318109),(1056,16980295801),(1057,3318111),(1058,609133602644441458769033109512),(1059,311994743623349231121865490508),(1060,3285359),(1061,4058747614811174461495),(1062,76776087826070365852590264),(1063,100615582834820),(1065,69218973049173059629457468),(1069,143617668984422439949571260420),(1072,454900949786730537),(1073,270245117720600596),(1074,3320765255822310834192),(1076,18135842856281025699545094),(1077,314455812589526081664652034054),(1078,110621398517234025747955790),(1079,238718270792998917),(1080,572025879736991852),(1082,64683139808167592733712417),(1083,36173559474338005431469926387738530013683713622020),(1084,7674732831760427630725),(1086,131951059804241),(1089,83014805782536),(1090,9076694405056833142919),(1093,14161658060),(1094,16980090932),(1098,454892702577008665),(1101,136903896260761),(1102,68916446482411162749247630),(1103,4686035973815725793288),(1104,77077876509571710413684926),(1105,77078097816445851171913780),(1106,9408830365177337749556),(1107,1026939476390822022),(1108,70126147029240944149037108),(1109,631421964145050523924038295749),(1110,15101001881),(1111,572019281996005463),(1112,9408884439714182652111),(1114,1153054010859307213),(1115,4685981958111276490793),(1117,1139547610292166804),(1118,70126220505419381507285014),(1119,65289742454717961103401013),(1149,1148550411634647175),(1155,562979093835259945),(1158,463909248687333417),(1162,15053106167432971141196),(1164,56631157776466),(1165,139105000063164),(1167,314474552969038610054706028588),(1168,136904097628375),(1169,69827377741886),(1170,158880638222340),(1171,33854018585804027250196524),(1172,9445881502405955821775),(1173,463909248217456662),(1174,56631157776406),(1175,1139543211977138364),(1176,1071984270166614182),(1177,572024230469492798),(1178,16118796218247631296296920847959080966),(1179,77078208559968937301237943),(1180,8412152194057900466201),(1181,53327991848977),(1182,70126220505415531538866201),(1183,4686031507602916499503),(1184,116005389713495),(1185,8191210153272293859463),(1186,1220742),(1187,8322490455),(1188,138003475005588),(1189,77380587629365827590619284),(1190,34088551882774),(1191,1148556456263385142),(1192,14905541237433698803765),(1193,17114521753),(1194,633902378359595112352035946518),(1195,10268893316),(1196,101712878960664),(1197,141304224751712),(1198,141303955292256),(1199,1153060609405583580),(1200,3320765255823988736044),(1201,314474552710833739215743172652),(1202,69822218027972258880102425),(1203,141304358969468),(1204,141303955308668),(1205,1112490274037334068),(1206,1459221260218761286),(1207,3542202753600629358668),(1208,557140121178949993541145010201),(1209,123705327009928),(1210,17114325164),(1211,633902377326437832633704947753),(1212,141295700902008),(1213,1148519072331514006),(1214,9408668240538688847912),(1215,128101158518824),(1216,490921499461754888),(1217,101708449775640),(1218,1085494519158571117),(1219,127008694263961),(1220,314466089639593440526574231573),(1221,69825095983126),(1222,110016861775403971802210345),(1223,110621398472192531379150926),(1224,136904298873028),(1225,51133398310982),(1226,490945142183379022),(1227,828752501658509364),(1228,30240126828564),(1230,8214690364031415881901383115702304),(1231,56628540219439),(1232,1153058408905760952),(1233,16948752297899146146178560586592354308),(1234,1153058408301273140),(1235,1026939472229589124),(1236,118757524570247),(1237,314474553042879636692636508204),(1238,9408668240540568223894),(1239,30830818381368988665061396),(1240,14429642806),(1241,9408961006404734492724),(1242,139102718148756),(1243,61026586763311),(1244,1810638),(1245,1139547611030364308),(1246,617049777489969193),(1247,10402971780),(1248,30226724586605827746005062),(1249,4169324478868675223593),(1250,56631426146372),(1251,37480279504296900724785160),(1252,1148557009912398008),(1253,82473305399348),(1254,10805780576),(1255,563012082607030340),(1256,436862909092601864),(1257,69825498669118),(1258,68726724984883),(1259,508963388110790697),(1260,1148554809278398648),(1261,572019281996005438),(1262,981903480117117076),(1263,609131789255712106102624796806),(1264,22542136057876),(1266,136903963369668),(1267,32989040254996),(1268,10268876934),(1269,1040453574210543766),(1270,69827377725500),(1271,454896551270432809),(1272,9297843639466133823521),(1273,563000534983155732),(1274,1148557009375502524),(1275,65286606454170690079088693),(1276,572010484829143110),(1277,62128917299232),(1278,563005485335617581),(1279,2555863417153749640113457493278761),(1280,33854018585810625662386222),(1281,121502545199184),(1282,1148548762098712766),(1283,8227819876156455706665),(1284,139103053660364),(1285,999903581619470359),(1286,34088551882790),(1287,9445881522749001416924),(1288,103366039732276),(1289,563009333156831302),(1290,2140029502323630850052),(1291,76171182117838041390874820),(1292,1148550411231813822),(1293,9445881510652964102334),(1294,4612194980714175127593),(1295,631422266376505425373113540633),(1296,454892702174330905),(1297,13355319364),(1298,136901614051380),(1299,7969844701544349311077),(1300,2535603291981925487562397982302249),(1301,563012082606932016),(1302,32989040255012),(1303,563012082606768164),(1304,103912238432364),(1305,9372085536505726689332),(1306,16980091054),(1307,923341288442593425),(1308,4990005140187388196233125818408968),(1309,77077544414123640489361580),(1310,100617327853740),(1311,2535603291982183741980529763196974),(1312,62128917282848),(1313,1148550411634614312),(1314,136904768676024),(1315,9445818464106941382829),(1316,140754200363223),(1317,140204578291884),(1318,62128917102600),(1319,508960088904769561),(1320,43985163067417),(1321,896278454763593753),(1322,463922444504588313),(1323,30240126844950),(1325,4685909891719534927897),(1326,1139529467075084436),(1327,16980353230),(1328,391851654179504153),(1329,1031443076353261701),(1330,75323056635921),(1331,38387970002196153164365832),(1332,38487470710809),(1333,123709555359796),(1334,68727664648261),(1335,74355948497810652302508182),(1336,1220660),(1337,140204713123892),(1338,9076770979995400216723),(1339,572019281995890735),(1340,8560320698773867495464),(1341,136904298946775),(1342,34088551882759),(1343,119688342164335497415589956),(1344,633893310382813228819342893076),(1345,55529901105197),(1346,1153045214430617745),(1347,16779034843),(1348,9076843046387410673871),(1349,8117535710334767276053),(1350,77077581330138584218648710),(1351,3173159765939943784452),(1352,77077913267912831046582324),(1353,1130506872912248884),(1354,9187586560124268249128),(1355,51682885427219),(1356,69825297104947),(1357,34156213048129349400985616),(1358,30238717452295),(1359,8117233995004431229007),(1360,4685936918815998140457),(1361,69826370822199),(1362,1139531663681945745),(1363,33854018585813373099032620),(1364,247727118711201797),(1365,68726725288027),(1366,391851654649405462),(1367,572010485164728400),(1368,38387970114800438842490927),(1369,4686036006804967432289),(1370,22542136057878),(1371,1148555359906676919),(1372,454892702174330888),(1373,70126220757660545743331415),(1374,314466089934835922396606816260),(1375,7674638263316085088398),(1376,572010484829044787),(1377,8892267487368991350926),(1378,4686036006804967260237),(1379,166646381895917574),(1380,463926292795170823),(1381,18740379584585983085174805),(1382,1148553160883421371),(1383,127005875298344),(1384,127004800630824),(1385,1148554809278128180),(1386,936832844864536709),(1387,1121531562716233881),(1388,123707340300340),(1389,7674768860557446545543),(1390,7010483408622471749767),(1391,1139528365683712054),(1392,16980312211),(1393,5192928283521803160387878474145817),(1394,120409141018772),(1395,9194569798),(1396,896272954856759337),(1397,17114800353),(1398,563017031214342189),(1399,77077913344507014826090704),(1400,1153058410315186401),(1401,26391030841369),(1403,571987392802971689),(1404,1044961018638082147),(1405,118761685901447),(1406,118761685811348),(1407,136904097587406),(1408,9335174029560946368727),(1409,1153061709319733421),(1410,9408924968811891384480),(1411,77380661420850671200747726),(1412,1153058410315129016),(1413,72846304058972241673969799),(1414,495452589698629654),(1415,9408911450314413629510),(1416,981903480117117081),(1417,8892267488468502978696),(1418,572024230469492830),(1419,824257148368265256),(1420,752181410978512936),(1421,463924641380343855),(1422,8523409190731657134287),(1423,123709488136340),(1424,1108004270018969750),(1426,1148536114761842854),(1427,311998672632244962616758673449),(1428,9445872504553489522904),(1429,215426351327753424556846628868),(1430,103366375186484),(1431,508960090381574231),(1432,38387490413869084560539692),(1433,56631157776422),(1434,70126220951342823417462991),(1435,69521425955105634350530710),(1436,4685981958109665878057),(1437,309515537153829871254816047108),(1438,67627347927110),(1439,37782658352987170354241561),(1440,69827377872990),(1441,77380661380305078804144288),(1442,1153054010859249824),(1443,309518863470797812551794163720),(1444,563017031214735420),(1445,8214690355266556165292223898001429),(1446,1148554810351878184),(1447,21103583771368225432713768973826670598),(1448,118760409899029),(1449,1764745439023238241396491630592018),(1450,72846303851798961427906600),(1451,62126970511368),(1452,70126146939162904421793832),(1453,8781474434586324025489),(1454,7969682571959239868456),(1455,33549831559837081724575750),(1456,56630687752199),(1457,7674624745369370665000),(1458,9408920468511067455663),(1459,999917327058567313),(1460,77078097730863163929305140),(1461,72846562344935913623519272),(1462,2039910),(1463,132503634845736),(1464,572025879736934494),(1465,1837523628246237188),(1466,77380661366797577248817318),(1467,279804675344742553180554018825),(1468,3800475183379724541977),(1469,563012082606710829),(1470,2576175538827914847540069577990149),(1471,123709487366169),(1472,69827377856604),(1473,8892371100950437871782),(1474,15101100185),(1475,125908578574484),(1476,60480052453414),(1477,8191210148874247389329),(1478,1031442522436575284),(1479,136903627776207),(1480,38085258954455229361668140),(1481,314469716712371345072197058604),(1482,8523251547150365376687),(1483,67625804152854),(1484,1121522211564716072),(1485,9076834030941080043654),(1486,7674566190327542120583),(1487,633902378396466153429483135184),(1488,1085491219885859022),(1489,62129655119889),(1490,72846340749789057327202344),(1491,8117414167029421744180),(1492,1121515068900688009),(1493,56631627538470),(1494,76472675504764283819761758),(1495,8781650092566125265041),(1496,999899734134145169),(1497,8892375605650314944687),(1498,37936842579973),(1499,4685981958110806728745),(1500,53332153065494),(1501,29139474259987),(1502,1769943792292634630),(1503,131951059410985),(1504,9187451426842921345172),(1505,77077544427636638461911080),(1506,69827377872958),(1507,9445881516150320717996),(1508,76773504727881966606950425),(1509,1148544910317723688),(1510,20937876514619975096159613612529664041),(1511,9445881518899099713708),(1512,170161456479554950114239618792342096896044),(1513,1148550411634614491),(1514,43985028849689),(1515,7268584671377546231884),(1516,1787976885586771972),(1517,77077913371533559049035784),(1518,572025878663061551),(1519,77380144799410672119767247),(1520,9408924968811891458255),(1521,14161068164),(1522,1040457421293019176),(1523,6493974569610130808872),(1524,779210706197209128),(1525,140754468831420),(1526,68725986926624),(1527,562980193548214313),(1528,4612194980714644938793),(1529,70126220505421030774726681),(1530,609136623815170812868958421032),(1531,77077507502623844883153030),(1532,108307264380953),(1533,563009333827960868),(1534,62128917086216),(1535,1013430322749120654),(1536,140754200223928),(1537,31131979875570177766735876),(1538,9187564042126802657476),(1539,9445881440274957656105),(1540,1787959290313760772),(1541,4685981958111746252841),(1542,1139540462862303411),(1543,8449590688689067499668),(1544,572025875844210733),(1545,136903627669652),(1546,56631425687559),(1547,9076883578784056729640),(1548,68725852823612),(1549,77077507516135194125549774),(1550,76170812957718852141391897),(1551,572019282331623504),(1552,47832917008403),(1553,34088551653395),(1554,463901000940683289),(1555,21442624430087),(1556,247606143699950350403966803974),(1557,84122438541352),(1558,563012082607079492),(1560,558497487125069900),(1562,1318928),(1563,609131486839271778474338287641),(1564,69826572378191),(1565,8560118009300697546791),(1566,463924642386993193),(1567,1035883444330487849),(1568,572019281996062807),(1569,4169419068205819101221),(1570,311994743623349224523654709292),(1571,69822679752751),(1572,9445818456959042035872),(1573,131407545245776),(1574,62126970511365),(1575,508960087898234885),(1576,1135039063399112893),(1577,572025879736918076),(1578,274751466596843564),(1579,4612172457768168833068),(1580,14646962521644095184916),(1581,567488191557648428),(1582,567488191758975020),(1583,37782658352987170354176022),(1584,15302434957),(1586,9408924972660920426711),(1587,68725651234869),(1589,69827176046639),(1591,4648854256392002174998),(1592,1459221260285812740),(1593,936843839980765224),(1594,75264524615086170844102863),(1595,59380540940324),(1596,77078245372369749291688086),(1597,9408924972110560223272),(1598,563017030140936269),(1599,8892371076208741384232),(1600,29140346839060),(1601,4132331908230449299472),(1602,486444287844851717),(1603,314470621930798349222781698064),(1606,247725470450524196),(1607,40878588658345834333469803795362250777),(1608,1026939476390346884),(1610,1040449721154461736),(1611,56631426277455),(1612,454893802491289620),(1613,167681563672652),(1614,14967038078),(1615,62128245579783),(1616,1031448024223162516),(1617,77078245480472634096861318),(1618,33539064520726),(1619,2662705),(1620,463926291520200745),(1621,119989651124386389173518340),(1622,14610384318460303433760),(1623,121502545199136),(1624,56628070391815),(1625,55531578957860),(1626,96114288681857373186736174),(1627,14967038156),(1628,4649088457317393342510),(1630,1824027674583752780),(1631,1783495277937418316),(1632,2555893129225665282792510233845785),(1633,53332153065504),(1634,136903963369620),(1636,1148554810352271575),(1637,1148536114828992690),(1641,9408852906269715611783),(1642,14765719699),(1644,9076798001593969721415),(1645,9076798001593969074199),(1646,70126220933327874010955926),(1647,68726725247067),(1654,140204713058509),(1655,8892267488468502978700),(1656,1121528813736173783),(1659,1148554810352247000),(1662,1139543212379906212),(1663,68726255534157),(1664,8892253977669620867212),(1667,56631359037508),(1668,463924644199129120),(1669,504463087085592613),(1670,463924641380319239),(1671,2089231806845254059076751080964100),(1672,1040453574210543748),(1673,936845489315389576),(1675,132506252427473),(1676,1040450275608289415),(1678,68725651431484),(1684,1144052860663316671),(1685,76473450461723493535613024),(1687,4685936895723972141081),(1688,4685756755037546512428),(1691,2576175537620538721078412552167479),(1692,9445872513900143747292),(1693,21104030014087648602418576122127507497),(1696,1148554809278136473),(1698,454896551404675113),(1700,9335174030109896794296),(1701,62129789829217),(1702,74357424381469331744276614),(1705,62129319985231),(1706,65289927187891973176492167),(1709,6789226047682825166935),(1712,120960977502356),(1714,55617339782629798798172247),(1715,76776087812551869449257115),(1718,572025879736918108),(1723,9445854497302611009720),(1726,626472924403049034315885912248),(1730,1842020078028251140),(1731,28413077566733106960080900),(1732,572013781216280623),(1733,563012082741321796),(1734,999917328870719671),(1735,56630687957000),(1736,218254735982601),(1738,9408924972111030304974),(1739,62126970576913),(1740,140204444491960),(1741,62127104794641),(1743,972895730301067399),(1745,136904097587350),(1746,120960776290437),(1748,1153058410314793113),(1751,1013431976446263441),(1753,9445881521099398504670),(1754,441397847553171511),(1755,65287897906426778783105092),(1758,136904097587398),(1759,8523368657784918974599),(1761,69827377619015),(1762,1153061708514320574),(1763,9076770979996205965462),(1765,7932955736241568268423),(1766,139104932782228),(1767,118761350340756),(1769,1148554808607236246),(1774,572024229395554372),(1777,136904097587335),(1779,9076838537839242788999),(1780,1121528813937500375),(1781,9335137996365948010660),(1782,9076770979996205637767),(1786,12027736550504988786756),(1787,572025878461775924),(1791,391847256133115929),(1793,508960090515251217),(1794,139102718148761),(1795,16980304025),(1796,9445881516150320914622),(1798,123709555359892),(1799,1153045214564843680),(1801,1459221259547115524),(1802,138554573168781),(1804,8302025743848535875744),(1808,1135039063399170237),(1809,9076798003793396162695),(1811,136903627317341),(1813,8892253978219376681096),(1814,136904097587349),(1815,1117020816129425449),(1818,125909048418501),(1819,122060220588185),(1822,136904298971351),(1823,1148519072331514009),(1825,1148557009375502556),(1826,314467903397433403022699077654),(1832,8302007711856162185364),(1833,7969880750134456926341),(1839,120407261872268),(1843,1031445275376517253),(1848,950363987329343654),(1849,9408924972660920205478),(1850,38386715538020300621275180),(1853,55531847393350),(1854,118478530806414892184436742),(1856,563017031214538822),(1857,4169428084752600719385),(1862,2535603286540910613948541442342918),(1864,563017029805056045),(1865,4169450601101000327247),(1866,16617114660564635238629881849370001412),(1867,563000534513369133),(1869,53331011903505),(1871,309517654360668408464068411462),(1872,121504558719036),(1873,828762948495523990),(1880,3320801288470640820242),(1885,4686036006804967399511),(1887,572025879535558743),(1889,140202833797270),(1894,609123930094064865856539369559),(1895,423386197419933721),(1899,4685936918815998140441),(1900,4169428084752130580505),(1901,13356277768),(1902,138003474841748),(1904,4686035995257410584622),(1905,609138438975003851867305590934),(1906,9445746396616225054880),(1908,38388006891179601243521084),(1910,13355786320),(1911,139103322169492),(1912,15053007084392475664460),(1914,1148550411634647206),(1915,454892702778163205),(1916,463893304023654407),(1917,30238247649287),(1919,463901001544704022),(1920,139104932995124),(1921,454892702778335252),(1923,463926292795285545),(1924,279805279992169346329320284185),(1925,56630687506451),(1926,33539064520742),(1927,60480052543575),(1928,60480052568151),(1930,391843405828882440),(1931,15436669071),(1933,4649011904371877331020),(1934,56630687973398),(1935,62129185644621),(1936,47832447107091),(1937,571990141984759834),(1939,1148555359436914863),(1941,1148557009912447198),(1944,53332421533776),(1946,139103322169540),(1947,110621398472192531379216462),(1951,38386900045993434027507756),(1952,123709689569425),(1953,28412966742138079974432772),(1954,9408771817283475685518),(1955,124809335308436),(1957,309521885379608566890307633196),(1959,1121528263174127640),(1960,30829305680793252013326340),(1967,62129789739056),(1968,4575067280097163911190),(1971,572013781216305199),(1973,255033179546553311831286497284),(1975,53331011772433),(1976,432396697558696012),(1977,572024230469533775),(1978,69824827506767),(1980,283758665985802284),(1981,1783478785128718412),(1982,490925348289355796),(1983,9408965508355497320620),(1984,572025879736934462),(1985,9076870067985173766183),(1986,454892702644117512),(1987,463918594066292758),(1988,572025878663061566),(1989,117661570228361),(1992,391843406902665236),(1993,463904850171043881),(1994,463901001410486280),(1996,37783101318059662709833774),(1997,463901001746030614),(1998,572025875709927444),(1999,1139537163924217958),(2000,1139533865389334624),(2001,56630687957060),(2002,9445881521099197178046),(2003,1139536064412590180),(2004,314474553005990655443782287404),(2005,572010484828676113),(2008,38388006882153158119112748),(2011,27203708975707365537128454),(2012,7896134314484615553175),(2014,423386197420032007),(2018,55531914371117),(2021,572013783833829438),(2023,463922444504588329),(2025,30225285519868054475153412),(2026,26391030824985),(2031,140754199961753),(2033,4612194981816908029993),(2034,69827377856572),(2035,463918595744014361),(2041,60480052510807),(2042,572019281593335895),(2043,56631157776435),(2045,572019281996030000),(2048,2089231806845364757556692634509333),(2050,563003286044237904),(2052,68723436593188),(2053,14647174208971610841094),(2054,572024229798355023),(2055,310776963134562310),(2058,69825901322327),(2059,33853944789819433645621292),(2060,53331481591816),(2061,222657547345936),(2062,283753167957860360),(2064,68726725271643),(2066,68726724976693),(2068,15101255863),(2071,62129789599789),(2073,47834124582919),(2076,30829748429675369062522886),(2077,37783101318062962251612238),(2078,563017031214809165),(2081,62125561405457),(2082,972861642084851847),(2083,77380587570808037049868449),(2085,995365344221339735),(2088,558479892791279660),(2092,56631426015279),(2094,13221568582),(2096,62128917299292),(2097,391835709247488007),(2099,123616465476733266517180420),(2102,572025877991931983),(2103,1148550411634614455),(2109,68726724984891),(2110,123616428434603792144596998),(2113,558479892791304238),(2114,1819484489450373164),(2115,441397847553171506),(2117,10847144930335655264275),(2120,463918594066292761),(2126,69825297096763),(2127,1148550411634647238),(2130,2662693),(2132,1783487578738401321),(2134,123314603001751481291939888),(2136,37480722248671019093499948),(2143,9076838540037728886919),(2145,1085497268072390852),(2147,633902377325933420680353144854),(2149,906210194089666827543739220009),(2152,855785096552431751),(2153,69827377356839),(2154,237713202851774116047855476780),(2158,391858251249393671),(2159,14905478150204336472081),(2161,119687825367244666030006296),(2165,7231862348606625349765),(2170,12282159236),(2175,6494042131851214160008),(2180,12819292332),(2182,79171347030041),(2185,131398552559686),(2186,17114587340),(2189,1153060608197533870),(2198,100615448576132),(2199,572024230469156911),(2201,51132458631176),(2206,8191178623127905370262),(2207,141303419248764),(2208,572024230469533743),(2210,15089720408761308700718),(2211,88255274419400942389723140),(2222,391843406298685460),(2226,75324130361361),(2230,1153060608197492910),(2234,29319956398883712532529156),(2242,43985162936337),(2251,1112516666678870180),(2256,38083487882363923601915926),(2257,2555799030065094259274660068925462),(2258,1040432131183337622),(2261,8117418667880270217364),(2270,139104932864184),(2272,72846340961463739788607638),(2273,558479892791279653),(2274,558480992504234021),(2275,53331011706888),(2279,53330877685777),(2289,628947897750361596845895303334),(2292,1085498917339742412),(2293,1153060609002799278),(2299,9445818463007429484711),(2305,8191178622027588354190),(2310,1040432681274671254),(2311,7969822202790015082632),(2320,9408884439714383716527),(2321,9408965504507206820023),(2325,689131017068421252),(2328,17593863929873),(2329,1130507972356915350),(2330,508967235126427693),(2338,9445818456959310561440),(2345,727939572700690847966047551493),(2348,1139547611433074913),(2352,62127776047141),(2356,120960373522565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742961 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b400783c90821 0x379c06c869b1372 0x15c0ca849f0db6 0x23416480b682cf) (w 0x117c00782d300fa 0x62c0ce89750256 0xf84273867307c6 0x59c33988a10db6)) (q (w 0x19f205bc195093e 0x127c2748cd3163a 0x15e0ca8057016e 0x21cc61a80910f6d) (w 0xf3c0258f6f016f 0xf8c098841109ce 0x1a6c02b849f0db6 0x2dc21b841082cf))) (q (q (w 0x147402c806d0ab6 0x131c2c788450b1a 0x1f405b419597da 0x21cc5fb84110112) (w 0x2244ba845c833b 0x6740518021157e 0x11d44398c35059e 0x3bb405f402188c2)) (q (w 0x120433680a308be 0x6b4439819d059e 0x59c01081950356 0x1cf425488df0d36) (w 0xac446a849f0db6 0xac446f42d380ae 0x121c886819487cf 0x104432086a508c2)))) (q (q (q (w 0x2b345b7849f0e7a 0x222434d80570db6 0x182c1f388c10d42 0x1b6c566826512a6) (w 0xb4c02b8c7b0cce 0x10f66048a56886f 0x67221bc43711a9 0x6ac0d6887301c6)) (q (w 0x59c010800f032a 0x1b6c39e80d90d36 0x15c15888df093e 0x8621b88d50952) (w 0x2cc5028c171495 0x22c415341678cce 0xc4c0f586cb0166 0x36434d8223001e))) (q (q (w 0x29c436d849f1bce 0x31ec566826503be 0x10dc01086670c16 0x8602b82b10db6) (w 0x16cc3cd82171145 0x1ed481241959dea 0x24c4592419d84b2 0xb4c333860b159e)) (q (w 0x1152010c02100ae 0x182c63242a78316 0x1dbc7618b45054e 0x8636d80570042) (w 0x1b6c7cd8cdb0945 0x127c38488c111b2 0x236202bc8df0042 0x1e0401088c112ee))))) (q (q (q (q (w 0x15e02b87170dca 0x343c42a898d18cd 0xa9e0828c09133e 0x139c04480fd106d) (w 0x2f541e783bd1372 0x127c36d8473149e 0x230435088890042 0x235446d805712a6)) (q (w 0xac671b888880af 0x293c1e789b109cd 0x127c36d82b105a7 0x236c0108057062e) (w 0xf9e1f3805791aa 0x23647cd82a71f29 0x230416c886f17de 0x317c5dd8b3a854f))) (q (q (w 0x1a8428988d7039e 0xb6434d886f054e 0x1a0401080711182 0x15e02b83e70952) (w 0x1b1c02a8c790451 0x26c46c68ccb12f6 0x1b941ad8317093e 0x15602b8e370042)) (q (w 0xd6c02a83b70be9 0x1b9401080571c6e 0x15e1858d8c80ab 0x8d2114c3590761) (w 0x5d43224087810e 0x17b4538813102f6 0xf3c43983bd09ce 0x236c527835517fa)))) (q (q (q (w 0x24e424f86db00e2 0x8409c8359098e 0x5ee02a84a90dca 0x21a0afc15f18b5) (w 0x228a043c02100e2 0x12ac20885b30e16 0x69c22e8f170142 0x8d624f86db09ce)) (q (w 0x38e0da80e30699 0x8d42738de70c2d 0x36434d8089001e 0x6b4439866501c6) (w 0x1b6c46080870356 0x842638939093e 0x21e0bd80550952 0x30d422e40e38562))) (q (q (w 0xf3c44283ed1ede 0x1b6c4d884e7076e 0xc5c4b282e5093e 0x21c0718021098e) (w 0x1b94114405580aa 0x15602a88d4810f 0xef40a280db163d 0x842548a6900e2)) (q (w 0x172c1e78ec30206 0x20da010c6db00aa 0x15e401040558956 0x38e0df8e2a8043) (w 0x127c27680f91b9d 0x26648e189e682f7 0x38ac07880be846b 0xb3c7158503036a)))))) (q (q (q (q (q (w 0x3c6329861a817f 0x3c2153caa30742 0x311c54d40f18e86 0x3c615380f10d12) (w 0x352a158c7fb20a1 0x3404208430b975a 0x2d9c0cf857702e2 0x28d41cd83b30142)) (q (w 0x5c629881b50266 0x28c56185772405 0x67e0da81330902 0x403432e83d31679) (w 0x58e0b1845a869b 0xf9e32d82b51ebd 0xfb617d91c505f9 0x1ed440883c51bb9))) (q (q (w 0x40244f78857039a 0xb6c8128385131a 0x147428f86fd04b2 0x11560da80be886f) (w 0x67c180445b80b2 0x205a180c82b059e 0x292222ec3df177a 0x174a22fc7710c2a)) (q (w 0x184c37944a38c0e 0x156e8848a6e89cf 0x1b0c6f581f10ba1 0x1dc430786371a72) (w 0x15e653d8ba083e3 0x16844948447160d 0x33e3b680cf0aca 0x12942b8805716cd)))) (q (q (q (w 0x2840b54057836a 0x1e2c1b9826512ea 0x7c067416b836a 0x31d42bc40cf89de) (w 0x1db42b280cf0b42 0x30ac6aa40cf89de 0x36a4073800f0b36 0x127c4908cc51b4a)) (q (w 0x111e3ea84f30daa 0x24bc3ba81771689 0x22d420844a59dde 0x15e60db8b050ede) (w 0xdd42948bdf0821 0x2f4c1cc43758eea 0x2bbc5f084830822 0x166e1a38a448a53))) (q (q (w 0x22241e78a690c2a 0x3c4f283bd1b3e 0x127c28d8da519aa 0x3c0c34280b68b97) (w 0xb6471a8cb711ae 0x9c46a88891182 0x36c00785cb0daa 0x27946628da519aa)) (q (w 0x2484275851b093e 0x288c59040b78a36 0x23541de84730112 0x279436a88db0b97) (w 0x13ac28d849f1b4a 0xb0c87f40b7816e 0x6641c389608bdb 0xe1c43145f593ce))))) (q (q (q (q (w 0xf4c1ec8fb68c2f 0x191600e83c48c83 0x379a05bc0b711b9 0x37c17e46498dbe) (w 0x18233ec3c50c8a 0x2482030c55d0ac6 0x2dc46e85670a36 0x10c431e9046816f)) (q (w 0x29ec20884830b56 0xdc63bb84ef06e2 0x2de05b8e2711b9 0x29146a48e350c31) (w 0x13cc4f28921003e 0xe141c387de8863 0x163c2358cbe8907 0x13be54e87890b16))) (q (q (w 0x8ea2aec5310601 0x303c208463d9906 0x1b8c0cf83268d13 0x15d62ba8e08864f) (w 0xdd2350c04307fd 0xdd6274853500c2 0x298a073c0e71855 0xaf47fd40f781ee)) (q (w 0x56407381548db7 0x5661c28f9882ab 0x8ea04ac3b70129 0x308a385c1fd0516) (w 0x237239dc1052342 0x184c378475989d6 0x3f42e584bc8ec7 0x15fc36a8dcd0a86)))) (q (q (q (w 0x236c3ac88dd093e 0x237c55988d68b97 0x1df43b188db11c2 0x237436a8b6d0b96) (w 0x3a2e5c57f0eb2 0x38b46f1804f14c6 0x1cf436a8c9d009f 0x1dd646e87590b96)) (q (w 0x109478b889d0981 0x24846de8e2d0a82 0x6ac0d68c9d10e6 0x127c2bf801f1482) (w 0x237405b87750e7a 0x3dfa212c5cb0eb2 0x109446d45419496 0x2bec00744259112))) (q (q (w 0x1b545298b208b97 0x13023bac0711106 0x127c3ba80db17f2 0x109444488db08e6) (w 0x1d8a212c75911ba 0x23523bac6d512b6 0x16a23bac7751602 0x1dd446e478b9e82)) (q (w 0x38f23bac4250eb2 0x14dc66245678ace 0x159c3be479581b6 0x23822b3c6d50ec6) (w 0x237c2b388d71ada 0x14dc067456791b6 0x10943ba856711aa 0x33e46e80b70eb2))))))) (q (q (q (q (q (q (w 0x13e36a80ff009d 0x14ee2b1853b00c1 0x13e46e8759009d 0x23e44778d6d12b9) (w 0x40a41a9456391e6 0x186437b86f10ac6 0x1d6436a80b7009e 0x237400f80cf084a)) (q (w 0x109621288d4809f 0x13744d0893706a5 0x109400f85650eda 0x23743ac80cf009e) (w 0x13cc24f8e04809f 0x1f5442688dd009e 0x13c4a988dd009e 0x378c4f4815a819f))) (q (q (w 0x2c2422385910b3a 0x30ac3ea84f30daa 0x13c46e80cf0236 0x6e45038b36819f) (w 0x1b6c1cf88730242 0x13cc1a488c11f26 0x371a1a4c01f11b2 0x297c092c00f024a)) (q (w 0x1df430c843101ee 0x7c24f8c0115ae 0xd2408d84f30daa 0x33c34c88d511c2) (w 0x254c46d88dd009e 0x38d46d1404f809e 0x13ac5318c130112 0x33c07f8e2c819f)))) (q (q (q (w 0x3fe2cd88c081ef 0x21ca08dc45f11bd 0x8c0d581ad017e 0x37c648826109de) (w 0x8e24f80db01ba 0x3d9c4f38c590905 0x28c44e8c12817f 0x32dc57f8e2d171e)) (q (w 0x5f4075832e8693 0xb3c1a4840b081a 0x2fc0d581ad10e6 0x256447084eb0046) (w 0x23740278b6d016e 0x3dc08d8615148a 0x185407f88dd009e 0x2352011c8dd009e))) (q (q (w 0x13c01186151bd2 0x1854664402391ba 0x8e02788dd0046 0x35341a48ba90ea1) (w 0x6ac0d689b110e6 0x13ac24f86d5003e 0x6040cf8872816f 0x27843f680db08ea)) (q (w 0x235c03588c1016e 0x238402786810daa 0x2224011801f11b2 0x1ae46e84eb093e) (w 0x35345d48751064d 0x6ac0d689b110e6 0x13ac24f86d5003e 0x36c06740b7862e))))) (q (q (q (q (w 0x29141a980b713c2 0x13c46e806b0c1e 0xdc2035c8890046 0x34a46e540bf8a6a) (w 0x3c0c6f682d70d9e 0x1e5429b8bdf114e 0x300424f8353017e 0x33c43bb85b511ae)) (q (w 0x1ac0b688d514f6 0x237436a801f098e 0x374a035c023009e 0x1dac6008575065a) (w 0x36c05b89e0817f 0x2fc60d89dd11aa 0x13ac600839906a6 0x1ac3b58889093e))) (q (q (w 0x13c46e801f0046 0x13e0c984108047 0x15c402b82cd1761 0x127c6e38b1080d7) (w 0x226c09084f30daa 0x359a011c8dd0046 0x15545a040b781ae 0x6c413a40bf8cb2)) (q (w 0x279c0cc83a4819f 0x1d5c4918d8701be 0x3de206bc7f31006 0x3ae2a989230eae) (w 0x3fe37e8f791265 0x3741b48d912065 0x2ee47bd915d0812 0x46e08684730b06)))) (q (q (q (w 0x12bc1b48bb90811 0x468a0b6c10d13ce 0x6061c3810d05b2 0x128a16bc3eb16e9) (w 0xcb631083278b66 0x16cc56786070bf1 0x22143618ca2865f 0xedc73985f91262)) (q (w 0xda44f04349959e 0x163480a846b0812 0x14dc34d857886e3 0x1c4c140839c87d7) (w 0xa065438e5f15ca 0x1b741db88b50179 0x2b3c8e0440b8ede 0x2b3c91980b2881b))) (q (q (w 0x10c61de9196884b 0x12fa0a8cc2b02a1 0xe5c82844479406 0xce458b8bf488bf) (w 0xd14370860b159e 0x6cc41581508947 0x13760798345023e 0x122a1c9c3b30725)) (q (w 0x78422880330792 0xce1648b63011a 0x1a6c040c08108a9 0xf2611987de811b) (w 0x483a245c0391855 0xd140dd8e5101ce 0xe427140e789ee 0x13dc0e0802f109e)))))) (q (q (q (q (q (w 0x102a017c0f3170a 0x1b46c7440b8ada 0x13be04b88e089c7 0x2b8a279c6d112a9) (w 0xf5438487650da2 0x2764353897e8a6b 0xd1c36b84f50dee 0x158e46e801f11b2)) (q (w 0x1596329884b1f01 0x234c00f84ef11a9 0x1c241ea84f28acf 0x23041a382ea89e7) (w 0x13ce2798103021a 0x13cc4ac8da91111 0x259c46f85431606 0x234c5b685670da2))) (q (q (w 0x252a279c02311ba 0x3f9c44480f309f2 0x237c23989690a86 0x7c46a809711b2) (w 0x13cc01188dd11a6 0xb0c12744f391b6 0x27a2b3c61322da 0xb0c2f6875f061a)) (q (w 0xe745e789750462 0x130a2b8c1b50d36 0x2f9c20889450846 0x23c63982c908a2) (w 0x113c36287110ae2 0xaba211c1b50d36 0xb0c2f6809f061a 0x6d44ba879304ca)))) (q (q (q (w 0x27e0da8be9013a 0x1314015803302d5 0x6d466a800f026e 0x2d43c9402b928a) (w 0x22c0198372816b 0x45e08b815482d7 0xc3607984f90366 0x3cc2b8c1b31781)) (q (w 0x10ac0bb82d08aeb 0x173c2f9856685a3 0x16ac2a28991091e 0x1aec35f895f1dca) (w 0x446c3b18177042a 0x1dcc29e82d10b92 0x26ec4a284f515c2 0x1724594859682ef))) (q (q (w 0x186427a87730a7a 0x3cc1a986d724b2 0x7c8de89bb02ee 0x5de46e84f311be) (w 0x154451f815913cd 0x3d9c2398ac50a96 0x3420accb710dfa 0x32fc3208c1f101e)) (q (w 0x2dc42398ac50a96 0x8c46940d182b2 0xb465b688dc82b3 0xe721a9c3d50ac9) (w 0x251411881612356 0x108c38880770be6 0x27c015439d889e 0xae34d8cd50be6))))) (q (q (q (q (w 0x2d613280b506e5 0xb244a2823106de 0x1a6c129809f0586 0x1bb43748ae706df) (w 0x7c011839d0056 0x1b4409c81770e2e 0x34c7a2402b91ba 0x28c04f82f312ea)) (q (w 0xaa069c31715ce 0x21cc61a80d31372 0x11cc191918503ee 0x434277869b07aa) (w 0x7c011831705b2 0x151c46e8b6d0272 0x25140b5402b82b2 0x17cc46082191632))) (q (q (w 0x251437484be81a7 0x34c738809f06de 0xedc368801f073a 0x20ac2f983470d36) (w 0x5cc2f640d39182 0xbcc0d2879304ca 0x17cc06989b90146 0x20ac2718873186a)) (q (w 0x7c27788c1076e 0x23740bb8b6d0e2e 0x11cc01581590a8e 0x25f407e80328057) (w 0x17cc26b810305d6 0x6b41a388731056 0x29544fd88c10356 0xac00f84ef07aa)))) (q (q (q (w 0x235446e815916da 0x1904434402b91b6 0x275c37e854b15da 0xb42019c3d908e6) (w 0x235401581591db2 0x65c13a87a08057 0xac46d40d38b1a 0x256418688888057)) (q (w 0x5ce015816b91ba 0x23740cbc4f91111 0x250426041a58056 0xbce015888885d7) (w 0x40c0a980591b1d 0x15c446082d91dfe 0x3cc5b684730366 0x8c46a88d305e6))) (q (q (w 0x69646e8173034a 0x28c07789bf0341 0x363c2bd887d208a 0x54c5c380590822) (w 0x244408188fd0366 0xb645508eff1e0e 0x232a077c89301e6 0x24140b980ef0ae2)) (q (w 0x8c46a88d3003e 0x3d3c44980f304c2 0xae01588dd034a 0x168443984612309) (w 0xd4c470876d009a 0x8c46988d907aa 0x237427a8177003e 0x2db2026c02b0a6e)))))))) (q (q (q (q (q (q (q (w 0x151c46e815914aa 0x2bac470404d809a 0x158c02688c081df 0x136015802311a6) (w 0x13444489591159 0x6dc4b8404d8056 0x13d429b88af0a8e 0x234c0778b6d07aa)) (q (w 0x2374026802b0046 0x2db45db80ee82e7 0x1340b988d309b6 0x236c01588dd0046) (w 0x2fec17b87248057 0x22c72f8454809b 0x3d1c60240ef80fa 0xedc21484110956))) (q (q (w 0x1bca0b9c76b089a 0x23020bbc6d7068e 0x69646a88d91dae 0x2384179c54f1c89) (w 0x56400f81a4861b 0x2374015861502ee 0x51422d8872834b 0x434470869b1276)) (q (w 0x1b422a887286a7 0x12045d7436f80b2 0x445420883ef0cda 0x21cc22a817d00ee) (w 0x7c01181ab035a 0x51c34d802b11ba 0x434470869b06de 0xac0ac835301b6)))) (q (q (q (w 0x18540bb88d51182 0x5de0d288dd0056 0x9541c985990ab5 0x3a0d2c5f3059e) (w 0x30d40d2812f01de 0x692077c82b10e6 0x3bc61a80fd225a 0xd1c7d5882b10e6)) (q (w 0xf5452d88c10dae 0x236401586150046 0x56447088dd003e 0x23740bb876b11aa) (w 0x14dc92240ef8056 0x3f63bb84f5036e 0x3be46e802b01de 0x3cac507866d1411))) (q (q (w 0x3a0bbcced0da2 0x424446040118022 0x6960ac80ef05a2 0xe141c38f791f95) (w 0xe6c0f8434785f6 0x23743b8854317d6 0x7c6077802b0c6e 0xd4e2a78cc306e1)) (q (w 0x21cc163911316b5 0x80c8f58353035a 0x235c5d5854303ee 0x694015877103e2) (w 0x56407783d511ba 0x197c1a341f185a2 0x3afc32e80d30276 0xc5c26b8ac10a9e))))) (q (q (q (q (w 0x7c446f854f07aa 0xb440ac80ef034a 0x34c07e88d481a7 0x1a8a069c8dd0056) (w 0xb3431d808f0cfe 0x18e420841f184be 0xcf421a8a3c84bf 0x2eac65481f7077a)) (q (w 0x244677825f11ae 0x30d420889b9090e 0x1dac22683b70852 0x51408188e110e6) (w 0x69436b802b13a2 0x3bc03880d311ba 0x26e40b9425f82b2 0x238446b83b70852))) (q (q (w 0x3c4438c866282e7 0x7f41018bbd10ba 0x97c06d81731756 0x69403880d30d02) (w 0x3bc16888dd0056 0x102c0d240ef82b2 0x235401580d311c2 0x36145b940d381de)) (q (w 0x56614a85e881df 0x28643368a47075d 0x1af46be86f882e7 0x34c0b541a59aee) (w 0x23747e78b6c82d7 0x7f601188d30a9e 0x230212fc0d31111 0x237427c81fd0aea)))) (q (q (q (w 0x5ae0b588e104be 0x27020fec2031665 0x25645a642038b02 0xb468638aac858f) (w 0x34c46e82c70055 0xa8446040d382d6 0x97c27c8fdf19ee 0x1dac01188d316da)) (q (w 0x34c46e816b0056 0x34e4d3800e8047 0x5ae2a4854d108d 0x237446a80fd0055) (w 0x85c66e40238046 0x236404483e10c0e 0x45b42988e350822 0x130c73383c70a86))) (q (q (w 0x235c46f849f0a86 0xbec37284fd01b6 0x26d2015c02305b2 0x5045204089893e) (w 0x146c044890f17fa 0x127c57e84bf077a 0x150c47b408981b6 0x127c06d8089097e)) (q (w 0x16cc59a8a5c8113 0x224444788970c0e 0xac469849f0112 0xae16c82fb01b6) (w 0x11cc0788a8b13f5 0xef4482890b0f3a 0x22624f80db0986 0x3c601186e50efd)))))) (q (q (q (q (q (w 0x22212fc32d1fc9 0xb6417d890b1d42 0x385471081828113 0x17542e984b5078e) (w 0x1b7c30385b3016e 0x22447840b7893e 0x28b40e38317016e 0x1c5c16c82fb01b6)) (q (w 0x2de01186e509fa 0x30440c1c3a31fa5 0x240c47782a70c36 0x6405b82a191fa) (w 0x2de16c82fb145a 0x224444c825f111d 0x181c2d98b34858f 0x22624f8089065b))) (q (q (w 0x2ff4608805f1851 0xef404488e911da 0x36c51681c710a6 0xcb2044c2d905f6) (w 0x22447188f1093e 0x36c42982610956 0xb1c05b82d905f6 0x3c40158a2d038e)) (q (w 0x3c401582c70542 0x28b417d81c70032 0x412c47b402b85b2 0x22fc25f890f122e) (w 0x10c86e8b97092a 0x13f419182911ea2 0x131c01e810d1bfe 0x6437285b70056)))) (q (q (q (w 0xbec06e80db145a 0x23ba044c02305b2 0x6401589030f52 0x22416c82fb145a) (w 0x1e2435083228057 0xe8c3ef8c091b22 0xb6415384730c36 0x6446d88e10113)) (q (w 0xb6417d80dd145a 0x16fc4108a7e816f 0x1bf428f851d06ce 0x28b416c89ed1fca) (w 0x28b40ea80b681e3 0xae44488d50056 0x186c62782a70305 0xb6417e826f11b6))) (q (q (w 0x11cc1cb8088816f 0x22646d80dd01be 0x26244d740b7816e 0xa860218e128307) (w 0x1e246048d910646 0x2382163c7df101e 0x3c3205bc8d5016e 0xe343e8825b041e)) (q (w 0x42408287f50f0e 0x10f2084c26f1ec2 0x1d04241820fa072 0x9bc08486fd070a) (w 0xb6477d82fd1dee 0x22605b808904b7 0x32e44db828d1ebd 0x22448884730c36))))) (q (q (q (q (w 0x2de10787de8113 0x207a044c08911a9 0x1f8c28f851d1ee6 0x1bf41c28d6d0c46) (w 0xac0448888841f 0x22654e80b68057 0xa9c329902f1a1d 0x28b400c8d8908e6)) (q (w 0xa3616c82fb01ba 0x25340ae8c090f71 0x82c1d0836d0a96 0x37451680190e0a) (w 0x236a0aec2d905f6 0xa9c22f428d851a 0xb646c480d108e6 0xa9e20c8cbc81a3))) (q (q (w 0xcb66049019197d 0x34614680d111b5 0xa364db899f1ebd 0x1cfa068c0d111c1) (w 0x6406e8d0f04e2 0x9c616c8a2d05f6 0x2a8c16c8d890469 0x19f46cb43478ca6)) (q (w 0x21c40d8903d0c46 0x203c62c83470dfa 0x2a8c3f187c30fbe 0x1a3416c8d890ca6) (w 0x82416c8d890fbe 0x48d2104c6531546 0x9c4104834784d6 0x23e43298d891546)))) (q (q (q (w 0xac16c80d111e6 0xec08a402b9112 0x36442a7814507fe 0x11cc17d82dd1532) (w 0xafc85640d18f5e 0x40645fe81ad04e3 0x207c06880dd1b22 0x3de43f389d30e96)) (q (w 0x1f7c3f187e50f1a 0x24ec15f868a81a3 0x11cc6fa87b10b7e 0xd4e3c388170fd2) (w 0x30a21b8c9470045 0x37417c801906a6 0x3cc424e437385f6 0x76c3e385b10d72))) (q (q (w 0xafc7988c9a8727 0x16fc2de868b0d72 0xffc020893b077e 0xe4c1b9805f17fa) (w 0xbe417d801901ba 0x11cc068870505b6 0x19642a8874486e7 0x401428f80d68737)) (q (w 0xdcc2a78ff506e2 0x11cc06887050736 0x30a4238840881af 0x37417c80190776) (w 0x16fc858437385f6 0xbe41b9805f17fa 0x152c2a886b10dfa 0x196c18384671a96))))))) (q (q (q (q (q (q (w 0x290206bc47301ae 0xffc2048141082e 0x205c1d283df13a6 0x11cc3c383bb0ffe) (w 0xe96370832e873b 0x237c1d7c5431515 0x1040a383ef91a6 0xdc41ce805f07fe)) (q (w 0xbfc35880df15da 0x19649308bbb05f2 0x35c12c8257205e 0x20543e340d788e6) (w 0x19c20b81db07be 0x11cc0a48a410632 0x19c00e8bfc84af 0x6b41388df4873b))) (q (q (w 0x1f2c12b88150fd6 0x76c00287c70f9e 0x196432d84730726 0x2072002c2fd073a) (w 0x1a2c1ef82bf0fe2 0x48c418c86251cf6 0x95e32c865b08e6 0x5145fe80c90755)) (q (w 0xafc6218df484e3 0x207c41187ef1032 0x9c409f80cb1e3e 0x11cc1a98257035a) (w 0xbf41ce86590cb6 0x17c01d83fe8197 0x274c06580048077 0x1c141af836106c6)))) (q (q (q (w 0x35c1cb837120a2 0x1632d84730076 0x274c7c48f4b1be9 0xe142418f791032) (w 0x196c32c80050dfa 0x1623980d7072e 0x10743e388151be9 0x14fa065c63503b6)) (q (w 0xe7406584710b7e 0x152c2a886b105fa 0xdc4828830708ce 0x1fec6a58473072e) (w 0x2f142338f788197 0x1fec06582578dfa 0x11cc06b8397000a 0x1a2c3f582be800b))) (q (q (w 0x406420f806d1b22 0xfbc2398a410632 0x374239839706e2 0x196432d80d7000a) (w 0x274c25b89608197 0xe142418f791b22 0x196c32c80cb0dfa 0x37423980d7072e)) (q (w 0x10746fa4005800a 0x1ff42a88cbd102a 0x41441c683070fea 0x95c239839706e2) (w 0xe5c0028d4b0ff6 0xac46d847301ae 0x17c1ff400591c2 0x152c1b940cb87b2))))) (q (q (q (q (w 0x1c1416d8b15201a 0x194c8178a7701a2 0x4142068c4730196 0x40bc06887fb01fe) (w 0x236c239865314ee 0x2354015800511c2 0xcb44fd40059112 0x9fa015c071156a)) (q (w 0x30dc4fd40d182ba 0x299c52040d788e6 0x363207fc07113f6 0x45141f64257893e) (w 0x30c41ef89d3103a 0x2a2c185803b0cb2 0x15dc8308a5f0836 0x1c45fe82570a8e))) (q (q (w 0xf9c2398a4f079e 0x8c01e80ff062e 0x3fe36685e48077 0x3de45148b7d014d) (w 0x2ff483089230a3a 0x12dc239862b07ce 0x293c6e186fd00e2 0x42742a3864884e3)) (q (w 0x20dc4f38235128a 0x210424f8543075e 0x1c45fe83bd11be 0x313c015847307ce) (w 0x203c33e42bf8046 0x12dc59f80d10906 0x313c01582bf0dfa 0xf9c0388bfd05b2)))) (q (q (q (w 0x26c42e2803a8057 0x1b941ad88df1082 0x8c46c802b1182 0x151c12b88d28077) (w 0x1bf425b827106a2 0x236401588c10076 0x293c1e7807117fa 0x271c520402b800a)) (q (w 0xee527807113f6 0x3cda015c02b11c1 0x162c2c6852308c6 0x302441f8867197e) (w 0x2ad454e901906d2 0xb64437807113c2 0x106020845c81a3 0x30c2015c02b11b5))) (q (q (w 0xf4c58a90610e06 0x194c6a5841d149e 0x27ba12bc07117fa 0x258431a82db0ff6) (w 0x40bc20e82570a96 0x275c5fe86531a96 0x293c1e9807108e6 0xd7c019425791c2)) (q (w 0x3e045b88ac51ef2 0x18ac4eb8a4f1a5e 0xac12b88e108e6 0x102002c8db000a) (w 0xef45348bd50872 0x51c06d8543106e 0x3e8401e807113c2 0x1446a402b8046)))))) (q (q (q (q (q (w 0x1e3c1508238800b 0x1c8c3f182f71022 0x4074897403398ce 0x144444041856a) (w 0x40243118644800b 0x20643f18a3f1bea 0x32f42a5854f101e 0x11cc5f689fb197e)) (q (w 0x8442042578dfa 0x1446f82718046 0x239c05d88c28543 0x27ec2a387170042) (w 0x2fb408d40bb8046 0x46e520851d13f6 0xafe49d84cf1edd 0xa8405d811b1181))) (q (q (w 0x8446940bb800a 0x3a5c0af411b8046 0x11cc16c861b021a 0x1cf42c188c118ce) (w 0x1415080bb0236 0x147c0c0816c8177 0x2ec46090610a3a 0x14150873d0236)) (q (w 0x252409789448177 0xedc46c80b3084a 0x1b94002802109fa 0x27ec2a380bb0e2e) (w 0xa840118a410a36 0x19cc10d800e82bf 0x2284226812f0252 0x1b942a38781084a)))) (q (q (q (w 0x2522094c3b70e2e 0x1a6c059809f128a 0x64c12388aa813f 0x2f9c5ce897b0d96) (w 0x86c007812f0bca 0x27c88a857b0122 0x20ac34d88730be6 0x2b3c09490610a36)) (q (w 0x8427e83b711b2 0xa8438b86e5000a 0x6b40d580bb0046 0x2422048c8db02be) (w 0x8bc856409f9f3e 0xda4191850d1972 0x270c0868dff1e2a 0x233c386871905b2))) (q (q (w 0x1c45fe847311d6 0x19cc15c8ab68167 0x10bc0a289b901b6 0x29342a38549099e) (w 0x2ee0388bfd077a 0x4bc2f282ab009d 0x418428d84c5128a 0x2cc1db869b0176)) (q (w 0x21d404f827111d6 0x13f439e803b0356 0xef437280050042 0x8c048807117fa) (w 0x27845a88a408077 0x9fc39d82c6809f 0x2d44633409f85b2 0x313c04f40b38332))))) (q (q (q (q (w 0x27e239862b1386 0x27e04f8cc11185 0x131425e80ff1289 0x2adc4a282b88177) (w 0x26e42bd867304f6 0x23941db85b30176 0x27c18b8cc111ce 0xef401d85f10166)) (q (w 0x8427e873d17fa 0x24403886e5000a 0x3748ba403b8046 0x27845f6805d0e9a) (w 0x73483e405d80ca 0xffc6c3840907ae 0x160c2c3851f0a3a 0x24602e80710e32))) (q (q (w 0x131415c92231371 0xef4267814501b6 0x151c2c28bd507fe 0xec46d409f80e2) (w 0x2ee4a388d28077 0xdfc656813f172d 0x3a0c1ff8549084e 0x92207fc3d508e6)) (q (w 0x3fc46d41298a9a 0x1401082a111a6 0xb82002c0230076 0x3c6a01dc003022a) (w 0x135c232846d092e 0xa445a983ff0f0a 0x37fc06e814114ae 0x235207fc9af021a)))) (q (q (q (w 0x24940d84005800a 0x1c3443780dd022b 0x29420afc2d91f22 0x2f420b6c3d108ca) (w 0x2e5c6a9849715da 0x37fc5bc8785125a 0x22220c0c3d5021a 0x438c3454005800a)) (q (w 0x3dec6338e970c52 0x6bc64f88770b06 0xb6462780e10f82 0x714516419388e6) (w 0x43c21f84d518de 0x313c4e1844300d2 0x1a6239862b05b2 0x1f820e2c51d165d))) (q (q (w 0x20cc3df90cb0c52 0xf444b6422f8f7a 0x1efc406822f0806 0x91e5bf8004845f) (w 0x9c67a08adb0821 0x181c1978c4b0ba1 0x234a13dc6e10b66 0xf3c5904247848e)) (q (w 0xef40a28a690206 0x13a47778f3501b6 0x6c213fc6df00e2 0x2dc3e18bb5189a) (w 0x30440cc8efb0fc6 0x406a150c6fd0e82 0x3d444a8804300b6 0x37409d8a570642))))))))) (q (q (q (q (q (q (q (q (w 0x1bf43a082a101be 0xe1c05b405b85b2 0x216a150c9e71df6 0x7fc43542ab8332) (w 0x4ec52b83210336 0xb6443782ab01ba 0x8e417a85008337 0x20f470980430a42)) (q (w 0x1f8c40788290f12 0xcc06e80710fbe 0x37403884b715da 0x3bbc10485608557) (w 0x11b408089da8573 0x29dc49f8ab108ca 0x320425882fe8203 0x14dc0308dae858f))) (q (q (w 0x36c777890110fe 0xd1c2308477058e 0x13a4329902f0c4e 0xb6c7bc874680c3) (w 0x82415882fb0d62 0x8c2bf81010ca6 0x36c2bf82b88203 0x1446980610202)) (q (w 0x84c19a4061848e 0x18603088e08203 0x3de453b83f50bd5 0x3e040cc81490412) (w 0xffa15cc6fd15da 0x25bc320843b16ee 0x188c37e903d16e2 0xb1e06e865310e2)))) (q (q (q (w 0xf641fa87b1028d 0xe147bc8a770bd6 0x37410482c71832 0x2dc47c082b901be) (w 0x76a15cc6fd15da 0x1ef43e487ab0076 0xf640d882fd0f7e 0x41642f584770d6a)) (q (w 0x3e041048f7914ee 0x21c431186fd15da 0xee0cc82b90ca6 0x17ac23b83d90229) (w 0x30641c28f7914ee 0xec06f80dd058e 0x1bf457682b90412 0x1844708f8116e2))) (q (q (w 0xee12380050afe 0x3de208aceef11a5 0x13fc01942098332 0x82406f80dd058e) (w 0x34bc37e8aed0082 0x3f8c0388f8116e2 0x15fc01d806111c2 0xee08d8247000a)) (q (w 0x18604e8bff04e1 0x46e01189470075 0x8263e992530f11 0x3f92123c03d122d) (w 0x9c661c89ed2076 0x119c25b8f990931 0x1bf423b806d1b36 0x8c409780608573))))) (q (q (q (q (w 0x14dc41585f3150a 0x230461a88730ef2 0x3ac13883830572 0x15fc3728c391f3a) (w 0x238401181990e2e 0x410c5794061935e 0x1f043ef90a90362 0x418c0a281070412)) (q (w 0x4be4f086171f22 0x6642bf806100e2 0x3e742f58f7880c3 0xf5447081991f02) (w 0x46c2bf80610302 0xcda030c03b000a 0x8c426a8e130706 0x82401a810b07ae))) (q (q (w 0x1c406e80df101e 0x16e02d821e806b 0x29c4118bd907f9 0x3ac08584848413) (w 0x9c637e8aed1316 0x450215cc4b70411 0x121441187df0c52 0x1bf4576805f1b22)) (q (w 0x12dc18182b8858f 0x1bf402d8271058e 0x20c4280405b9872 0xae41558b4b05b6) (w 0x30e406e80df0066 0x1c425b804115da 0x408451f42718dfa 0x9c43118b3b0a4a)))) (q (q (q (w 0x16c0388041096e 0x30e437e80dd01be 0x3fe07f821e80b7 0x3dc41e8846507fd) (w 0x18a4343421f8bfe 0xae4104870108da 0x1492138c16d00e2 0x2fec4b082c789fe)) (q (w 0xc0e59d85ff070a 0x142bf805b11c1 0x16e01d80610236 0x405420c8b770571) (w 0xf5437e8c391882 0x33fc74f804c8573 0xf542d786230fee 0x16c15c88e0809b))) (q (q (w 0x18406f80dd0236 0xef413d405b8076 0x21cc46b84771b2e 0xf4415b8b9080c3) (w 0x11dc6cd8ba30d06 0x1843118b7b10e6 0x26bc0cc88d91182 0x28ec1648b5884f7)) (q (w 0x3e2c00680b90942 0x2f9454692210ce6 0x16cc0f48607065e 0xbea006cacf0db2) (w 0x250c11840b993aa 0x70c29b856d076e 0x188c05c82318706 0x2364460800d11ae)))))) (q (q (q (q (q (w 0x131c00289af04f6 0x46c02d873d0076 0x409486f8ba2801b 0x327c3118b7b0f1e) (w 0x230446c887300c2 0x1862bf873d01fe 0x15fc39e80ff1181 0x31cc05a8d1281ff)) (q (w 0xedc4158f410be6 0x14dc2b68bcb0d36 0x8c06d803d0386 0x37403080ff11b2) (w 0x16c002800d01be 0x4ba006c11b0076 0x20b2030c0710332 0x306426986b91b0a))) (q (q (w 0xbd413886ff092e 0x1c47ea8f8505ee 0x51a05ac0dd01be 0x3fe038810d02be) (w 0xd41b68801074d 0xcc1c282db0a0a 0x9c420286ff0556 0x37406f816d00e2)) (q (w 0xaf407f82b50576 0xc0a01ac061016a 0xd45f881cf0c46 0xaec15a8bbf0a6e) (w 0x18406f80dd016a 0x15fc006807102da 0xec02d873d000a 0x366c439400d8236)))) (q (q (q (w 0x354c7b8403587aa 0x19547408f7080c3 0x2c345cb8c191a3a 0x2d61ea892d1e3a) (w 0x2302077c13d01dd 0x105c03040ff8302 0xbec4f986b51326 0x15fc07f823107aa)) (q (w 0x3a041c2870680c3 0x1adc24b86550cae 0x3c745868b97016a 0x13407740b587aa) (w 0x15fc05a806101be 0xec002803507aa 0x236c006811b00b6 0x36324800e800b))) (q (q (w 0x2f1201acaf70335 0xee7bc8923154e 0x29b40d8846f07f5 0x319c42c898c809b) (w 0x3e44386826306d2 0x133c20c882280b7 0x1f7c07587570aaa 0xbd40fd8e8c80c3)) (q (w 0x15547ea823b05ee 0x374038875718d6 0x2d2c42b40b58dfa 0xec812898d083e) (w 0x37c02d80710066 0xce05a86fd01ba 0x17fc8048f3f0b29 0x227c01981cf1676))))) (q (q (q (q (w 0x37406f8071016a 0x2d611290d08067 0x2cc44b085eb1789 0xf6c80a84191f3a) (w 0x258a075c19907aa 0x82435b8c671d2e 0x37c21390671ee2 0x106407588230812)) (q (w 0x3c2c1ea83db202a 0x1d5426683fc81ff 0x45da80150d72 0x266416c871d1052) (w 0x46e4f384830fa6 0x8cc29287430641 0x1d04241811b0a12 0x1bf416c830513ce))) (q (q (w 0x160028888825f 0x6b477b8d2b11ed 0xb6403681490212 0x26640e38efb13ce) (w 0x6b423a8a388213 0x57e24f86df027b 0x283478683a320a1 0x21cc167824d03ee)) (q (w 0x266413781c70212 0x234a084c60b13ce 0x57e03688d502be 0x30d4298817d0821) (w 0x21cc46988df0a22 0xd5c08480db02be 0x8c00286e511b2 0x2dfc46941099182)))) (q (q (q (w 0x239a084c10902fb 0x23820c0c90b0042 0x7ee011819b8042 0x7ec475869d11d9) (w 0x234a0fdc0230302 0x89601182098336 0x426002810903f5 0x57c0fdc55d10e5)) (q (w 0x51c54783fc8463 0x237c11888d8849b 0x40a44698109000a 0x144a084c8d30212) (w 0x305c4dc826500a2 0x8c4a3810880a3 0x7dc1e78b828213 0x71c1de823914d2))) (q (q (w 0x1c431b8cfd2186 0x4ec65290828463 0x235c64c8d451f0a 0x2bdc038868101a2) (w 0x9ac50a40d19182 0x2eec06f813b194a 0x22546a28f8503fe 0x231451081cf1932)) (q (w 0x14068802b11de 0x268a015c10900e2 0x2eec510807100ca 0x18fc6064065839e) (w 0x150c906833902e2 0x6b41ad89b110e6 0x235c51081f700ca 0x1411886df0dca))))))) (q (q (q (q (q (q (w 0xac46a83170046 0x236408480050462 0x9fc469402b91a6 0x237c08488d90056) (w 0xae46980230336 0xaa032c2e10b29 0x247a015c023128e 0x11a443686610a96)) (q (w 0xe4a068c6fd17da 0x27b406f80dd0b0e 0xb6437e89e7145a 0x101c4c741099822) (w 0xa820b8c821104a 0x1ae40b8800301ba 0xe14241825d1052 0x1a5442e80d10212))) (q (q (w 0x1bf43a08c1105b2 0x217c5de8c588007 0x30440688a9d10ba 0x3c2068c6fd0e82) (w 0x3c6082813b04b6 0x32f4082c43b10d9 0x504021841907fe 0x1f9415080b710ce)) (q (w 0x253452b83a112a2 0xc06880f105c2 0x2324001cc110e82 0xa078c6fd11e2) (w 0x78c02840038dfa 0x14636f80d50b66 0x82c31684ff0fb1 0x4268128c670742)))) (q (q (q (w 0xa82044caa90111 0x13fc43641418a12 0x16e421d8b810812 0x1ae420c83ff07fa) (w 0x2dc0b88a570086 0x50406f80dd0276 0x1efc04481b100da 0x1f6c12e87df10ce)) (q (w 0x14447781090fca 0x1d0460882d901e2 0x1a0400188e30dfa 0xd9a001c0050056) (w 0x18bc7f240439d62 0xc4604089870e 0x78403e8b548007 0x21cc1658c95001e))) (q (q (w 0x26c40af840d1056 0x2364469860b062e 0x342001c0050006 0xd6038889f006a) (w 0x73c44a90090075 0x230205bc071113e 0xac0028681006a 0x8ea01ac8d50006)) (q (w 0x34637e8c6b21a6 0xec078c43718cd 0x42603880d1113e 0x402481281c71309) (w 0x227c05b803b11de 0x424478807101a2 0xac18b80b78d02 0x5f40018035000a))))) (q (q (q (q (w 0x1f0c02f804c8007 0x309c5a9855521aa 0x295c03289510f1e 0x1d0406f80dd1316) (w 0x26bc608810d1bfe 0x1a0446086fd0306 0xd6001802b000a 0xee7ce81990075)) (q (w 0x2354568860b1575 0xc026c31711b2 0x182084c035000a 0x78c46b85090f12) (w 0x40c0858107081a 0x6647ce860b062e 0x12241678d1280c3 0x51402c806d10e6))) (q (q (w 0x18646c882b00c2 0x41e812899518cd 0x5067bc89271789 0x5041c38ee904e5) (w 0x1bf42a98555020e 0xe7c0818ee2820f 0x2d0449180650ca2 0x3b6c7a340658dc2)) (q (w 0x1120a0c5f905aa 0x10241b483d71b0a 0x104414882970826 0x37c3288669178a) (w 0x41c140836f0282 0x1942a385530aaa 0x18406d81b70a6e 0x2364568860b0dc2)))) (q (q (q (w 0xd418b81090afe 0x1a04001802b0e2e 0x16c05b4035800a 0xcc01d40458d02) (w 0x15fc02d807101a2 0xc0158035008a 0xc7a001c0050d02 0x4f2019cc5d2072)) (q (w 0xc104403580da 0x8447c403b8046 0x1b244ee404591c6 0x17dc06d857b0ae6) (w 0x1b6430589af143e 0xd2446040618cce 0x182c36c866700c2 0x1437284fd11b2))) (q (q (w 0x18601d84c70046 0x23840308a4311b1 0xfaa030c003000a 0x73c5a340658ada) (w 0x28c43c8bda816f 0x16cc301800f1512 0x235c05a882b1b2a 0x1b941db835b10e6)) (q (w 0x2dc36c8023000a 0x2440d581ad18ce 0x230446a807100ba 0x16c26388d911c2) (w 0x18434080030076 0x232202ec0050056 0x2302048c90b0816 0x17404888e120de)))))) (q (q (q (q (q (w 0xac002868100b6 0xe01d80610006 0xae11a8c5902dd 0x102465f85010b15) (w 0xac06e83690f12 0x36245548d090f3e 0xae16c85af1a1a 0x308c4e988271b69)) (q (w 0x8d41f682fb0a12 0x3f14516403b85b2 0x25341d08d0f03aa 0xec06f80dd0276) (w 0x36242d7802b1a1a 0x2dbc61d402b85b2 0x26641ae8f0d038e 0xee16c823505f6))) (q (q (w 0xb3c552867116d5 0x1e74200887308c2 0x36c2618055077a 0x184431b836f0076) (w 0xd5c46b85310a86 0x1b9424f802b11be 0xb646c48317000a 0x235446980230006)) (q (w 0x1b8c01a81fa8057 0x234c46f88c1093e 0xae46a802b000a 0xac46984a511bd) (w 0xae0118209000a 0x400201dc38502b9 0x126c4b1405585b2 0x1c742d78cff0d72)))) (q (q (q (w 0x1bf402a82e11ed6 0x16e16c8d891822 0x11ac2c390171701 0x4fc5da8ef70802) (w 0x15462c805b1812 0x304416c8d890fbe 0x1774280403b8076 0x405c8108b811682)) (q (w 0x10041e9846f103e 0x6c45da8ef707fa 0x1f0c62c8c09027e 0x6643f187df00b6) (w 0x16e60882d91b12 0x3c8c20f865d0a09 0xe148128c671546 0xa9a02ac05b00aa))) (q (q (w 0x3de43c7892307b2 0x29b404c405b8fc6 0x190202ec46b17da 0x2f145a085eb0a96) (w 0x18637e805d0cbe 0x319c28e80430339 0x10e16d9009204a 0x190441180a705d9)) (q (w 0x40340448e910a3a 0x1bf402e80dd01be 0x4034030804300b6 0x1bf402e80dd01be) (w 0x304401d80548087 0xc0201dc2d91b12 0x1a1443982cf00ae 0xec46088d30bb6))))) (q (q (q (q (w 0x40a446940558d02 0x2354340803b1182 0x40a446a405580aa 0xec46080550086) (w 0xc002868111a6 0x18c466f402b8056 0x100423585870bea 0x19c77b88591a0e)) (q (w 0x343c3f28aa9176a 0x266413782d90332 0xac104403b93ce 0x206c709402b8046) (w 0x20443c78d9107b2 0xf6470940558fbe 0x16e408878f00af 0x23da02ac0550fc5))) (q (q (w 0x3ac4a3405d807a 0x197449a40618046 0x153c3cb8ff3125a 0xdc2044d0151e16) (w 0x186030808901fe 0x451a044cadf119d 0x1e3c35a85af0f9a 0x52408580670fae)) (q (w 0x246785915d0286 0xea04cc0bb0045 0xf547858dff0bd6 0xbec2c18ff68077) (w 0x3fdc17e40b593e6 0xff41ff801d0b0a 0x384a05bc3d500ce 0x1f343c1881100be)))) (q (q (q (w 0xfc5af405f8f8e 0x1adc78785e91e3a 0xf540ed82fd0d6a 0x2dc02f8387007f) (w 0x66401d8791016a 0xf54785868106e2 0x3daa01dc09100c2 0x26644f382e104de)) (q (w 0x2460cc8f0b021a 0x1ad47878b5f0bd1 0x7417f82fd070e 0xf54000806707fa) (w 0x3df405c40678332 0x19c02f803f070e 0xf540cc80910f22 0x102c044403f9e16))) (q (q (w 0xec02e8073048e 0x8c2638681007e 0x325c124403b80c2 0x24b458685eb092e) (w 0x4346ff8b790f0a 0x92201fcf0b07aa 0x1acc24b844502b2 0xf544968f1d161a)) (q (w 0x2ef473e405f9e16 0xfc02f810b01de 0x1a04030803b01be 0xc002802b07aa) (w 0xa2c64090508057 0x21bc7ea82ff05b6 0x1774843403b839a 0xbec0e482b120a2)))))))) (q (q (q (q (q (w 0x1ec416e8bbb0192 0x1c2c69781450076 0x2f1201dc3d900e2 0x320c7bc823b0bc6) (w 0x34bc01d81990c2e 0xfe34280710e16 0x320c35a909d05f5 0x4142030ccb1182a)) (q (w 0x1860308869213a 0x19e0e48c811fa9 0x161403081991f61 0x2784342803f14a2) (w 0x1c2c6978067028a 0x1ad460a403f80e2 0x8ea030c86905f6 0x1f142ef81b10162))) (q (q (w 0x31c428388130d72 0xd9484e886f12de 0xac4828865d05b6 0x18401f808313c2) (w 0x5140338d2f0e16 0x29a4528841500e2 0x405c810403b8076 0x210c32e8557080a)) (q (w 0x1f8c7bc87490e8e 0x18401d83850dfa 0x34bc3858083007e 0x8240338071028a) (w 0xc00280230d02 0x329c160403b8056 0x11d4658881b0cfa 0xb6c18c87b1049a)))) (q (q (q (w 0x1c2c55a80552032 0xfe1a68d2f00e2 0x1ae202acc030c79 0x17843a28061904a) (w 0x1fa4160823b0bc6 0xb6c1ec8bbd000e 0x37438580550e0a 0x32c2003c07101be)) (q (w 0x204c3c187f10582 0x42744f78e131016 0xb6c0038a510b0a 0x10c01f81ad00aa) (w 0x1c438580dd01be 0x288402d40079a5e 0x37c0388c030fc6 0x45446a403f81ba))) (q (q (w 0x1a0400380db0ac2 0x204402b40079a5e 0x263442888570f06 0x1c1c28c6713de) (w 0x37c340803f05b6 0x1e038870b01ba 0x1ac470985e31969 0x2ef417c88130ffe)) (q (w 0x8e463b826b06d2 0x7244c08fd51df2 0x34bc06f800704b2 0x8c10480710e16) (w 0xac00180050076 0x6ac89f8e0e800f 0x102407f827500ba 0x151c23090150a9e))))) (q (q (q (w 0x1ca424684150abe 0xee01183d514a2 0xf4299894f0179 0x10841238a810dba) (w 0x131c340805d0112 0x1f1415980ce807f 0x21647ea8199202e 0xfc50986e71a16)) (q (w 0x19c20a80230d02 0x19c2c280831e36 0x157c2a3909113c2 0x2944394848d082a) (w 0x3ba01fc03b07aa 0x17c01f80df0e56 0x294439484150076 0xac00383d5091a))) (q (q (w 0x222400286810006 0x279c13789988007 0x15542a790d4800b 0xdc2578a7d0bfe) (w 0x75c3ef89ab1956 0x26640cc89e70236 0xfea003c6fd0e82 0x1d5426684cb020a)) (q (w 0x45da80150d72 0x6643ef8e951052 0x422c42e82d91332 0x1bf43a086950fa2) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,172884213855153324353265199180501043445780),(1,1245237),(2,30240126902292),(3,21104030011615395559457481054698668052),(5,8523427206779501207699),(6,8523395679382683140228),(8,9798991877),(11,31133049948863736154619920),(15,2040039),(16,17114521721),(17,983093),(18,136901613223976),(19,1108004270018470023),(22,118209782161460),(23,123707340300433),(25,20937409890438213715186062860912754694),(26,9076766473640214732817),(27,47832446869511),(28,15101264019),(30,16979533911),(32,4686022496002326732808),(34,1008875593884500054),(35,69823399006939383589814312),(36,1085493414545752104),(38,72846045597354987298152488),(39,65289225891826956536905753),(40,1085494519158988840),(46,1008874494372872279),(48,120897083408421898657611794),(50,17114734817),(52,2555893129225665282793059989659672),(53,72846267120461842346066065),(57,4649043430118823223321),(59,79723788034088),(60,84121834545192),(61,5172611201923062654970348990144564),(62,79723788017704),(63,84121834528808),(64,1085487367232561192),(66,990910677626429492),(67,9334872240000218857513),(68,963870384137904182),(70,1148550406399467560),(73,463918594536169494),(74,9408924967160140472465),(75,1080990362929733719),(76,14362312757),(77,247604632505741808273891450901),(79,42373828137108045891304669998408278041),(82,74357719596926305678991495),(83,3689754181594427990020),(85,549710667369788644338594611334),(87,631423777755140872551546732710),(89,972885280040640565),(93,14362312825),(95,572025879736803407),(96,9408758316381741719697),(98,373811964620619780),(99,1035875746742345753),(101,56630217744391),(102,127008962437172),(105,1026939472229482628),(106,1085494519158989007),(107,609131486839352852613479792665),(108,14429610036),(112,4426869444992736445571013873323709903138914308),(113,8892253978218906919048),(114,9076626847212118368308),(115,123707340300328),(116,10000425012),(118,1080947483116642342),(119,30226355539100274184593412),(120,38388006963239392224124969),(122,6936804518167793008680),(123,16711983319),(124,10268876852),(125,10000310324),(126,16712081633),(128,74355948497810652570968104),(137,9445881440274957656089),(139,7969822190145161560104),(140,968374534258720808),(145,824242854582960260),(146,609131789255712106652380577924),(148,171520924371681629496027257908294620225554),(151,2576175538829501420657744336453652),(154,1139511322648936488),(165,1040450275608486041),(167,115461875015732),(168,55616491349509745386078248),(170,7969822190145161576488),(175,1040454664996462609),(177,932349589020999830),(179,42374254142003659302199251840791838760),(181,311994743623349234970693132364),(182,508954591950610457),(185,633902378027490735708811419831),(187,9445881522749202899166),(189,118211258556468),(192,1035897191648772182),(195,968375085693083798),(196,3209981195395692404740),(198,1148540510660558981),(199,139647976980504),(201,171523084407751979196369006463749072363544),(202,631423777865821340842898915368),(203,16711884824),(204,68723436593172),(206,309518863434048459936100737077),(207,1085485721589309585),(209,9408924972111030395086),(210,77380587629366378151846072),(226,563012082338586711),(232,463926291520102405),(238,88255274414892394825711620),(239,95118829191208),(241,1085494519158644776),(242,90718635196456),(243,125905154768936),(244,127008962027560),(245,138000320208948),(246,125905692565556),(247,20771479598993610828204317588674912281),(248,5192925804921125558695574080061585),(249,1026915284114505769),(250,9408924972660919164967),(254,463922444504473607),(257,30226724586609126750650438),(258,18740600954530314533937159),(260,8456708182),(261,69825297080375),(262,8191286718313780134033),(263,2576175538829464572208891725987884),(264,27204041017110589860069415),(265,100617059360808),(266,96218475716648),(267,127005338427432),(268,100616522227752),(269,119861264629893),(270,127004801294376),(271,309519165702423881585854701576),(273,12685000756),(274,8456421429),(275,77077913371533558714646569),(276,9335169494070380101673),(277,574473698252265853157117050920),(278,1116994424627699753),(279,48020917240859311758458829888603947049),(281,1787976884513071108),(287,1035927975692148761),(288,103365100068916),(289,563017027187785773),(290,8597011484801921089576),(293,8486470652292165214248),(295,8560081975006121230376),(296,8560118003803140194344),(297,8560118009300832550952),(298,8560118009300698333224),(299,21104030014091276007066705870251720736),(303,69823915430190760080146472),(304,14698610836),(310,4686035973815725793318),(313,68727664771117),(320,9298158932674152136757),(321,846777896961876020),(322,138554371768461),(323,563003285842878544),(326,4169428084749983195183),(329,30239925592079),(334,77078282337941882249027756),(335,4990047223805073543605530114949160),(340,7969660041314437996604),(342,4685981958108659130390),(351,436901396495933457),(353,97318524297256),(354,132503030849576),(355,34155881065300962478047236),(359,132503030603816),(360,633902377325933420680353079318),(361,4990022472863264578890443010678809),(363,5192928279894472799186767297429638),(369,508962289739964421),(370,12282388532),(371,12550823988),(372,12013690932),(373,7969876226740264353879),(375,101708315557912),(376,5030572426814613989120105539313717),(377,38387195238940656766492694),(388,103916265185332),(390,76770590011705133063413782),(391,846777896961998900),(392,828760198978109492),(393,846774597487591476),(394,846777896022474804),(403,1062976521021718568),(404,69822255308792517060386856),(408,7969682559312574849084),(409,855785096552431766),(413,101166680678452),(415,101717106917416),(416,101717107744820),(417,136901614297140),(418,101717107744808),(421,391843406902722585),(423,9445854497300932665396),(426,1117018609252900881),(428,1116994424628510761),(435,37782953708079925550268453),(437,15101255732),(442,1139543212245655767),(443,8302025743846857711668),(444,455615737116792050061920739380),(445,77077544414117043821928500),(446,1153058409375260724),(448,7969822186296535294004),(452,563009333827764284),(453,123709756219444),(455,102815344263220),(456,1121500773102043188),(458,1031422182813761588),(459,62127776178221),(460,1148544363515281623),(461,572024230469443663),(462,508960086690045957),(466,1071983720276615208),(468,787367950760942625581515055150),(472,16980049972),(477,224851335888900),(480,38388006958739093010702380),(484,26296276646654006083641348),(486,20098056261950449128321303060289080939612907880492),(493,572025879065714767),(494,37783101291044112863518745),(497,9076798001593970188423),(498,9187451426842451410996),(500,16980574295),(504,9408884439712303341743),(507,87046238094972701852762121),(519,563017029201076269),(524,69827377602630),(536,1112516666678607941),(537,572025878931587117),(541,69827377635407),(544,314474553042879639991171342361),(545,2535516618647980040922327681220612),(547,7969939277134644887632),(548,4058707082415199346702),(552,7637744768020833730696),(554,1085487366695616552),(563,572024230469304367),(564,572024229395554336),(572,508966138030661649),(573,277328795487595776311523065872),(577,1783494176009527342),(581,1013428673682939944),(582,463918594938707993),(584,125358822285364),(585,1148557009911996468),(593,8892371075657509290024),(595,572013783363805209),(596,17114521624),(597,125908712800453),(598,16711884896),(601,563012082338209833),(603,563017031214538760),(604,70126147123818736689381428),(605,1148513572759175208),(612,1031445275443667077),(616,508963389251969103),(620,626472924587502940611713089588),(622,12282175528),(623,999917878962077846),(624,9076626847211917049908),(626,123709823795353),(627,9445854497301805334568),(631,1144046262183272535),(632,9408839364679943987252),(637,1121496923536261172),(641,1085487370991141009),(646,53332421566486),(647,140200014716980),(649,1085494519159013582),(650,5192928279894509769247105644683286),(651,9335083923479846879284),(652,118210654576692),(658,4169419075903608242180),(659,9445881507354026573984),(660,9408924968811891458263),(661,9445746398265492471968),(662,828760199582089268),(663,139100905914420),(664,16980336855),(666,77078356174386844823642137),(668,5963711797206095015914076960366596),(669,1031448024693031127),(672,9408911456361258533036),(684,65288783462737805420044340),(695,1022418281489924148),(719,490926998093725742),(722,139102718148660),(723,72846230033291969760231464),(733,68726255132717),(736,69219342092158518741434516),(740,1139547610292166844),(741,972895730904744068),(742,1049457474527338644),(747,8117540254073347932212),(748,66494130186100789196529668),(754,1040435979809603719),(757,56629546967087),(759,8412706204990915739700),(761,80274080735272),(763,609138438975003871652071530521),(765,990907379897016372),(767,68726255362056),(768,101167016558644),(770,1121500773101895732),(771,128108608659496),(772,1013430876531531828),(773,132506789404712),(774,1031425481684066356),(776,132506789388328),(777,136904835899432),(778,136905372803112),(780,1080992019110461481),(782,1117024664621465641),(783,1117024664621449257),(789,563012081197359145),(793,17181941812),(801,648580471500079129),(803,8449437548705657290792),(805,120960708714548),(807,136901479923764),(818,1148550408010080308),(823,9445881516150320775343),(828,1148555360443424943),(829,1121523861571182644),(834,53327991832593),(836,1031444175865364628),(839,1031424930250530868),(840,747680009971744820),(841,55616048501530842670792756),(843,77077913330979720786182196),(845,2089179),(852,572019281996030039),(853,69272856854552),(873,77075810226494035533922327),(885,140199410892852),(887,103366442246196),(890,1031427681042202664),(901,572013780679335944),(903,9408924968811555815614),(906,1044961019980455988),(908,53332153065480),(909,846777896962039860),(915,70427898931851280142991412),(918,250091091976681944363867111428),(919,8560320698770512724020),(920,1130504672546816052),(921,139102650925108),(922,74355948493304302285168775),(923,77380661294669607016521769),(924,950360687451996212),(928,572024226576769071),(935,100616321048628),(937,37782510954677715259981856),(938,88859811125191751070040070),(941,127008694263833),(943,1153061708313116862),(944,9372085536505726763060),(947,631425893670518148126872502461),(948,572013784303329327),(964,218254266122244),(965,77379554490088415019925649),(967,222652312633348),(968,311998672964313385240023711769),(972,122604070346814),(973,1085494519158644788),(974,53330877554705),(977,108097937136992260),(978,4685936913316292403225),(979,3252501),(982,120960776290356),(985,101715093651496),(993,3318049),(999,3350821),(1001,3252519),(1005,216057927548972),(1006,69827377618952),(1007,217707194990636),(1008,216060075294796),(1009,222105241501740),(1010,224854020571180),(1019,508963389520404559),(1020,572024229395554366),(1026,2576175541549400078894363406999606),(1027,8892344033168151609384),(1028,8560329682882506645654),(1039,222657145061452),(1041,217709342736460),(1045,1499283),(1047,216060880781411),(1050,2576175538829280073252304631316526),(1051,120960709066900),(1053,71939646596761006392098838),(1056,16980295801),(1060,3285359),(1061,4058747614811174461495),(1063,100615582834820),(1072,454900949786730537),(1074,3320765255822310834192),(1078,110621398517234025747955790),(1080,572025879736991852),(1090,9076694405056833142919),(1093,14161658060),(1094,16980090932),(1103,4686035973815725793288),(1106,9408830365177337749556),(1108,70126147029240944149037108),(1110,15101001881),(1115,4685981958111276490793),(1117,1139547610292166804),(1118,70126220505419381507285014),(1149,1148550411634647175),(1155,562979093835259945),(1158,463909248687333417),(1162,15053106167432971141196),(1164,56631157776466),(1165,139105000063164),(1167,314474552969038610054706028588),(1169,69827377741886),(1171,33854018585804027250196524),(1173,463909248217456662),(1174,56631157776406),(1180,8412152194057900466201),(1181,53327991848977),(1182,70126220505415531538866201),(1187,8322490455),(1190,34088551882774),(1194,633902378359595112352035946518),(1195,10268893316),(1200,3320765255823988736044),(1201,314474552710833739215743172652),(1204,141303955308668),(1205,1112490274037334068),(1206,1459221260218761286),(1209,123705327009928),(1210,17114325164),(1212,141295700902008),(1217,101708449775640),(1219,127008694263961),(1221,69825095983126),(1227,828752501658509364),(1230,8214690364031415881901383115702304),(1231,56628540219439),(1234,1153058408301273140),(1236,118757524570247),(1238,9408668240540568223894),(1241,9408961006404734492724),(1243,61026586763311),(1244,1810638),(1246,617049777489969193),(1248,30226724586605827746005062),(1250,56631426146372),(1252,1148557009912398008),(1253,82473305399348),(1254,10805780576),(1255,563012082607030340),(1257,69825498669118),(1262,981903480117117076),(1263,609131789255712106102624796806),(1264,22542136057876),(1268,10268876934),(1269,1040453574210543766),(1270,69827377725500),(1271,454896551270432809),(1272,9297843639466133823521),(1274,1148557009375502524),(1275,65286606454170690079088693),(1276,572010484829143110),(1277,62128917299232),(1278,563005485335617581),(1279,2555863417153749640113457493278761),(1280,33854018585810625662386222),(1282,1148548762098712766),(1285,999903581619470359),(1288,103366039732276),(1289,563009333156831302),(1291,76171182117838041390874820),(1293,9445881510652964102334),(1294,4612194980714175127593),(1295,631422266376505425373113540633),(1298,136901614051380),(1299,7969844701544349311077),(1301,563012082606932016),(1302,32989040255012),(1303,563012082606768164),(1304,103912238432364),(1305,9372085536505726689332),(1306,16980091054),(1307,923341288442593425),(1313,1148550411634614312),(1314,136904768676024),(1317,140204578291884),(1318,62128917102600),(1319,508960088904769561),(1320,43985163067417),(1323,30240126844950),(1327,16980353230),(1328,391851654179504153),(1330,75323056635921),(1332,38487470710809),(1333,123709555359796),(1334,68727664648261),(1336,1220660),(1337,140204713123892),(1338,9076770979995400216723),(1340,8560320698773867495464),(1345,55529901105197),(1350,77077581330138584218648710),(1352,77077913267912831046582324),(1353,1130506872912248884),(1354,9187586560124268249128),(1355,51682885427219),(1357,34156213048129349400985616),(1358,30238717452295),(1359,8117233995004431229007),(1360,4685936918815998140457),(1361,69826370822199),(1365,68726725288027),(1366,391851654649405462),(1367,572010485164728400),(1371,1148555359906676919),(1372,454892702174330888),(1374,314466089934835922396606816260),(1377,8892267487368991350926),(1379,166646381895917574),(1380,463926292795170823),(1381,18740379584585983085174805),(1383,127005875298344),(1384,127004800630824),(1385,1148554809278128180),(1386,936832844864536709),(1387,1121531562716233881),(1388,123707340300340),(1390,7010483408622471749767),(1394,120409141018772),(1396,896272954856759337),(1398,563017031214342189),(1400,1153058410315186401),(1403,571987392802971689),(1404,1044961018638082147),(1413,72846304058972241673969799),(1415,9408911450314413629510),(1417,8892267488468502978696),(1421,463924641380343855),(1424,1108004270018969750),(1427,311998672632244962616758673449),(1429,215426351327753424556846628868),(1430,103366375186484),(1433,56631157776422),(1435,69521425955105634350530710),(1436,4685981958109665878057),(1440,69827377872990),(1441,77380661380305078804144288),(1442,1153054010859249824),(1443,309518863470797812551794163720),(1444,563017031214735420),(1446,1148554810351878184),(1447,21103583771368225432713768973826670598),(1451,62126970511368),(1454,7969682571959239868456),(1456,56630687752199),(1458,9408920468511067455663),(1460,77078097730863163929305140),(1462,2039910),(1463,132503634845736),(1464,572025879736934494),(1472,69827377856604),(1474,15101100185),(1475,125908578574484),(1476,60480052453414),(1477,8191210148874247389329),(1478,1031442522436575284),(1481,314469716712371345072197058604),(1482,8523251547150365376687),(1483,67625804152854),(1484,1121522211564716072),(1485,9076834030941080043654),(1487,633902378396466153429483135184),(1490,72846340749789057327202344),(1491,8117414167029421744180),(1496,999899734134145169),(1497,8892375605650314944687),(1498,37936842579973),(1503,131951059410985),(1505,77077544427636638461911080),(1506,69827377872958),(1507,9445881516150320717996),(1508,76773504727881966606950425),(1509,1148544910317723688),(1510,20937876514619975096159613612529664041),(1514,43985028849689),(1515,7268584671377546231884),(1517,77077913371533559049035784),(1518,572025878663061551),(1520,9408924968811891458255),(1521,14161068164),(1522,1040457421293019176),(1526,68725986926624),(1527,562980193548214313),(1528,4612194980714644938793),(1529,70126220505421030774726681),(1534,62128917086216),(1536,140754200223928),(1539,9445881440274957656105),(1541,4685981958111746252841),(1544,572025875844210733),(1548,68725852823612),(1550,76170812957718852141391897),(1552,47832917008403),(1553,34088551653395),(1554,463901000940683289),(1557,84122438541352),(1558,563012082607079492),(1562,1318928),(1566,463924642386993193),(1567,1035883444330487849),(1568,572019281996062807),(1570,311994743623349224523654709292),(1572,9445818456959042035872),(1575,508960087898234885),(1576,1135039063399112893),(1577,572025879736918076),(1578,274751466596843564),(1579,4612172457768168833068),(1581,567488191557648428),(1584,15302434957),(1587,68725651234869),(1589,69827176046639),(1591,4648854256392002174998),(1595,59380540940324),(1598,563017030140936269),(1599,8892371076208741384232),(1602,486444287844851717),(1603,314470621930798349222781698064),(1606,247725470450524196),(1607,40878588658345834333469803795362250777),(1608,1026939476390346884),(1612,454893802491289620),(1616,1031448024223162516),(1617,77078245480472634096861318),(1618,33539064520726),(1621,119989651124386389173518340),(1622,14610384318460303433760),(1623,121502545199136),(1625,55531578957860),(1627,14967038156),(1631,1783495277937418316),(1644,9076798001593969721415),(1659,1148554810352247000),(1663,68726255534157),(1672,1040453574210543748),(1675,132506252427473),(1676,1040450275608289415),(1688,4685756755037546512428),(1691,2576175537620538721078412552167479),(1693,21104030014087648602418576122127507497),(1696,1148554809278136473),(1698,454896551404675113),(1709,6789226047682825166935),(1712,120960977502356),(1714,55617339782629798798172247),(1718,572025879736918108),(1731,28413077566733106960080900),(1733,563012082741321796),(1734,999917328870719671),(1738,9408924972111030304974),(1739,62126970576913),(1740,140204444491960),(1748,1153058410314793113),(1751,1013431976446263441),(1753,9445881521099398504670),(1755,65287897906426778783105092),(1759,8523368657784918974599),(1761,69827377619015),(1762,1153061708514320574),(1763,9076770979996205965462),(1781,9335137996365948010660),(1787,572025878461775924),(1793,508960090515251217),(1795,16980304025),(1798,123709555359892),(1804,8302025743848535875744),(1808,1135039063399170237),(1809,9076798003793396162695),(1813,8892253978219376681096),(1815,1117020816129425449),(1818,125909048418501),(1819,122060220588185),(1823,1148519072331514009),(1825,1148557009375502556),(1833,7969880750134456926341),(1839,120407261872268),(1843,1031445275376517253),(1848,950363987329343654),(1850,38386715538020300621275180),(1853,55531847393350),(1856,563017031214538822),(1864,563017029805056045),(1865,4169450601101000327247),(1869,53331011903505),(1871,309517654360668408464068411462),(1873,828762948495523990),(1885,4686036006804967399511),(1887,572025879535558743),(1889,140202833797270),(1894,609123930094064865856539369559),(1895,423386197419933721),(1899,4685936918815998140441),(1900,4169428084752130580505),(1902,138003474841748),(1904,4686035995257410584622),(1912,15053007084392475664460),(1914,1148550411634647206),(1920,139104932995124),(1923,463926292795285545),(1924,279805279992169346329320284185),(1925,56630687506451),(1930,391843405828882440),(1933,4649011904371877331020),(1934,56630687973398),(1936,47832447107091),(1939,1148555359436914863),(1951,38386900045993434027507756),(1952,123709689569425),(1953,28412966742138079974432772),(1955,124809335308436),(1959,1121528263174127640),(1976,432396697558696012),(1977,572024230469533775),(1978,69824827506767),(1981,1783478785128718412),(1984,572025879736934462),(1985,9076870067985173766183),(1986,454892702644117512),(1987,463918594066292758),(1988,572025878663061566),(1992,391843406902665236),(1994,463901001410486280),(2001,56630687957060),(2002,9445881521099197178046),(2003,1139536064412590180),(2004,314474553005990655443782287404),(2012,7896134314484615553175),(2014,423386197420032007),(2023,463922444504588329),(2033,4612194981816908029993),(2034,69827377856572),(2041,60480052510807),(2052,68723436593188),(2053,14647174208971610841094),(2055,310776963134562310),(2058,69825901322327),(2059,33853944789819433645621292),(2064,68726725271643),(2094,13221568582),(2096,62128917299292),(2102,572025877991931983),(2103,1148550411634614455),(2109,68726724984891),(2114,1819484489450373164),(2120,463918594066292761),(2127,1148550411634647238),(2130,2662693),(2143,9076838540037728886919),(2154,237713202851774116047855476780),(2165,7231862348606625349765),(2170,12282159236),(2180,12819292332),(2186,17114587340),(2198,100615448576132),(2201,51132458631176),(2206,8191178623127905370262),(2208,572024230469533743),(2226,75324130361361),(2258,1040432131183337622),(2270,139104932864184),(2275,53331011706888),(2279,53330877685777),(2289,628947897750361596845895303334),(2292,1085498917339742412),(2299,9445818463007429484711),(2311,7969822202790015082632),(2325,689131017068421252),(2356,120960373522565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742961 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec5da801307f5 0x21b43ef82331b86 0x1bf43a0820b117a 0x40245658320802b) (w 0x27f2015c2d90742 0xf0448f403b8b5e 0x40541ea841907b6 0x43c0e987a2807f)) (q (w 0xe1c5b08005145a 0xfe420e8724800b 0x27e2021c46b0a3e 0x90a02ac6fd081e) (w 0xf5416c8005172e 0x1efc03781ae800b 0x1d4c49387db0e32 0x2f742a78ebf01e2))) (q (q (w 0x370c21d83f880af 0x286c0b9822680b7 0x1dbc6ca860308fa 0x2f7407887e280bf) (w 0x1bc385896080cf 0x20e20c847b033a 0x20c0e7900912c5 0xf6c20c881f00ce)) (q (w 0x3bc2033c3d5202a 0xf5480b896d1426 0xffa041c7e51026 0x11ac28f83f907ee) (w 0xf543f187c30106 0x80c0fe8ac68107 0x66463390090a3e 0x1bc23d409187aa)))) (q (q (q (w 0x19c01d889f00aa 0xf5480a83db0832 0x18641780608077 0x19e47480211221) (w 0x399c71a83e3001d 0x245205ac49f0956 0x287410740b78a3e 0x2e637e8aed17e2)) (q (w 0x2f648386b115d9 0x2ae0b0812b0155 0xa064cb9f1b65 0x235446c88d3130e) (w 0x3460738002819f 0x32206ec1210005 0x2022064c47d0ad2 0x2f948f186771f72))) (q (q (w 0xd143708acf074a 0x39e1a28bc281bf 0x3ae001884f0945 0x213c03f89cd241d) (w 0x13dc09c89830946 0x236c460800311aa 0xdc267875481e3 0x5479f85ff0832)) (q (w 0xb643ed87d110ba 0x304400386fd0e82 0x4e446b80070056 0x3c40678c110006) (w 0x33c01e860b11be 0x2302003c8db0046 0xf3200ac8d501a2 0x14dc5c280f30e82))))) (q (q (q (q (w 0x237c60889f70dfa 0x6ec16c84f711ae 0x2354011803d0006 0x1e0038015019e) (w 0x2382015c0f30005 0x31840c240379486 0x14dc5c280f301a3 0x237c4fb83830382)) (q (w 0x236c00184f711ae 0x1c01e8015006e 0x1e01180cf11aa 0x37a01bc1e901d5) (w 0x2d5a06fc5b30c0e 0x122c0a940eb877a 0x6ec4ab800101b6 0xdc46088df1822))) (q (q (w 0x8c01e85b70d02 0x235427b800703d2 0x21ca000c003019e 0xbc450b805901d6) (w 0x4bc06d8ca102a6 0x6ec2d986070dca 0x37c00a88db12ae 0x13dc00084c70e7a)) (q (w 0x8c067803d11aa 0x237c001800703d2 0x60678023007a 0x563b780c90345) (w 0x238201bc0e701bd 0xa064c607002a 0x14c2fe40df82aa 0xdc46040e7843a)))) (q (q (q (w 0x1c46a80010192 0x3ae00180cf098e 0x21ca078c1bb0005 0x1b94178815322ca) (w 0x2a3207fc0230006 0x40c0738a5703ee 0x328450b83bd01fe 0x238446d86d90056)) (q (w 0xdc27b85b30c0e 0x3ac07880030192 0x2354263803d0002 0x23640038023019e) (w 0x49c02381568003 0x13b468c89e9068a 0xde26e8002800f 0x78c229897502cd))) (q (q (w 0x11e36c909f1b2a 0x4e417c8ac705f5 0x13b44f540c98006 0x8c4a38224819f) (w 0x64c0708cac81cf 0x4001813908e6 0x1e9c3e9853881c3 0xb6408880c881d7)) (q (w 0xc09c8f428193 0xb6417d82f90032 0x3c41d48f7a81e3 0x3244a68a570522) (w 0xbec00c80eb1002 0xb64001813905f2 0x313c07040c98002 0x133c73d40e18002)))))) (q (q (q (q (q (w 0x112405b40eb9ef6 0xa4c4db80eb0b12 0x21cc1dd803308ea 0x43c088823311ae) (w 0x31bc34d80470102 0x131c16c857f0006 0xf40648385070e 0x236c47080010046)) (q (w 0x176c11280e701c2 0x11d403184008067 0x2ed40468873008f 0x238407088db0066) (w 0x176c11280010006 0x38fc460403381ce 0xcc4c188e115a2 0x2da019c0030272))) (q (q (w 0x18c55783fb1b86 0x4e43a981af08ea 0x1f8c3e187e50006 0x153c1058c1117ba) (w 0x120c6558081976a 0xf446f8bdd01e2 0x42a782d91f7a 0x3262ed80330046)) (q (w 0xcc2a783291181 0x3244c185db0002 0x21ca019c0030272 0xbc40a983cf14ca) (w 0x27a40d981211642 0x13b424f86df1b7e 0x4372800311a6 0x8c18b80330bb6)))) (q (q (q (w 0x234c00388c08193 0x1e00180330192 0x2c6c241403391b2 0x29b463786ad0466) (w 0x27041fc80630086 0x31144398475238e 0x238416c8681011a 0xf540018139000a)) (q (w 0xb42046c54d0066 0x1e04627828d0792 0x15fc372808d11b6 0xc09c800511c2) (w 0x8c01e803307aa 0xd9c101408d8a8e 0x319c0218019018a 0xe1483d90090332))) (q (q (w 0xb640018139011a 0x6601983d516c2 0x25843c78bb51389 0x81c1c28c7d0fc6) (w 0x3c435786b3092e 0x6448c8b33152e 0xc09c8b61000a 0x8c01e88df0066)) (q (w 0x26dc2f5829a8033 0xb641038293133e 0x40c5da8db68067 0x1f8c1908c210f1e) (w 0x23616c800318b6 0x2cc60c841f17ad 0x2341c2907b18ce 0xac00184f70376))))) (q (q (q (q (w 0xc09c800516c2 0x2ca062c3d50066 0x6ec046815320ba 0xcc062892d0206) (w 0xac5b0800507aa 0x400184f70272 0x2354011803d11be 0x230200cc8d30032)) (q (w 0xf0200cc019006e 0x3afc46c88c11822 0xfa019c019000e 0xc09c88c1000a) (w 0x237c00c80330002 0x234c01b8023007a 0x2ac2a384468003 0x21cc615807908ea))) (q (q (w 0x6cc09082f102a6 0x13b401186e50056 0x16000849f0006 0xc276802b1c19) (w 0x400288d5093e 0x92c0c88e36800b 0xd1400384ed01be 0x40018005024e)) (q (w 0xc0d981868003 0x406e86e5045a 0x9c4d440058046 0xc37181271736) (w 0x1c68c89de800f 0xc093849f1b8e 0xc27680050dc6 0x295a003c099000b)))) (q (q (q (w 0x1446940199416 0x2a5c0408442804f 0x4e457b80270a9e 0xae00380010006) (w 0x15ec22b81f70031 0x144c84f8ef5044e 0x11c5a340198002 0x31bc1198bb50026)) (q (w 0x326464690090906 0x6446b81cf1a8a 0x1a6c5f782d911b6 0x6cc59388d911c2) (w 0x401580270006 0xc09c8069000e 0x1c000802b004e 0xb741e18b2a8027))) (q (q (w 0x27bc43082ff0d6e 0x40018139039e 0x4e00988c08033 0x8b400988ad11a9) (w 0x8c00086e50006 0x3a4428e82108027 0xec02b805504da 0x1bf400080030272)) (q (w 0x241c041402b97ba 0x2ccc14a80910d6e 0x31f443282568067 0x2f742a78ebb0736) (w 0x2f400181390dfa 0x1f8201bc001038a 0x6bc3df822f09a2 0x4e483089fb0a3e))))))) (q (q (q (q (q (q (w 0x71423980010006 0x222c23e8e188077 0x3cc0e08ca1097e 0x99201fc4f70a6e) (w 0x1204561910902c6 0x28dc20840478146 0x2b74007405595ca 0x397c047808b2212)) (q (w 0x170202bc82b02ca 0x15f42558bb11e8e 0x12aa02bc9b900ae 0x2b54915406984c2) (w 0x120402380a31626 0x1408f882b00ae 0x11e00181bf01e6 0x114c22b8ac30a81))) (q (q (w 0x3bd484f84810442 0x104202bc6671b2a 0x1dbc5a18c490a4e 0x1b3439a89728103) (w 0x12fc427800f0d7e 0x3cc27b83cb0072 0xe629b8003170a 0x1bf42a78c7d0055)) (q (w 0xae0138013062e 0xffc5ed83d511b1 0x473c23a806f077a 0x238443980270002) (w 0x2354003802b11b6 0x22e01588e08107 0x24b448c80331fe5 0x9c00080030272)))) (q (q (q (w 0x22c02b88d88067 0xc0df8013000a 0x1646d85b70066 0x236c02380950005) (w 0x1c04180050a8e 0x21ca002c8d50026 0x4019c6e506aa 0x12ac76e40478046)) (q (w 0xedc106875d1372 0x1b941408781023e 0xc0df80f30046 0xec2a388e10dba) (w 0x11c0568007006e 0x4c2db80050d02 0x8c01388d5007a 0x471c1598210800b))) (q (q (w 0xefc1438f851572 0x235c8e7847500de 0x9c009831710e6 0x9c01e88df0002) (w 0x11444dc40078046 0xde04782cd030a 0x16401b91090181 0x40241c18b47146e)) (q (w 0xac0e7801911c2 0x4c46f88db11ae 0x8c01380f3007a 0x1c0df80ad0002) (w 0x1e00188d5000a 0x2f34359854d1d25 0x28747f190090b86 0x40e780b90c46))))) (q (q (q (q (w 0x237c46b8473004e 0x235401e8005000e 0x168a002c023004e 0x2f8423e88e10f32) (w 0x13dc01c8069073e 0x14dc5c280f30382 0x14009800311be 0x1e0118027007a)) (q (w 0x235c00c838301a1 0xcc46d4019804e 0x14dc00c8007005e 0x4c00080f3170a) (w 0xc00281c10046 0xe70388de8003 0x1ecc5ae896b0249 0x127c27680f903ce))) (q (q (w 0x3a002c001171a 0x1b7c6df83e114ea 0x4e00180ba800f 0x66000888d1235) (w 0x1d82011c0011731 0x1aa44b440278afe 0x26945b688db11aa 0x237427c8f011176)) (q (w 0x237c001801311a6 0x1a22001c00101f2 0x4cc066819f00d6 0x2f8c0ca40138002) (w 0x447d86d903d2 0x51c00d80ee8057 0x1c424689e107aa 0xce1ca86ea805f)))) (q (q (q (w 0x18446f586c30031 0x6600081e70c6e 0x9a01bc0031111 0x1b9451940278dca) (w 0x6401cc0010042 0x4013401991be 0x1dc2d340278042 0xee00082c5042a)) (q (w 0x237c01e801911a5 0x418b80868033 0xc4c36080b4808f 0x14c42a18a710e66) (w 0x22da02bc0010482 0x32035c2ad157a 0x3624f83cb1c6a 0x363444280d9001d))) (q (q (w 0x1b8c24f83cb1c6a 0x1ccc00082e52212 0x29c400940838a2e 0x4e01a88730002) (w 0x11c24f88c10dc6 0x237c00c80370006 0x235200cc8df004e 0x6646f801906ea)) (q (w 0x34534812b19b1 0x1b7c24f83bd1c6a 0x6401c88de804f 0xc5c11440198176) (w 0x40128a948073 0x40f38056808f 0x446f888d11be 0x237c001803880af)))))) (q (q (q (q (q (w 0x20a001c00100ae 0x233417288df14e2 0xe00080190006 0x127c00184eb0b49) (w 0x2372001c00111be 0x16412840198032 0xe653083ff03ee 0x184c01287710349)) (q (w 0xc242e440578002 0x20e00088bb237a 0x5dc3b3845914bd 0x18dc30789f51c86) (w 0xa7a043c7650da2 0x1bd4302852f0546 0x940f386d705ca 0xec2045c0010c26))) (q (q (w 0x446f8019004a 0x2460008f00811b 0x25639e801f09dd 0x43d41c883ad09b1) (w 0x1b5c17283430c1a 0x2544789091118a 0xdc00f808d0122 0x64041800311a6)) (q (w 0x242a046c00111be 0x15c043837d1792 0x400f87710c1e 0x2444239803880af) (w 0x79c01286131392 0x41ea80572122 0x272404588d08073 0x401286130e2a)))) (q (q (q (w 0x22e5278910810f 0x22c2498ed91195 0xf5402b8039010e 0x234c46f8037011a) (w 0xe600080190006 0x2314848802509cd 0x23e436887650926 0xdc04680830072)) (q (w 0x6400188d311be 0x29cc48540038002 0x7c46f808d0006 0x2352001c0010032) (w 0x142c7114019812e 0x25ac4cb8411001e 0x14276864b171a 0x40f380f90f66))) (q (q (w 0x2224002c00102f6 0x4024403791a6 0xe412f80968073 0x3e43d983150706) (w 0x222400081e70006 0x1ecc4564037806e 0x235444480498002 0xe7c5744037806e)) (q (w 0x2cdc26f88d900af 0x21cc65b81b91a22 0x2e341de91cf0242 0x234c276851902f6) (w 0x23c2041c001006e 0x1c255408786d6 0x127c6df800f0016 0x45c6851909da))))) (q (q (q (q (w 0x6ec02b8b36800f 0x14ec46c812109be 0x235427680070716 0x401b808311a6) (w 0x2e00089ca800f 0x2a7c4b084b31401 0x31f4770851b0a3a 0x2d047e783a10746)) (q (w 0xc37e854f1f12 0x21ca02bc00101f2 0x236c2d4835508fe 0x6ec2b5803f0ef2) (w 0x13dc1c58ca10822 0x3e4003805711aa 0xdc39e80030e2e 0x1752003c8890002))) (q (q (w 0x1c5c303832718a2 0xde00081e70006 0x19e425589b90bf5 0x25ac48884bb0d36) (w 0x79c01c87310e72 0xfe00087b301f2 0x10c1ff8063014d 0xf542688fa3002e)) (q (w 0xfc0e288d908e6 0x23541c188d30b6e 0xe401b80050092 0x79c2b783150006) (w 0x1c00087b301f2 0x2a440718502800b 0xdac04088ec802f 0x11f400084f70382)))) (q (q (q (w 0xe6000838b0822 0x5a01fcf411b5d 0x255c005800f00ea 0x6cc07c866500f6) (w 0x3e9200bc0010d36 0x88c76e86750772 0x1a6c02a84ab1372 0x167c38f40578002)) (q (w 0x21743f0851f0086 0x30f42f586ad0cc6 0x2e242a68549121a 0x41008fcf07aa) (w 0x53c2e783128087 0x1884390871f0706 0x1a5c37d829d0d4a 0x114c2258ca3161e))) (q (q (w 0x89c36c8667079e 0x180c6ca909f11f6 0x238402188d90f36 0x131c07c83170d02) (w 0x10e00080030412 0x15ec28d8b651149 0x6fc0d780570b1e 0x4439857f01f2)) (q (w 0xd540e288d9045e 0x238446d8c0708e6 0x16dc2bf80430f02 0x1410480030e2e) (w 0x42fc0194043800e 0x182426485d70d9a 0x13dc65084110a6e 0x1b642d9838b01f2)))))))) (q (q (q (q (q (q (q (w 0x1cdc46c40338002 0x23842b4805f0ede 0x13dc6508411098e 0x15e000838b01f2) (w 0x40c50b905d02a5 0x6ec61e892b0b5a 0x18e2ed83d50c3a 0x15a41aa803f10f5)) (q (w 0x220201fc90b120a 0xd540dd852b0f16 0xc38b89110ef2 0x3e427b8ca10716) (w 0xcc46a40758002 0x1c5c031803f00ea 0x3e427b8ca10822 0x235402b80030716))) (q (q (w 0x1c00282090086 0x3e0c19240058002 0x1446e4007955a 0x14c1bd40059112) (w 0x3c9c0d38a93026e 0x13c445283b90142 0x6f42b68a710a6e 0x7e484240338002)) (q (w 0x3201fc3250642 0x10c43ce400d8482 0x1f48754035806a 0x99401d800f0796) (w 0x3641c781b503e2 0x430881e714e2 0xd439e88730077 0x40f3849f0c22)))) (q (q (q (w 0x1400187170ef6 0x23542ed88db0e7a 0x14446c404391a6 0x10e46988db0086) (w 0xc38b877b0075 0x10c03380510042 0x127c01080351102 0x19c3088045000a)) (q (w 0xd600081e70086 0x1e7449d900f0d09 0xd4469403b8002 0xe8401d8a9a806b) (w 0x119c7c086530196 0x29e2021c6fd08e6 0x16cc3038037001a 0xc0f3804311b2))) (q (q (w 0x234c46a80010d02 0x361048005006a 0xd608682f30881 0x4a2028c00311aa) (w 0x24c496884b0bd6 0xac46c83d51e16 0x43428688e111b6 0x14e002800d00a2)) (q (w 0x23cc015807311e1 0x14028805311f2 0x181c5f9402b801a 0x19cc28a40518032) (w 0x445446c85b30c0e 0x104402888e10226 0x1e045388261170e 0x13f408680030e2e))))) (q (q (q (q (w 0x426380050272 0x23540158681001a 0xae1b588d2801b 0x992028c001001a) (w 0x2842029cb6f1616 0x904007805305ce 0x18841cf8fe50706 0xc9c0f481e3127a)) (q (w 0x79c00184a711b2 0x2362029c0010c22 0x238400a876f0226 0x14446d861100a6) (w 0xaa00ac00d000a 0x3dc4139402b8002 0x3a0424b865521aa 0x24c78e884b172e))) (q (q (w 0x21ca028c3d5125a 0x9e410e824f0be6 0xef4326872f1b2e 0xdc53c842d0482) (w 0x1c5c2d98607064e 0x434081e70006 0xdc02888d8806f 0x15fc00a802b021a)) (q (w 0x23740028003001a 0x1b643338c8e801b 0x56000860311f2 0x198442e884900c1) (w 0x1bf43ee8bc51246 0xc6c10081f90302 0x51c061809b063a 0xae000807113c2)))) (q (q (q (w 0x3e543858269190d 0xde0388201184a 0xc01581ad11b2 0x42941e240518b6e) (w 0x2f5400e8a6d03ba 0x30947ca80370162 0x437e80710402 0x741b588e6803b)) (q (w 0xc015805111aa 0x7610480010b6e 0x9c53889b91ac1 0x234c00080d50a26) (w 0xae3ad88d4804f 0x7646d80270039 0x2364612839d00d5 0x7403886fd096e))) (q (q (w 0x2be42f340278006 0x309432981c710e2 0x9c04340378402 0x4001801d006e) (w 0x1a0430e803711ce 0x14006801d0006 0x8148058cbe804f 0x44f68df71dc2)) (q (w 0x2dc10587e4806f 0x293c31580370b06 0x1043ee80d708e6 0xac03886fd096e) (w 0xc00e849f0dbe 0x3401388d30bb6 0x44ca00ec209000a 0x3b84013cf7114da)))))) (q (q (q (q (q (w 0x236c301893d0746 0x236400080030dfa 0x1e9403887dd006a 0xae001810d1316) (w 0xde7c484731a75 0xdc0d887e10f7d 0x1c41aa8147096e 0x1bf44c5802b017e)) (q (w 0x1400e810d001a 0x1b64470402b8006 0x2e1c13091e90bee 0x236446d86030b66) (w 0x131c09c857f09fa 0xac7c880db2122 0xde002801d001a 0x131c00a805f11c1))) (q (q (w 0xdc84888d911b6 0xac002801d001a 0x146c3148c56802b 0x6c26282b5014e) (w 0x13f431581ef077a 0x15fc286847317fa 0x1c408684c70272 0x3e4406d816d2122)) (q (w 0x5446a801b8002 0xc002800d003a 0xcc43940378b6e 0x23642d9835911c2) (w 0x131c09c8317006e 0x541aa90910056 0x2374002800d003a 0x36133803e800b)))) (q (q (q (w 0x13b403480d90b95 0x221c07c8519171a 0xb200ac00111a6 0x54444801d8002) (w 0x230200ac00511a6 0x356c46c402b800a 0x48a016c0010682 0x238436e89ad01ca)) (q (w 0x1a3c1a081ed005a 0x417280cd0e9e 0x5401588d51112 0x22240008ad8802b) (w 0x560158015005b 0x419f8a710c8d 0x1b8c00988d48067 0x4469849f06d6))) (q (q (w 0xb4a009c0150056 0x1b8c5b888d50a8e 0x236446d849f06d6 0x4c104800111a6) (w 0xac01980cd0006 0x160008005002a 0x29441de858505d5 0x236401783d5091a)) (q (w 0x406685b714e2 0x131c09c857f09fa 0x540158033000a 0x69c152833c8027) (w 0x151c0819109227a 0x1afc24a89191e3a 0x14dc0d583bd0986 0x236446a802f091a))))) (q (q (q (q (w 0x3342db8a71072a 0x14009800105ca 0x237400a802b0066 0x25aa009c0f7000b) (w 0x79c012804714e2 0x174a00ac001000a 0x22a42b783c71c42 0x29c400080030e2e)) (q (w 0x4e00988d28007 0x2382015c00114d5 0x2222017c00519ee 0xba011c0050046) (w 0x4c0118aa1032e 0x26f2017c00516da 0x28941c08157177e 0x45b6888901f2))) (q (q (w 0x8c7c38103032e 0x140098b6d005e 0x2d3418688d88047 0x8c086801f004a) (w 0x31c00080050026 0x4c0118005003e 0x5400184b8805f 0x140f380250c26)) (q (w 0x8a001c001005e 0x236400180132122 0x52001c005003e 0x2222011c005095a) (w 0x235427a8777134a 0x8c0638001000a 0x2382017c005003e 0x22245128d411672)))) (q (q (q (w 0x145b683d511b6 0x235427a80150002 0x4c848802f000a 0x7c46c80030046) (w 0x1382001c8c1000a 0x1834538882b225a 0x1436b834305ca 0xc42001c0010006)) (q (w 0x419d40058002 0x56000830e8027 0xc52011c0010625 0x4538402f8002) (w 0xde00080e88067 0xba2020c00101f5 0x40ec40478002 0x14e00082e480a3))) (q (q (w 0x223202bc00105cd 0x4177405f8002 0x18e00084e080c3 0x13ea033c0010445) (w 0x428740698002 0x1ce000851880d7 0x156203ac0010a59 0x42d2407b8002)) (q (w 0x20e00080d880fb 0x1242043c0010bdd 0x449c408b8002 0x2460008600811b) (w 0x192a049c0010505 0x432740958002 0x266000867a812f 0x1a4204dc0010c65))))))) (q (q (q (q (q (q (w 0x434940a18002 0x29e00086aa8147 0x1b4a055c0010d2d 0x437540ad8002) (w 0x2ce0008c548163 0xdaa05ac0010ddd 0x462b40b98002 0x2f6000871a8177)) (q (w 0x1c9a05fc0011a61 0x42ec40c18002 0x3160008df68187 0x3b82063c00106f1) (w 0x43a740c98002 0x33600087ac8197 0xe2a068c0010761 0x407c40d58002))) (q (q (w 0x366000834e81af 0xd0a06ec0010681 0x451240df8002 0x216000808481c3) (w 0x2292071c0010311 0x410240e58002 0x96000802481cf 0x792074c0010f65)) (q (w 0x456940eb8002 0x3c6000837681df 0x77a07bc001067d 0x41f240f98002) (w 0x3fe00089b281f7 0x912082c0011349 0x459641078002 0x3d600080f48213)))) (q (q (q (w 0x4d2085c0010975 0x45d2410f8002 0x4560008b688223 0x7aa08cc0010231) (w 0x45d3411b8002 0x6000817a823f 0x992091c1c70045 0x11447a412580ae)) (q (w 0x49e10488dc808b 0x1152094c17902b5 0x27403b81a102ca 0x324203bc1b50262) (w 0x1cc27681211ca6 0x276001849f01ae 0x3a406783cf187d 0x48404e8cb709be))) (q (q (w 0x234c444800109da 0x33e00188d71182 0x4865f6899d0fc5 0x150c095cc35010d) (w 0x2a74001805f0076 0x1dc008412f893e 0x248c41185470f12 0x460418c2313a6)) (q (w 0x146c3178a31010d 0xe841d180c90242 0xec4398c350022 0x11a424f8a9d17da) (w 0x235c09788df0dfa 0x150c043403b8006 0x4202fc00300be 0x2e044f6862d01ce))))) (q (q (q (q (w 0x248c3fc858304e6 0x34dc1c440118dfa 0x21c1de838300b6 0x146c28f851d106e) (w 0x237c00883a30192 0x6b4019887300be 0x23424f803b0356 0x235c46088d311b6)) (q (w 0x4646a8003019e 0xee05a8093001d 0x10602080eb0009 0x84c10c8a350075) (w 0x14c08791090666 0x4b4031403b81ee 0x464020800f006e 0xde371805301ee))) (q (q (w 0xdc02dc08d1111 0x4446a88d3003a 0x302c46c40118006 0x297c04e814b01d2) (w 0x13b446b89cf11be 0x1cc1de80950a36 0x17e46080031112 0x146c1c1815f0255)) (q (w 0x10c6b68b4911b2 0x234c24f88d70dfa 0x10e00188d5011a 0x17c021809b11bd) (w 0x1a043bf88c111a6 0x2352008c73d0022 0x4400e803700b6 0x1152008c8d30006)))) (q (q (q (w 0xe8c493401d8be6 0x291201bc9231682 0x234c0088615004a 0x234c0128c008087) (w 0x4439e80430efa 0x10e008802501a2 0x10c00880e100b5 0x27b446f40438006)) (q (w 0x10c52280c10706 0xcc03e80cd0a36 0x235400884eb093e 0xc46b401191a6) (w 0x237c1f480108087 0x10cc7d480c880b7 0x248c5a087690742 0x17e2d780110a9e))) (q (q (w 0x242039c04300b6 0x182c63f8111024a 0x3c0a6800a80ef 0x1dc03f807901a6) (w 0x236400180d700ef 0x1cc030888911b6 0x237401a894680e7 0x3a8a01ac01100e6)) (q (w 0x43d404880f70426 0x3dc039c0530082 0xea03cc4c70112 0x3dc029804121ea) (w 0xd403c8913119a 0x3dc6b2403b8022 0x230446d8011009a 0xd601d80350083)))))) (q (q (q (q (q (w 0xd401280d111bd 0x14c1d980908077 0x3ac648404d9d9a 0x35c56b80990d7e) (w 0x9430a888909f2 0x1df408240798006 0x1cf403c88931e9e 0x1e601d8717006a)) (q (w 0x4403c8ed711b1 0xea01ac035003e 0x237201ac0350082 0x2a7c500403b928e) (w 0x31f444480d700be 0x32428e851b0dfa 0x153c5a089230532 0xc02d801111ae))) (q (q (w 0x18848fb8e708083 0x3f9401892691c5e 0x2441c181f3172a 0x37408480cb00ea) (w 0x146c02088c100a6 0x2d041cf82990192 0x236c44480d71246 0x1dec00880350a9e)) (q (w 0xc39e805b0e2e 0xef40e88a008063 0x13f42628a9f1b0e 0x147428f82990066) (w 0x3144918b410a36 0x131c018813911ae 0x16c00880350a9e 0x1d40f940318006)))) (q (q (q (w 0x7cc65780848083 0x37c029806900ea 0x6ac03d405f8006 0x230402980fb00be) (w 0x38427c80d71e0e 0x235c00f88d90a9e 0x37c026405f8006 0x424446080530dae)) (q (w 0x235c46c805f1112 0xc400f80350022 0x1b3464840318006 0x23fc7d38900806b) (w 0x11cc1cb404d8006 0x314c555880480bf 0x188c37e854f1ee6 0x3f9402f80be80d3))) (q (q (w 0x235c311854f1246 0xc018805b0022 0x17c034804280bf 0x16e02d80310022) (w 0x16c00f80190021 0x94a008c0310d02 0x4446a40198586 0xc673a803e8023)) (q (w 0x2b242d78f0b169d 0x29b454180b2807f 0x2e4008405b906a 0x5a40bf405f91a6) (w 0x19a403382650822 0xa1404786a50cd6 0x122430588071c56 0x1a600181c3059e))))) (q (q (q (q (w 0x6ec27b80d7022d 0x1e603088890022 0x164036806910e5 0x24f41d180c9004e) (w 0x129c54f88d90c16 0x21042bf80330a6e 0x262c37e8011098e 0x230401d8027821a)) (q (w 0x16603c80f700be 0x2302013c02700bd 0x16401d802700e6 0x52013c07900be) (w 0x9c46e40598066 0x1a601d805e804f 0x1ce02f8f070085 0xdc4f68b931fc9))) (q (q (w 0x280201bc05f0166 0xc842a984cf0832 0xe8416f820b1546 0x8da01bc05f006e) (w 0x7e463580670246 0x139436680370512 0x14dc0198a9f1112 0x1cc02f86fd0022)) (q (w 0xfcc7ba8e9e806f 0x171c659823d0d66 0x72c13985bb0866 0x15fc46080370c5e) (w 0x17c02180270022 0x4401680690dfa 0x8c13e81f2805b 0x207c0184037823e)))) (q (q (q (w 0xcc0388a9f0bfe 0x4344c580110a6e 0x41b2018c05f0086 0x10cc6598f710d66) (w 0x15fc01881cb04e6 0x4344c586fd0022 0x10a018c05f0086 0x230201fc05f007e)) (q (w 0xdc0c240318062 0x262a01bc0030066 0x27b48d28f710206 0x236401b838300ce) (w 0x15fc0db803f0a6e 0x1f742ff80530022 0xc4021805f00e2 0x9e0138069005a))) (q (q (w 0xb604386cd006d 0x1600180410009 0x236c00880fd004d 0xc64a3805e804f) (w 0x3dcc008857f00b5 0xc431186fd2282 0x4344c58ca5004e 0xc401386231fca)) (q (w 0x10c03c88c100be 0x440db802c807f 0x35b428d8c530706 0x10c00180270062) (w 0x14c02c403f807e 0x188c7f2838301ee 0xfc01880270086 0x16608488888083))))))))) (q (q (q (q (q (q (q (w 0x8c0e181c70c85 0x9c0088033006e 0xe0c01f805900a6 0x10c6b6851b18a6) (w 0x237401380310082 0x9c620805e8023 0x7c46c800311ae 0x3d401a40118022)) (q (w 0x8e00180e9017a 0x6cc079800b02a1 0x14c1da81008017 0x242013c6dd01ee) (w 0x9e01380f700a6 0xc06b80e900ed 0xde5e580e48063 0x151c76781f509ad))) (q (q (w 0xfe086860b143e 0x2772020d0211e35 0x16e2e68c91022a 0x99400782150031) (w 0x15c02380f901d6 0x85413b8264801f 0xbc115825104aa 0x7c0638057001e)) (q (w 0x1b4402d400f804a 0x13ac1cc8a45093e 0x238200cc003003e 0x7443940578022) (w 0x43404582611276 0x3a4030801d89fa 0x16e00180330afe 0x5ac49681030015)))) (q (q (q (w 0xc446c85af19fe 0x236c01088d31112 0xc6001801111ae 0x16c01881390039) (w 0x230446d857f0066 0x15c01088d30076 0x21ca00ec8dd0006 0x2364019851b006e)) (q (w 0x43408980bb1276 0x188c341828f00c2 0x234c2398a2b0b76 0xc600188d70042) (w 0x2dc1e187cf00a1 0x188c3fb8d8b18ee 0x3ac08a82d680a3 0x255c08e83b9042e))) (q (q (w 0x2e36c800b0216 0x21cc44482bf1c05 0x14446c80370016 0xa3c01980bb0a36) (w 0x1a0c3288a2b0b76 0x234c46b862308e6 0x1e0401880030042 0x234c460803b1082)) (q (w 0x8400e86810afe 0x2362005c8dd00ae 0x23044448113007e 0x235446d876f0092) (w 0x2c02b802111a6 0x71c017401d91ba 0x188c1548c770706 0xc601d88d2805f))))) (q (q (q (q (w 0x30b454186b518dd 0xde00886230712 0x10201fc4651e11 0xf0c292803f077e) (w 0xde08683dd006e 0x35c27b8a270045 0x126163821e807f 0x188c01f80371111)) (q (w 0x234c46088d70076 0x15c010800b11aa 0x23740018011003a 0x2222005c057004e) (w 0x30046d488d30a6a 0x7c46c896911be 0x2c01288e10da2 0x9400c401d8022))) (q (q (w 0x4a200cc0330016 0x2b5c01184c5020e 0xcc005802509f2 0xde0368a4c8047) (w 0x17cc00786e912a9 0x11c260803710e6 0x222406386c70d9a 0xf0c41182330046)) (q (w 0xa1c61683bd077e 0x6446983d50fee 0x23642d786d10066 0x7446b8473003e) (w 0x2d3446d88d51182 0x44005802511c2 0x4447080270006 0x2c01288e11b32)))) (q (q (q (w 0x344ba400b8022 0x232006c00b073e 0x632007c00b0006 0x18c1da866f0052) (w 0x25c0198091000a 0x37c029876b0da2 0x19c02a40198016 0x324402580a4803b)) (q (w 0x3fa011c00301a6 0xc016402589f2 0xd400240278016 0x6a2002c00b0006) (w 0x2c400a80a902ea 0x4dc2bd89750156 0x24042821b0026 0x22c0198261000a))) (q (q (w 0x8427e83590006 0x1600581390dca 0x2a4110869f055d 0x281408d8a4b1766) (w 0x86c2bd8dc5156e 0x199c019869b01a6 0xc1db80530bca 0x7dc2a380ae8013)) (q (w 0x8cc0068f21152e 0xf3c411881f0e5a 0x17fc38c82870786 0x1bc23a91cf1d36) (w 0x5c36c866710e6 0x237c783888911b2 0xc00588d7007a 0x230401088d511a6)))))) (q (q (q (q (q (w 0x23740128888801b 0x2a006c057001a 0x237400f8013847e 0x3446a8005001e) (w 0xc5c053400580ae 0x2362006c011000a 0x235c01d87910012 0x8446986e5062e)) (q (w 0x8427e80030022 0x2372004c1390dca 0x1400680090032 0x19d400e400580ae) (w 0x1446d40098ce6 0x23b40008038800b 0x25ca000c0111132 0x86c33581030046))) (q (q (w 0x151c2b5806709a6 0x168c01386bf092a 0x345c27b85370056 0x3c1c48581bb01aa) (w 0xc00580111206 0x22640c788d10002 0x1c3a000c011000a 0x14a45a285330316)) (q (w 0x140328000801b 0x2f1c2c980808003 0x37403a8d1701e2 0x14c06b80d509ee) (w 0x402b88890ede 0xe7c0034001800a 0x1b646d9875f0d86 0x13a400640078cce)))) (q (q (q (w 0x1a006c76f1d86 0x4c2b688c1021a 0x15c00688d30ede 0x2362003c001000a) (w 0x4446b803b0f22 0x84469906f0006 0x3bc46e80ef062e 0x14000800700ae)) (q (w 0x1db430c8af08003 0x2c001801f0da2 0x600088da800b 0x44003c08d0089) (w 0x3e92006c00b0006 0x1e0446c83b90df6 0x9c1c180671692 0x1a0405d8c350a36))) (q (q (w 0x28ac15a862b08f2 0x188c23986830ca2 0xf446f80011e0e 0x8446988d511ae) (w 0x2c001805711ba 0x28bc0e380ca802b 0x402c83831112 0x54460800311ae)) (q (w 0x84469803d11be 0x9a00ac8dd00ae 0x13dc19881c10706 0x235c00085371112) (w 0x5401e88df0006 0x237402b802111a6 0xc0088007002b 0x2441d40078016))))) (q (q (q (q (w 0x27c406d80e3079e 0x3c5452782e30356 0x245c60e834b021a 0x4e4467804d00ba) (w 0x131c340861f00e2 0x400a800d007a 0x2600180110016 0x54000801b118d)) (q (w 0x27fa00bc0030016 0xf5400b86230bfe 0x1c40e28473149e 0x2c000801502da) (w 0x10429240178022 0x17fc0868f15190a 0x5c47788c50c46 0x1c4000816d0012))) (q (q (w 0x2c0088015001a 0x1a004c8dd0006 0x27c6c340078076 0xb8c2ff88e111b2) (w 0xf541de8043009e 0x11cc5278bfd050e 0x5b4003800900e2 0x3426384fd0002)) (q (w 0x4400580150272 0xec104400791aa 0x4409340098022 0x321402480a2801b) (w 0xd640868f910066 0x342bf81391182 0x10c311801500e2 0x2c0048001000e)))) (q (q (q (w 0x3b45c580668013 0x7dc19580270ada 0x40c05680a1036e 0x15c18b81390d02) (w 0x3400080150a6e 0x4400580070012 0x23641e783f0802f 0x9c78e84d500ce)) (q (w 0x5140d58c850186 0x188c29b8017028e 0x187c038804300ae 0xc400080150d02) (w 0x340038009098e 0x1e46e80030016 0x4447084a911a5 0x3c00288d48013))) (q (q (w 0x1c000868111c2 0x25e2004c0110012 0x13e407080d9005e 0x1b4446b86e501ae) (w 0x7c46c800111c2 0xe0018011000e 0x7c00180131111 0x2222001c009000e)) (q (w 0x2354001806b1db2 0x236447080090002 0x440058007003e 0x434088e1000a) (w 0x11000e 0x0 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R u1 Z3 1),(R u1 Z3 1)⟩,Z945,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2646⟩,⟨⟨Z184,Z3917,Z184,Z184⟩,(R u85 Z1110 85),Z2047,Z2859⟩,⟨⟨(R u106 Z505 106),Z4146,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1315,(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨(R u78 Z721 78),Z1496,Z2437,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,Z980,(R u37 Z1914 37),Z2753⟩,⟨⟨(R u79 Z334 79),Z4024,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2096 106) 121),Z2906⟩,⟨(R u79 Z545 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2351 u14 14) u42 42),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z772 79),Z1566,Z2482,Z3390⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3752,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,(R u37 Z1970 37),Z2795⟩,⟨⟨Z405,(R (R Z4050 u32 32) u96 96),Z405,Z405⟩,(R Z1206 u32 32),(R (R u106 Z2167 106) u122 122),(R u121 Z2938 121)⟩,⟨Z576,Z1423,(R u106 (R u78 Z2373 78) 106),Z3227⟩,⟨(R u78 Z816 78),(R u36 Z1725 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3471⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3822,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1062 85),Z2011,(R Z2829 u53 53)⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R (R Z4078 u32 32) u96 96),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R u57 Z1251 57),Z2219,(R u121 Z3040 121)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u21 Z1452 21),(R u79 Z2412 79),Z3262⟩,⟨Z921,Z1808,Z2610,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2678⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z3925 u32 32) u96 96),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1129,Z2057,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,Z1326,(R Z2299 u173 173),(R u121 Z3132 121)⟩,⟨(R u79 Z754 79),(R (R Z1521 u14 14) u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3321⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),(R u101 Z1935 101),Z2767⟩,⟨⟨(R u79 Z346 79),Z4030,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1169 85),(R u121 Z2109 121),Z2910⟩,⟨(R u79 Z550 79),Z1370,Z2358,Z3188⟩,⟨(R u79 Z776 79),(R (R Z1577 u15 15) u32 32),Z2486,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1035,(R Z1983 u167 167),Z2799⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1220,Z2181,(R u121 Z2942 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1430,Z2383,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z894,(R u106 Z1756 106),Z2579,Z3489⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3854,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1077 21),Z2020,Z2838⟩,⟨⟨(R u78 Z491 78),Z4129,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u121 Z1271 121),(R u106 Z2250 106),Z3095⟩,⟨(R u78 Z654 78),(R u21 Z1461 21),Z2416,Z3293⟩,⟨Z925,(R (R Z1812 u97 97) u100 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3639,Z35,Z35⟩,(R Z962 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2686⟩,⟨⟨(R u78 Z288 78),Z3933,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1140 21),(R Z2062 u100 100),Z2888⟩,⟨⟨Z532,Z4164,Z532,Z532⟩,(R Z1338 u122 122),(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨(R u79 Z760 79),Z1533,Z2464,Z3326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,(R u101 Z1939 101),(R Z2776 u53 53)⟩,⟨⟨Z373,Z4034,Z373,Z373⟩,Z1182,(R u106 Z2148 106),(R u57 Z2925 57)⟩,⟨(R u79 Z556 79),Z1384,(R u78 Z2365 78),Z3200⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u79 Z1595 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1039,(R u101 Z1988 101),Z2806⟩,⟨⟨(R u65 Z441 65),Z4064,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1230 u96 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3026 121)⟩,⟨Z612,Z1440,Z2390,Z3246⟩,⟨Z899,(R u36 Z1770 36),(R Z2588 u122 122),Z3500⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3902,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1083 21),Z2025,Z2842⟩,⟨⟨(R u78 Z497 78),Z4134,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1288,Z2256,(R Z3099 u122 122)⟩,⟨(R u78 Z705 78),(R u85 Z1478 85),(R u79 Z2421 79),Z3301⟩,⟨(R Z930 u81 81),(R u36 Z1819 36),Z2630,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,(R u37 Z1908 37),(R Z2696 u100 100)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3939,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z2897⟩,⟨Z541,Z1353,Z2325,Z3166⟩,⟨(R u79 Z764 79),(R u78 Z1545 78),Z2469,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2791⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,Z1194,(R u106 Z2158 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z565,Z1391,Z2369,(R Z3209 u122 122)⟩,⟨(R u79 Z808 79),(R u79 Z1599 79),Z2547,Z3445⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,(R u21 Z1046 21),(R u101 Z1998 101),Z2814⟩,⟨⟨Z455,(R (R Z4072 u32 32) u96 96),Z455,Z455⟩,(R u57 Z1239 57),Z2201,(R u121 Z3036 121)⟩,⟨Z616,(R Z1445 u96 96),(R Z2406 u15 15),Z3258⟩,⟨(R Z904 u17 17),(R u36 Z1775 36),(R Z2593 u122 122),Z3506⟩⟩,⟨⟨⟨Z175,Z3910,Z175,Z175⟩,(R u85 Z1106 85),Z2031,Z2852⟩,⟨⟨(R u106 Z501 106),Z4140,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2265 106),(R Z3104 u122 122)⟩,⟨(R u78 Z713 78),(R u85 Z1487 85),(R u79 Z2427 79),(R Z3312 u96 96)⟩,⟨Z941,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2642,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,(R u37 Z1873 37),Z2674⟩,⟨⟨(R Z192 u100 100),Z3922,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1111 85),Z2051,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,Z1316,(R u37 Z2284 37),(R u57 Z3117 57)⟩,⟨(R u78 Z722 78),Z1500,Z2439,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,Z981,(R u101 Z1932 101),Z2764⟩,⟨⟨(R u79 Z335 79),Z4025,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1166 85),(R u121 (R u106 Z2100 106) 121),Z2907⟩,⟨Z546,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2354 u14 14) u42 42),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z773 79),Z1571,Z2483,Z3412⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3755,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1026,(R u37 Z1971 37),Z2796⟩,⟨⟨(R u1 Z408 1),Z4055,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R (R u106 Z2168 106) u122 122),(R u121 Z2939 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1424,(R u106 (R u78 Z2374 78) 106),Z3231⟩,⟨(R u78 Z818 78),(R u36 Z1728 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3473⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3823,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1066 85),(R u36 Z2016 36),(R Z2830 u53 53)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4124,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,(R Z1256 u17 17),Z2220,(R u121 Z3041 121)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u21 Z1455 21),Z2413,Z3263⟩,⟨Z922,Z1809,Z2613,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z957 u17 17),(R u101 Z1889 101),Z2680⟩,⟨⟨(R u78 Z284 78),Z3930,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1130 21),(R Z2058 u100 100),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,Z1328,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨(R u79 Z756 79),(R (R Z1523 u14 14) u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u81 81),(R u101 Z1936 101),Z2768⟩,⟨⟨(R Z349 u69 69),Z4031,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R u106 Z2144 106),Z2911⟩,⟨(R u79 Z551 79),Z1372,(R u78 Z2359 78),Z3192⟩,⟨Z777,(R (R Z1578 u15 15) u32 32),Z2487,Z3422⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1036,(R u101 Z1985 101),(R Z2802 u117 117)⟩,⟨⟨(R Z429 u137 137),Z4061,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1221,Z2183,(R u121 Z2943 121)⟩,⟨Z598,Z1434,Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z896,(R u106 Z1758 106),Z2580,Z3491⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,(R u21 Z1078 21),(R u36 Z2022 36),Z2839⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4131,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,(R u121 Z1274 121),(R u106 Z2252 106),Z3096⟩,⟨(R u78 Z698 78),(R u21 Z1462 21),(R u79 Z2417 79),Z3295⟩,⟨Z926,(R (R Z1813 u97 97) u100 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,Z967,Z1905,Z2688⟩,⟨⟨(R u78 Z290 78),Z3936,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1141 21),(R Z2063 u100 100),Z2893⟩,⟨⟨(R Z533 u15 15),Z4165,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1339 u122 122),(R u101 Z2316 101),(R u121 Z3150 121)⟩,⟨(R u79 Z761 79),(R u78 Z1536 78),Z2465,Z3327⟩⟩,⟨⟨⟨Z87,Z3706,Z87,Z87⟩,Z995,(R u101 Z1941 101),(R Z2777 u53 53)⟩,⟨⟨(R Z375 u136 136),(R (R Z4035 u32 32) u96 96),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1188,(R u106 Z2152 106),(R u57 Z2926 57)⟩,⟨(R u79 Z557 79),Z1388,(R u106 Z2366 106),(R Z3205 u122 122)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u79 Z1596 79),(R u121 Z2516 121),Z3428⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1040,(R u101 Z1995 101),Z2811⟩,⟨⟨(R u65 Z443 65),(R (R Z4069 u32 32) u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1233 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3027 121)⟩,⟨Z613,(R Z1441 u96 96),Z2394,Z3251⟩,⟨Z900,(R u36 Z1771 36),(R Z2589 u122 122),Z3501⟩⟩,⟨⟨⟨Z162,(R (R Z3903 u32 32) u96 96),Z162,Z162⟩,(R u21 Z1085 21),(R u36 Z2028 36),Z2849⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4137,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,Z1293,Z2259,(R Z3100 u122 122)⟩,⟨(R u78 Z706 78),(R u85 Z1481 85),(R u79 Z2424 79),Z3302⟩,⟨(R Z932 u81 81),(R u36 Z1822 36),Z2636,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,(R u37 Z1910 37),(R Z2697 u100 100)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4017,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1154 u151 151),(R u57 Z2083 57),Z2899⟩,⟨Z542,Z1355,Z2329,Z3168⟩,⟨(R u79 Z766 79),(R u78 Z1546 78),Z2471,Z3373⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z2792⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,Z1195,(R u106 Z2161 106),(R u121 Z2935 121)⟩,⟨Z566,Z1392,(R u78 Z2370 78),(R Z3210 u122 122)⟩,⟨(R u79 Z810 79),(R Z1601 u96 96),Z2548,Z3449⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3818,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1050 21),(R u101 Z1999 101),Z2815⟩,⟨⟨Z459,(R (R Z4075 u32 32) u96 96),Z459,Z459⟩,(R u57 Z1242 57),Z2205,(R u121 Z3037 121)⟩,⟨Z617,(R Z1446 u96 96),(R Z2408 u15 15),Z3259⟩,⟨(R Z906 u17 17),Z1782,Z2594,Z3517⟩⟩,⟨⟨⟨Z178,Z3911,Z178,Z178⟩,(R u85 Z1107 85),Z2035,(R Z2855 u117 117)⟩,⟨⟨(R u78 Z502 78),Z4141,(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2268,Z3105⟩,⟨(R u78 Z718 78),(R u85 Z1488 85),(R u79 Z2428 79),(R Z3313 u96 96)⟩,⟨Z942,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2643,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3611,(R u1 Z9 1),(R u1 Z9 1)⟩,Z953,(R u37 Z1875 37),Z2675⟩,⟨⟨(R Z193 u100 100),Z3923,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1112 85),Z2052,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z515,Z4150,Z515,Z515⟩,Z1317,(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨(R u78 Z723 78),Z1507,Z2444,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,(R u101 Z1933 101),Z2765⟩,⟨⟨(R u79 Z343 79),Z4026,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1167 85),(R u121 Z2102 121),Z2908⟩,⟨Z547,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2355 u14 14) u42 42),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z774 79),(R (R Z1574 u15 15) u32 32),Z2484,Z3413⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3756,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1031,(R u37 Z1972 37),Z2797⟩,⟨⟨(R u1 Z415 1),Z4056,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1215,(R (R u106 Z2169 106) u122 122),(R u121 Z2940 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1428,(R u78 Z2375 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z821,(R (R Z1737 u33 33) u42 42),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3475⟩⟩,⟨⟨⟨Z155,Z3824,Z155,Z155⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2017 36),(R Z2832 u53 53)⟩,⟨⟨Z488,Z4125,Z488,Z488⟩,(R u121 Z1265 121),Z2221,Z3052⟩,⟨(R u79 (R u78 Z648 78) 79),(R u21 Z1456 21),Z2414,Z3291⟩,⟨Z923,Z1810,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z958 u17 17),(R u101 Z1891 101),Z2682⟩,⟨⟨Z285,Z3931,Z285,Z285⟩,(R u21 Z1131 21),(R Z2059 u100 100),Z2886⟩,⟨⟨Z522,Z4162,Z522,Z522⟩,(R Z1336 u122 122),(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨(R u79 Z757 79),(R (R Z1524 u14 14) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3323⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u101 Z1937 101),Z2770⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,(R u85 Z1171 85),(R u106 Z2145 106),(R u57 Z2923 57)⟩,⟨Z554,Z1373,(R u106 Z2361 106),Z3193⟩,⟨Z795,(R u79 Z1591 79),Z2488,Z3424⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,(R u101 Z1986 101),(R Z2803 u117 117)⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,Z2185,(R u121 Z2944 121)⟩,⟨Z600,Z1435,Z2387,Z3239⟩,⟨Z897,(R (R Z1761 u97 97) u100 100),Z2583,Z3495⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3868,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1080 21),(R u36 Z2023 36),Z2840⟩,⟨⟨(R u106 Z495 106),Z4132,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1277 121),(R u106 Z2253 106),Z3097⟩,⟨(R u78 Z700 78),(R Z1470 u157 157),(R u79 Z2418 79),Z3296⟩,⟨Z927,(R (R Z1814 u97 97) u100 100),Z2626,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u37 Z1906 37),Z2691⟩,⟨⟨(R u78 Z293 78),Z3937,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1142 21),Z2064,Z2895⟩,⟨⟨(R Z538 u15 15),Z4166,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1340 u122 122),(R u101 Z2317 101),(R Z3155 u117 117)⟩,⟨(R u79 Z762 79),(R u78 Z1543 78),Z2467,Z3328⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,Z1001,Z1957,(R Z2778 u53 53)⟩,⟨⟨Z382,Z4041,Z382,Z382⟩,Z1189,(R u106 Z2154 106),(R u57 Z2927 57)⟩,⟨Z558,Z1389,(R u106 Z2367 106),(R Z3206 u122 122)⟩,⟨(R u79 (R u78 Z805 78) 79),Z1597,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3430⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1041,(R u101 Z1996 101),Z2812⟩,⟨⟨(R u65 Z446 65),(R (R Z4070 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1234 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3028 121)⟩,⟨Z614,(R Z1442 u96 96),Z2399,Z3252⟩,⟨Z901,(R u36 Z1773 36),(R Z2591 u122 122),Z3503⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,(R u85 Z1103 85),(R u36 Z2029 36),Z2850⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,Z1296,(R u106 Z2261 106),(R Z3101 u122 122)⟩,⟨(R u78 Z707 78),(R u85 Z1482 85),Z2425,Z3304⟩,⟨(R Z934 u81 81),(R u36 Z1825 36),Z2639,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R u37 Z1911 37),(R Z2698 u100 100)⟩,⟨⟨(R u79 Z331 79),Z4018,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1156 85),(R (R Z2086 u33 33) u42 42),Z2901⟩,⟨(R u79 Z543 79),Z1358,Z2332,Z3178⟩,⟨(R u79 Z767 79),(R Z1548 u96 96),Z2477,Z3376⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3747,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z2793⟩,⟨⟨Z403,Z4047,Z403,Z403⟩,Z1201,(R (R u106 Z2164 106) u122 122),(R u121 Z2936 121)⟩,⟨Z567,Z1393,(R u78 Z2371 78),Z3211⟩,⟨(R u79 Z812 79),Z1712,Z2551,Z3469⟩⟩,⟨⟨⟨Z149,Z3820,Z149,Z149⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2000 101),Z2823⟩,⟨⟨Z462,(R (R Z4076 u32 32) u96 96),Z462,Z462⟩,(R u57 Z1245 57),Z2217,(R u121 Z3038 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1447,Z2409,Z3260⟩,⟨(R Z908 u17 17),Z1785,Z2606,Z3519⟩⟩,⟨⟨⟨Z179,Z3914,Z179,Z179⟩,(R u85 Z1108 85),Z2045,(R Z2856 u117 117)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4144,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2274 u100 100),(R u57 Z3106 57)⟩,⟨(R u78 Z719 78),(R u85 Z1490 85),Z2429,(R Z3314 u96 96)⟩,⟨Z943,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2644,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3612,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z954,(R u37 Z1879 37),Z2677⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z3924,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1128,Z2053,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z516,Z4151,Z516,Z516⟩,Z1325,(R u37 Z2287 37),(R u57 Z3124 57)⟩,⟨(R u79 Z753 79),Z1518,Z2450,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z983 u81 81),(R u101 Z1934 101),Z2766⟩,⟨⟨(R u79 Z344 79),Z4027,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1168 85),(R u121 Z2106 121),Z2909⟩,⟨Z548,Z1369,(R u106 Z2356 106),Z3186⟩,⟨(R u79 Z775 79),(R (R Z1576 u15 15) u32 32),Z2485,Z3415⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1033,(R u37 Z1974 37),Z2798⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,Z2170,(R u121 Z2941 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1429,Z2382,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z883,(R u106 Z1755 106),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3488⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3825,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1076,Z2019,Z2837⟩,⟨⟨(R u106 Z489 106),Z4126,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u121 Z1268 121),Z2222,Z3088⟩,⟨(R u78 Z651 78),(R u21 Z1458 21),(R u79 Z2415 79),Z3292⟩,⟨Z924,Z1811,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3635,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z959 u17 17),(R u101 Z1895 101),Z2684⟩,⟨⟨(R u78 Z287 78),Z3932,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1133 21),(R Z2060 u100 100),Z2887⟩,⟨⟨Z528,Z4163,Z528,Z528⟩,(R Z1337 u122 122),(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨(R u79 Z759 79),(R u78 Z1532 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,(R u101 Z1938 101),Z2771⟩,⟨⟨Z370,Z4033,Z370,Z370⟩,Z1180,(R u106 Z2147 106),(R u57 Z2924 57)⟩,⟨(R u79 Z555 79),Z1375,(R u106 (R u78 Z2362 78) 106),Z3199⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1592,(R u57 Z2490 57),Z3425⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u101 Z1987 101),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z440 65),Z4063,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1227,Z2188,(R (R u121 Z2945 121) u122 122)⟩,⟨Z603,Z1436,Z2388,Z3242⟩,⟨Z898,Z1765,Z2586,Z3496⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3895,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1081 21),(R u36 Z2024 36),Z2841⟩,⟨⟨(R u78 Z496 78),Z4133,(R u78 Z496 78),(R u78 Z496 78)⟩,(R Z1282 u81 81),Z2255,Z3098⟩,⟨(R u78 Z704 78),(R u85 Z1475 85),Z2420,Z3298⟩,⟨Z929,(R (R Z1815 u97 97) u100 100),Z2627,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u37 Z1907 37),(R Z2694 u100 100)⟩,⟨⟨(R Z296 u69 69),Z3938,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R u57 Z2076 57),Z2896⟩,⟨⟨(R u79 Z539 79),Z4167,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1341,(R u101 Z2322 101),Z3158⟩,⟨(R u79 Z763 79),Z1544,Z2468,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3743,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1958,Z2790⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,Z1192,(R u106 Z2156 106),(R u57 Z2928 57)⟩,⟨Z562,Z1390,(R u106 (R u78 Z2368 78) 106),(R Z3207 u122 122)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u79 Z1598 79),Z2541,Z3443⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,(R u21 Z1044 21),(R u101 Z1997 101),Z2813⟩,⟨⟨(R u65 Z449 65),(R (R Z4071 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3029 121)⟩,⟨Z615,(R Z1443 u96 96),(R Z2404 u15 15),Z3257⟩,⟨Z903,(R u36 Z1774 36),(R Z2592 u122 122),Z3505⟩⟩,⟨⟨⟨Z173,Z3909,Z173,Z173⟩,(R u85 Z1104 85),(R u36 Z2030 36),Z2851⟩,⟨⟨(R u106 Z500 106),Z4139,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1305,(R u106 Z2262 106),(R Z3102 u122 122)⟩,⟨(R u78 Z709 78),(R u85 Z1484 85),(R u79 Z2426 79),Z3307⟩,⟨Z936,(R u36 Z1831 36),Z2641,Z3599⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3661,(R Z61 u130 130),(R Z61 u130 130)⟩,Z979,(R u37 Z1913 37),(R Z2699 u100 100)⟩,⟨⟨Z333,(R (R Z4019 u32 32) u96 96),Z333,Z333⟩,(R u85 Z1157 85),(R u121 (R u106 Z2093 106) 121),Z2903⟩,⟨(R u79 Z544 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z771 79),Z1553,Z2478,Z3384⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3749,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1016,(R u37 Z1969 37),Z2794⟩,⟨⟨Z404,Z4049,Z404,Z404⟩,(R Z1203 u32 32),(R (R u106 Z2166 106) u122 122),(R u121 Z2937 121)⟩,⟨Z570,Z1422,(R u106 Z2372 106),Z3225⟩,⟨(R u78 Z814 78),(R u36 Z1724 36),Z2560,Z3470⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3821,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1060 85),Z2009,Z2824⟩,⟨⟨Z473,(R (R Z4077 u32 32) u96 96),Z473,Z473⟩,(R u57 Z1248 57),Z2218,(R u121 Z3039 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u21 Z1449 21),Z2411,Z3261⟩,⟨Z920,(R Z1791 u33 33),Z2607,Z3521⟩⟩,⟨⟨⟨Z181,Z3916,Z181,Z181⟩,(R u85 Z1109 85),Z2046,(R Z2858 u117 117)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4145,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨(R u78 Z720 78),(R u85 Z1493 85),Z2435,(R Z3315 u96 96)⟩,⟨Z944,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2645,Z3608⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
