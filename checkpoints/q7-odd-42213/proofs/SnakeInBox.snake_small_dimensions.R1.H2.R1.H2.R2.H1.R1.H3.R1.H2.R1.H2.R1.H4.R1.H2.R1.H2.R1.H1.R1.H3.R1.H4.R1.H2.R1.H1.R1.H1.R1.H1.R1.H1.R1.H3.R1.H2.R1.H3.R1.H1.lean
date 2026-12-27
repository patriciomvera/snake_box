import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2693017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 57349) (lf 57349)) (node (lf 86441664369572614550765582) (lf 1925187) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221977645) (lf 12839492374438441746460)) (node (node (lf 92919001325703) (lf 3342691) (lf 92919001325703) (lf 92919001325703)) (lf 811043) (lf 141300197744817) (lf 130307497435301)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (lf 1532079) (lf 100344827939109294114897932) (lf 131407344877774)) (node (node (lf 88520954929301) (lf 1925283) (lf 88520954929301) (lf 88520954929301)) (lf 864788446912544936) (lf 14564352149) (lf 210014909087806))) (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 18144022470681) (lf 126458870415456) (lf 18144022470681) (lf 18144022470681)) (lf 106115557138589) (lf 139103053652125)) (node (node (lf 918828892453707908) (lf 3408249) (lf 918828892453707908) (lf 918828892453707908)) (lf 99517145063557) (lf 811075) (lf 8121016421)) (node (node (lf 10537312389) (lf 10469531676) (lf 10537312389) (lf 10537312389)) (lf 15906250925) (lf 6375989319) (lf 2056419)) (node (node (lf 10404369013426501156891) (lf 15771959336) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1482805) (lf 1540282755446259734) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 35738356211759) (lf 123710025195679)) (node (node (lf 44533509398537) (lf 3408255) (lf 44533509398537) (lf 44533509398537)) (lf 96218610196615) (lf 56630687883271) (lf 8121098281)) (node (node (lf 30238650327047) (lf 105563719991326) (lf 30238650327047) (lf 30238650327047)) (lf 11879702695) (lf 8781650092566125265038) (lf 17181909238)) (node (node (lf 33537319477275) (lf 138550545711156) (lf 33537319477275) (lf 33537319477275)) (lf 11437260579116744491030) (lf 16711950553) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (lf 106113677893785) (lf 105015911309471) (lf 123710025179297)) (node (node (lf 10403094675) (lf 125353990062096) (lf 10403094675) (lf 10403094675)) (lf 92919941079177) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 100615985488007) (lf 12215148598) (lf 100615985488007) (lf 100615985488007)) (lf 35737416605737) (lf 123159329751244) (lf 1711436586065690684)) (node (node (lf 121508719730829) (lf 123158187999296) (lf 121508719730829) (lf 121508719730829)) (lf 4228341787) (lf 16846151899) (lf 3522847)))) (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (node (lf 87421577519247) (lf 16644595832) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311901) (lf 16980353243)) (node (node (lf 92919001391241) (lf 3244399) (lf 92919001391241) (lf 92919001391241)) (lf 1859747) (lf 141300197728417) (lf 1062975421309026468)) (node (node (lf 99516071190675) (lf 10201423896) (lf 99516071190675) (lf 99516071190675)) (lf 1053944579064430754) (lf 14027432077) (lf 7584211025)) (node (node (lf 720660063086346376) (lf 16644333688) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691421747) (lf 14564237461) (lf 141304224751809))) (node (node (node (lf 2483101701) (lf 3211583) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 6510338139)) (node (node (lf 9961593105863934074886) (lf 3539321) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 125906229436549) (lf 1859779) (lf 925799)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (lf 12684992653) (lf 7449731087) (lf 1859763)) (node (node (lf 102815008792731) (lf 100067638165556) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136125460) (lf 9076798002144061571270) (lf 3350935))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 87046201075363972919820304) (lf 16644923512) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362592303) (lf 122610245099679)) (node (node (lf 97317584773257) (lf 3539327) (lf 97317584773257) (lf 97317584773257)) (lf 127004935774343) (lf 127008023044231) (lf 909419)) (node (node (lf 87421443301523) (lf 123155906297886) (lf 87421443301523) (lf 87421443301523)) (lf 12819226791) (lf 62128917192783) (lf 2056315)) (node (node (lf 51129505521685) (lf 117659958689846) (lf 51129505521685) (lf 51129505521685)) (lf 1396149973036613654) (lf 1117015867454570648) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123708011454621) (lf 860289795624386718) (lf 141302345441441)) (node (node (lf 12013723795) (lf 136349106503696) (lf 12013723795) (lf 12013723795)) (lf 792726454291169416) (lf 1695939) (lf 130307497500845)) (node (node (lf 7895918115861830975622) (lf 1597475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416572945) (lf 1728595) (lf 141304224768237)) (node (node (lf 8117414157133615939724) (lf 15772155968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685107355) (lf 9224371956933029675162) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 122608365592727) (lf 125358687682646) (lf 122608365592727) (lf 122608365592727)) (lf 95509714830349899919622172) (lf 16980386013)) (node (node (lf 24740152582149) (lf 3457393) (lf 24740152582149) (lf 24740152582149)) (lf 55528894308389) (lf 1153027620231151776) (lf 127008828350631)) (node (node (lf 12147925139) (lf 138548666662936) (lf 12147925139) (lf 12147925139)) (lf 7315267629) (lf 15906611405) (lf 1007699)) (node (node (lf 972865490711134344) (lf 100066832859176) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691405331) (lf 120960373522580) (lf 141304157634752))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 53330676293663) (lf 15772450916) (lf 53330676293663) (lf 53330676293663)) (lf 139100905906333) (lf 6510338127)) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (lf 1368103) (lf 13758931077) (lf 843817)) (node (node (lf 17044108140551) (lf 10469900316) (lf 17044108140551) (lf 17044108140551)) (lf 1433647) (lf 16040730831) (lf 16712130775)) (node (node (lf 102815008776339) (lf 117659824472116) (lf 102815008776339) (lf 102815008776339)) (lf 103915996995749) (lf 9076798002144061472918) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3342667) (lf 1543626759) (lf 1543626759)) (node (lf 123705863954589) (lf 16912449648) (lf 123705863954589) (lf 123705863954589)) (lf 4228309039) (lf 1004422578034032798)) (node (node (lf 7674638256168252850316) (lf 9663963152) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 127005875298439) (lf 663623) (lf 1958123)) (node (node (lf 100615985504407) (lf 10604118046) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 62128917192781) (lf 1007707)) (node (node (lf 85837127663781805736280084) (lf 12214689846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 135801968320663) (lf 6241869851) (lf 3195163))) (node (node (node (lf 1140924421) (lf 3318163) (lf 1140924421) (lf 1140924421)) (lf 123708011454609) (lf 1441187619047702576) (lf 9445746397716005126304)) (node (node (lf 7748434236364146507923) (lf 10200834072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 385069) (lf 1925339) (lf 1957999)) (node (node (lf 18143619768341) (lf 14362632278) (lf 18143619768341) (lf 18143619768341)) (lf 91882494582086001678942224) (lf 1761491) (lf 141304224653533)) (node (node (lf 34636831121435) (lf 14362001475) (lf 34636831121435) (lf 34636831121435)) (lf 12550824091) (lf 68725718605853) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104910) (lf 14362214486) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 103916399665309) (lf 139103322218653)) (node (node (lf 112710479126669) (lf 3506547) (lf 112710479126669) (lf 112710479126669)) (lf 88255274378863047984037892) (lf 1597507) (lf 1108012517094375590)) (node (node (lf 99516071190661) (lf 92369446043676) (lf 99516071190661) (lf 99516071190661)) (lf 7315365933) (lf 5436465223) (lf 2056439)) (node (node (lf 32437673631771) (lf 123156577386536) (lf 32437673631771) (lf 32437673631771)) (lf 12550856883) (lf 47834326425623) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 35736342732817) (lf 15435915366) (lf 35736342732817) (lf 35736342732817)) (lf 1564735) (lf 6376054863)) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (lf 30239724199943) (lf 5839118407) (lf 991333)) (node (node (lf 47830433718279) (lf 10940039198) (lf 47830433718279) (lf 47830433718279)) (lf 4228243495) (lf 13893165199) (lf 16577650871)) (node (node (lf 981886983952629915) (lf 12080472116) (lf 981886983952629915) (lf 981886983952629915)) (lf 99517749035156) (lf 14564384921) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (lf 106113677910161) (lf 106115691405471) (lf 12986944728738600452128)) (node (node (lf 1543675923) (lf 105562780467216) (lf 1543675923) (lf 1543675923)) (lf 26940786663461) (lf 1477224662940811272) (lf 68727060930661)) (node (node (lf 118209782161559) (lf 11275624488) (lf 118209782161559) (lf 118209782161559)) (lf 35737416622121) (lf 7583965201) (lf 1135045110511911098)) (node (node (lf 86322065875085) (lf 138550679928886) (lf 86322065875085) (lf 86322065875085)) (lf 1107986125593821334) (lf 104576584825608357357961242) (lf 3440925))) (node (node (node (lf 1677860873) (lf 3490145) (lf 1677860873) (lf 1677860873)) (lf 1335331) (lf 1441187618913386528) (lf 15504023779)) (node (node (lf 29139004465171) (lf 100065759117336) (lf 29139004465171) (lf 29139004465171)) (lf 10994736881380318609442) (lf 7315529805) (lf 7449927759)) (node (node (lf 1261025489527685140) (lf 15435874339) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106114751766697) (lf 14430134419) (lf 1153060609606779068)) (node (node (lf 52231030431771) (lf 15301640259) (lf 52231030431771) (lf 52231030431771)) (lf 35738222026805) (lf 68725718491165) (lf 3457321))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 122606352326811) (lf 917571) (lf 122606352326811) (lf 122606352326811)) (lf 35738221977629) (lf 15101305051)) (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (lf 1351843) (lf 141300197744801) (lf 129757741859012)) (node (node (lf 10182728842672787832836) (lf 123155503644696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1925295) (lf 14027432133) (lf 131407344681134)) (node (node (lf 119307817394327) (lf 917539) (lf 119307817394327) (lf 119307817394327)) (lf 797232803100295312) (lf 14161584277) (lf 210014908956734))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 18144022470673) (lf 15033262176) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472885) (lf 9298167940976811278492)) (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (lf 125906229469349) (lf 1614019) (lf 843877)) (node (node (lf 12147990677) (lf 13087506460) (lf 12147990677) (lf 12147990677)) (lf 12684992677) (lf 7449731143) (lf 2056403)) (node (node (lf 10404369013426366930962) (lf 11275206696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33538661834789) (lf 12617996332616565440534) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 53330676293657) (lf 917611) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 123710025162959)) (node (node (lf 114908697059469) (lf 3441023) (lf 114908697059469) (lf 114908697059469)) (lf 127005338443943) (lf 127008023109831) (lf 925737)) (node (node (lf 47832447049751) (lf 10603749406) (lf 47832447049751) (lf 47832447049751)) (lf 12819243183) (lf 1712209) (lf 140754200477912)) (node (node (lf 51129237069845) (lf 105565330604086) (lf 51129237069845) (lf 51129237069845)) (lf 1396149973036711974) (lf 15101272217) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (lf 123705863938201) (lf 105015642808479) (lf 141302345490641)) (node (node (lf 12013707411) (lf 126453501706256) (lf 12013707411) (lf 12013707411)) (lf 97318121808009) (lf 1695949) (lf 110016382146554406048989228)) (node (node (lf 118208171532423) (lf 12885426211) (lf 118208171532423) (lf 118208171532423)) (lf 35737416605713) (lf 114912791199888) (lf 1711436586065559612)) (node (node (lf 6936696433977169445004) (lf 125357211287616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8254873627) (lf 14967070875) (lf 3277089)))) (node (node (node (node (lf 548883) (lf 3211569) (lf 548883) (lf 548883)) (node (lf 105014032031895) (lf 16912449603) (lf 105014032031895) (lf 105014032031895)) (lf 33538661785629) (lf 14832853149)) (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (lf 1351717) (lf 141300197630113) (lf 129757741613220)) (node (node (lf 10268876947) (lf 15771828248) (lf 10268876947) (lf 10268876947)) (lf 1417261) (lf 14832738501) (lf 7584210993)) (node (node (lf 7969714099905612644488) (lf 16912449571) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959857203) (lf 120960776290500) (lf 141304224555201))) (node (node (node (lf 4630585349) (lf 3277119) (lf 4630585349) (lf 4630585349)) (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 103915996946589) (lf 53332690001999)) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (lf 6641602578041397330052) (lf 1613893) (lf 7584145449)) (node (node (lf 17044108140563) (lf 126454307012636) (lf 17044108140563) (lf 17044108140563)) (lf 15906349229) (lf 100949364644900102929432590) (lf 1728691)) (node (node (lf 120407194837147) (lf 105565196386356) (lf 120407194837147) (lf 120407194837147)) (lf 1387137825643986964) (lf 8191327264458147414166) (lf 3416479))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (node (lf 88521357631641) (lf 16912449643) (lf 88521357631641) (lf 88521357631641)) (lf 4362592287) (lf 122609976598687)) (node (node (lf 6493974569610265067656) (lf 83572547584016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 100617059360903) (lf 963883583311200390) (lf 876643)) (node (node (lf 100615582834835) (lf 125354929586206) (lf 100615582834835) (lf 100615582834835)) (lf 11745419407) (lf 6510223437) (lf 1024123)) (node (node (lf 51131384602653) (lf 123157516910646) (lf 51131384602653) (lf 51131384602653)) (lf 11437260579116744491030) (lf 1794139) (lf 3473689))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (lf 106113677861009) (lf 1581121) (lf 9445746397716005191888)) (node (node (lf 14161207443) (lf 138548129792016) (lf 14161207443) (lf 14161207443)) (lf 92919873962120) (lf 1794255) (lf 139104127393965)) (node (node (lf 7896026202252887867526) (lf 1335363) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 62126769446953) (lf 6107619411) (lf 141304224768221)) (node (node (lf 8117414155484147122316) (lf 12885819456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845873339) (lf 1810525) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 7010483411371519295630) (lf 126458199326806) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557187765) (lf 15101304989)) (node (node (lf 9887797121270329483268) (lf 3482023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 29140078338053) (lf 9445602264933595480224) (lf 1108016365720846534)) (node (node (lf 86321931657349) (lf 86871887822876) (lf 86321931657349) (lf 86321931657349)) (lf 4094009381) (lf 14832738445) (lf 1007667)) (node (node (lf 972865490711117960) (lf 105564391079976) (lf 972865490711117960) (lf 972865490711117960)) (lf 12282405043) (lf 120960776175764) (lf 141304157438144))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 18143888220177) (lf 15301738596) (lf 18143888220177) (lf 18143888220177)) (lf 7084401006900703232156) (lf 6510338079)) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (lf 30239724216359) (lf 15369543813) (lf 8121098341)) (node (node (lf 30238650343447) (lf 136349911810076) (lf 30238650343447) (lf 30238650343447)) (lf 3288719399) (lf 14027448463) (lf 16712130743)) (node (node (lf 120409073901723) (lf 123157382692916) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 9076798001593970114710) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3457357) (lf 2617434119) (lf 2617434119)) (node (lf 88521357598865) (lf 138555109113976) (lf 88521357598865) (lf 88521357598865)) (lf 4228309023) (lf 1843297)) (node (node (lf 7674638256168252850312) (lf 92368640737296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6715398561535624495238) (lf 5436399625) (lf 1925347)) (node (node (lf 118208171548823) (lf 136350046027806) (lf 118208171548823) (lf 118208171548823)) (lf 16040452239) (lf 53331750395921) (lf 1007675)) (node (node (lf 85837127663781805736230924) (lf 15772074038) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 855784546461073558) (lf 6376087635) (lf 3277083))) (node (node (node (lf 22541666164741) (lf 3375457) (lf 22541666164741) (lf 22541666164741)) (lf 8265006124671624773784) (lf 1441187619047702560) (lf 9445746397715736690848)) (node (node (lf 1220629) (lf 10939990040) (lf 1220629) (lf 1220629)) (lf 385059) (lf 1053962173398220994) (lf 7584211047)) (node (node (lf 18143619751945) (lf 15033172003) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783081) (lf 1794259) (lf 141304224653501)) (node (node (lf 52231030448159) (lf 14362894422) (lf 52231030448159) (lf 52231030448159)) (lf 16845856923) (lf 68725987057741) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843072142) (lf 136353804124246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100906021045) (lf 16980353229)) (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (lf 99517413531813) (lf 565315) (lf 1108016365720617126)) (node (node (lf 10268876933) (lf 98966515908636) (lf 10268876933) (lf 10268876933)) (lf 90673421238059478307602444) (lf 6376005711) (lf 2023651)) (node (node (lf 50029859676187) (lf 125355600674856) (lf 50029859676187) (lf 50029859676187)) (lf 12282388627) (lf 1540282755446358086) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 53328528777233) (lf 15772467302) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244535) (lf 6376054815)) (node (node (lf 113811198828687) (lf 3539325) (lf 113811198828687) (lf 113811198828687)) (lf 56628540137479) (lf 6912925767) (lf 8120999977)) (node (node (lf 47832447000599) (lf 92369580261406) (lf 47832447000599) (lf 47832447000599)) (lf 3154436111) (lf 16040845519) (lf 2039929)) (node (node (lf 981886983818403986) (lf 15772057652) (lf 981886983818403986) (lf 981886983818403986)) (lf 846776247694688404) (lf 136904298930391) (lf 3326223))) (node (node (node (lf 11208302727) (lf 3277139) (lf 11208302727) (lf 11208302727)) (lf 123705863954577) (lf 106115691372719) (lf 1585320401457250336)) (node (node (lf 1812127763) (lf 9664225296) (lf 1812127763) (lf 1812127763)) (lf 22542605918217) (lf 745549) (lf 68727060930637)) (node (node (lf 100615985488019) (lf 12080021539) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622097) (lf 62128917192721) (lf 2072701)) (node (node (lf 103914386186389) (lf 12885450816) (lf 103914386186389) (lf 103914386186389)) (lf 1107989974220062870) (lf 14967087323) (lf 3490077))) (node (node (node (lf 2751668233) (lf 3514795) (lf 2751668233) (lf 2751668233)) (lf 303139) (lf 106115691421873) (lf 8634112179769926238370)) (node (node (lf 15944596496389) (lf 105563317338136) (lf 15944596496389) (lf 15944596496389)) (lf 1433773) (lf 6241755205) (lf 7449927727)) (node (node (lf 1261021641035644936) (lf 15436374118) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 97318390276241) (lf 14698569875) (lf 1139548160517701820)) (node (node (lf 86440483642843358226989070) (lf 15435874371) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 68723839311931) (lf 12839366271999406604316) (lf 3162411))))) (node (node (node (node (node (lf 286727) (lf 3326251) (lf 286727) (lf 286727)) (node (lf 105014166282391) (lf 1597552) (lf 105014166282391) (lf 105014166282391)) (lf 68723839311925) (lf 139103322218715)) (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (lf 1368227) (lf 106115557105825) (lf 129757741858980)) (node (node (lf 10182836931262867980292) (lf 125354526933016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1532067) (lf 14832771277) (lf 7584211053)) (node (node (lf 119307280507017) (lf 1335408) (lf 119307280507017) (lf 119307280507017)) (lf 864788446912544912) (lf 14832836805) (lf 210014103650366))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 35736342749213) (lf 15772418144) (lf 35736342749213) (lf 35736342749213)) (lf 106115557073053) (lf 1826911)) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (lf 125905424130181) (lf 1630403) (lf 6913040425)) (node (node (lf 12147925125) (lf 117658213859356) (lf 12147925125) (lf 12147925125)) (lf 11611185293) (lf 5302181903) (lf 2056371)) (node (node (lf 10404369013426501148690) (lf 136350717116456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661720085) (lf 122610110881991) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3490121) (lf 13221798021) (lf 13221798021)) (node (lf 53330676293649) (lf 1925232) (lf 53330676293649) (lf 53330676293649)) (lf 4362592311) (lf 123710025162911)) (node (node (lf 114910844559503) (lf 3473791) (lf 114910844559503) (lf 114910844559503)) (lf 100616656707719) (lf 118211393151111) (lf 991273)) (node (node (lf 47832446984199) (lf 13087522846) (lf 47832446984199) (lf 47832446984199)) (lf 11879702671) (lf 6510223439) (lf 16712122584)) (node (node (lf 51131384569883) (lf 12214362166) (lf 51131384569883) (lf 51131384569883)) (lf 1396149973036711958) (lf 16711884953) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (lf 106113677893777) (lf 864796144299327662) (lf 141302345490593)) (node (node (lf 14161191059) (lf 9664552976) (lf 14161191059) (lf 14161191059)) (lf 792726454291169416) (lf 1679555) (lf 139104127590605)) (node (node (lf 118209782210711) (lf 12886237248) (lf 118209782210711) (lf 118209782210711)) (lf 62126769446957) (lf 123159329751184) (lf 14020088513050138345532)) (node (node (lf 8117288054694580748428) (lf 126456722931776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124558541550665754) (lf 14698569883) (lf 3293473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 122606218076311) (lf 16913031292) (lf 122606218076311) (lf 122606218076311)) (lf 68723570810925) (lf 139103053766813)) (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (lf 29140078370853) (lf 869299194305052832) (lf 1892455)) (node (node (lf 99516339626131) (lf 10201464856) (lf 99516339626131) (lf 99516339626131)) (lf 3288703013) (lf 15906480325) (lf 62129856716849)) (node (node (lf 972865490711134356) (lf 16912769148) (lf 972865490711134356) (lf 972865490711134356)) (lf 3557187603) (lf 120960776290452) (lf 141303956119745))) (node (node (node (lf 2483134469) (lf 3326271) (lf 2483134469) (lf 2483134469)) (node (lf 35736342749201) (lf 126459138850916) (lf 35736342749201) (lf 35736342749201)) (lf 139100905971885) (lf 6510338135)) (node (node (lf 96216999387271) (lf 3219847) (lf 96216999387271) (lf 96216999387271)) (lf 8412490009117514285188) (lf 11953940561512599404548) (lf 991335)) (node (node (lf 30238247673875) (lf 10469859356) (lf 30238247673875) (lf 30238247673875)) (lf 15906218125) (lf 14027448519) (lf 1126035161941164210)) (node (node (lf 102814874558611) (lf 12080144436) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 9076798002144061571222) (lf 3449251))) (node (node (node (lf 2617319431) (lf 3260747) (lf 2617319431) (lf 2617319431)) (node (lf 88521357631633) (lf 16913358972) (lf 88521357631633) (lf 88521357631633)) (lf 4228341815) (lf 1008928926708973774)) (node (node (lf 7674566190327676371080) (lf 85771570872336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 127005875364007) (lf 1035941177349128326) (lf 1007723)) (node (node (lf 118207768879251) (lf 126454441230366) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 7583965261) (lf 8389615707)) (node (node (lf 51131384569877) (lf 125356540198966) (lf 51131384569877) (lf 51131384569877)) (lf 100617327796375) (lf 6376104027) (lf 3490073))) (node (node (node (lf 22541666164743) (lf 3277149) (lf 22541666164743) (lf 22541666164743)) (lf 123705863905425) (lf 35738356260897) (lf 8302034753247350751392)) (node (node (lf 12013756563) (lf 85772107743256) (lf 12013756563) (lf 12013756563)) (lf 96768366002312) (lf 1925327) (lf 1067481769849749676)) (node (node (lf 7896026205551422750854) (lf 1597603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 62125695639569) (lf 5839151123) (lf 141304224768189)) (node (node (lf 8117414157133615890572) (lf 136352327729216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819325083) (lf 68725987057755) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 14362173526) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557187741) (lf 139103322218701)) (node (node (lf 86321394720901) (lf 3359091) (lf 86321394720901) (lf 86321394720901)) (lf 55528894341157) (lf 1153027620231053472) (lf 1108016365720846502)) (node (node (lf 99516339658901) (lf 10469269532) (lf 99516339658901) (lf 99516339658901)) (lf 3020201997) (lf 15906480269) (lf 679987)) (node (node (lf 1269787) (lf 11274838056) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 1761367) (lf 141303889002688))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 35736342732825) (lf 136354743648356) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401697964) (lf 6376087639)) (node (node (lf 113811198713999) (lf 3441021) (lf 113811198713999) (lf 113811198713999)) (lf 30239321546759) (lf 1026932878448541828) (lf 925797)) (node (node (lf 47830836387863) (lf 138548935098396) (lf 47830836387863) (lf 47830836387863)) (lf 4228259887) (lf 14966972615) (lf 16577781975)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366241173668) (lf 15101272279) (lf 3178765))) (node (node (node (lf 4765048839) (lf 3490125) (lf 4765048839) (lf 4765048839)) (lf 106113677910169) (lf 96111964126363120197550110) (lf 1585320401457348688)) (node (node (lf 7674638256168252833928) (lf 98965710602256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8486322024707295297670) (lf 581641) (lf 2056427)) (node (node (lf 100615582834823) (lf 138549069316126) (lf 100615582834823) (lf 100615582834823)) (lf 8781505959783715618958) (lf 7584096337) (lf 16980599003)) (node (node (lf 88521223397525) (lf 12214730806) (lf 88521223397525) (lf 88521223397525)) (lf 1107989974220161190) (lf 6376087579) (lf 3293467))) (node (node (node (lf 1677795333) (lf 3408225) (lf 1677795333) (lf 1677795333)) (lf 8265006124671624773776) (lf 11806208975238779502624) (lf 9445746396616225063072)) (node (node (lf 15944596496403) (lf 92369177608216) (lf 15944596496403) (lf 15944596496403)) (lf 876591) (lf 1679437) (lf 7584211023)) (node (node (lf 10330320810210796666888) (lf 15033720928) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 97318524493969) (lf 1728659) (lf 1153060609606910172)) (node (node (lf 34636696870935) (lf 15033172035) (lf 34636696870935) (lf 34636696870935)) (lf 9224227824150620029082) (lf 53332555702301) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 8191210140077751713934) (lf 138552827412566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100906021021) (lf 14832738461)) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (lf 95119098552453) (lf 581699) (lf 9076870067985174806694)) (node (node (lf 12147957909) (lf 100066027552796) (lf 12147957909) (lf 12147957909)) (lf 11879686309) (lf 7449747535) (lf 2023635)) (node (node (lf 10404224882845128286226) (lf 126455112319016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824083) (lf 1540282755446358038) (lf 3219847))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 53330676293661) (lf 15435956326) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244511) (lf 6375989279)) (node (node (lf 927837191354310790) (lf 3359103) (lf 927837191354310790) (lf 927837191354310790)) (lf 88859811084653856798556166) (lf 5839052807) (lf 827433)) (node (node (lf 30238650327059) (lf 98966650126366) (lf 30238650327059) (lf 30238650327059)) (lf 7449468967) (lf 14966972559) (lf 3080313)) (node (node (lf 981886983952621714) (lf 12080513076) (lf 981886983952621714) (lf 981886983952621714)) (lf 103366241058964) (lf 123709622509721) (lf 3490067))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (lf 123708011454623) (lf 106115691372703) (lf 1585320401323032608)) (node (node (lf 82814444134824463330082835) (lf 117657408552976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10920688686960707141640) (lf 647235) (lf 68727060930605)) (node (node (lf 118208171532435) (lf 12080930868) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446959) (lf 123709085573265) (lf 68726792364093)) (node (node (lf 103914386186381) (lf 13087801408) (lf 103914386186381) (lf 103914386186381)) (lf 9076653868811560468630) (lf 16846135515) (lf 3522845))) (node (node (node (lf 84122371432583) (lf 3539297) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 106115691421857) (lf 1876069)) (node (node (lf 29139004497941) (lf 10201096216) (lf 29139004497941) (lf 29139004497941)) (lf 1532077) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 1261025489527685128) (lf 876579) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106114751766673) (lf 14832836819) (lf 1153060608667254972)) (node (node (lf 86441664369572614550798358) (lf 15436636262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504349) (lf 12839492374438441861148) (lf 3195179))))) (node (node (node (node (node (lf 548871) (lf 3457325) (lf 548871) (lf 548871)) (node (lf 122606352326807) (lf 16643981379) (lf 122606352326807) (lf 122606352326807)) (lf 68723839311917) (lf 123709890977949)) (node (node (lf 92919001325701) (lf 3211631) (lf 92919001325701) (lf 92919001325701)) (lf 1466531) (lf 141300197728433) (lf 125909249589412)) (node (node (lf 86321931657363) (lf 126454038577176) (lf 86321931657363) (lf 86321931657363)) (lf 1925307) (lf 15906513101) (lf 62129856946225)) (node (node (lf 119307817394313) (lf 16643981347) (lf 119307817394313) (lf 119307817394313)) (lf 1466419) (lf 14832836757) (lf 141304224751841))) (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (node (lf 53328528793629) (lf 15033303136) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472877) (lf 53332690034775)) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (lf 125906229502117) (lf 1728707) (lf 8121098343)) (node (node (lf 6641530511650192507012) (lf 123155772080156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 15906218149) (lf 7449862223) (lf 1859795)) (node (node (lf 87421711769747) (lf 138549740404776) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674136125476) (lf 119311441649815) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 87045020344130017658339344) (lf 16643981419) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356146207) (lf 123710025097375)) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (lf 127005875314855) (lf 127007486173319) (lf 893035)) (node (node (lf 84023517546408279781031942) (lf 117658348077086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040468655) (lf 7583965263) (lf 17181909208)) (node (node (lf 33537319477269) (lf 13087719478) (lf 33537319477269) (lf 33537319477269)) (lf 1396146124410372118) (lf 136904298930329) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (lf 123705863938193) (lf 864796144299262110) (lf 141302345441489)) (node (node (lf 10403111059) (lf 9664593936) (lf 10403111059) (lf 10403111059)) (lf 96768366002340) (lf 1794253) (lf 139104127590573)) (node (node (lf 118209782145159) (lf 548899) (lf 118209782145159) (lf 118209782145159)) (lf 62125695672337) (lf 123159329734800) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 12885778496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819341499) (lf 16846119067) (lf 3326241)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 122608365592731) (lf 123159664394326) (lf 122608365592731) (lf 122608365592731)) (lf 68723570810909) (lf 15101305037)) (node (node (lf 756688309476966532) (lf 3375473) (lf 756688309476966532) (lf 756688309476966532)) (lf 29139809902597) (lf 1153027620231151792) (lf 61029808136231)) (node (node (lf 10537312403) (lf 136349643374616) (lf 10537312403) (lf 10537312403)) (lf 4094042157) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 972861642219094152) (lf 98967321215016) (lf 972861642219094152) (lf 972861642219094152)) (lf 3959873587) (lf 118761350267028) (lf 141304157634784))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 53328528793617) (lf 15301697636) (lf 53328528793617) (lf 53328528793617)) (lf 139100905971869) (lf 53332690001951)) (node (node (lf 113809185431687) (lf 3375485) (lf 113809185431687) (lf 113809185431687)) (lf 8412526040113556504708) (lf 15369609413) (lf 8121016361)) (node (node (lf 47830433718291) (lf 15771861020) (lf 47830433718291) (lf 47830433718291)) (lf 8707709976289488437388) (lf 14966989007) (lf 16712130791)) (node (node (lf 120407060603027) (lf 13087703092) (lf 120407060603027) (lf 120407060603027)) (lf 1387141674136010772) (lf 9076770979996205891734) (lf 3514795))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (node (lf 106113677910173) (lf 16643981424) (lf 106113677910173) (lf 106113677910173)) (lf 4228341791) (lf 1008928926708908190)) (node (node (lf 7674638247921714299016) (lf 86871082516496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 127005338427527) (lf 1035945575395639430) (lf 1941739)) (node (node (lf 87421443301511) (lf 10604077086) (lf 87421443301511) (lf 87421443301511)) (lf 12819226767) (lf 5436448785) (lf 8389615675)) (node (node (lf 85835946946058649289785356) (lf 126456051843126) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105015642742935) (lf 6241869907) (lf 3522841))) (node (node (node (lf 1677795335) (lf 3293533) (lf 1677795335) (lf 1677795335)) (lf 123708011454617) (lf 11806208975238779502624) (lf 9445746397716005191840)) (node (node (lf 14161240211) (lf 86871619387416) (lf 14161240211) (lf 14161240211)) (lf 96768365985928) (lf 1794243) (lf 1135037413930401964)) (node (node (lf 1253401) (lf 14362001443) (lf 1253401) (lf 1253401)) (lf 62126769446929) (lf 12470404365078690807826) (lf 139105067180221)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 16845889723) (lf 53332555816989) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104918) (lf 15772336214) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 123709890863261)) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (lf 55528894275589) (lf 1153027620096835744) (lf 1071983720075411622)) (node (node (lf 10537345173) (lf 10940022812) (lf 10537345173) (lf 10537345173)) (lf 7315234853) (lf 1695823) (lf 1666398938913718322)) (node (node (lf 17044376608787) (lf 117659019165736) (lf 17044376608787) (lf 17044376608787)) (lf 12148170899) (lf 52232641470487) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 52232909938719)) (node (node (lf 96217938911367) (lf 3473789) (lf 96217938911367) (lf 96217938911367)) (lf 56628540153895) (lf 1630279) (lf 7584129065)) (node (node (lf 30238247673863) (lf 10603487262) (lf 30238247673863) (lf 30238247673863)) (lf 7449485359) (lf 16040714439) (lf 16577781943)) (node (node (lf 981871590655615122) (lf 126455917625396) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366241173652) (lf 16711885015) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (lf 123705863954585) (lf 106115691405495) (lf 1585320401457348640)) (node (node (lf 1204243) (lf 100065222246416) (lf 1204243) (lf 1204243)) (lf 1384489) (lf 663561) (lf 1941613)) (node (node (lf 118207768879239) (lf 11274616867) (lf 118207768879239) (lf 118207768879239)) (lf 1450033) (lf 6510223377) (lf 16980598971)) (node (node (lf 121506840682651) (lf 136351656640566) (lf 121506840682651) (lf 121506840682651)) (lf 1107989974220161174) (lf 8255135771) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 22541666230281) (lf 22541666230281)) (lf 8265006124671490523280) (lf 1441187619047604256) (lf 106993846205060452603936802)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (lf 483363) (lf 6241787981) (lf 7584210991)) (node (node (lf 10330320810210796666888) (lf 15301640227) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751783057) (lf 14698602707) (lf 1153060609606910140)) (node (node (lf 52228882915351) (lf 15033983072) (lf 52228882915351) (lf 52228882915351)) (lf 1548349) (lf 68725987057693) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 16980353181)) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (lf 125905692598437) (lf 680003) (lf 7584145509)) (node (node (lf 99516339626117) (lf 105563585773596) (lf 99516339626117) (lf 99516339626117)) (lf 12685025453) (lf 5436465167) (lf 2023603)) (node (node (lf 10404368998033204142098) (lf 11275165736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6863008549520194945170) (lf 1540278906820018198) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (node (lf 35736342700049) (lf 136354877866086) (lf 35736342700049) (lf 35736342700049)) (lf 4362592315) (lf 123710025195735)) (node (node (lf 44533509398543) (lf 3383707) (lf 44533509398543) (lf 44533509398543)) (lf 100617059377319) (lf 56630687948871) (lf 991345)) (node (node (lf 47832446984211) (lf 100066161770526) (lf 47832446984211) (lf 47832446984211)) (lf 7449600047) (lf 16040714383) (lf 140754200477912)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 136903762043033) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (lf 88521223381137) (lf 106115691307167) (lf 141302345490649)) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (lf 97318121824421) (lf 745539) (lf 68726792429645)) (node (node (lf 118209782145171) (lf 12214255651) (lf 118209782145171) (lf 118209782145171)) (lf 62125695688721) (lf 123709085556881) (lf 1711436586065690716)) (node (node (lf 121508719730843) (lf 117660629778496) (lf 121508719730843) (lf 121508719730843)) (lf 4228358203) (lf 14832853147) (lf 3359007))) (node (node (node (lf 92918464454791) (lf 3228003) (lf 92918464454791) (lf 92918464454791)) (lf 417827) (lf 106115691323553) (lf 125909316706469)) (node (node (lf 29138736029701) (lf 13087473688) (lf 29138736029701) (lf 29138736029701)) (lf 1433763) (lf 7315628109) (lf 131407143362735)) (node (node (lf 1261025489527668744) (lf 1925155) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106114751733905) (lf 14564352197) (lf 210014909087838)) (node (node (lf 86441664369572614550798350) (lf 876611) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570860085) (lf 12839492372788972978204) (lf 3244331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2956112844308e5 0x166a52bc4bb0b35 0x24ca25fc4bf0c56 0xfdc201877b0c3e) (w 0xf4c38f83da94b3 0x1f24452887687a7 0x296e1c983d687b7 0x297608f82a10779)) (q (w 0x114c52fc74b0f05 0xc8c19281e294c3 0x2996388878294c7 0x191c10d80650a81) (w 0xc041a18347037a 0x1ecc42e85a094cf 0x29ae0be8a698f8a 0x143c04f4a6d8c5e))) (q (q (w 0x29c631785a094df 0x2172539c421076d 0x22fc40c4a75917e 0x5e41e287c514ef) (w 0x18cc5304a798712 0x29f645988b094f7 0x2a063af8a7f90ea 0x1b7c2f98a838cae)) (q (w 0x114415983c2950b 0x1fa43ff829905f2 0x1e5c3cf87990f42 0x1ca434a4a87801a) (w 0x4ec0bc4a898e3e 0x2a3637987809517 0x6d60ea80e10369 0x7940f683e90379)))) (q (q (q (w 0x2a4653a87c4951f 0x1c4c1e24a938b3a 0x230c4108a958f06 0x218443287ad0f5e) (w 0x23a41b489a4952f 0x13ca54cc07d0102 0x167254dc6470c82 0x43c0104a9d8e2a)) (q (w 0x2a7e2c5858d0086 0x1dd4550c7230b19 0x2a961c483c49547 0x22fc45e4aa78286) (w 0x1e0c555c8af1553 0x1d2c31d8aad8ec6 0x5240a78020955f 0x2ace0a1859e9563))) (q (q (w 0x16ae2d5871d0b61 0x100c2d8c0fd0751 0xe640dd4ab58e2a 0x4d45384ab78736) (w 0x1ecc45e878494e3 0x1e243c389e09573 0x28ac3c689ee9577 0x95c0c84abb9576)) (q (w 0x116422f8308957b 0x2b0612a8190957f 0x227a561c2a305d5 0x2b1639e88bd117e) (w 0x20c2563c11d0b19 0x27b255cc46f1572 0x2b26514895304ba 0x1f6640988a50fb1))))) (q (q (q (q (w 0x2122565c8b31065 0x9544a44849915a 0x2b3e0c88acd84de 0x22f4568c8bf10e5) (w 0x1c5a56ac65b15a7 0x1e0a44ac7b3112a 0x20c456bc7b3117a 0x204e452881295b3)) (q (w 0x1ecc56dc8730cb5 0x2b3e56789e095bb 0x2b3c13782571281 0x29dc4074acf8322) (w 0x1ecc45e877e95bf 0x1eb4451873c95c3 0x2b46568885c95c7 0x21ec43c4ae58b36))) (q (q (w 0x196c574c83715cf 0x2bb6565881095d7 0x6962eb83e30349 0xeaa1f1c73907ad) (w 0x1dfa2ebc7ab1022 0x19142d64aef8e96 0x2bce388877e95e3 0x2b8c43b4af58b36)) (q (w 0x2be656a878295ef 0x11e257dc74b0f01 0x2bac23c4afd9066 0xa8c518830895ff) (w 0x1d12580c2830536 0x11143c14b038e62 0x20c2583c74b160b 0x228439e4b09917e)))) (q (q (q (w 0x20d2586c7ab1617 0x2c3e23b8ae395c6 0x11da3e8c8ad0fa1 0x2c4645e87b31062) (w 0x20c2589c2611225 0xa6c1844b1594ee 0x2c6638f83b6962f 0x204258dc3790611)) (q (w 0xe241d58b0d961a 0x2c7e2228476963b 0x1dea590c24b0429 0xe241d54b238a2a) (w 0x2c9e3998744964b 0xbe23edc7af0fb5 0x213a594c40b07fa 0xbe4270880310e2))) (q (q (w 0x2cb639887429657 0xeda597c7330e85 0x2cce0888b31872e 0x2bd259ac1110041) (w 0x1d1a292c5250a52 0x108c3bc45298f12 0xbe43d48804966f 0x204445988a0900b)) (q (w 0x2cee2b8858c9673 0x1de259eca650b35 0x1d5c1844b3f885e 0x2d0e316865a9683) (w 0x16325a2caeb08ed 0xe4c1db4b478c3e 0x1ebc41b84769693 0xc741844b4b90f2)))))) (q (q (q (q (q (w 0x2d3e4598810969b 0x28264c48a090041 0x2d4648686b31209 0x1a6a5a9c1a70041) (w 0xeda5aac2c70e6e 0xafc1e94b57885e 0x2c2658488bc96b3 0x11e25adcb110f09)) (q (w 0xa6c1774b5d95da 0xa141754b5f86f2 0x22944514b618506 0x62a5b2c83516c7) (w 0xc841844b6784c6 0x2dae22f845916d3 0x16aa5b6c7870e8d 0x1d443c14b6f8c8a))) (q (q (w 0x1c7439583d896e3 0x2dd6389878296e7 0xbe25bbc7550bd1 0xb2417648039006) (w 0x2dee30c8b3e96f3 0x15ee2bd81af0bd1 0x20443c187130755 0x20cc3d987ab117a)) (q (w 0x29942ce4b7d9062 0x1ecc42e88bd16ff 0xbb25c1c8731703 0xc240318b8586e6) (w 0x2d84074839502da 0x4540c94b8796be 0x25140104b8984c2 0x55c0a689399272)))) (q (q (q (w 0x2ac44a3494582a6 0x25164a2897113e6 0xf62558c5f703a5 0xa1c4b08b8b8e72) (w 0xe4c5ab4b8d850a 0x2e3e58a847296af 0xea4409c8131169 0x3f42fb840f0ec6)) (q (w 0x2e4e45288b49723 0xebc5cac8130ec5 0x2cd60928b34972f 0xa441b58b5d075d) (w 0x2e66222847296bb 0xea440887ab1066 0x17dc3b14b9b8712 0x28743c489de973b))) (q (q (w 0x28425cfc40f0806 0x1d2c3b14ba18d0a 0x2e963a587609747 0x2aac3b04ba78dae) (w 0x295458a83c09557 0x29dc45743c18886 0x2ab63a58aac9753 0x20645d5c4450785)) (q (w 0x20c42394bad8f66 0xd241a0848c975f 0x11145c783c29763 0x2b2e56588b09767) (w 0x44c0c94bb588e6 0x14d42f1864c976f 0x1632326c21b0426 0x20c25dcc72d0ed6))))) (q (q (q (q (w 0x22ea5d6cb1f175a 0x2e541d34bbb8f62 0x166a5dec40f0bee 0x1ecc42e8bbf8c5a) (w 0x2f0e38a83a89783 0x221a5e2c23111dd 0x212637e84e11092 0x1b0c4864bc78892)) (q (w 0x230c4328b3c9793 0x207441087ad0f5e 0x2cf6222862d0786 0x230c5e5c8a510c1) (w 0x2c145e7c59b179b 0x18b459e87130e2a 0x2f463978744967b 0x2f4e118844b08ed))) (q (q (w 0x1d825eac8a51081 0x20725ddc8231776 0x2f5e461881d914a 0x23ba5ecc7830786) (w 0x1b0c47a4bdb8286 0x1e7a5efc2c317bb 0x2f8600687ff113a 0x1a0c34383270ddd)) (q (w 0xc8419382ee97c7 0x6b40f54be58dde 0x34c1848a6f082a 0x2f9434282df053e) (w 0x17dc47684d900d6 0x196c32a821f0bd6 0x1554142883f10e6 0x242c5f184ab1222)))) (q (q (q (w 0x6c43ac872c85bf 0x10e4477821d01da 0x16843c18a7b0252 0xb7c3d9885d117a) (w 0x16242bf84b30042 0x23e435a890517c6 0x2f7c36188f5058e 0x23ec3c489110e96)) (q (w 0x13ac271890b050a 0x14e429685350e82 0x19c34884a50996 0x2404316872f096e) (w 0xef216fcbd10b6e 0x1a1434387730b12 0x10b41844bdf8546 0xb1c59e88f897cf))) (q (q (w 0x2f9a5f4c2b1096e 0x2f9e1db841b8836 0x240416f8be917b9 0x2ada16fcbd10b6e) (w 0xf5c10d821d049a 0x1eb43fb82dc97d3 0xb7c48647f790ee 0x2a06540865485bf)) (q (w 0x2fae3d588b10ec5 0x19745f6ca7f0ec5 0x2c5e58b83b897df 0xe9a5f8c4b317c5) (w 0xe4c1dc4bf38712 0x2fde04282ee97eb 0x2fe60d5860d0bd1 0xeda5fdc3950611))))))) (q (q (q (q (q (q (w 0xe241e14bfd87ee 0x300635a890497ff 0x300e20e84310611 0x1e0a2bdc7550af5) (w 0x18cc57c4c0595a6 0xfb42324af98896 0x1e9a232c21b042a 0xe5c07847a78f52)) (q (w 0x301e35a890c8f53 0xedc23083230611 0x30261c98a5b0772 0x1952605c10d0041) (w 0x29ec31988c715ce 0x303e3298792981b 0x2084432c87b10c9 0x304e073816a9823))) (q (q (w 0x1e0a598c10d1661 0x241260ac4390e92 0xe641844c178d6e 0x306e08f8b569833) (w 0x2ffa60ec74b0ebd 0x114c5ec4c1f888a 0x196a610c74b0c66 0x29fc32e4c238aaa)) (q (w 0x309e3978740984b 0x195c614cae908e5 0x2b9657286569857 0xea4616caed08e5) (w 0x30c62aa865c985f 0x2fb432b4c338486 0x30de5688656986b 0x1cfa61cc22b14e2)))) (q (q (q (w 0x1b645d04c3b8b6e 0x2b2c3b04ba18dae 0x30fe2028479187b 0xe2412184051765) (w 0x310e36189969883 0x265c622c6c31431 0x312660883c6988f 0x312e09d83890b42)) (q (w 0x312a626c6c3131d 0x2cf44f54c4f8c5a 0x1b0c4c94c5193aa 0x315636e876098a7) (w 0x2112536c13514d9 0x1c1c3b0484590f6 0x270c62589aa98af 0x1f3e3d887ce98b3))) (q (q (w 0x125c24a8425157d 0x4a40be4c5b849e 0x317e2ad865a98bb 0x31863d0879f0019) (w 0x123a631c6bd13c5 0x26d2632c3490682 0x28ca633c98f0d7a 0x268a634c99b0d86)) (q (w 0x31ae63486b50d7a 0x5f2636c1a9042d 0x18cc4a34c6f80ee 0x20144464c718c5a) (w 0x13f627e875e98e7 0xa141668c1907ad 0x31d61c983b49833 0x82411c7b11045))))) (q (q (q (q (w 0xedc52e8c77872e 0x31ee161830898f3 0x268a63ec6c31379 0x7a263fc99b0db2) (w 0x1ec440b4c818352 0x205e5f082f88f63 0x31d25f0c6c313a9 0x1ffc17c4c83854e)) (q (w 0x321e388875e990b 0x322636186bd1465 0xc22425c84b09c1 0x10641844c8b8826) (w 0x10ae63c84198856 0xef41db82a118ed 0x2b2e565876698ef 0x1b5439283eb162d))) (q (q (w 0x155403d89a2962f 0x2246449889098f3 0x1f1a646c1ab0bd1 0x268a647c8111166) (w 0x1b0c4f54c919912 0x1ad46344c939326 0x325602083b698d3 0xeda047c039011d)) (q (w 0x1ad44f14c978646 0x1ac1ab82ee9933 0x32763c487409937 0xbba64fc6b51399) (w 0x224c4214ca1806e 0x328e076839e9087 0x2c12652c6b51369 0x22f45d58ca78e26)))) (q (q (q (w 0x21cc3d98ca99032 0x2eca655c2430cb6 0x2540f64cad87ee 0x32c63618990995f) (w 0x1972659c83508ed 0x1a1265ac17f07b6 0x8dc48f4cb78dce 0x1e5c0064cb98486)) (q (w 0x1ad451b47978f32 0x32f622e848c9977 0x31d41db80411815 0x203a605c3930832) (w 0x224c3fc4cbf94ea 0x330625b8bbe8ff3 0x167a661cc4f13b1 0x4ec662ca8b1522))) (q (q (w 0x332611b8656998f 0xe24665cc490b3d 0x4a42d04ccd8276 0x4a421c8a5a999f) (w 0x30e63178c3899a3 0x302e14282cd1815 0x10ae142842b05a5 0x334e12083691759)) (q (w 0x2ec41278c21128d 0x33c46e8cd313be 0xe1c1cb8021007a 0xac414283b7077a) (w 0x2e8a669c3410696 0x20cc66ac7ab1162 0x9642464cd79732 0x336e1158a6c99b3)))))) (q (q (q (q (q (w 0x1f2266ec1ab09e5 0x337e41a88a5914a 0x338e23b8ce182f2 0xf2262ec06b18b9) (w 0x18b45724ce58886 0x33a609a893e99cf 0x10ca675c4a50995 0x10fc6394ced8656)) (q (w 0x1dfc3c1833f0dfa 0x33be03a817e98e7 0x1e426c4cf181fe 0x9342c888d70956) (w 0xe241e34cf383aa 0x16846688a6499eb 0x18b442e88bd177e 0x119462e80d299a3))) (q (q (w 0x249446e87c5049a 0x2e7c1ab836f0f66 0x2ecc5d682c31032 0x11141c48c4317fe) (w 0x251c12185390a5a 0x132c4d889c91432 0x19c15884a513be 0x2e7e319862d0c4a)) (q (w 0x2eb607985eb0b19 0xe7e1cf830709e5 0x163428580e90c12 0x1cb25dcc58f1772) (w 0x1dac30d8609073e 0x37c01080430b16 0x16dc2b885ad1772 0xa1439784a50986)))) (q (q (q (w 0x2e7c1cfc69100ce 0x311a5cfc6250f12 0xb1c5dccbd10b6e 0x13625cfc62d173e) (w 0x1e462ec5910956 0x87430f88d303aa 0x10e4326891917d2 0x24ec2b48ab50252)) (q (w 0x29c45df85a114ca 0x217445e88111082 0x21dc3d987ab0f5a 0x263c32d887310ea) (w 0x194c25b86c30aaa 0x14e427582c70486 0x19c25284cb0a6a 0x2fa63c48c9283ab))) (q (q (w 0x4a45df8a9102f9 0x11843968c190ad2 0xa1418487570732 0x9340f64cf7859a) (w 0x24c44738c03012e 0x3cc07e85570bd6 0x21cc0bf865b0cae 0x1c446394cf98f8a)) (q (w 0x1ecc42e88bd177e 0x254467b830b19f2 0x260c4de807b14da 0x90c0ea89a31486) (w 0x13b428b8c4717d2 0x12dc25285b70996 0x19c142872f0d1a 0xb7c6138b9f0d22))))) (q (q (q (q (w 0x2a7a0eac2cd058e 0x7543a24a6d8c3e 0x2cf450b41d58e5e 0x196a5f4c9d313d2) (w 0x20cc43a84790e1a 0x2ad43bf88110f56 0x217445e8bbf0e22 0x15546554cf78806)) (q (w 0x247448f893119f3 0x100c2aa89bc99f7 0x32ac3d9883108e6 0x73a654c4451952) (w 0x1f0c049814701b6 0x1e643ce84f50f6a 0x19243fd87fd09e6 0x11241b2893f05f2))) (q (q (w 0x12c03c844b087e 0x5fc23984790052 0x1f2441b83af02f2 0x1eb43d787d71022) (w 0x21d443b88790f56 0x100c07e85550cb6 0x26a44ea84c3073e 0x27244af89d113a6)) (q (w 0x33ec65c84a51952 0x51e1588789173e 0x1e843ff8b290751 0x114403a800d0f3e) (w 0xf0c0bf812d026e 0x206440887c9078e 0x21dc3d987ab0f5a 0x155432d887310ea)))) (q (q (q (w 0x26ac4f5838901fa 0x258c4ed89e71386 0xac465c8cfb028e 0x28621cfc789173e) (w 0x27244ef879999f2 0xe7c30f8a9f0ae2 0x19c1588285094a 0x29b21cfcb9f0f12)) (q (w 0x33dc5df891d0ad2 0x196c43987b310ba 0x2cf44d489d50aaa 0x12941cf8c590486) (w 0x19c1588285096e 0x309c3c481d5173e 0x33cc10e439f85be 0x299409484390c9a))) (q (q (w 0x2efc2d0893f0ad2 0x217445e884114e2 0x21cc43b87b30f5a 0x27244ea85550cb6) (w 0x1e623cec653096e 0x12dc121879d167a 0x26ac62789de8f33 0x187c3cc479d9386)) (q (w 0x155456e8cf68f33 0x51c65489a913aa 0x1e74121879919f6 0x16dc26585390a6a) (w 0x12945cf81d5073e 0xb7c03382b1096e 0x31da0a3cc270f12 0x75614282c30836)))))))) (q (q (q (q (q (q (q (w 0x1634285860909e5 0x132c2db85710b1e 0x1b0c628439f894a 0x1e6615884b7059a) (w 0xa14169839317cd 0x130c62387990f3b 0x19c59a8789073e 0x309c0a384a5050a)) (q (w 0x1b0c522479985ae 0x22fc66847998f32 0x32ac32d8cb110e6 0x15542618c470c5a) (w 0x26844d18243073e 0xac439784b71326 0x12941428067166a 0x1d142db8be8873f))) (q (q (w 0x1e641cf82c703aa 0x309c3c48147166a 0xa1439784b7094a 0x51e16f80670562) (w 0xe5c2c8803b0041 0xc7c1dc82ef0e56 0x75659a8c770536 0x1cb415085750041)) (q (w 0x7545fd8b350772 0x13ac276842b0c46 0x2c5c2db84cb09c6 0xb1c1618c770e8a) (w 0x19c59a86910e5e 0x339a0eac4a5050a 0xc241f5872d0ad2 0x246419182370bee)))) (q (q (q (w 0xe4c6058bf5076e 0x1cbc25b84a505a6 0x26843488067050a 0x22bc63f8760873f) (w 0x1d2c42e82a90f66 0x15a42ba8bbf0042 0x1d6425b84a50e5a 0x269c2528b350772)) (q (w 0x86a215c3f71342 0x2c1449d89930912 0x21843d688c314f6 0x5ac3a5862d0b42) (w 0x269c25b842b072e 0x132c29a853909d6 0x265c4c8813b094a 0x1ecc43986568857))) (q (q (w 0x17ac469885d0482 0x18b42c880cf0b42 0x23c0108045007a 0xedc1de872b072e) (w 0xb344c8813b0856 0xe7c18083490682 0x265c26585390a5a 0x1cbc25b87450b6e)) (q (w 0x19c59a82df0d22 0x269c61384a5050a 0xe7e0a3865303aa 0x2942215c4b30d0d) (w 0x10ac64447998d86 0x2cd41dc83970042 0x114c4a8479f894a 0x18b43618bbf152e))))) (q (q (q (q (w 0x30323d0c4b70276 0x24944a385550bee 0x2aba3d0c7a11432 0x1e843cc47ad88a6) (w 0x108424481bb0432 0x1cb42b485750f26 0x1294265853509d6 0xd243cf83b10e82)) (q (w 0x194c1cf83010696 0x19c34882df028e 0x167a1d8c72f050a 0x1d641d8479f8e2a) (w 0x132c2758301028e 0x2f840338303094a 0x1d121d8c2cd073e 0x1cbc1d887a18b6e))) (q (q (w 0x1ebe39787a08763 0x1ed639787930e81 0x25423e1c653028e 0x1f2625b8c390d86) (w 0x93c3e48cd31391 0x1142c885eb0c46 0xe5c04787990042 0x12341db83bd0e56)) (q (w 0x138c275852d0f86 0xb341d887af0996 0x2cd416f83490682 0x754252828500ce) (w 0x23e1cf8653028e 0x1e4a1cfc07b02f9 0x132c27683090826 0x1d141db83230b6e)))) (q (q (q (w 0xb4c1c98bf50e82 0x129459a81d5011e 0x19c14286530e5e 0x18b432b408f828e) (w 0xec607f817e83ab 0x1f0e3d98819078d 0x28723e4c6c31261 0x19c67547d79986)) (q (w 0x10e4094864c8fff 0x2e82420c3c3078e 0x21861d387610516 0x8443cc1a703cd) (w 0x2f8c5f885850b12 0x21841fb86b51422 0x20643d9880f115e 0x138c29c87451082))) (q (q (w 0x24941278a190ffe 0x2e4450b89df128e 0xe246278c411842 0xa14329872f094a) (w 0x1f5c3a5869100ce 0xac416f81470f5e 0xdfc0694819896e 0x1e410f899111ae)) (q (w 0x136432d86c300d6 0x14b45f184ab0aaa 0x274c25b84e30a72 0x12942658873107e) (w 0x51c16f869100ce 0x193429c84ca9083 0x10e45c8891d049e 0x297c49f87150252)))))) (q (q (q (q (q (w 0x22f45388bbf0b42 0x194c25b84a510ba 0x21764e4862d0e96 0x21743d98841193d) (w 0x1f5c03386530f26 0x12dc15882df028e 0x1ebc40c89c90c5a 0x3423ebc81913aa)) (q (w 0x1c4c3b14819812e 0x22c442ec3a91083 0x2d4a408c7ab1022 0x16140f681e7012a) (w 0xdf406848618b12 0x6a401083090136 0x1174326821902b6 0x1dfc382875e94db))) (q (q (w 0x1ecc3d588bd1162 0x1d2c32a887310ea 0x29b446e47ab8c5a 0xa142528925128e) (w 0x26c0f647b380ce 0x6a40908309084a 0x22f60ad82190042 0xf3c361893b1232)) (q (w 0x29b60338285094a 0x24ea54fc45d0c99 0x29b454f8add8d86 0x1ecc2aa87ab0bd6) (w 0x87c11b822b0482 0x13b429c852d0a6a 0x194c03384a50996 0x1d642be872c8f57)))) (q (q (q (w 0x2a7c0d483cd117a 0x24c44a8845d0432 0x87c11b822b0f56 0x13b427582850ca6) (w 0x129426585350a72 0x1ec53543cd80ce 0x15f650c89a30c5a 0x1eae2d08ad10cb5)) (q (w 0x155462187b38c5a 0x2a7c09488bd896e 0x132c29c82c70ca6 0x4a42be8067094a) (w 0xb1c32984b7153e 0x19c25284cb0a72 0x310c09a8adc94db 0x4d42be48bd917a))) (q (q (w 0x12dc45e8a1912a2 0x2e4438a8ce68afb 0x2864498874b0bee 0x2a7e3618918917b) (w 0x1d2c67387151722 0x2b442fb8a9e95a3 0x29b412788bd1886 0x1d142db83cd0afa)) (q (w 0xb7c348872f096e 0x1f5c16682c7028e 0xf340a38c0e879b 0x15f63cc89a6879b) (w 0x1f5c1638147079a 0xf362598592828f 0x265a348c6bd1421 0xe6c39647998c5a))))) (q (q (q (q (w 0x15ac67348bd8aea 0x69c0784a6d8bda 0xe6c56ec10f15a3 0x31f44c74b178aea) (w 0x51e04781471653 0x24f410c8c130435 0x2a5c10f822b0872 0x18b42aa85a10f66)) (q (w 0x26c44d4813b137a 0x12dc0a382c70fae 0x14d404782df00ce 0x264a047c4c30a72) (w 0x1d020a3c9c3058e 0x132a047c72f011e 0x19c04784a50f42 0x21cc0ea408f8e5e))) (q (q (w 0x132e3a5876485bf 0x1d9645c881510b9 0x1cbc3d9c5c50e89 0x34c04c85608faf) (w 0x275242ec25f0196 0x20c0664b359962 0x286435a8a1096a7 0x2e862df8744973f)) (q (w 0x1582047c7d7011d 0x142606980cb0a12 0x2e825f0c6b513d5 0x6ac0f34be78e5e) (w 0x2fee079818c97d3 0x1952605c24b0319 0x22cc43a8c0f8aaa 0x30b41d348b19162)))) (q (q (q (w 0x103c1138c349827 0x30e636c875e985b 0x1cb2620c5710b59 0x1d82627c3f307e2) (w 0x2d4a628c6dd081a 0xfa421a4c59812a 0x31de094859e886b 0x166a63fc36f119d)) (q (w 0x15544a84ca98e22 0x322e20f8c8a9963 0x1972661c323086d 0x171439f4cb19962) (w 0x2f865f089e299a3 0xf2256fcadf0751 0x3372669c477162a 0x2a6c10d82170a72))) (q (q (w 0x14343424a9b894a 0x338423c4cdd8d0e 0x33de2b8858e99e7 0x33e6204823508f1) (w 0x33ee31d844b0f05 0x33f600e801902d1 0xed267fc5bb1659 0xc843bb8725063a)) (q (w 0x340e05880d29a03 0x2caa682c6f30efd 0x1d0a0cdc1990336 0xbf42334d078b82) (w 0x19e434c4d0985f6 0x3c0b44d0b8e5e 0x190c2d44d0d8022 0xe4c64a8c749a1f))))))) (q (q (q (q (q (q (w 0x34460af8a08992b 0x344e20a84250611 0xbf41ca82ad0769 0x19403383d89a2b) (w 0x346629b87029a2f 0x2caa68dc32503d9 0x1a5237dc6f90df6 0xe41dc4d1d8cf2)) (q (w 0x298268fc1190326 0x116c6894d218c76 0x19ca691c495092e 0x7e40e84d258c4a) (w 0x349e0ac8b8c83f3 0x34a631f86070cdd 0x205a0cdc0a50335 0x6640cb80a3014a))) (q (q (w 0x28e11181fd0402 0x1a72052c6d90ec1 0x6663788197896e 0x632695c12907b1) (w 0x330a696c191006e 0x330e1dc83b707ce 0x2afa697c1150779 0x34c6248849706fa)) (q (w 0x1a62699c725076d 0xb341ea4d35896e 0x228e5c988a29a6f 0x29d444f4b938ec6) (w 0x1de269dc59d1a73 0xc2269ec78b0c22 0x6a41fa4d3f88ae 0x350e2da8c409a83)))) (q (q (q (w 0x28626a2c1a903cd 0xd0c5a64d478976 0x352602e8698969b 0xedc1de83951699) (w 0x4742c74d4b892e 0x353e01d86869a9b 0x1a146a8c7290769 0x355639483b89aa7)) (q (w 0x19d26abc5711a99 0x1e9c0064d598a0e 0x1b0435d8a328f4f 0x357616883d89ab7) (w 0x119a6afc0b10435 0x112c5574d6187ce 0x358e1808436955f 0xf526b2c2a90771))) (q (q (w 0xd241ec4d67869a 0x2ae26b4c39314b6 0x1cdc52d4ab98de6 0x296c6b48d609ad7) (w 0x325e64b83b89ac3 0x35b6008800f02d9 0x2ae631d844b1571 0x11d441cc83b1071)) (q (w 0x10e41ea4d6f9192 0x35ce1a083d29ae3 0x35821c0c31d0701 0xe4c1db8d691812) (w 0x35d6193877c9ac3 0x1cb26bbc78d165d 0x2afc24a4d7981ca 0x18c1ea4d7b84ba))))) (q (q (q (q (w 0x349e1df8d269afb 0xc226bfc6110b19 0x12526c0c427082e 0x163a6b9c45b1ae6) (w 0x46c0c98d838076 0x11741e94d858e3a 0x1d2c6b78cfa9b0f 0x20ec3f04d6f8896)) (q (w 0x2aae5558a5e8fc3 0x33ea6c4c1510319 0x112c5884d8b8e96 0x1b3c3bb4b119b16) (w 0x12441db8d4b0e4a 0xe5c0b64d4b8846 0xc941564d8d8726 0xfc5374d8f807a))) (q (q (w 0x363e1418d8e94df 0x1c0236ac6d50eb1 0x129426647018da2 0x19ee254867a899b) (w 0xb4a25ac4a30969 0xa1416a42d3850a 0x133e25284ce85ab 0x1bb2381c6d10e05)) (q (w 0x1b3c37746ed8d9e 0xab614182ac8ddf 0xaba155c2830555 0x1ccc52d42af8506) (w 0x30ee3988c3a8eb3 0x1d02651c3f11945 0x1cc43d04d918e66 0x355e2dc8d568f43)))) (q (q (q (w 0x34625a6c2831699 0x4545394d198da2 0x1b8e36386e294e7 0x15ba15ec27d0579) (w 0x126c256456f893e 0x1bf636486fc895b 0xa6233bc6cb0ced 0x97c62c429984f6)) (q (w 0x10b62168d0098b3 0x2f9260cc7371831 0x94454d4be58d9e 0xc161828d149537) (w 0x1492680c2591a61 0x17dc61645258c72 0x1bee36486fa985b 0x3022533c34514cd))) (q (q (w 0x128c4304c099ad2 0x2a1e13d8a8690c3 0x323d2c7a50019 0x1e8c006479b8f36) (w 0x3763de80dc801b 0xbe23d1c7fb05f1 0x200417c47bd8ffa 0xc6e403831a85f3)) (q (w 0x13821f2c82507c9 0x213427047fb908e 0x200642784e08ffb 0x1402270c85109c1) (w 0x214c280480790aa 0x209642b852a8a03 0x15ba295c8590a55 0x21a42ec456f90b6)))))) (q (q (q (q (q (w 0x211e43f86768bb3 0x1c5a33bc8810ced 0x226c38b484d912e 0x1c5e44c8716909f) (w 0x20923efc8bf0fbd 0x22fc2ec4825917e 0xf9645983e48bb3 0xc6a426c8b31099)) (q (w 0x224c280431b9126 0x14ae449852a8a03 0x3723e6c87b0f99 0x21ec40340dd90f6) (w 0x1f7641d87dc900f 0x1fea3d1c8ab0f45 0x22b43f547fb9156 0x1e6e456879a8fd7))) (q (q (w 0x1fb23dec8ad0f79 0x22743f947ed913a 0x20ee44e883c8fe7 0x3241ec89d108d) (w 0x222c17c400d9116 0x1ff644587fc85f3 0x1f523dbc8710f6d 0x21c43f247d590e2)) (q (w 0x211e438886e8fcb 0x20023d2c8710f49 0x20bc416480190e2 0x1eee41787ba905b) (w 0x20323f3c82f0fcd 0x13a4010480d905e 0x129e253802089d3 0x82251c4a30041)))) (q (q (q (w 0x1264010482f92d2 0x129625280208933 0x82254c4a90041 0x13bc01044e589ca) (w 0x21464ee802089df 0x82429ca0d0041 0x27cc0104855940a 0x21664e3802090af)) (q (w 0x8242dc9fd0041 0x27dc010486991fe 0x21c64d7802090df 0x13ca010c9230041) (w 0x25b4279401f803e 0x5600a84f290f7 0x21ea00dc01b09e5 0xa2433d44f39302))) (q (q (w 0x21ee1438ca28cf7 0x1262417c279105d 0xa24254449992d6 0x19de14086768953) (w 0x2142140c2811079 0x2634429483d92ca 0x214e4c2885490a3 0x216242ac97110ad)) (q (w 0x25ec42d485792c2 0x216e479886890b3 0x21c2434c97510dd 0x245c010486f92ba) (w 0x21c660c83d28043 0x299a43fc23115f1 0x9344304881802e 0x222e1c98b8690c3))))) (q (q (q (q (w 0x224e0aa814b1079 0x1c9c3b386d70d11 0x225e2c9858f0bd6 0x110c5538b1508dd) (w 0xe341c5881688df 0xebc1d4828f102f 0x325c01c82ac9133 0x7c504489b8772)) (q (w 0x227652480150036 0x22ae0aa814b0945 0x22b60aa814b1411 0x22ce22181430789) (w 0xb1c45fc7370d31 0x248e41183c491ff 0x114c69089699192 0x1de24b6c1430712))) (q (q (w 0x1c8c4bdc6ed0656 0x16342c989818a1a 0xe124d7c6111546 0x114c55343858686) (w 0x27761cb83b8938f 0x2d9423949f38546 0x100c22589f78e7a 0x15b425e8c6093fb)) (q (w 0x22ca502c59d0b42 0xa841dc4a0d8712 0x26d257cc39314cf 0x27525b2c9bd0d66) (w 0x252a5c3c9cd0d66 0x102448d4c198d72 0x25ec3ba4ca3880a 0x34562ba84a292f7)))) (q (q (q (w 0x802698c593158e 0x80405381fd0336 0x11be201846e8337 0x2a9e1c48adf154d) (w 0x364e0aa814b10dd 0x34fa6cac2c70d29 0x125c248837706fa 0x365e22d84949a7f)) (q (w 0x366669f8d8106ee 0xe546cdc0410769 0xd0c1848305860a 0x352c24b8491085a) (w 0xef46c781ec9b3b 0x1de41908b409b3f 0x108c6ce4b418efa 0x10419382ac9b3b))) (q (q (w 0x1de439283b5076e 0xc141db4da18efa 0xddc1844305872a 0x4b4630437d86fa) (w 0x369621c848c9b47 0x13825b8c62916e1 0x2fe22a8c5490aa2 0x2fe63aa86490aee)) (q (w 0xe5c2bc815d01e1 0x2472086c10d034e 0xf126d3c8d704ca 0x36ae0968da98722) (w 0xf126d6c6290cad 0x1d5c3bc4daf8e2a 0x36ce05980d09b63 0x36b26dac00d0f81))))))))) (q (q (q (q (q (q (q (q (w 0x143c0504dad8bde 0x114c31987849b6f 0x44409284989b73 0x36f622289da9b77) (w 0x36fe30f81230b19 0x370632586491139 0xf0a6e1c0f50f49 0xad41e34dc58e26)) (q (w 0x2ac04b80ca9b8f 0x113e22787829b93 0x233a6d1c1371b45 0xf126e5c265049e) (w 0x2aa43e24dcd8266 0x1f840fe4dcf8f06 0x208c5548a949ba3 0x292a54ac87d10e6))) (q (q (w 0x374e36386cd0ec2 0x30726eac74b0149 0x58c5044dd78db2 0x59c6884dd982ba) (w 0xcd419b87809a23 0xcd419b87849bb7 0xccc6e28dda9bbb 0xd3420d4dc5866a)) (q (w 0xf226efc2850da2 0x4126f0c3350666 0x108c5a44db59b6a 0x37963e788a89bc7) (w 0x31d26f3c5451095 0x3d42ff4de98846 0x212c3fe8c6110da 0xeec39287789bd7)))) (q (q (q (w 0x1b34364877e9bdb 0x37c63a987829bdf 0x15c42c84df3887e 0x196c28e877e9beb) (w 0x10fc2394df78c62 0x37ee02284a29bf3 0x37f61fd843d08e5 0x195a6ffc2cd07b9)) (q (w 0x112423b4e018c66 0xb6e16d83c69c07 0x296a702c7cd02f1 0x4944284a5b8e72) (w 0x382612781bc9c0f 0x37ea705c4390f05 0x5941ee4dfb8506 0x222644486fc9c1b))) (q (q (w 0x1e02707c6310f05 0x142c3114e118ea6 0xfec6fc4e138b1e 0xd641b088029bf3) (w 0x385635e8a3486c3 0x34442d64e178d8a 0x20e42394d118e72 0x2b6656c84729c33)) (q (w 0x11ca70dc8c90f05 0x5fa70ec8a5106a 0x1d5c3bd4cdf99be 0x37646e085aa9c3f) (w 0x2aa465383c49c43 0x329e23b883114ee 0x1dfa711c4f51139 0x2f5c53d4e258de2))))) (q (q (q (q (w 0x163c28584b49c4f 0x440888e298b1a 0x2ed65da8ba29c57 0x306c21782ad18e9) (w 0x385e3d08e16855b 0x12d2716c74b1869 0x163c2858e2f802a 0x30f42394e318b1a)) (q (w 0x18c43148800987b 0x18c4314884a9c67 0x15c42db858c9c6b 0x38e629685609c6f) (w 0x19720bac8a502e9 0x17dc32b45538aa6 0xa1c14183b49c77 0x38fe1ed865a9c7b))) (q (q (w 0x1c9c34c4e4182fe 0x4940104e438b66 0x10841de4e458246 0x392653b83c49c8f) (w 0x4442524e4b9062 0x1b7456584789c9b 0x4447224acb880e 0x32ce4528cb29c8b)) (q (w 0x329a727c6d30cf5 0x366c1db4ca7888a 0x39462bc84a69b37 0x394e32b8ad30efd) (w 0x2640f64e558de6 0x396605880d09caf 0x1a4269bc4631a6d 0x2ac06546919c2e)))) (q (q (q (w 0x397609989469cb7 0xf1272fc5310e05 0x12d2730c1330886 0x110c1004e638a1a) (w 0x1ac1744e658266 0x368c15d83c69ccf 0x39a64018c850f4a 0x11e2735c5031139)) (q (w 0xafc1ea4e6d86c6 0x33960998ce49cdf 0x1292738c4050ec1 0x183c30180df002a) (w 0x39ce032858b0b1e 0x196a73ac0e70379 0x39e61208e778aae 0x28273dc1450579))) (q (q (w 0x39f606880d3006a 0x352a73fc7870e7d 0x1ccc73f4d4b8f16 0x18442c94e818b8e) (w 0x3a1646387849d07 0x13326aec7371ab9 0x16b42d7864300ba 0x16f40a98af09d0f)) (q (w 0x352602d8d4895e3 0x21cc744ca750b39 0x3a3653f86589d17 0x3a3e1ec805b031d) (w 0x195a748c7110b39 0x155c3d54e8b9d16 0x266c35989a29d27 0x1d2c5f588c09d2b)))))) (q (q (q (q (q (w 0x17dc2078aac97d7 0x3a5e3888c34955b 0x44c74cc0830325 0x1d0e3c487429d37) (w 0x3a760ac8b730b5d 0x10a42488b6b0eed 0x14d42664b6b98b6 0x64274fc5af0b5a)) (q (w 0x3a8603e8253029e 0x3a8e0c680590325 0x1140c984890779 0x35543434ea58076) (w 0x309661287669d4f 0x268a754c6e70ef5 0x23c34a4eab8d7e 0x21947424ead8d26))) (q (q (w 0x196a742ca570de6 0x1a12757c2310c5e 0x20c0c44eb18cf2 0x19e43414eb38226) (w 0x359e1a88d669d6b 0x342a75bc5710b5d 0x35f43ac4eb985a2 0x3a226bec3930e66)) (q (w 0x196c43f88730e22 0x3aee25d85a090ff 0x3af620a837d18b5 0x3ab2602cc050cad) (w 0x1e9a75fc72f0cf2 0x1384502812f0272 0x14944124ec19096 0x2aa453a86f50972)))) (q (q (q (w 0x9941be84968a4b 0x340675e8d00904b 0x3af612c837d0919 0x2cea761c03d0195) (w 0x115c5a64ec58b6a 0x17046bb4ec798ea 0x3b26308877c9aef 0x3ada6ccc2711b31)) (q (w 0x8340f24ecb82ce 0x15ac7454207840e 0x3b362f68627041b 0x3b3e13e827f0785) (w 0x68a768c13b0b3d 0x1cf23eac8030faa 0x29dc44f4d399a72 0xf1476ac73d1da7))) (q (q (w 0x1cb276cc3891daf 0xe241d44edb8cf2 0x3b7e22283c49dbb 0x2132702ce051029) (w 0x1e343374ee18e96 0x162c021858c9dc7 0x16b407384991dcb 0x1f8422981fc9dcf)) (q (w 0x3ba653d86331192 0x178c2f285b71dcd 0x236a773c7310bbe 0x1ac03c82ed06fe) (w 0xedc1cb8dfa9dd7 0x27cc25a4eed877a 0x37ec1774eef8022 0x3bb420d83751dde))))) (q (q (q (q (w 0x3bc62738a0112d6 0x3bce49081ab1285 0x3bd61c480fd1166 0x164477a8ef11359) (w 0x1e4079899511b6 0x5f40bc806b00f6 0x4ec2ef85e50486 0x3b4443387cf1046)) (q (w 0x5e2778c49d093e 0x248411b8ef581fa 0x1de42118429135a 0x179c77889db0f12) (w 0x219c3e7813b0bbe 0x3bc624e849f1da2 0x128477bc3891dc1 0x127424f8ed110be))) (q (q (w 0x3bee12181789df3 0x3bce11582371de5 0x3b8277eceed0b21 0x3bbc6fd83b9070e) (w 0x12840be807b132a 0x219c3e78dbb10be 0x4ec24e849f1da2 0x26b47798dbb0b22)) (q (w 0x139c7788a0b1df2 0x3bbe4f885df0bca 0x3bc62e08dbb0b19 0x3bce4fa85df0bca) (w 0x3bfe07985c10b19 0x87c2e08ee31b79 0xe241e28eff02f2 0x3bbc4fa8ef3135a)))) (q (q (q (w 0x3b4443388230f9e 0x178c2f2849f093a 0x36f64f8813b0bbe 0x3b8e31d8a970b45) (w 0x2a5a777c0e10931 0x276c779c62d088a 0x127c768813b0f12 0x3b947774eff893a)) (q (w 0x177c2f285c50b1a 0x11c462b87808bcb 0x225441988c1115e 0x127c1c48405109a) (w 0x315e222874b0942 0x27e4780c6f11d7d 0x27ec781c6b50f0a 0x3a164328e85118e))) (q (q (w 0x27146de85e511f9 0x127476845e59dce 0xd4c10d4dbd893e 0x3bbe08d8eee9dcf) (w 0x2f0639e8bc1113d 0x27e2782c22f18bd 0x227c39e4f078d72 0x2b1e2e18ac69e13)) (q (w 0x280a785ced113e1 0x3c3e5038f0d8d7e 0x8f45cc45e58bca 0x2e62789c4031e23) (w 0x1cf44548b999072 0x127c24e8ab29e2b 0x3c5e35689fa9567 0x3c661ca83970375))))))) (q (q (q (q (q (q (w 0x2f0278dc2a30779 0x219a5e0c49f093a 0x12cc7174dd19ba2 0x127c24e8ee29e3b) (w 0x37442d14ee38286 0x26526e8c49f093a 0x33544504f1f8d8a 0x3c86453873c99ab)) (q (w 0x4a4791cd390b3d 0x98412a81b69e4b 0x3ca639a85ae9e4f 0x632795c4290ef9) (w 0x69c4904f2d84aa 0x3cc621487789e5f 0xef41cb82a10931 0xe5c24c4f33876e))) (q (q (w 0x3cd61de83b70552 0x1cf279bc6810b21 0x187c3bd4cd599aa 0x38409084989e73) (w 0x248e49188669e77 0x250a5fecbfd08e5 0x12cc7834f2f9e5e 0x3cf63d883a89e0f)) (q (w 0x4ec5df862d152d 0x392279fc49f093a 0x3bec4d687c50712 0x12cc2c780f31b76) (w 0x16a409484c30cf6 0x54627864b0b5a 0x187c30d81bb036e 0x1cc42db85711dca)))) (q (q (q (w 0x12645008f3f13e2 0x141c78e41b7888a 0x19bc33a8e830c8e 0x6f40dd82511e76) (w 0x1c8c3bc877507d2 0x1e1c2e086111dca 0x374233dc4991402 0x110c6e8c1430c5e)) (q (w 0x64c10f824b1286 0x38dc2c989f10076 0x39262e2811b0c3e 0x29dc1e28129031d) (w 0xe2420184731062 0xec6fd83bb135a 0x3c762e284990236 0x15c42f58ce713e1))) (q (q (w 0x111478e858f0b26 0x24840dd823d07d2 0x23f408d85c51c92 0x127433d89f5036e) (w 0x6de24c8195093e 0x2712724c6b513f1 0x3c3450385e5036e 0x1e1c5bd41b793b6)) (q (w 0x297470b899496f7 0x3bfc4f8811f1e6a 0x1c7c3a08b7b13ea 0x367a5bdc725085e) (w 0x23f41258f3514ba 0x10bc08f861f16f6 0x21ec1f881bd0376 0x281c2f289c5036e))))) (q (q (q (q (w 0x1d020dbc4991e1a 0xfb40de8b6b0e32 0x28044b581d70922 0x2d025b5c4290f12) (w 0x93c62d84910686 0x2dac3bc8757037a 0x10a43c48a0112d6 0x3c3450381b70bca)) (q (w 0x2dee2ae867296d7 0x27c2548ca9102f1 0x14a42db8cc7998e 0x127c24e823701fa) (w 0x23f479384908a53 0x26b433d89f50a52 0xfc41f483ed1b36 0x1e245b589210376))) (q (q (w 0x17944e28499036e 0x1d1a0dbcf0d140e 0x2a4453843f18b8a 0x30ec4d689f101fa) (w 0x4cc113849d076e 0x16b429a85ae8a53 0xfc429488fc8cf7 0x14a63c4861113ea)) (q (w 0x2482538c3b71359 0x6c40d689430a52 0x632294c0ed01c2 0xd0c5b44a9184de) (w 0x28044b58491092e 0x98412a81b896d3 0x30ec6634b6b96d2 0x87c0eb892101fa)))) (q (q (q (w 0x12741db8b69135a 0x2da65b588fd093e 0x2dae39885b70b59 0x1de43bb852916d1) (w 0x14a607680e10f12 0x110c0998a950cad 0x192c4fa89430486 0x17ac5b586250c86)) (q (w 0x280400f80e701de 0x2da64ed80e11c6e 0x2da447e85bf0cf5 0x39c0778a01003e) (w 0x39245014b698e62 0x385e3bd86e5198f 0x385a101c2030319 0x339a5b4cb690c36))) (q (q (w 0x3cba673c49f093a 0x339c70bc231047a 0x1f640e84eff8bd6 0x18444fa47d98752) (w 0x384077858d1dfe 0xf141c48a709dff 0x171447e4f1d9046 0x2efc4338f1d0276)) (q (w 0x111424f849d13ea 0x170407080ed1dfe 0x276c5b489f11dfe 0x203c1d445298a52) (w 0x3bfe2e08d7e96d3 0x193a78ec0e101de 0x16fc2d685af0a6a 0x1f840fe813311fa)))))) (q (q (q (q (q (w 0x3b8c3c189f11192 0x3b8e4fa89430c66 0x20e4239840314e1 0x2dac31287831192) (w 0x1e0a538c44513e2 0x2484538862d179e 0x27d470b8ee3034e 0x127c24e84451e3a)) (q (w 0x39c07780e1032a 0x1c6464e40ed81da 0x2f3e30d8e3694e3 0x1d240768a7113b5) (w 0xe246e640ed8e32 0x3b6076852894e3 0x6241be83730119 0x6e455f8255092a))) (q (q (w 0x1e2421484271b02 0x2361f48a0112d6 0x14a612980890311 0x27d42c685eb19cd) (w 0x17140c6821f04ae 0x339e07380ef01c2 0x2aca6e6c72f0e7d 0xe24459882110ca)) (q (w 0x250c0dc842f135a 0x2ace4ed83e919ce 0x69c39f87870c9d 0x16fc2d685af0a6a) (w 0x193e07380ef0e62 0x16b407082030371 0x39c07787310b7e 0x23455989f10c9e)))) (q (q (q (w 0xfa407380e10022 0x2f3c00f408d81da 0x28042d685af0a6a 0x1cc407380ef01c2) (w 0xfdc5cc42038b6e 0x24847688867046a 0x27d2327c49f093a 0x110c11485c11ba2)) (q (w 0x69c0ef89430b1a 0x65410189f10c9e 0x3312101c0ef01c2 0x4ec24f849d046e) (w 0x193c77f89f48c9f 0x192c00f464f81fa 0x193c4f88b6b179e 0x108c49081b9135a))) (q (q (w 0x23f410189db0852 0x39c07683e9011a 0x28040db80e101de 0x3c3450385e5138a) (w 0x103c07e87d8811b 0x142c2c740e18712 0x38dc2db8e1281db 0x3b42c641b78ae2)) (q (w 0xd5c23c89da81db 0x1ec4ca82ed1dd6 0x1632101c17d00d6 0xac4101464f9c26) (w 0x219c09d87cf1072 0x27c424e849f1da2 0x3844d68dbb036e 0x8dc50585f7032a))))) (q (q (q (q (w 0x332a101c92113ea 0x29f409d82031082 0x127424f8ed110be 0x26b46dd81b713e2) (w 0x27d42fb823701c2 0x6de0ca8a0b1242 0x6dc1fb8f19076d 0x65407089ad1b76)) (q (w 0x27d411b8a0b0bee 0x1c743d940e19242 0x3bbc2e2864f036f 0x64a070c0e111fa) (w 0x6dc50342038076 0x75c10141b79e1a 0x17140db858d0b1e 0x126479d8f0d140e))) (q (q (w 0xa2c1ab82e8836f 0x33341d384790562 0x1d123ecc389080a 0x3b8442f48418e3a) (w 0x366c4d68ed10712 0x1cac2b881df13e2 0x127c24e858f0b26 0xac46664ab38942)) (q (w 0x265479982eb135a 0x2e6624f849d0d7a 0x2e645e7c7a113e1 0x21042c681df13f2) (w 0x2acc259803b1bf6 0x23f424c8f3b1416 0x281c04680e1036e 0x77e4e285e51e1a)))) (q (q (q (w 0x3ccc420cef71359 0x217c25086bd132a 0x23f424e849f1da2 0x3be447e4ab393e2) (w 0x3cd44d64b9993e2 0x2ace55989f91732 0x128455984211081 0x127424f8ed110be)) (q (w 0x1f62420c8fd13e2 0x5f403587b11072 0x127c76888670f9e 0x10623ecc13b093a) (w 0x297417582ef0682 0x2ace500896b0542 0x265455987d91359 0x90c0be806b00f6))) (q (q (w 0x219c3e7884113b6 0x16dc4f8813b1da2 0x12640db88fd03be 0x27d4505849f093a) (w 0x281c04680e11e76 0x6de4e285e51e1a 0x4ec0efc22b1dd1 0x16dc2e289f111fa)) (q (w 0x4cc0ef47d993ea 0x77c0c688fc83bf 0x16340eb80e7032a 0x3bc0d389430fb2) (w 0x27140708f3b036e 0x3c3450385e5032a 0x3864fa808d1416 0x11da077ce4b08e5)))))))) (q (q (q (q (q (q (q (w 0x1aa44fd41b786d2 0x171c3a28a030e5e 0x77e3c6874683af 0x75c50345e58b8e) (w 0x168a3ecc0e11e1a 0x16ec78545a38276 0x1aa461389fa9083 0x1cc46de89f09567)) (q (w 0x12744204b998e8a 0x12742d14841893e 0x114c53845a3893e 0x27c4322894314e3) (w 0x213c43288230b46 0x128424f83890e2e 0x1d1a427c6250e96 0x332e3c68cc58b82))) (q (q (w 0x128424f83890e2d 0x111454647178e96 0x1cbc4ed8a0313f6 0x17043a387450f1a) (w 0x339e43288c70e96 0x2e626cdc60f0b25 0x2345058ce71082 0x281c07087d911fa)) (q (w 0x16b2046c9c51e1a 0x16aa070c5a900ca 0x280a3ecc163098a 0x16dc07048418d52) (w 0x276a5ccc7310ae2 0x58c2d94ce798ae 0x36f603185ae9b77 0x280c4ed84451e05)))) (q (q (q (w 0x231c38b8a0b0f12 0x12743168bbf10ca 0x1e8461389f1093e 0xb245614717938a) (w 0x1b0c03589f9132a 0x280c2aa84d90d6a 0x12745df88631086 0x1c5c4d6849b093e)) (q (w 0x23604687a113e2 0x2f4404685c113e9 0x126e42089fa811b 0x1c5e77f871d0e7d) (w 0x126a39fc07902f9 0xadc59e408d811a 0x218e3168b068937 0x1114505878913b5))) (q (q (w 0x1bcc68287850e96 0x3cc44b4ac38c5a 0x2cf61d383a90516 0xbb26e8c0f30751) (w 0x90462f4dfb8102 0x385e3898ed69c27 0x16ca046c08d1e1d 0x45c5a344c5898a)) (q (w 0x123276bc5710b72 0x2f044f84ee1957e 0x135e26b87aa9783 0x3b8e38c872301c1) (w 0x19ba6accd590ef9 0x3c82774c78b04de 0x8a42394eeb8f9a 0x2c1277bc4431ddf))))) (q (q (q (q (w 0x3c277cc74b158a 0x53408483970af2 0x3c0e2ba858c9dff 0x1bba571cae308f1) (w 0x19e43434f0b865a 0x3c763c58b369e33 0x1292790c44508e1 0x1c8c3ba4f2781c2)) (q (w 0x140c283858b1e5f 0x282c6738a029e67 0x2cb4673c7870f1a 0x168c09d8922965b) (w 0x2cb44f849238712 0x281c47e84451246 0x2cb631289c51e1a 0x27c279acce719fd))) (q (q (w 0x114c3128f351246 0x2cb44ed825d1286 0x23f430a866b0cea 0x3c345038ce703ae) (w 0x213c4e24923938a 0x248c307866b1416 0x281c0eb88fd19ce 0x1f52427c9c51e1a)) (q (w 0x7f420484070676 0x3bdc6fe8ce51cca 0x19144a181330452 0x1f845e585a313e2) (w 0x232446188391046 0x282c4ed8445160e 0x18943a387870f1a 0x137c00589ff12ce)))) (q (q (q (w 0x7a219dc1d711fa 0x185c13385a38132 0x10241b7892111b6 0x23477b847707ee) (w 0x111450187871416 0x1e344ed8229138a 0x5e2046cf0d140e 0x68c2048bb50386)) (q (w 0x1ee43e980a903f6 0x259c26e87bd05f2 0x137c005800713fe 0x101c62a400b8452) (w 0x1fcc63782bc83f7 0xcf40fd8c850016 0x33945468781071e 0x2aa453e88a51cc2))) (q (q (w 0x20cc41a87df14ee 0x4cc114808d1062 0x280c00389ff12ce 0x1e1c505874b088a) (w 0x3c34503878d13b6 0x9443364007938a 0x15c4778400b8c2e 0x27c2046c5eb1732)) (q (w 0x335c1e4808d0276 0x1cbc33c86950562 0x2944fd86f113f2 0x29dc53e8a8d0f02) (w 0x11cc41888331552 0x2c4908409046a 0x11143a580071286 0x1e345058a0313b6)))))) (q (q (q (q (q (w 0xcec0eb88fd0f0e 0x3c34503884f135a 0x183c3354007938a 0x281c4e2833b000e) (w 0xe2476f40079e1a 0x281a046c13b0017 0x1bba0ebcf0d0e8e 0x1a141da833b8656)) (q (w 0xa8c3a2871b0e3e 0x1aac34f899513f2 0x2f444fd44dd9406 0x271467389ad09ba) (w 0x1c0ebc1d70f0e 0x382003cf0d140e 0x75c50344dd8aee 0x3ad472441d79e1a))) (q (q (w 0x141c501884113f6 0x170400381d70a06 0x3922003cf0d140e 0x1dfc4fd86f11d7e) (w 0x166c43288c71586 0x18b44e2849f093a 0x282c3a5800713ea 0x1c3a0ebcab30f12)) (q (w 0x3a142cd44df9122 0x185e316849f093a 0x271400389f5088a 0xe9a003c1d713b6) (w 0x1c5e741d7880a 0x1ee656a8784800f 0x1e78780071405 0x12623eac23d08e5)))) (q (q (q (w 0x16a224cc081010e 0x188c27585db099a 0xb24175484181da 0x4742dc8b3a909f) (w 0x271635789fa9247 0x2d324fcc5770b59 0xbb41ec83d30732 0x27ec4ca82c705d6)) (q (w 0x1c50086ad0d8a 0x1d14503815913ff 0xf62505c0070e72 0xb1c24c8ab38736) (w 0x1ab436289fb132a 0x1c0ac87391587 0x2b0e5618006965b 0x1d145038b2d1415))) (q (q (w 0x2712505c0070e72 0xebc14586870cf2 0x271620188a90f62 0x2cb64fa8a0b1781) (w 0x3c925e0c4991e3d 0x166a5e7c49f093a 0x250c7848a750c76 0x127c24e8bcf157a)) (q (w 0x2f3e5968a0b13e2 0x126449089c51329 0x634079810b022e 0x2cb431d894304ae) (w 0x127444f8a750b36 0x2f3c24f8a0b13e2 0x26541b488da8933 0xa8c10f826d08f2))))) (q (q (q (q (w 0xedc1dc818d07ee 0x12644d68393023a 0x22a441c8b2d000e 0x6340858bc086d3) (w 0x2cb41b489db04de 0x1cdc4fd4369979e 0xda61b4873c8933 0x2f3c1b4814b1781)) (q (w 0xb1c1754369800e 0xda45938a0691b7 0x5547474369800e 0x27c424f8f229243) (w 0x1c094849d02b2 0x282e2e28a06938b 0x185a4e2c369138a 0xc9c4388a030872))) (q (q (w 0x3ad434389f513e2 0xda450085c70b7e 0x185e33c8007138a 0x27144ffcac313fd) (w 0x185c50380070e6e 0xda61b48a0b1e2e 0x185e47f8d671a31 0x281c4e2c7330f65)) (q (w 0xda61b48cc69417 0xf62561c6110b15 0x4741dc4b2d858e 0xec021818e9783) (w 0x1274317859a979f 0x1ce46204c55893e 0x331e1c383a89883 0x1c356849913fd)))) (q (q (q (w 0x27f611289fc8933 0x1ecc24cc499140d 0x27fc399849893ff 0x3c1c4554499800e) (w 0xda44b580070932 0xee21b4c0071416 0xfd224cc2a30212 0xa8c5fa41b18362)) (q (w 0x27fe2c4868692d7 0xf1a505c40508e5 0x13247284ce5953a 0x339e39a85ab0b5a) (w 0xed26fec3470e05 0x2c6a724c2a3072a 0x1cdc1ea4b1b86e6 0x1a5c39a8cea9ca3))) (q (q (w 0x11445954e618d2a 0x1141554e65889a 0x3a3e33c88fe9d0b 0x387a5e2c2431789) (w 0x1ea270fc3091806 0x6ea3d4c5750222 0x1afc51e4ef187da 0x2a741e24ef78d5a)) (q (w 0x3c1e53a8a770276 0xcac786c3e70611 0x24c2787c7790eea 0x3bd278bc0fd0c3e) (w 0xdc1724f1f8442 0x205c1d44f238082 0x3bc67788214902f 0x2e763a5840f1739))))))) (q (q (q (q (q (q (w 0x3c962ab822f0cb5 0x21414e837b05d1 0x5146e382989e6b 0x200c64287a50fda) (w 0xe9c18b87669b8f 0x3cee53e8b4f081a 0x29d41e380550b3d 0x514454889f1046)) (q (w 0x3d063168b7e9e7f 0x1a944bc4f43888a 0x3d1635a89768d4b 0x75e13d827f03ad) (w 0x6346968107105d 0x52474d882e9e8f 0x257a74dcea11e8e 0x56449b8f479842))) (q (q (w 0x3d2613f827d02a6 0x8bc1b687f718bd 0x20c04388d112ae 0x30844af814b105e) (w 0x1ac13d827f04fa 0x3d244b7862d00b2 0x1fe41b682dc8fef 0x21c40f836d92ae)) (q (w 0x23444af882f078e 0x24dc74d81510292 0x4a403580590fee 0x9f4130818d0326) (w 0x23423fbc27b04fe 0x20c043881f06da 0x257c417806b078e 0x5440a4814f0326)))) (q (q (q (w 0x9ec13f827d04aa 0x122468f436d8252 0x52c5a48393105e 0x24dc610895f02aa) (w 0x2ef44ad827d06da 0x9fc3a587f7122a 0x1d647a3436d84f6 0x63412a8483126e)) (q (w 0x24545de895b06da 0x260c3a585c50fee 0x1e343c489731316 0xdb613d827f04fa) (w 0x1ccc4bf82791ac1 0x1fde36189568913 0x112c1b78b4b18bd 0x92c12f893711a2))) (q (q (w 0x1d644ad4b4b843e 0x2eac201843912be 0x20e4411847908ee 0x308a5dec27f04fa) (w 0x2d2c48a8bbd10fa 0x2d2e316818d043e 0xdac468808912ad 0x63c5a58e9b86de)) (q (w 0x2c0c4b7896301e6 0x3cc1b689830b8a 0x2a345e889789697 0x24dc5de844b1192) (w 0x87c1318257122a 0x1d2c0c7818d1d36 0x171c3c389831316 0xdb44b18b4b12e6))))) (q (q (q (q (w 0x1aa44bc4b4b81e6 0x260c0c28bd1177b 0x25bc0ac895e9d37 0xdb47a189629e8f) (w 0x208c464882110ca 0x3d2e13f827d078e 0x25cc2e382570325 0x54c4af896f1e96)) (q (w 0x3d2e74d812902a2 0x260c12f836f11a1 0x11dc2398403122a 0x110c1e48a771062) (w 0x362a7a6c21f04fa 0x2c9c4af4f4f9552 0x24dc74d81931e9a 0xdb44b181291e96))) (q (q (w 0x3d462aa887e9e9b 0x25ba7a6c5c51e99 0x8c431985bf1ea2 0xedc656895e8b7f) (w 0x9fc13e871f0e66 0x260c11885bf0e8a 0xdb44b1878712e6 0x256c7a589370252)) (q (w 0x3d244c54cad9e9a 0x20e45fe4f49995a 0x362c4af88c90726 0x3d244b7844b1842) (w 0xdb44b1827f04fa 0x3d344ad8f4b126e 0x2ff610f8cad1316 0xdbc1e08b111e8d)))) (q (q (q (w 0x260c48a88d10812 0x2ff44b9826304da 0x258c13f827d043e 0x3d2c49b812906da) (w 0x64a1e0ccad1316 0x2d2c74d83c10b8a 0x2b1453243c181e6 0x18ec2258d390b3a)) (q (w 0x255c4b58976958b 0x255a357c6af0d42 0x20bc6b282a10d22 0x2fd44b7816702be) (w 0x1ccc64e4b118726 0x3cc09484889697 0x1d62244c17f02fa 0x166c0948a650872))) (q (q (w 0x21f432d84d10b42 0x1f143e78a751552 0x11ac316807b0912 0xb1c1ea44898486) (w 0x1e0c682843912f2 0x155432d88731552 0xe4c24489571306 0x1346121862d0e66)) (q (w 0x295c0948b2d12f1 0x196c4398a750b3a 0x255c38889830aaa 0x1ccc1c9848909a2) (w 0x3252244c2430c5a 0x56c15f882f0836 0x24dc3ac8d7d07aa 0x1c445328cfb0872)))))) (q (q (q (q (q (w 0x9e453a8aa90b3a 0x1346399839312fe 0x32541db80df105d 0xf5415f841b17fb) (w 0x25fc13c87591afa 0x260a610c7330726 0x2fc23a47098e12 0x2a605481a3038a)) (q (w 0x308421c87090f09 0x18b426888730cb6 0x1f4c3dd80a8817f 0x147c2e887fd09c2) (w 0x1432d865709ee 0x259c17b82f30012 0x2b9c10081fd12fa 0x232446388390fc2))) (q (q (w 0x2be2002c6330462 0x16417640099e46 0x25cc00280be8153 0x1639987410f0e) (w 0x52c4b788f10452 0x24054882f02be 0x4646b240098252 0xe4c0aa814b105e)) (q (w 0x1aac68e89788153 0x1a4205fc7331306 0x170473f41a38912 0x33c2ab88d0838b) (w 0x150c5fa889b007a 0x25bc417887f0232 0x23c40ac81550296 0x7144b986330346)))) (q (q (q (w 0x2fc1568915044a 0x4a449b800912ae 0xd241a7834312c6 0x116c6b48d6708c6) (w 0x10e4399839305f6 0x119c00283048013 0x4a421c846b0452 0x58449b815511e2)) (q (w 0x37c417816712de 0x106c64a8393076e 0x1613c897f0012 0x160028b4b12c5) (w 0x20bc72783ef1af1 0xa6c16282c70612 0x1ccc1c9897f04f2 0x3254088882e817f))) (q (q (w 0x25fc004841b076e 0x1a92100c39304f2 0x8044bb895705a2 0x1ccc00283d9017e) (w 0x106c1db8c95076a 0xe4c13c897f0012 0x8063fb8982800b 0x106c1da80050546)) (q (w 0xe4c4bf82790012 0x8d41b58cf2800b 0xfdc211891512c6 0x37c4178c951836) (w 0x255c0948d7d01e6 0x2a447889831842 0x24da004c0050eb2 0x8d40ad8b111572))))) (q (q (q (q (w 0x2454417836b12f2 0x35941fb8963059a 0xedc6f1879d16ae 0xf546be897f0012) (w 0x260c61089570726 0x1d6405488f10e66 0x150c0674009800a 0x9d41a58341007a)) (q (w 0x106c5fa889b10fe 0x325408c8c1b1a3e 0x20bc11886330b7e 0x5640a5893712de) (w 0x260c0d188f102a2 0x1e1c3c4897312c6 0x1ccc1c983d51afa 0x244ab87590252))) (q (q (w 0x14610897f04f2 0x47c41740059b22 0x8d449b891502c2 0x5e2004c0df0452) (w 0x3d3c418411f9c3a 0x2454204800908e6 0x24dc002898b0246 0x25bc6be843902c2)) (q (w 0x494417400982ce 0x2606f80090347 0x3d144c1896b0fed 0x25da004c0091306) (w 0x322c16689790d46 0x336a13ac27912fe 0x1e344b9807b0976 0x20bc0ad89370e82)))) (w 0x1ccc58882750552 0x322c166897900c6 0x9e4004896312fe 0x27597ea)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1139547607204798499),(3,1491011),(4,75262384594576193865670681),(5,1396151622304178198),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(70,11437373174605322559513),(71,1121523314164293729),(81,3189150858733221330172583010611119795462086660),(82,14020088513050473963580),(84,8449433044006854647843),(95,2776753146474725005509098974065259345173577763),(110,129660319644891343849947155),(112,9076798002144061571207),(118,118761350340756),(119,19647332235249081641074710),(134,968373436358566035),(143,19647332235236435579551764),(163,8523260544995784310824),(186,15532302638996890222600),(203,9076870067985174544455),(204,9076838540034976899143),(205,26125523834744210752942738446213621525698821931025),(209,815233455969320995),(210,1270082716897075218),(216,75564874335441879278280851),(218,837758051981418645),(219,11806208975237504303121),(226,139104933036257),(234,1585320401323089952),(235,1387177409069359139),(239,136904298922177),(252,5760439563852157033776580529463316),(253,14020088513050473668653),(256,1376291),(257,7969880736940317376645),(259,67405731727066671241920652),(262,29319919527921814218211350),(314,41376055197361361143520508894289092633),(320,1787985133870800962),(332,10773348923201055662084),(341,810742502202318980),(343,1026919682631049348),(350,10847144907794660253702),(361,819750800968704134),(362,1035927981531652230),(365,93693780387184392930508809),(367,1855536378965319712),(380,14794766160564486242338),(397,128452353101016640017170444),(413,138554371571901),(432,122105418783587037975224354),(436,1253443),(438,9482747956307065733155),(446,8633945523490613641361),(448,864788446912512165),(450,864796143695265936),(463,1261030437799796758),(472,10330415389651463372805),(480,1157562003699818517),(486,1031445275443626117),(489,104465886920854),(493,2892057),(497,968378385771675798),(498,126035017979635242799349786),(504,17181909145),(524,8633927506343123763357),(525,9335106447525834768546),(533,125909249327237),(534,1153060604975915181),(538,9298023808193998979227),(551,1720442134173540383),(562,549703412597448901392638066830),(567,215421213909605470835264708637),(588,8449424035159406223507),(589,31133418915278655752429609),(593,887298196832829572),(594,896305396087570564),(595,950348591616016516),(596,124804368744580),(598,1459221259950268420),(602,125358017388676),(607,12618036870511105556559),(610,74357129229057803783684231),(613,1711436585126035516),(614,126457663250566),(615,126458200121478),(619,29319919505392267518197769),(622,9076798003793396162695),(623,15680241429891399680048),(624,15053020595190753755202),(626,923326993851793540),(628,932334193106534532),(631,986377388634980484),(633,119860593524899),(638,14020088513049064480837),(640,128452353245149422426816524),(644,67707446749699107198189704),(658,15237519563324868132943),(660,6235715653377287422097),(661,128452427041132916653998094),(680,123314603042287727034376258),(681,12986944727638081798161),(695,1801489334743490578),(701,9335052421375286550675),(702,16912810108),(721,66498484090639526938230929),(725,999917878962077846),(728,11363464594523139842073),(747,1878030185027371028),(748,124826092304153396034289690),(754,136904298733721),(779,74357756490422698429005993),(806,554661822473859659052858130574),(807,76170591758970140002320532),(827,1837524729771876418),(829,9076770979996205965462),(855,6752323563882231423011),(874,138555311210682),(881,13429734148748914294828),(886,130307430383788),(887,138554371571884),(893,274853821881965740856030101538),(894,13503521126143398363182),(896,16040902862),(897,16040706222),(907,9445872513349314085012),(927,1261025489527685137),(929,1139547611432943809),(940,1121500773102297238),(946,15790975927630359339028),(971,14351864145614343290884),(972,963862685744357416),(973,14499438098204019703812),(975,1540278906014556182),(976,2040023),(977,14352044302795457003554),(978,14942159955973048942596),(979,15089733908562725355524),(980,99516138307731),(981,29319919505397767626555414),(982,4612100397425888780319),(983,16711999703),(984,3547445),(985,16712122521),(986,1135044010799005888),(987,3318029),(988,4058720597062372016160),(990,14499618255385133416482),(993,1860016886029533206),(996,10469318684),(998,3514649),(999,3547417),(1000,3219739),(1002,11806353092076257116189),(1003,16711999641),(1004,8191327264457945768071),(1005,3514653),(1006,3547421),(1007,3383583),(1008,3547423),(1010,3318049),(1011,3350817),(1013,3219749),(1014,3252517),(1017,3252519),(1020,3481897),(1021,14352044320389790793794),(1022,14794766178158820032578),(1023,117661570228391),(1024,14942340130748496445506),(1025,14905446625006743552034),(1026,15089914065743839068194),(1027,129661279064764051601522700),(1030,3350833),(1032,15385147558008749203476),(1033,3121461),(1035,419245489656327939787882393938688118669316),(1036,62870636653085369849487502),(1038,3449143),(1041,3547447),(1042,633896029395852148002358796433),(1046,3350847),(1047,80273342496803),(1052,3547457),(1053,3252549),(1054,864771401797632064),(1056,343045504282685230112778939766832085762182),(1057,3481929),(1058,3514697),(1059,3318109),(1060,2271904730338006202848682145497134),(1061,14610298737421724516418),(1062,1878068121400131634),(1063,1040424433662099591),(1064,1134987379439861884),(1065,80273342496880),(1066,963850593599782998),(1067,819735405523927094),(1068,1035908187637710950),(1069,684627416702812184),(1070,554659403773521579766935830664),(1072,537325523583176502069211308166),(1073,14093875475599671697463),(1074,3514711),(1076,1008886589873487968),(1079,810728206269186100),(1080,8634116662475879710870),(1084,66497856775239681491239059),(1085,100067639189659),(1087,240188780588218509647962955798),(1088,4564081965550534640428572447301767),(1092,14610325770565971460142),(1093,4746613743928654345959106799657096),(1096,3481969),(1097,7084373967159050666048),(1098,1860053722890649650),(1099,940903648829938181982963867708),(1100,419245489656327939787882393942537349005318),(1101,8412530547011919970441),(1102,1117012568181407864),(1105,3121529),(1106,3449113),(1109,7268841412844082880644),(1110,9150409303414520447096),(1112,1715933586945458268),(1113,11437373174605322534943),(1118,1126035161940942995),(1119,1040455772025577638),(1133,1040432130579267720),(1151,1040455772025577641),(1168,74356907723996135383269511),(1169,120960708944025),(1180,711649014467035166),(1186,689133764974657566),(1204,1724912745834758166),(1205,1031424932129874068),(1206,562997785868541983),(1213,9445872513899271258316),(1216,77380587575316034992365765),(1239,9445872501804441993364),(1250,16711606425),(1251,1396163716932083743),(1262,99516809379987),(1273,1031423831812767891),(1275,544971293200973856),(1276,9076798003793396162710),(1278,544971292596756509),(1279,1031448574045749397),(1282,983027757818548724375484547076),(1284,1116972980930379896),(1285,11806479192865823432736),(1286,11437373174605322559519),(1322,11806208974138932191261),(1323,1540287703718486098),(1324,626473226892776309469433274421),(1325,968378385771700374),(1326,846776247090651269),(1327,210015110283326),(1328,1720443783440949279),(1329,6383316631413488566420),(1330,210013029818430),(1331,815249400431542405),(1332,1265563178176659478),(1333,28412966809682178847457288),(1334,4612122917624860950560),(1335,108313439240333),(1336,1396146124611641369),(1337,869294245831483545),(1338,3383639),(1339,3383607),(1340,18740379584583234373206036),(1341,1720443783642275871),(1342,3416445),(1343,3121505),(1344,37783433354953239219109968),(1345,37783433354953239219109920),(1346,37783433323428041827393568),(1347,3456759802112509794809503356636015011421011972),(1348,130857387319462),(1349,10330568524683647590420),(1350,1720442135448969278),(1351,544759509646406076895413289100),(1352,8302007716801951219860),(1353,1265563178176757782),(1354,1589822349669490710),(1355,1544786353395785750),(1356,74959046136860937992806449),(1357,579423947990079194407487381654),(1358,1540282755446104086),(1359,92369446641692),(1360,138003475005588),(1361,9445872506202152960148),(1362,1396149973036736534),(1363,26296424243129542303277076),(1364,3383679),(1365,4612235516961863745596),(1366,4612122919272450531357),(1367,4612100397426224365599),(1368,703187724824897537175839735820),(1369,1107986124788383891),(1370,11363568183911840456729),(1371,981885336094474395),(1373,1157562001754161216),(1374,8302007698110253547656),(1375,8633945526239057166495),(1376,7969862721992052097160),(1377,1139534415280095428),(1378,544983388029968406),(1379,1013430876531761305),(1380,9150310206077084893214),(1381,37783101241484723135815712),(1382,869283249036984350),(1383,65287639638491247896166430),(1384,63475173286816934754680979),(1385,3137889),(1386,1724931989905735712),(1387,227057339187262),(1388,4501428928088392564768),(1389,1855536379099480096),(1390,7748434239113395355795),(1391,1400652473018236948),(1392,227057339318366),(1393,544971293066657824),(1394,29319919527919614859722784),(1395,3514721),(1396,2892097),(1397,1445708813008764960),(1398,2629941),(1399,210015110414430),(1400,9076811512392851906713),(1401,210014103650387),(1402,14094852763866106617926),(1403,2891897),(1405,210015110414398),(1406,1873533183140954144),(1407,29319919473864323226796064),(1408,6863004042621361627236),(1409,16711876823),(1410,1720442134173589559),(1411,1720443783441031223),(1412,3137857),(1413,3407993),(1414,2531449),(1415,544971293200875552),(1417,7121168378863580069916),(1418,2629943),(1419,824246153520529555),(1420,135802303979668),(1421,8633945523490613698722),(1422,544965795038658580),(1423,1441187618577842208),(1424,67101249760377172994998414),(1425,9335178522163913654413),(1426,1387138925356941332),(1427,16711876791),(1428,12080971828),(1429,2150158270771006118241827568320546),(1430,9076838516396282683542),(1431,140754200232119),(1432,103366241001619),(1433,12617949331),(1434,12215189558),(1435,9445872513898734166197),(1436,3088693),(1437,120960776331412),(1438,7708078289670807604500906595754034),(1439,9445872513898734067869),(1440,633901773306272447823716139170),(1441,1585320400987488288),(1442,29319919473864323361013792),(1443,1139529467074683028),(1444,103366375415956),(1445,139104932602039),(1446,1053947328648847525),(1447,3416373),(1448,125354527105048),(1449,62870046267194771252543621),(1450,1071983718196240553),(1452,855784546259771542),(1453,4058707070319363227680),(1454,279804976653788186213557207060),(1455,869294245496037512),(1456,11342733448),(1457,3449209),(1458,125356406153268),(1459,68010047053911997807755400),(1460,1855516035382657044),(1461,1121518367436062870),(1462,139104932864216),(1463,8302007728899599098006),(1464,210013231210558),(1465,116010759012502),(1466,210013029646387),(1467,9335052421375286984858),(1468,1040428282288341127),(1469,77379554490087314904318097),(1470,11843233067774922489876),(1471,14094852755069543628822),(1472,1860038328989499414),(1473,1589822351347269654),(1474,869290946692694152),(1475,125356540370998),(1476,7969862734086948462728),(1477,968374537145335958),(1478,118208439959606),(1479,1400655222401368096),(1480,37783433305389451108917273),(1481,1697925787183448124),(1482,1391681012522254396),(1483,37783433282875301464145940),(1484,136904097587335),(1485,2398346975800010735636),(1486,1711436584387518493),(1487,15302574166),(1488,136905708200089),(1489,208915598639164),(1490,208915598770236),(1491,208923115102268),(1492,3121463),(1493,1396151622304153638),(1494,118761349423125),(1495,1855518784765788192),(1496,869298093920936096),(1497,2398346975799809458208),(1498,4612100385331395133472),(1499,7969714102104837128325),(1500,136904701182038),(1501,1400688211777126460),(1502,15435964451),(1503,1540284404713799750),(1504,99517749035161),(1505,1387154318989631508),(1506,711652310518341665),(1507,18611443550928946813736404135912677439),(1508,10200883224),(1509,3449175),(1510,3137879),(1511,972885831676248197),(1512,16711999704),(1513,1441205211434975263),(1514,3449161),(1515,3137847),(1516,4501428926438655279142),(1517,5829855722268025618455),(1518,92369178206232),(1519,77682818994189795553878185),(1520,15302393920),(1521,9298212981371668365508),(1522,1135037411916849288),(1523,136904701567129),(1524,66499000599473590939918484),(1525,210564866080828),(1526,1589839396126556220),(1527,37783433305410893599178784),(1528,9298212981371668365445),(1529,1387141674270367780),(1530,100617461989524),(1531,792726454156796037),(1532,1139531116677685405),(1533,972865490711134229),(1534,56826265845467948130549795),(1535,1396149973036736550),(1536,125354527039512),(1537,9335106447525364908189),(1538,4501442454832206561312),(1539,10201374744),(1540,609137228241178122638452768916),(1541,7969709598505209872532),(1542,4612122918174146879519),(1543,1585329197751713884),(1544,2810167),(1545,19647332235247982129479712),(1546,210023566794846),(1547,1026904285507821592),(1548,125354929758238),(1550,208915598770268),(1551,1396151622304178214),(1553,1585329197751713824),(1554,37782916796576829731733536),(1555,17181909223),(1556,1589806406750928928),(1557,29319919527907518889558048),(1558,37783433305411991298629661),(1559,19647332235247982129446932),(1560,1585329197751697440),(1561,12987016787981905698841),(1562,37783433305411993916112928),(1563,1544788004811014176),(1564,14020088513050473963612),(1565,17181909207),(1566,37783433354935644885319712),(1567,37783433354935644281241632),(1568,999917878961954966),(1569,117659019386966),(1570,14362001449),(1571,14362673238),(1572,1544764912113598486),(1573,28412966809694825110355993),(1574,98967321714740),(1575,1108009767241474203),(1576,14020088513050473570349),(1577,105564391481408),(1578,1540284404713676831),(1579,4612194962023282827317),(1580,7674552683927042113669),(1581,77379886400854259230040221),(1582,99140034721629315506159624),(1583,12987016787982039646225),(1584,14647012050793696116740),(1585,125357210992681),(1586,1153027620096827559),(1587,125356406538292),(1588,15302197361),(1589,1867944),(1590,67102393593621030745907350),(1591,10330361346455935041553),(1592,117658348167263),(1593,63473111530031987532652650230614163490),(1594,103366375415972),(1595,1540314091527749702),(1596,756658069148213257),(1597,70730683680981960566825122),(1598,12080021545),(1599,5829819707765329109022),(1600,66497856896837421320347788),(1601,1031427681043259565),(1602,14610298719827390726178),(1603,1711436585126035539),(1604,1867817),(1605,8633945525140149616802),(1606,75566055071195379098968221),(1607,2531609),(1608,15302197360),(1609,12886278208),(1610,103366375415941),(1611,99517749108884),(1612,125357211394112),(1613,92919738802185),(1614,139104933036225),(1615,125356540305462),(1616,792726454156828805),(1617,810733703222796349),(1618,125356406087732),(1619,3468280650072966037526),(1620,1540298698834763846),(1621,29319919473864322891169817),(1623,66497856775238581375606917),(1624,12987219449965137100830),(1625,1265547233580154912),(1626,29319845686869884097691656),(1627,1139536614974136484),(1628,864776896871931929),(1629,138553766936689),(1630,7121289989798958989471),(1631,2810165),(1632,1540340480477945938),(1633,76169411045732989051043988),(1634,17181909217),(1635,1387207095547764756),(1636,12986944728738600034329),(1637,16711950529),(1638,26297162157928486959104025),(1639,1540314091997552710),(1640,140754200477849),(1641,19647332212727234408218646),(1642,68727597662268),(1643,4612100385331260874784),(1644,7121298999746992791697),(1646,125909249663140),(1647,1445673074249859080),(1648,1445673074249875476),(1649,19647332181193240051105812),(1650,103374594981762691779313686),(1651,69823657410009289765077124),(1652,6715326459403781218327),(1653,117661570228358),(1654,8744621485983115149468),(1655,1261025489527668741),(1656,1261037034869563397),(1658,1396146124611698710),(1659,118761685811348),(1660,11806479192864883712025),(1661,1720442133703827487),(1662,963859941059395735),(1663,140754200305879),(1664,77379886400846562447302801),(1665,62870636662092569238446216),(1666,1720442135448969310),(1667,140754200477921),(1668,105565935476894),(1669,1121523316177813670),(1670,963857191877664901),(1671,74357239914028594649227462),(1672,614085362838499057492575682680),(1673,8633945525139679756445),(1674,950367834143244420),(1675,1107994922022486151),(1676,16040648878),(1677,66497856833789775383339156),(1678,1108016365720871078),(1680,1720443782971187231),(1681,633896029395829624506663829661),(1682,9445746394416664543327),(1683,118209782243481),(1684,77379554476576516559077533),(1685,1107986125593821207),(1686,972865490711134341),(1687,846776246755106969),(1688,544758905958277532876113232004),(1689,138001327235220),(1690,1108012517094113351),(1691,9076838516396282732703),(1693,1697908742404325398),(1694,1139548159779283132),(1695,633896029395852146353091379345),(1696,75564874335441879278280861),(1697,1108009218291196054),(1698,66497856896837421320347796),(1699,117655261208647),(1700,1108012517093875847),(1701,76472859994752709356159124),(1702,972892981387763865),(1703,1031448570488758405),(1704,124807187701924),(1705,1062975418758766756),(1706,124806717800596),(1707,118210654806169),(1708,633901772974231069891986161824),(1709,15301812265),(1710,1040432131183132807),(1711,67102393539577835217404049),(1712,609137228573228533610041229460),(1713,9298023808193663434908),(1714,1031423832416747653),(1716,1107986125795221654),(1717,1040435979809628310),(1718,963870386419851397),(1719,37782141889192951520952351),(1720,1107986125593821247),(1721,9445602261084432236694),(1722,9445872497403912102053),(1723,136904298733751),(1725,633896030576466281221019943071),(1726,1121500773102297223),(1727,1139534415280095380),(1728,9335106449725394895010),(1729,972892978166177925),(1730,1112507865954984069),(1731,869295344537821334),(1732,7969817686545936883860),(1733,1720443782971269151),(1734,7896021713497137275014),(1735,125355601207437),(1736,17181909175),(1737,6752319063033396625460),(1738,9076870067985174683817),(1739,9445602261084499468448),(1740,633901773306294968571034615953),(1741,1013428677173084308),(1742,5192923326925279062997258722361504),(1743,564567155771003225575670390932),(1744,77380587534779238151790760),(1745,119988322814686348131360772),(1746,869298093987987519),(1747,7121262956098378498064),(1748,1396149973036482579),(1749,1396149973036507155),(1750,1585320401255530525),(1751,1396161518378606614),(1752,1153060607593251003),(1753,62871780364728738858016908),(1754,163423802475829895813851561988),(1755,887303695062114436),(1756,1720435537305067551),(1757,74357129229057803179778183),(1758,74356907868128918665224327),(1759,1139529467074879645),(1760,9150589481488032718968),(1761,1002751380351690879196421210116),(1762,1720545485649223727),(1763,231979223440663917566649080893901694027242964015792132),(1764,435807185773826451725500874887),(1765,869283249304879120),(1766,140754200355032),(1767,154489571754046),(1768,1387190602873348146),(1769,208924121587772),(1770,1711436585461653564),(1771,1711436585461653596),(1772,9150553421901131186296),(1773,210014908588079),(1774,210013029539887),(1775,1139542110049312935),(1776,1396146124343336982),(1777,1139516820879220884),(1778,3088665),(1779,119687567288490562035482690),(1780,1139516820879220900),(1781,1382790497486574173689316830798016512346079236),(1782,77380587498732848476881044),(1783,25636462686),(1784,210013029646395),(1785,210013029670971),(1786,120960709066900),(1787,14094897806459651350560),(1788,1441220604597854240),(1789,792726454291079303),(1790,16040706225),(1791,74357461157846294518423702),(1792,1585320401322639391),(1793,1441187618108071968),(1794,1391629878721429524),(1795,9297974246605583335548),(1796,65893578449967793822720146),(1797,210019539697758),(1798,74356870862035935812698271),(1799,1720442134375030846),(1800,210014103388219),(1801,12987016787982039588881),(1802,136354743648297),(1803,554009278781251606),(1804,1950094376940568608),(1805,237502699651134),(1807,626468995135826796303411855517),(1808,614083549412826601206813065336),(1809,1117012568180719693),(1810,210022760923230),(1811,1400688210098970655),(1812,1026939476390346884),(1813,1026939476390617235),(1814,4612122919274463854624),(1815,8634103167071704154309),(1816,70730573144656898392965268),(1817,14942340134597927993410),(1818,14610298741271156064322),(1819,136903963369620),(1820,123159329734855),(1821,12987070831177568092189),(1822,12617949347),(1823,1265564827913945120),(1824,29319919473846178935898120),(1825,74357461301979076122427542),(1826,99515802632220),(1827,869294244891959444),(1828,1031427681311695017),(1829,1445689568937787414),(1830,7342619381939397771396),(1832,1040435979809603750),(1833,4501501003276764282912),(1834,36876406926330942429298720),(1835,66498484090639526938181777),(1836,62870636662092569238446220),(1837,53198639737299335484866695),(1838,7895918079571503816727),(1839,16040730798),(1840,8781690634858308878470),(1841,130307430326404),(1842,2150158270771006118244576951369762),(1843,792726454291169289),(1844,28317776302989068642130713059196548773031746617348),(1845,9150566960191495512184),(1846,11806208974138261110801),(1847,9076653868811560542377),(1848,14020088513050138124341),(1849,4746640985561912119879232652591255),(1850,981886983952621719),(1851,1585320401456857105),(1852,1585320401456799761),(1853,727939573918184966781059522583),(1854,515044718053547161499015979150),(1856,1139547610023387289),(1857,1139534415279980692),(1858,887308094182588581),(1859,609136020865042665328319053961),(1860,1860038328989663254),(1861,29319919527919614859411478),(1862,14056855885013754445856),(1863,1040457421293019305),(1864,1540298698834763798),(1865,29319919505392267518197777),(1866,125355600846888),(1867,37782510954696409440813088),(1868,7969714099905478402181),(1870,74356907868122320588816537),(1871,74357424381469331744276614),(1872,972864940955279495),(1873,972865490711117959),(1874,636366469455831110559301009541),(1875,1031432078955413652),(1876,9335178527112722612397),(1877,11275280424),(1878,9187586565073077551201),(1879,12986944724889504325663),(1880,129757876101284),(1881,5903665252851260727429),(1882,129757876101316),(1883,1108004270018969750),(1884,9187519006128649724039),(1885,1540287703718486038),(1886,579414276066963901515499298961),(1887,1121527164602982497),(1888,465523892125557326400555437714272176775172),(1889,53198824209243672341971077),(1890,123709823836308),(1891,70729281750959153810415793),(1892,1153060608667295932),(1893,9076770979995400462471),(1894,4612122917624860639254),(1895,170428463505443),(1896,12617964804669589348377),(1897,3088695),(1898,2547833),(1899,139102650605721),(1900,544969643463712790),(1901,9224480049372071608498),(1902,1387141674270367764),(1903,1396151622304153622),(1904,579414275993122874328551260319),(1905,1130525566757953671),(1906,120960776290437),(1907,72241508932122967436157078),(1908,76472860125378542650794137),(1909,2302073),(1910,887312492832915590),(1911,11806208975238779363353),(1912,4503234731599910820776388678795406),(1913,12654903331561725681686),(1914,10330415389651731947542),(1915,1884281),(1916,563016480183558199),(1917,10330613566177009647636),(1918,8117513251720191443078),(1919,968373436022988947),(1920,1121523316177100897),(1921,120960775782547),(1922,12987016787982039638033),(1923,15237433991081979469849),(1924,3375225),(1925,138554371571853),(1926,8633936517940425097378),(1927,633901773896631326170330546338),(1928,11806353092076122857501),(1929,11806353092075787296797),(1930,544971293066715168),(1931,9335047858390890127381),(1932,127008962543780),(1933,1031427680908943508),(1934,9335178524913699397813),(1935,10330415389101976133654),(1936,1441187618913443888),(1938,1585320401456848913),(1939,4990022473165680938140083596443780),(1940,8523368657784919343254),(1941,9445872506202152771741),(1942,7969862721992052097172),(1943,1153060608667254995),(1944,9445872513898734166173),(1945,9445872497405791445197),(1946,779215655408902277),(1947,8744788136213368578196),(1948,1139548160517439645),(1949,15385147558008279416877),(1950,1950091627557437460),(1951,13909236889828251287559),(1952,14094852756718811070486),(1953,115465033783040500491018262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693017,get4 s2693017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c13a80df0345 0x68e1c9806317fa 0x231c48a8ae71c75 0x18ec1158a5f0246) (w 0x9d46bb897284eb 0x37c417816712de 0x322c49b8c95076e 0xf5421c845b08ba)) (q (w 0xe4c4bf82790346 0x258c002898b0e66 0x3b1c17641a38012 0x20bc6be805900c6) (w 0x25fc64a83b701be 0x116c73742758726 0x68c4ab82751916 0x25fc13c800912c6))) (q (q (w 0x330a004c7330726 0x322c3ac84190222 0x1413c8d6912fe 0x68e39983930012) (w 0xb140d18ca1105d 0xe4c20c8cc307b2 0xc8c18f80051916 0x9e43ac83e70612)) (q (w 0x25fc39980091ad2 0xb4435889788347 0x255c0888125105e 0x322c20c8cc30346) (w 0x35a4002897f04f2 0x1d64399839307b2 0xa8c05f40058012 0x32541da83d90402)))) (q (q (q (w 0x35a41c98005076e 0x1600487590e66 0x1600289c511e1 0x299a004c1590b5d) (w 0xb1441740bf824a 0x25ac24c83d90232 0x20ba054c3930152 0x25da0d1c1550296)) (q (w 0xbac13ac2a30d42 0x20bc1628081055b 0x144c381090232 0x261c357873712f2) (w 0xbce39b8979000a 0x236c17bc6a112f1 0x25dc0d182a1010e 0x144c382f30152))) (q (q (w 0xf6416382f6860b 0x2a44bb8393060a 0x2a6002898705e6 0xbce39e8de502fd) (w 0xb1408880bf105d 0xbaa17bc39307b2 0x258a182c2a1006e 0x24dc1d98ec7158a)) (q (w 0x5844b782eb05da 0xc14417816700b2 0x144c3897f079e 0x5e21d9c0df0252) (w 0x1a9c4c143cf9dd6 0xecc1ea82c712f2 0x144c3839305ee 0x20bc02c82ac85ef))))) (q (q (q (q (w 0x25e406f83d1060a 0x144c382f70e6e 0x1413a8986855b 0xc1617b873712f2) (w 0xed4645845b16b1 0xe4c4bf8279060a 0x326c0bf4305855a 0x22a441c87cf08f2)) (q (w 0x106448a82350e7a 0x23c4079897f04f2 0x261c18289630152 0xe4c1da83f7000a) (w 0xf4c1a182e68153 0x2a615680a9057e 0x2a2156c1351589 0xbdc39b897904ea))) (q (q (w 0x25da054c005130e 0x2a44b582758d72 0x2992054c005130e 0xb3468e42f79552) (w 0xece3628956860b 0x1600289870152 0x5fa054caf30b39 0x3b545d5407780ee)) (q (w 0x106613f827d07a3 0x119e13f827d1755 0x1dda244c72b0771 0x260a268c6150dda) (w 0xf444b1451f8d7e 0x9f43c3878b130e 0xf46002895f04fe 0xc2458d82c305cd)))) (q (q (q (w 0x255c4bc82a31c92 0x1b9c4c186c10d4e 0x9e6211897f04f2 0x147c4c383d11989) (w 0x16fe09d83c687a3 0x16722e8c823078d 0x1aa44c146919892 0x1cbc352c9790d43)) (q (w 0xa9c65b46a78e82 0x1c2676a83c68d5f 0x258a3cec73d130d 0x9e43bb44198832) (w 0x261c15183b50e4a 0x25da3ddc4230d4e 0x261c4c187bb0d66 0x1b044ab47bb8d4e))) (q (q (w 0x1a9c4c389830f76 0x261c002895f0832 0xa8c6a944198d4e 0x1eee2f586548d4f) (w 0x17147a1813b11e1 0x25cc3a287a112de 0x1cbc410886507a2 0x208c46486a112f2)) (q (w 0x257c13e827f1756 0x29dc44f879d000a 0x257c13f827d1756 0x9e435343d1800a) (w 0x1b04359895712ee 0x108c3c48983130e 0xf444b142798832 0x2f5c3c0427984f2)))))) (q (q (q (q (q (w 0x1cbc5de43d1888a 0x14233895e8833 0x1d12233cccb12c6 0x25e4350c72f0b82) (w 0x11143c089830de6 0x119c41188c90e96 0x144af8ccb12c6 0x16fa233c2791316)) (q (w 0x2f022dfc27f04fa 0x25e2353c7b30e3e 0x1fde3bf8d051e02 0x1d2c4b3c62d0efd) (w 0x1fdc2e888c892fb 0x23c409d86b512ee 0x9fc13e87450b8a 0x262c3a5800512be))) (q (q (w 0x1e844b7862d04f2 0x260c20c846712e6 0x9e628f8986800b 0x14b47304005800a) (w 0x95477044198d2e 0x147e2098e4888cf 0x24522e8c23302fd 0x3cc08b83ad081e)) (q (w 0x144ad827b04fe 0x299e29b8cea92ff 0x2040c44ab98d2a 0xe6c4174ac582aa) (w 0x2b140c483d9010e 0x3a4a417c737058e 0x24dc468822f0c5e 0x4a40d1815118b2)))) (q (q (q (w 0x33ac29c852d105e 0x2b142ca84b7099e 0x25e47478274899f 0x170c4b984cf0d5a) (w 0x1d1a13ac0870326 0x1c22267c5c506da 0x1242384c27f04fa 0x3b3c21c88d18f1e)) (q (w 0x170c39e88a91046 0x261c3848129031a 0x258c130875b099e 0xece41783b2899f) (w 0x68c362827512ad 0x98435689790766 0xdb459741a392c6 0x257c0d189870b8a))) (q (q (w 0xfdc2078915099e 0x25fc0eb83a712c6 0x144ad8b4f04f6 0x5c432d41a384fe) (w 0x12dc5e58ae70b42 0x1fdc74788c3118e 0x1aa44bb895712f2 0x155431686b50d86)) (q (w 0x1d142e089731306 0x256c5a7827b0756 0x9d6399827f000a 0x75e00281d712b5) (w 0x23fa1b6c6f112f9 0x9d413c43b39572 0x1fda13ac1a311e2 0x260c35a89770c5a))))) (q (q (q (q (w 0x9e4665897284f3 0x208c44f88c90f3a 0x257c09d83c714ee 0x23c40eb896304ea) (w 0x2d3c13f827d0346 0x12dc63b41a38e96 0x9d60d18b0a83af 0x163213cc5070d05)) (q (w 0xdb475f44cf8ad2 0x25cc4c186b512ee 0x230439787450b82 0x1a9413a89870346) (w 0x9d61cc83d48347 0x1bb21b6c7b1074d 0x1952352c515065a 0x179447847098c5a))) (q (q (w 0x29dc60f85bf12c6 0xfdc07983af101e 0x1ccc3bc858d12be 0x184468387190e3a) (w 0x9ec13e87870b82 0x68c4c5800512b6 0x18b425d8c4a8b7f 0x17144af897911e2)) (q (w 0x1d043a387330e5e 0x25cc002895b04fa 0x262c3c4879d8b7e 0x1c8c2c841a38346) (w 0x3a3c3888cc0905f 0x1ad44bc89770fee 0x29d455482010d52 0x32ac32d895f10e6)))) (q (q (q (w 0x18b44c1827d0aaa 0x25cc0d189630486 0x175c40d42018b7e 0x9ec13f827d1756) (w 0x257a002c00512b6 0x23c41e08005138a 0x68c4b1879d0402 0x68e1ba8d02800b)) (q (w 0x14100c6bf130d 0x14bc33a40059306 0x9f6225847284f7 0x17fa13fcb0d074d) (w 0x90c32b43c189ee 0x1c445df45bf8c5a 0xc122ebcdf70a32 0xe646a043058e6e))) (q (q (w 0x16840cc80a88f3b 0xf5409487290333 0x1fde316873707a6 0x1600287a112dd) (w 0x64a478c1531815 0x141004915810e 0x18546ac40059306 0x24de1fb83a68403)) (q (w 0x255e2b885b51afd 0x21ec0d586d50e59 0xda447e495b989e 0xa06250828086d3) (w 0x3c2a250c4a10ced 0x15c45b546778a2a 0x257e3978eac91fb 0x3cca4b1c7371a6d))))))) (q (q (q (q (q (q (w 0x1cbc76d45058a0a 0x25ce39c8eca92df 0x3a72237c22508dd 0x13ac44049778e72) (w 0x25e608e8d309103 0x3662021c0431d49 0xd94565497f8f16 0x149631c85249307)) (q (w 0x159243fc62d10fd 0x1a6a2b2c56709c6 0x12622b3c6970e36 0x15d47154499872e) (w 0x1a6e2e08b6c8d2f 0x7a2292c5470a49 0x370a4c3c50b0a1e 0x3cda4c5c00501f6))) (q (q (w 0x1de43be8ded0e46 0x2b2e091842f0c3e 0x1c8c2c880451cc5 0x10bc59f8ded0efa) (w 0x7b2579c61f0246 0x2c2e3be8af98d4a 0x1df2588c2970755 0x29d46724b2f8a1a)) (q (w 0x4bc2cf4b3f94ee 0x129a5abc4bb0ada 0x1cac01c889b0102 0x4ec0bd489b8506) (w 0x2db6097859c96d7 0x2ef604082c505d5 0x39325fec4bb0b3d 0xe441e34c0b824a)))) (q (q (q (w 0x46474c4c1b827e 0x170c13781929843 0x322c16188409893 0x12142788d6d05ca) (w 0x3b940c7864f04aa 0x21c00780130326 0x108421183930e3e 0x1cac08e82a1077a)) (q (w 0x12141774841817e 0xa841de80871897 0x1acc5224c59823a 0x32565188c779492) (w 0xbba64dc4951636 0xa840098c9b090e 0x11ee23d82ee9937 0x322c58d834d05c9))) (q (q (w 0xe5464d4ca18da2 0xa841de80bf08f6 0x21042e2842b18b2 0x47404382a11aaa) (w 0x128c3118590817f 0xbaa23dc4e509de 0x1cac1cb847b00c6 0x108421183b9050e)) (q (w 0x210625a859089cb 0x316652486bf1489 0x37ec14184131636 0x6142728c9b80c6) (w 0x32ae08e80bf0b8a 0x1b6411385f71849 0x294c4998a350aaa 0x2942612c953149e))))) (q (q (q (q (w 0x1ae45194cad8d7e 0x3094661c6bf1983 0xfdc655847b0292 0x139414184210846) (w 0x47405f85c5030a 0x15d464d84a6984b 0x4742728283184a 0x13960c285c5017e)) (q (w 0x2c6c52486ad1475 0x18c03282e50d3a 0xa1c3958ca108f6 0xa8c1dc8d550e3e) (w 0x4740c284e50932 0x104c21185c5017e 0x312c0c444e58842 0x1cac524c47b0102))) (q (q (w 0x126415183b9050e 0x108421180bf023a 0xe5c5244c2589ca 0x4741dc82870e56) (w 0x29262108423017e 0x37ea625c5c51929 0x326e2538c958582 0x108c64d8c9508f5)) (q (w 0x312c58d8c8b0842 0x29241418413017e 0x325608e84e5184a 0x6e427385df1081) (w 0x32543d4c5750f52 0x2fc08e818904aa 0x309427284210826 0x47444d847a992b)))) (q (q (q (w 0x1e3c24a489b8506 0x20444d87a9157e 0x312c58d8c95030e 0x13946128a490506) (w 0x107c21184130842 0x61e2e280bf023a 0x129450486991ded 0x1c7c71e85c51bf6)) (q (w 0x4741db83970e52 0x3bdc50444e586e6 0xe5c2e282c10586 0x2fc272811d076e) (w 0x31dc58044e5830e 0xe5471e84e50612 0x61c1de829b076e 0x2dfa0c3c5c5023a))) (q (q (w 0x13960a1863b08a6 0x28a4524c6b9143d 0x61c08e8f1b184b 0xb041724c4b8b8a) (w 0x21a424c87a898ef 0x1ea608e81850102 0xbb416186ad1441 0x322c21080bf0f52)) (q (w 0x25d451284131636 0x17140c38a291896 0x21a424c8a488f53 0x61c2e28a290102) (w 0x5244344c4b817e 0x312c0c48c95829e 0x4740c387a904aa 0x37ec44d4187817e)))))) (q (q (q (q (q (w 0x108421180bf05da 0xb8c0c947a98546 0x1a5c3d442e3890a 0x4740c382e30546) (w 0x2c6c63b830885c7 0x193c23d84f10102 0x1084143872b072e 0xee420f84230826)) (q (w 0x61c05f811d077a 0x1a5c253847a883f 0xa8c14180bf0846 0xb840c780631712) (w 0x11ee0c3811d083e 0xedc7768d571b19 0x63c12a806308f6 0x61c08e82e10326))) (q (q (w 0x13c4445447b883e 0x3a8c12a82610c9e 0x128c040818f02ae 0xe5c0c3872b0b1e) (w 0x107c14180bf076e 0x122c6fd44f1823a 0x3a8c37684f10eee 0xe5c076858f0946)) (q (w 0x4741db87250e56 0xa8c1418187017e 0xb8c23d841f0536 0x244a05fc41f08f6) (w 0x23320c3c8cf0476 0x61e0c38227045e 0x1dea13dc27b0cdd 0x16d456142e38c32)))) (q (q (q (w 0x11ee56a8d04883f 0x1cf2278c5d30add 0x8fc736456f9726 0xe2472584708ba7) (w 0xca4786464f888a 0x2c840f281e7069e 0x27cc34b4329842e 0x1742d547a98222)) (q (w 0x574673488b80b2 0x226e00e80110c8a 0x27ce3a886350efd 0x2a210ac25b0429) (w 0x1672590c1350c76 0x1e0231bc1350c6e 0x18e45954b899c2e 0x525c9c0050c6a))) (q (q (w 0x1dd2625c55f0aba 0x164263bc97b0dce 0x8a40be4c9b8e4e 0x13dc32b4ca1826a) (w 0x1463944f78cb6 0x28e00280a298e7 0x226237dc0050df5 0x143cb4899800a)) (q (w 0x36002800c8f2f 0x1e9a3cdc0050f35 0x1463047a7800a 0x1e9600287a498c3) (w 0x66a401c0051005 0x14402419b800a 0x32160028c84900b 0x1ef23d1c0050f45))))) (q (q (q (q (w 0x1417c47bd800a 0x28160028a0485f3 0xd82595c0051655 0x146f54361800a) (w 0x336e0028db49957 0x39a2672c0051b45 0x147604cf3800a 0x34760028e649a07)) (q (w 0x371a40bc005102d 0x15145954005800a 0x34c62258eee9a3f 0x286a69bc4051745) (w 0x240269cc90f0b72 0x34e669c85b70b8a 0x24326a9cd09055d 0x22b41ec4d598b8a))) (q (q (w 0x2dd41188c2e9acf 0xaf26b4c44b0c66 0x21b23fac7a50fea 0x1443d3486d8ffa) (w 0x70c07c81fd03fe 0x1fec43583c10202 0x196c27b851d09c2 0x20c43ef86c90cae)) (q (w 0x281c0fec83715ce 0x11cc41a8b630e7a 0x2dc452f87850462 0xf066b4844b0c66) (w 0x38da3efc7a51005 0x315432b89f10bd6 0x20dc0fe8a7515ce 0x3cc1e084731062)))) (q (q (q (w 0x8c452f8b711ad2 0x7f6319844b0f0a 0x36521e0ca8907b1 0x386446449f18cf2) (w 0x8c422581fd16c7 0xa643d287ee83fb 0x31563d384e08fdf 0x16b26b4c23d1c75)) (q (w 0x35b62bc873902be 0xeaa597c50b165d 0xe41734d798522 0x1c943ba4d9585da) (w 0x9bc2de86749b33 0xcb419581ec9b47 0x31ee1428c7a9b6b 0x1cac38e815907ad))) (q (q (w 0x31060ac8c409b87 0x1fee3fd886b0bf5 0xe9c1d4802f0fdd 0xcac19084928fdf) (w 0xbec180843290d7 0x379626486989b8f 0x212a6f5c7350592 0x1bf270cc62b0c4e)) (q (w 0x2c5452a4e1d866e 0x2cb252ac443078a 0x4ec1e24b158e6e 0x1cdc4f84b2d8712) (w 0x38ee02e8cea9c57 0x1a4a725c4b70acd 0x1b44726c69500ce 0x13246dd4e4f8da6)))))))) (q (q (q (q (q (q (q (w 0x64406f81929b77 0x399615b8bfe9cc3 0x2caa734c74b1519 0x46c6244e6d8dba) (w 0x39fe3e68f1e9cdf 0x2912749c11b0325 0x1e3467f4e998d52 0x257c6758a2519ff)) (q (w 0x13b436886931c9e 0x3a6451d872f0da6 0x393e09d8b3e89db 0x333a74cc13b0b41) (w 0x1a74667c3dd096e 0xa2c3424e9b8e6e 0xf1c38a8ed09d3b 0x1a1474286829d4b))) (q (q (w 0x3ab6140884c9d0b 0x1672760c1130311 0x42c0c74ec7827e 0x8c46534ecb829a) (w 0x329a767c62d0286 0x329e31682430276 0x3b563168ef30b41 0x1a12770c6130ce1)) (q (w 0xc1c1818a311602 0xf0a181c6d30d9e 0x227c4118aa916ea 0x36bc76843079152) (w 0x29d445488230276 0x15c420f43c3913e 0x18442b88ee4883f 0x1fc418987bc9603)))) (q (q (q (w 0x3b460a883d29b5f 0x295a777c1530311 0x3c2e53a8aa914ca 0xf72786caed08e1) (w 0x11da78dc4390252 0x4544974f238486 0xdb61b688c8925f 0xed2799c387074d)) (q (w 0x19c6de4f458e3e 0x1b4c36786849b7b 0x2e3e5c78b2c8d9f 0x309c7a3c6a91475) (w 0x1cc45d04f49948a 0x1b444af8f469743 0x1e12368ca450da6 0x11147798a9d12d2))) (q (q (w 0x2892369c62d0276 0x3d1e7a487870da2 0x1fba7a5c36b1341 0x39941d483c501b2) (w 0x7ec05282bb0712 0x208c3a58405183e 0x230453e88c90f62 0x3d2a732c4451cd2)) (q (w 0xc0e05284710606 0xfdc204892f076d 0x274c73289bb0e3e 0x29143978a3b0e66) (w 0x13b44f48f47149a 0x39944dd83031402 0x2324460883914fa 0x28ec4e984451cd2))))) (q (q (q (q (w 0x27a4500872f0e66 0x29343a58a4509da 0x28942e387451e8e 0x17043c943038da2) (w 0x13b47a38f490da3 0x1a3c5ec492f8e8a 0x18b47798ed5153a 0x289609d84450da6)) (q (w 0x26ec4d082a30d9d 0x1a7c73282b71462 0x2a3446488230792 0x285c222813b148a) (w 0x1ccc3988a3b13a6 0x28043a5892f0e5e 0x3d1c52684ed13d2 0x2b6a15bc3031216))) (q (q (w 0xa2c1d743038aaa 0x1b3e2aa870889db 0x3b42485c1170319 0x337c23c492f8872) (w 0x26ee54e89689343 0x4ec58389d3952e 0x34b467349e9888a 0xe9a500c25702a6)) (q (w 0x2f5c7344a178522 0x28ee03084cc9463 0x3a62522c3f70751 0xe2c1d34a4d8c5a) (w 0x18c437c877e97b3 0x19142da866c8df3 0x56c56e4cdf8c26 0x318256ec5750736)))) (q (q (q (w 0x1542696cc85056a 0x3a6632b865b0bda 0x3b4609781390f4d 0x341276ac06519d5) (w 0xd942384f478e96 0x90c5054f49880e 0x33262fb8cc89417 0x3a927a5c38b07c9)) (q (w 0x3a9609d804f009a 0x3d3615e87bd0fe1 0x3d3e224843f1005 0x3caa15bc2b718b1) (w 0xf3262cc78b0c32 0xac41e44f518242 0x3d5601f81ec9ea7 0x2caa7abc5eb0d9d))) (q (q (w 0x21c7604f598a3a 0x3d6e2f581e69d83 0x18bc0a18a9d1165 0x154e2f985529ebb) (w 0x11c45ff82d9074d 0x3d7e41c88230f62 0x6da485c2611215 0xabc17441b7848a)) (q (w 0x1b409c817a9ec3 0x2c3c0e384709ec7 0x3d963d28f4e838f 0x3d9e290852315dd) (w 0x1d82406c80d06e1 0x1e2c6d04f698dc2 0x9a44a44da18846 0x11143c04f6b849e)))))) (q (q (q (q (q (w 0x1b3473889e69edb 0xbe44134f6f8d8e 0xa541d744118822 0x10846cf48278802) (w 0x1e2c24b4d9f822a 0x9846cf4f718846 0x3dce16886989b3f 0x30563bc8c150921)) (q (w 0x115c22d82850611 0x3dd615b83d707b2 0x1b2e36686cb1129 0x3dde1468401075d) (w 0x1382227c753089d 0x1bdc3c24f798ea2 0x37c62268df09ef7 0xa441c4828d150d))) (q (q (w 0x1a60558068950f 0x3df63a983df0f05 0x3dfe48e84291385 0x32125ecc3ff17b1) (w 0xf527c0c43d088e 0xeba7c1c287050a 0x1e9a7c2c28d0816 0x4fc06e4f87871a)) (q (w 0x24e04981ce81bb 0x11ca0e7c13f1b51 0xc220e6c1cd0392 0xadc55f4309856e) (w 0x2fc615b8bf0957f 0x3022438c2b710e1 0xadc62d4c09856e 0x300e15b8c0298b7)))) (q (q (q (w 0x322a5f1c2b717c5 0xadc6894c8b856e 0x2a6e15b8a9a9a27 0x2d32691c2b71a45) (w 0xadc6bd4b4d856e 0x360615b8d809af7 0x358220dc2b70835 0xadc00a4d61856e)) (q (w 0x367615b8d9c802b 0x2d0269fc2b71a7d 0xadc1be4b41856e 0x6e15b801a86fb) (w 0x38c200fc2b7003d 0xadc7174da9856e 0x38c615b8e729c5f 0x3402739c2b71d79))) (q (q (w 0xadc4bf4d01856e 0x209615b882492ff 0x2c6a75ec2b71e1d 0xadc70f4b1b856e) (w 0x312e15b8c4a9c3f 0x119a194c2b70651 0xadc63d4467856e 0x31ee00a886e856f)) (q (w 0x200a787c16107a5 0x7c42b44418882 0x93c4984f89802a 0x12dc2cf4f8b93d6) (w 0x3e3e1c48f3e9f1b 0x244a753c2a31d4d 0x3dae7b5892704ba 0x31ee00f801b18f5))))) (q (q (q (q (w 0x3e4655f8b1b0919 0xbba589c2551625 0x13427c9c467053e 0x2c6c5a0851f0eae) (w 0x108c7b88373085a 0x124422b8b1a885b 0x2c6c6cb44d1892e 0x365e26884171b02)) (q (w 0x53c05c8ef10435 0x1d9e20287669de3 0x200a7b8c713074d 0xee27cac3f90802) (w 0x1bb27cbc2870506 0x7b43bd80970132 0x7400988569f33 0xc2404d88569f37))) (q (q (w 0x7b40f381a9034e 0x94c466409b9f36 0x97c4674f9b8496 0x3c627cdcf9b1226) (w 0x33f41ec4f9d8546 0xdd40654cfd850a 0x7940f682091806 0x2c40654f9f812a)) (q (w 0x3e8e09a8f1e9f43 0x26e4b08c030135 0x25c7d2c1a90611 0x3e9e60181ed03ce) (w 0x3ea612882691281 0x3eae1378263123d 0xc2263ac2a318e9 0x3e62230c46308c2)))) (q (q (q (w 0xedc1de87250546 0x36d43bd4f99885e 0x3ebe191877c9f5b 0x244a194c1a70651) (w 0xa541d34fb1826a 0xe6c58a42958802 0x3e2600d8f889f67 0xc227dac4570611)) (q (w 0x23fa6a2cc031a8a 0xaf27dbcb150e52 0x306c0e78fb98672 0x27c3928b229837) (w 0x7b41db8f990536 0x394252eca5d077a 0x6a47c84b23858e 0x23fc39483d49f23))) (q (q (w 0x3e6622e8737058e 0xde47ddcf9103cd 0xdfc04f4fbd891a 0x3eec0f1848d0a26) (w 0x10b2289cf91157e 0x37a44c6442d8f16 0x34cc59b4f918506 0x53c0c44d338846)) (q (w 0x5241944fbb8102 0x3efe1bc8abe8653 0x109c20b8b1b1af5 0x3ed622d8fb49af7) (w 0x21a2216ce3d0859 0x1e027e0c15b02c2 0x741944fc38dee 0x3a3c68c89f08653))))))) (q (q (q (q (q (q (w 0x191c63d49f18e6e 0xb2404d4fc58c82 0xc5c1d3409b8586 0x118463683089f8f) (w 0x3f266ed847098db 0x118c2308c031f59 0x3eb6390872907ba 0x1a5468c84631dcd)) (q (w 0xdcc6894ee791fe 0x632268c4d11a46 0x30227e5c15104ae 0x56c5044c0982a2) (w 0x2ae434c4fcd82c2 0x3f3e68c86949573 0x11e3458677008d 0x34627e8c1390f49))) (q (q (w 0x2a241e98fd386a2 0x3ede1638fb7162a 0x23fa7eace3b05d9 0x1ca41e98a891fa6) (w 0x26da7e9c73307b2 0x3c06682877f1e02 0x23a27ebc29f196d 0x53c5044fd980f2)) (q (w 0x157c44e4fdb8292 0x191c44e4fdd8aba 0x3f8612088e89fbf 0x34ba6e4c07f1b91) (w 0x1b9c1844d2f885e 0x3f9665b83089fc7 0x3f927f3c4e70ca1 0xd0420d8e491aa2)))) (q (q (q (w 0x12321a0c2eb05de 0x52442b4fe584ca 0x1e0437886949fd3 0xa8c5b083409fd7) (w 0xb0c1ba82e68683 0xe5414d83089fdb 0x1e927f7c3b7077a 0x37227f8c8690092)) (q (w 0x8ac7454dc986f6 0x39b636d8e6c9fe7 0x3fca7facd491571 0xcf43c04ff38c5e) (w 0x3fe60d5889c9fef 0x1e41b78cb302f9 0x3fee31289e89967 0x1342659c23f1965))) (q (q (w 0x11247e444d184d2 0x3ff604088529f93 0x5ea7ffc14910a5 0x400e09c900180de) (w 0x3f4a802c6f10acd 0x1c1c7385007858e 0x402e1638ab8a013 0x3a3c03287330cf2)) (q (w 0x403e38d8686a01b 0x11e27f4c14f1fd1 0x1292574c65d15d2 0x82c0f34d179a2e) (w 0x19dc0f64fbd9f7a 0x404e1cd8a08a023 0x4056120855b0cb9 0x9d658d848104e9))))) (q (q (q (q (w 0x8fc03c836f1341 0x405e23183dc8903 0x402a80cc2c713e2 0x8a40bc500b8e66) (w 0x40760d581e4a037 0x2ae280fcd95055d 0x3dac24850218e5e 0x409668c88fea047)) (q (w 0x11da802c4b72009 0xa62813c24506de 0x40a61d483ab0802 0x156c1228aeb204d) (w 0x406639b9018a04f 0x32f2815c36508f1 0x8ac474895306fe 0x227265ec21f0482))) (q (q (w 0x1a7230ac6050c2a 0x10ec220502d99d6 0x11061b98b408877 0x10461ef83130821) (w 0x20f2817c24518bd 0x406a818c149029e 0x3efc248501b826a 0x40ce712895e9f7f)) (q (w 0x35ec7dfcfbf092d 0x9747df4d7b84ba 0x36be6d782bc9f7f 0x2d02147c28f150d) (w 0x309c5104a878686 0x40de6138906a06b 0x1192030c06119d5 0x119637f853b0a7e)))) (q (q (q (w 0x40e61a9864d1a15 0x1194381834d06a2 0x33ac1a68d0aa077 0x904637503d8e06) (w 0xf6c120807698df 0xdf203bc24118be 0x96469f8495082e 0x19047c4503f88ba)) (q (w 0x3e167c28898a083 0xeaa821c7b1075d 0x1aa44f2428f851e 0x411e29d8c6ca08b) (w 0x1c0a81cc2cd2071 0x40e62309039208e 0x35c61c38d7116e9 0xc22823c6a91379))) (q (q (w 0x1bdc5955049816e 0x413635a8a4ea097 0x18c34c504f946a 0x356e6ad8e94a0a3) (w 0x3a5648c86c11261 0xbb2829c3991ca1 0x263a82acb611636 0xb9a82bc9bd0d82)) (q (w 0xa8c7eb8b1b056e 0x261428fc6790a3e 0x416e15b9054a0b3 0x417612a81511ae5) (w 0xc1282fc6a9149d 0x3f3c34c5061868e 0x34d669a859aa0c7 0x86c1098641156d)))))) (q (q (q (q (q (w 0x4196376877a956f 0x124a833c69f1469 0x11747c144418882 0x41a63588a3e9f07) (w 0x28fa835c6c3149d 0x1ab44f2506d8d52 0x41c635f89eaa0df 0x27b2839c6c513d9)) (q (w 0x18343bc5075a0e2 0xf0639b83c0a0ef 0x2dd23cec79d0611 0x8d449350799612) (w 0x3a1418e8684a0f7 0x41fe1589004a0fb 0x126a570c6f115c1 0x1aac510449b8976))) (q (q (w 0x420e19681e2a103 0x40ce39087492065 0x642842c46110e1 0x1e947ca508782a2) (w 0x1d5c7f150898566 0x1b9c230879c9fc7 0x18843ba479d8ef6 0x20047a7508b8dca)) (q (w 0x1bcc75f8906a11b 0x112444c508f8de2 0x40ee81d8ebe9133 0x1bc43798ebf139d) (w 0x1bc475f89b4a123 0x90c03d8e40a127 0x425e283897aa12b 0x300c3bc8fe30ef9)))) (q (q (q (w 0x425e84b87749fc7 0x289a84cc5552129 0xb3480b509b8d86 0x1a4c1688ceaa02f) (w 0x32da84ec7030d2a 0x28f27d7c6e71f5e 0x4286361909f8d62 0x3e52851c6a91339)) (q (w 0x18647f150a586ba 0x42a61228afea14f 0x4212855c28d074d 0x387a856c6791f5e) (w 0x37fe39b84611bfe 0x30ba657c113195d 0x1cdc80b5079a0f2 0x2d3c5ba83a8a02f))) (q (q (w 0x11c441888331552 0x111478683a8a15f 0x1b0c4d250b18712 0x40b285aca4f2167) (w 0x2de05d80b706a6 0x31026dbc03f1b6d 0x16d45804c418b72 0x3fa60a88fe89603)) (q (w 0x337a765c5b91d95 0x15ac31b4cdf84a2 0x390e39a8e428c6f 0x33f206ec39101b9) (w 0x18cc7824391850e 0x3c1671e8fee99fb 0x280243fc23110fd 0x5c7784a018c8a))))) (q (q (q (q (w 0x39b63638e6c9de3 0x358205bc34b016d 0x10bc52e434b9f2e 0x306e0018c1a94bb) (w 0x144a04dc2c70135 0x93c7de4513849e 0x31ce6f78c729ac3 0x3eb20cdc2230335)) (q (w 0x4c7cf42238e36 0x3e7e2178b309f2f 0x1a0477e800f1cc5 0x1c943bd872b0b22) (w 0x48c1de861f076e 0x2b2c5794efd885e 0x3762b680dc9597 0x3722216c4230859))) (q (q (w 0x16f45004af3849a 0x37262758ef09403 0x35ea194c1070651 0x4d47f94d7b8f16) (w 0x1e76601879c9de3 0x3e5a111c2890445 0x1ec5b54f97849a 0x3ef61a383089f5b)) (q (w 0x1c843ab8fd70611 0x1aa44864fef8f3a 0x3b9a816c9071fe7 0xf72773c2c70e6e) (w 0x3f7a85bc7190e4a 0x2ec7fc4fdf8c82 0x1b947ef821b042e 0xafc23190b705c6)))) (q (q (q (w 0x24cc30c82511fde 0x2ee4c483f70806 0x269276ac5371da9 0x357c6364fef8d7a) (w 0x8d40bc4c6d88c2 0x1f0e3e187c49abf 0x23b27fcd07908e5 0x23d283cc23d0486)) (q (w 0x28b285cc90d182e 0x1a8c4cd46bd8d7a 0x3fbc51a499d933a 0x42f62ae8670a177) (w 0x19c25adc6f716b5 0x227285fc2511fbe 0x3a940be50c18aba 0x430e53b8a75114a))) (q (q (w 0x28ca862c831106a 0xd7440246a38d46 0x106c78250c786ca 0x432e53781eca193) (w 0x43364cc86c1144d 0x1e12867c6c51d55 0x18b45df830720fe 0xc1e44f8aa914ea)) (q (w 0x434630286410cdd 0xf5a869c445060d 0x1e1286ac71b0e52 0x1ca437883dd0872) (w 0x12dc09486990ace 0x29d45548bbf0b3a 0x28b286bc62d0e6e 0x36c418450d98d5a))))))))) (q (q (q (q (q (q (q (q (w 0x1ae486c4db18836 0x436e3908778a1b3 0x437649486b31261 0x289a86fc35113e1) (w 0x1afc4ea50e18d7e 0x439635f89bca1c7 0x439e80d81351525 0x29943bf8df7178d)) (q (w 0x21f446484f71bde 0x5e25e3c49f0e22 0x43a60948a939526 0xeaa5becb7d1e45) (w 0x38161c6812f1c0a 0xeac3898df718e5 0x2d3c554887d1eee 0xa443e387c50f9e))) (q (q (w 0xd847a78b7c98e7 0x2df614883f90802 0x10fc5a7836115f9 0x1e945be8ff9075e) (w 0x31cc0bf8f6300e6 0x38143168a031486 0x1ce35b82430522 0xd867a78b5b1005)) (q (w 0x2a4e2b6812f1525 0xd861fc840106c1 0x5e2568c57515a1 0xa5c40b4a6994d2) (w 0xd8214bc827075e 0x4e42ce4361a14a 0x1cc84c8a3295fb 0x3d3c2394b5b8c5a)))) (q (q (q (w 0x1d43d2836116fb 0x5e40bf88270272 0x21f441c87cf0f62 0x16543cc8a930cb6) (w 0x15544cf89950486 0x1a345ad899b1346 0x7145134b5b98ce 0x3f0c7ca4c73949e)) (q (w 0x71450f4e058f4a 0x1adc6394f63946a 0x266284cc7371ec6 0x4264875c9a5038a) (w 0x2d6e85c873716b6 0x23e434d80731395 0x275c4c889cd1352 0x4232039c68d16b6))) (q (q (w 0x42543c284f70a8a 0x1f14554862d13e6 0x1ec0bf87cf10fa 0x1f1c5a78f770486) (w 0x280c521807b02fe 0x1b0c75f86f10486 0x42363618c7296b7 0x2d6e039872f16b6)) (q (w 0x16446a2872b12c5 0x42147e684b30242 0x2d6c83550959312 0x1e947ca83a896b7) (w 0x4e403a87130892 0x5e40bf877f0f0a 0x21cc3e787b11552 0x1e6432d8a9310fa))))) (q (q (q (q (w 0x90c4cf89950b2a 0x257c37889a30aaa 0x2d6c4d2872f21d6 0x1ce59480730cf2) (w 0x1ce0398bc911e9 0x2d1a3ccc789184d 0x318a594c10f0aea 0x21f45a14b5b8f32)) (q (w 0x1cc5ad4b438f9e 0x1d6c55d8c2696b7 0x2f2634d89b29577 0x196c631c3db02f1) (w 0x42e631781352133 0x36ca875c7991325 0x25c84e8e5f20fa 0x36ce33c82fb0dce))) (q (q (w 0x5843ce86ff2079 0x36cc74290390ed2 0x8ac65c89410c3e 0x1dc72088d9043e) (w 0x1ec2aa8c270c5a 0x16544f589651386 0x1cbc33c81c521d6 0x2d6c64e8abb1d7e)) (q (w 0x2d6e397807321d6 0x40da6d9c61f1e55 0x1a345ad88fb0f12 0x1042c9407380e6) (w 0x3cae259842b16b7 0x40de24983771681 0xf3a039c0732169 0x1b140395039826a)))) (q (q (q (w 0x41f639d8794a07b 0x43ae143828507b1 0xf722ebc5d70cb5 0x40f475550ed870e) (w 0xb34876407380e6 0x109c6c083a91f6a 0x11da755c73707ee 0x3d3c81ec473214a)) (q (w 0x43be21c8fc2a14b 0x4212878c4491f85 0x7b2879c73721d6 0x86a87ac0950242) (w 0x34a87bc6470166 0x43e6059821b0a5e 0x43ee37284af0d11 0x22f477281270b19))) (q (q (w 0x167a87ec7550ae6 0xfdc1d4871509aa 0x12445438496a1ff 0x33ec31d8e90950f) (w 0x43b621c90eca203 0x18b42018c2b0752 0x1cdc6c889ed1266 0x43b42395103858e)) (q (w 0x401c4f68a590752 0x43b616387371072 0x43b40eac87d03a9 0x4a4881876b0ee2) (w 0x1dae30f8cb90bd6 0x1dac0bc87cf03a9 0x7562f5861f1972 0x1dae39281291629)))))) (q (q (q (q (q (w 0x1f1453a8aa90331 0x36444f6824302f2 0x436c3bc862d0ed6 0x23fa0ccc2c70e6e) (w 0xaba3b5d00b00ca 0x402e1738d95064e 0x27ac4a085552171 0x5e43e688371e46)) (q (w 0x2f141158940a207 0xd5c19084612206 0x1dec1ea84392016 0x1c8439482890cf2) (w 0x165480381290ed6 0x6643ca82c70e6e 0x3fe20eac07303aa 0x1c5487483dd0872))) (q (q (w 0xba2874c3a9070e 0xd0c18451039bfa 0xa2472883e70687 0xb9c3b5831f0e52) (w 0x43a2882c2c7200e 0x90c16387370c5a 0xebc145910513da 0x1cc2ca81d507ee)) (q (w 0x10cc12681a283ab 0xe646cc832b0612 0x30421c88e907ba 0x6641fb847908e6) (w 0x1ac09485eb0a86 0x5e432b865b12a6 0x27b4121901b02fe 0x1cdc3168d911312)))) (q (q (q (w 0x299486b40c1858e 0x1ca41ea84390c5a 0x1cdc2ca90070ed6 0x3043ca8aa9058e) (w 0x2d3c3e68ae71066 0x1cc0ea880f102a 0x3ce41ab900a8183 0x100c41b892708ee)) (q (w 0x6660bc811f0f9a 0x25d47e08f3508c1 0xabc882819883ab 0x25246868d090452) (w 0x10e465988df03aa 0x1c84394867907aa 0x31cc7e9876b0252 0x16540608a2913c2))) (q (q (w 0x30603982c70e6e 0x4a42aa862d2131 0x26cc12189bd1fa6 0xb1c06089bf1356) (w 0x1bc405440c180e6 0x21cc2b38a751552 0x18b43d5865b096e 0x118479a883c8333)) (q (w 0x250446c816102b6 0xf540cc822b0482 0x1dac2aa81290e52 0x27b44b289eb200e) (w 0x75616387370b2a 0x1e9485283612055 0x390443e80751072 0x31ce12185550cb6))))) (q (q (q (q (w 0x196c2b58555178d 0x2f1e43e862d0b3a 0x3f4e3e287cf14ea 0x2744003813918e5) (w 0x18b41218a9313aa 0x31cc7e9817898e7 0x26a44e589c30486 0x3642060c68d0182)) (q (w 0x405c68c4c738f0e 0x436c392869511fe 0x3f4e16387370ef2 0x402e163873721d1) (w 0x11cc03a83651ec9 0x1f34419817f08f2 0x25ea7b2c815169e 0x19c439086790abe))) (q (q (w 0x402a815c25b1dce 0x4bc5038a471eca 0x402e6398a4f0272 0x300c04c83751cb1) (w 0x402c84cc2351266 0x40ac3128fdf0abe 0xfdc24088e904b6 0x18444c48a4f1fa6)) (q (w 0x254c09489bf13da 0x43a2882cc73026a 0x43a60bc87c7169e 0x18947ef855f2132) (w 0x1204474825b2056 0xb1c39b8fd307ee 0x31cc52786111312 0xb1c39b83b2a057)))) (q (q (q (w 0x426635a8a348767 0x5841d991078cf2 0x1654527902b2213 0x441463989ed137e) (w 0x44161fb8d30a057 0x18443bc874919f5 0x1f345548837220a 0x254a67dd01b0f8a)) (q (w 0x31cc4f68cfb2056 0x3fe62258ff899f7 0x3c09082230765 0x2ec84c4223858e) (w 0x2ee6398a4f137e 0x198c39481a32139 0x118463683dd21ee 0x88c5048af300fe))) (q (q (w 0x26241638737162e 0x3b9a111c25b0c22 0x8d48058625220e 0x23a412d82231266) (w 0x165409480bb0902 0x198e63989bf149e 0x1c8433c8af914b1 0x3f3412883b30242)) (q (w 0x100c05d893302c2 0x2ee3088c73137e 0x18941ee87291dcd 0x8d408f90e90872) (w 0x1cdc2ca82231266 0x1204474825b058e 0x159a08fcc73149e 0x138c0d1870319d6))))))) (q (q (q (q (q (q (w 0x1dec77286ed0cce 0x21439087270cf2 0x5847e683b31e6a 0x1204474825b023e) (w 0xb1c2ca86630176 0x31cc52789bf0c22 0x198e72f86948177 0x112438988c91f85)) (q (w 0x28d414b83a921da 0x371c11a89f11eca 0x88c09781391266 0x281c5238595023e) (w 0x1204474876d0ee6 0x2ec1fb89bf149e 0x16548848c7313da 0x20ba05dcc73149e))) (q (q (w 0x2be40f6877b007e 0x47e30882510242 0x1f12111c1211f2d 0x18ec80d90e705ee) (w 0x33ec05d89530896 0x71205dcc7313da 0x2ec4eb82f78e5e 0x365205dc0730182)) (q (w 0xf547e683991636 0xb1c39b845d1b0e 0xc9c17340c19312 0x1c9423f8fb50eee) (w 0x365c1638b1507a6 0x6642aa8a4e8893 0x2d2c5148b4b058e 0x254c09a822b08ff)))) (q (q (q (w 0x1db65a58a290182 0x436c39286170d29 0x185e16387370ef2 0xf546ca80592025) (w 0x11f4242905516b2 0x1cdc30b84171b02 0x1e2c6cb8611058e 0x185e3b68b4b1312)) (q (w 0x2ec30b879913ad 0x16fc49340bb80e6 0x11ca2dfc5eb0c3e 0x185e11a8d5f1e36) (w 0x11e40bf83571ccd 0x1dde09483ce8edb 0x227c3d88bc321ad 0x26ac4f0873d1152))) (q (q (w 0x5e42368780962f 0x34641a890b70252 0x1d2434a88ff0de2 0x1cdc2df877921b6) (w 0x2aa445487cf058e 0x100c4538ae7113e 0x75c7e945bf8e7a 0x252430f90db11fe)) (q (w 0x185c3b68243124e 0xebc1c387150516 0xb1c39b85bf0752 0x227c53a87b11072) (w 0x1cf445487cf2036 0xba40428fc083af 0x237c6018375202e 0x8fc4ba89271292))))) (q (q (q (q (w 0xa2c30b876d0486 0xfdc1d483af070e 0x1f3c3d8901b03ae 0x1cdc39e88a91072) (w 0xd947a741d7858e 0x18b457b8c228b7f 0x75c4d989bd0486 0x15443dd90da83af)) (q (w 0x1bc437b88050d2a 0x15ac1d5877f0626 0x435c7be87150e22 0x276c39b8b170c5a) (w 0x22a43d889e113ce 0x229c573889f1552 0x2c5a189c9ab0e7a 0x75c4f5831307ee))) (q (q (w 0x13b43b641d7858e 0x100c66386168627 0x19e4152842a89db 0x2ec83e81d68f77) (w 0x2a2466741d780e6 0x1dfc21c86f10ace 0x18b486b871114ca 0x276e5548a750e6e)) (q (w 0x3b9a57bc73d113e 0x7a43bd820f0e42 0xba41578325064e 0x10e408f847706ae) (w 0xb1c39b83dd2032 0x14dc8814b1784a2 0x2a241d588ff0516 0x2d6616383870e52)))) (q (q (q (w 0x184480c8b1721b9 0x201a58bc06b16b2 0x9438687070bfa 0x1e045c986350056) (w 0x1c4c5ba88470f4a 0x253c1d590a506ba 0x2c5c14589511286 0x10e423b835705d2)) (q (w 0x10041fc8b5907ba 0x4e4035831307ee 0x5e40bf8129025e 0x2aa445386530eb6) (w 0x1f3c276901b113e 0x1cf445487b11072 0x198a015c737058e 0xc943bd80d50e42))) (q (q (w 0xb1c39b82e9064e 0x4064661431386f6 0x1c3681286948cc7 0x1ca45ac8d490765) (w 0x1ec433188078e6e 0x198e2ca873d1152 0x250e25484a511fd 0x1bb462585150199)) (q (w 0xfd43bd81b30412 0x3b0c17441b38eae 0x6cc18483750162 0x1eec08f88cd1e6a) (w 0x56c0b082c71286 0xa2417f870c8367 0x236a104c2c70e6e 0x56c4a18461053a)))))) (q (q (q (q (q (w 0x18440d9470d82c2 0x5ec03590ff0e1a 0x227c53a86630252 0xb1c41c87cf09da) (w 0x22a43d888070e6e 0x6ce10485950e7a 0x252a331d0df1c55 0x406c4a886630d66)) (q (w 0x2c5e39e88a90f9e 0x141c0b4805f0199 0x2be437680e703b2 0xc2470f875707ea) (w 0xb1c1ee82090626 0xdd47b0405f8e6e 0x343402f82fb03b3 0x17e39b82c707ba))) (q (q (w 0xc4e7478ed51c55 0x17c21881d91805 0x34340bd806b0626 0x233c58b83dd0252) (w 0x201c10481b31226 0x1654015821f047e 0x1f3c27686112036 0x1cf445487b11072)) (q (w 0x1642015c737058e 0x2a6c109850d03b6 0x2a246cc88ff06a6 0x118480b87290e56) (w 0xb1c12884311806 0xc8c184405f8c22 0x8d430b876d0732 0xfdc02f891b1b8e)))) (q (q (q (w 0x257416387371fa6 0x88c46a41b38c22 0x8fc437806b1236 0x5840ad817b1abe) (w 0x2d920ecc1290eee 0x14345614223a032 0x1dec773865f1f8a 0x88c39287290e56)) (q (w 0x35fa189c2510c22 0xd4c32f821303b6 0x1ca43958a891dce 0x10c460184611bfe) (w 0xb1c12883130ee6 0x6ea0edc61112ba 0x1994334821d21fa 0x34642318353156e))) (q (q (w 0xe641cd8a8911fe 0x184416387370e52 0x7640d981db0446 0x1cf445488390f9e) (w 0x406a0d9c02b0c22 0xac0d9893d1dd6 0x6ce35989e28057 0x1ec440389eb2032)) (q (w 0x7662ca873d1152 0x56c41e87bb0365 0x6ce4f581d902c2 0x18ec3788e4b0b41) (w 0x6cc4a081351642 0x1cf444f8a751552 0xb1c05d802b1356 0x1dea015c1d700e6))))) (q (q (q (q (w 0x16fc23c41b39cc6 0x102c40141d788e6 0x140c25a41d987fa 0x6ce1fb81b283b7) (w 0x112210ecf830721 0x1ec40bc81291d56 0x87c39e88a90f9e 0x40e449e42239b2e)) (q (w 0x365c10f8d7b0446 0x34ac0bd43138f16 0x1f3c3d8806b100e 0x1cf413a88a905da) (w 0x88e16387370446 0x16541118af71365 0xac10e8313058e 0x2ec03985950e6e))) (q (q (w 0x1c4c1c68e048057 0x88e1d783ab08da 0x11c43b484391a81 0xd9485383091806) (w 0x1a147f683870746 0x1fa414590290532 0x19f416b87970446 0x3e52111c6791fae)) (q (w 0xc4e85281d705e2 0xac87143918f4a 0x1f440d0402b8176 0x1afc48640bb8baa) (w 0xe8e16389da8343 0x227a1fac38b0751 0x3942224c73d0746 0x1bc421c869d0e52)))) (q (q (q (w 0x16840548a65096e 0x1cdc53a8aa90b3a 0x65e0cb859a88db 0x16fe3c28a650de2) (w 0x216a2eac02b0341 0x5840ad88cb010a 0xf5447782450e1a 0x1554394887f0332)) (q (w 0x240c3b588fb0252 0x31cc5a5890d200e 0x1cdc16385d5121e 0x1cc01588f911e6) (w 0x3a946d7402b8b2a 0x3b74228844d13ce 0xf141e3800b16d6 0x208c3e787b114ea))) (q (q (w 0x2c7439e88a9113e 0xf0a039c13b0712 0x2e2439e86f11c96 0x29dc7a9813b1552) (w 0x111478483c38276 0x1a3403985d59356 0x2ea039c02b05ae 0x1fc42ce81f10382)) (q (w 0x1fd415e856d01ba 0xce4037807507be 0xf1c5b581791dba 0x1f3c3d88a75165a) (w 0x22a444f88a71046 0xefc00383890e7a 0x3c0b540bb8276 0x3f14050821b0022)))))))) (q (q (q (q (q (q (q (w 0x2c40d180cb0abe 0x40dc21484271b02 0x18443c5837f12ba 0x7062b687f482d7) (w 0x26cc3168b3f0b3a 0xf0c21c845102d6 0x1e410f893d11aa 0x1394035806f00ea)) (q (w 0x29d45548b6b02f2 0x1654454889f0f9e 0x1cc09d83bf000e 0x1a3401582d70176) (w 0x41fc05440738e7a 0x7c65268b3f02d7 0x2ea1efc10f10dd 0x4ec1c48b1d05b6))) (q (q (w 0xb6c7d6898e85b7 0x22a441187cf16d6 0xac34680730e7a 0x6a42d186ec80e7) (w 0xdec1ba83091c3e 0x168e087887885b7 0xb6c50480d70445 0x43d417582ef0592)) (q (w 0xea41d583f70516 0x18445278a47043e 0x24cc4a982f71312 0x20c446482f711d2) (w 0x206c53b8823169e 0x1c005901b1abe 0x1ac1c48073077e 0xac09d817902f6)))) (q (q (q (w 0x185e17b89ec8447 0x1d403c80730446 0xac09d817b00de 0x29dc00586168447) (w 0xac09d82230f8a 0x3f3c685422380e6 0xba41ba82db0cf2 0x21a416dc2c90e5e)) (q (w 0xfdc14590f50b46 0x187c4ba83a90756 0x252446f8927169e 0x406c6af881b1452) (w 0x1ac1c4800b1df6 0x4ec0bc821f02f6 0x168c16d883c8c2f 0xeac1fb828b21ea))) (q (q (w 0xb6e30f89650752 0x2cfc2ce84510381 0xefc0038a751e0e 0x203c16d41c18276) (w 0x32e411589410382 0x27b44f088d90c5a 0xe2416b868d0c2e 0x5e410f817b00d6)) (q (w 0x1bc03a80790276 0x2a216dc13b02f6 0x18b45268617a00a 0xf1c00582b113c2) (w 0x1f1453b8a751552 0x1cc09d822305b6 0x11e2111c02b0712 0xb6e20083af061a))))) (q (q (q (q (w 0x19963e28a770015 0x4ec53a8aa903e1 0x430406a41f18c5a 0x2afc3aa832d0dd6) (w 0x1e2c81b8ec90ef2 0x386a196c6111312 0x2cb431d86eb9046 0xcb421c874912a6)) (q (w 0x26243c590370ef2 0x65406e432d8c22 0x2afc05887f50432 0x7044a983c70c4a) (w 0x203c40a8fa314ee 0x360452289330662 0xdfc1968429084e 0x1c346898911d2))) (q (q (w 0x1ac1c482d7077e 0x4ec0bc821f02f6 0x5ec037807500f2 0x3763c58c270276) (w 0x10e45648a450881 0x29d45548b2d09ca 0x1f1c3e28b4f14ee 0x194c235838901ba)) (q (w 0x1e2c61386111312 0xd547d2821881bb 0x2642b085310a5e 0x2ac55f80cb01a6) (w 0xdfc50482c915e6 0x10a430f90f50b46 0x8ac49988e912a6 0x1ac10f82370482)))) (q (q (q (w 0x262409d817b02f2 0x1f12196c0dd1452 0x28a4196844183e2 0x1cc111879901ba) (w 0x8a45c740dd8056 0x110477d42238886 0x1e640e289ab1366 0x4ec06e89bf0e5e)) (q (w 0x3eb206ec0730056 0x2c4d288210f9a 0x199477d432d8276 0xcb619689ec8edb) (w 0x26647d6813b0cc9 0xcb417b813b0eda 0x324c03980dd0056 0x15b4147432d81ba))) (q (q (w 0x1c316844d0b3a 0xe241e382b5077e 0x37403990b4851f 0x2cb23b6c2f70ccb) (w 0x40dc3a484390dd6 0x2464214861f0ef2 0x1e410f823711a6 0x256409d817b02f2)) (q (w 0x26643c484410c5a 0x1fa6397908c8eef 0x1fa43168def051d 0x29dc53a8aa9165a) (w 0x3eb43e387c5169e 0x374039813b0eee 0x1db4332832d0056 0xdac65389b2851f)))))) (q (q (q (q (q (w 0x26fc4d589bd0d36 0x374147898f00e6 0x141463d432d8056 0x974868867504f6) (w 0x170430884e5127a 0x342c63346658f12 0x2cfc2d082b1096e 0x2aa433289b30c5a)) (q (w 0xcb47d687c514ea 0x37414789bf131e 0x1ce015813b00e6 0x11143168a6521a5) (w 0x243a06ec89f1552 0xd94858428f8342 0x1cc147432d8802 0x2aa4532830686cb))) (q (q (w 0x1682183c62d113e 0x5141e3866580aa 0x2c4465f8bbe8edb 0xcf42b387f5096e) (w 0x307c0e781450562 0xefc003868d0016 0x1dde37884450712 0x3d0c0a2813f0f49)) (q (w 0x20845a788651622 0x200c48287771036 0x1d4c37b908f065a 0x1c5828a650f0a) (w 0x18b41c48909077e 0x3002196c2d7088a 0x1dde32d821f2076 0x4a448689030aaa)))) (q (q (q (w 0x2b9c459800b11de 0xcb446488c71046 0x18b41c483bf0b2a 0xcb648688fb1206) (w 0x1fa60058e7b183d 0x11143c2908f182d 0x4a481d8904900f 0x11dc0058d79043e)) (q (w 0x232441c88230f62 0xdac76788ef100e 0x1114486832d11ea 0xe241df859511f6) (w 0xbdc481862d11ee 0x1e64039802b06ca 0x312c25a402b86ca 0x1ce281852d0ac6))) (q (q (w 0x1ad4196c6b9149d 0x201e37f869c86cb 0x1c6439087491fd5 0x21e6298869c90b7) (w 0x140c03982b71c5e 0x1ce58586710862 0x22ce1288c1912a5 0x1642467cfa9123d)) (q (w 0x1c84391875500e6 0x19c45859097083a 0x1cdc12880738c22 0x23d64e689291296) (w 0x14b454dc01b19d5 0x164415b84af0d32 0x1c6439187570eaa 0x371c4f84ab78cf2))))) (q (q (q (q (w 0x3f3402f4af3923a 0x275c4a989890f76 0xecc0328ee680bf 0x254457bc6791d1e) (w 0x2bcc02f86bf13aa 0x3ebc3388ab70ef2 0x2a6a55bc6110cf2 0x12bc34c86950a6e)) (q (w 0x1d5c3aa8591056e 0x2a6e33c87190e46 0x2c165718c7f12a1 0x2bcc02f825104ce) (w 0x233c54d877907ee 0x19e47d78ab7043e 0x165447ac61111ea 0x189401580fd01e6))) (q (q (w 0x2a8a1b2c3650c76 0x187c5a385931302 0x2a8e2ca85c91303 0x2a8c3dd8fc12159) (w 0x25d449389490c3e 0x3cc31d83651396 0x3a6a1b2c02b01fa 0x1c8439287491c4a)) (q (w 0x326c1cc8e9a9547 0x138c28684330e06 0x1dd44bd832b1b8e 0x3af2219caa30ef2) (w 0x10e423187830e92 0x227c53a8aa90866 0xb1c156873d1226 0x2474499891f122e)))) (q (q (q (w 0x1c6445980728867 0x99c58289529167 0x19c410f88cf04a2 0x22cc3bc909707ee) (w 0x382c55148b38c22 0x233e3a48a751552 0x3f7c6ff84b11f99 0x227c39e898912a6)) (q (w 0x2a8e3928611119e 0x340c378856b032d 0x2aa429284f50efe 0x191c44f8f8914ea) (w 0x275c49f89d50e7a 0x1644551800713a2 0x1c8c3a487550ede 0x10c430887190e42))) (q (q (w 0x5c43d281d6832f 0x20e453a859d0272 0x275439e88a9113e 0x1c4e889d71386) (w 0x1cac2b4820f07ba 0x164410381e50e3a 0x139c28685150ca2 0x65c3ba897b09c6)) (q (w 0xfdc218841d056e 0x165445986611616 0x184407b80ff01fa 0x3f620cbc0f3135e) (w 0x1f1444f817d0e7a 0x12dc0a3869c83af 0x2c842d091010de2 0x99c0eb8a751552))))))) (q (q (q (q (q (w 0x1c643908073043e 0x75a039c13505ae 0x87c13385691d12 0x425c28686710b22) (w 0x1844039877512f6 0x14d434e4073826a 0x1c843aa86510a76 0x138c7f341478e32)) (q (w 0x107415b814712f6 0x1cc3308b0b0862 0x26bc219819703de 0x3f407985950cfa) (w 0xab40cb40738c22 0x3f451a89e31252 0x2bcc54d8778828f 0x65e30886791f5e))) (q (q (w 0x38ac25b86f115e9 0x191c82041d79d1e 0x29d455481d7127e 0x422c02f873d113e) (w 0x3ebc47a8a9b0ef2 0x51c0cb86110cf2 0xac07980fd00e6 0x184454d405f8b2a)) (q (w 0xba42b98f36840f 0x14dc1a38d490036 0x3a3c71589f10766 0x270a107c6790e6e) (w 0x17c10789d7055a 0x1dd4845841d056e 0x3ebc0cb82070ef2 0x165403981470cf2)))) (q (q (q (w 0x184401580fd01e6 0x1ce30b85a080bf 0x34d20a3c5730ca1 0x14342c88c9b0ad2) (w 0x75c30f877512f6 0x227c53a8aa9119e 0x249c39b82c70e7a 0x3cc02f89cb1452)) (q (w 0x17e1b2802b01fa 0x65e07e8e951265 0x300c84b872512c5 0x254c1288b0b0ce2) (w 0x18446ad89d71312 0x94417d9094841f 0x275c4c48953214e 0x3cc0cb820f219e))) (q (q (w 0xac31d86250c22 0xd966ad90ba841f 0x13cc00d801f0945 0x4252219c4b3095e) (w 0x1f1230bc61104a2 0x254c09a8ca108da 0x1ec17d82cd0c2e 0x26244f689a5214e)) (q (w 0x65c1b290cf13ae 0x7c2538590832f 0x13cc00d80151c5e 0xac107819686cb) (w 0x5cc0368390832f 0x28a2036c0f701fe 0x17e02f8197219a 0x438a0cbc6bf1261))))) (q (q (w 0x83e39e889f0746 0x293c1d182430605 0x18b410789d713da 0x65c499420f80be) (w 0x435c142879c8c2f 0x1c8c395856912c6 0x3f8a330c61f168e 0x172433048b3859a)) (q (w 0x194c07985951ab6 0x254247ac73d113e 0xab447a89f18d7e 0x438c07e861720e2) (w 0x2a8e5738c2291eb 0x330c6611301 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(3,1491011),(4,74356907868128918665355417),(5,1396151622304178198),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,9335092931777203462164),(33,77681453790995008613195909),(35,76170776127303093832450181),(47,2854839792377997333215814825598937584370098201),(48,117661570228367),(52,59847953106111429574983815),(54,53171412006145085557749891014764699657),(57,115465034386566283214381078),(59,34155733495824480477544465),(70,11437373174605322559513),(71,1121523314164293729),(73,386605299501656585157741767432309592686596),(77,42041521148061108579830053115740192822),(81,389300641935207681905832873525591345864708),(82,14020088513050473963580),(84,14094852763866106617878),(91,74357461319992923332534415),(93,299612320325443395514253123604),(95,1008912431551160473),(96,74961924081164407383777400),(110,13909885416423077453879),(112,9076798002144061571207),(118,118761350340756),(119,19647332235249081641074710),(134,968373436358566035),(143,76472970819336187778670725),(163,1004420378809450654),(181,945889561694426729069674815510),(186,15532302638996890222600),(195,711654512695975969),(203,10469974044),(204,69821590838674304390135830),(205,389300641935232441916208542080267184160785),(208,10201538584),(209,62870599741582824055120008),(210,1270082716897075218),(216,75564874335441879278280851),(217,76473782489603824617029693),(218,837758051981418645),(219,11806353092076256960529),(224,8376887734489120844798876685746180),(226,139104933036257),(227,96718529974004235548991509),(230,11806335077677747380245),(231,1396163717401862163),(234,4685712042733213241308862319427609),(235,945889561695034767802505085015),(236,14905446626656480772125),(237,125358352932996),(239,136904298922177),(248,15238050989730165088281),(252,5760439563852157033776580529463316),(253,14020088513050473668653),(254,436884902009806879),(256,77380587521266241387331744),(257,7969880736940317376645),(259,5132071145447509583114823196287124),(260,127005875314851),(262,29319919527921814218211350),(263,2854839792377997333215815453040437669627600921),(266,68010268423848631332905102),(270,9076761960700511019160),(273,26296534923593984560586777),(314,636375536251859229494211821730),(316,1031448573509214404),(317,9445746396616225054880),(318,1441187618913255455),(319,544968543817842724),(320,218259904036963),(327,16644243480),(330,11363649248705133297709),(331,51177428023221085793878941840464576518),(332,10773348923201055662084),(341,810742502202318980),(342,544983388029968409),(343,1026919682631049348),(347,1040433780048076967),(350,10847144907794660253702),(361,819750800968704134),(362,1035927981531652230),(365,96725429056282854917668884),(367,1855536378965319712),(369,9335178530961348853917),(377,544953148775759880),(379,139104932913377),(380,1806001728584532012),(385,1855545175393943584),(386,1071983720276615343),(387,13909885416423077429303),(388,102266259734690),(393,122113314206249757130006560),(397,128452353101016640017170444),(404,67103500276667713489936531),(406,16643915877),(413,138554371571901),(416,1139536611954204808),(417,860289795288826018),(421,9076662876011016405140),(432,1000289707808124493122297569312),(434,8412706209390170570900),(436,548888),(438,1724911646188912676),(446,869296994543485073),(448,864788446912512165),(450,864796143695265936),(456,53171412006145085557749886066492489732),(463,1261030437799796758),(465,15238051037014668353623),(472,10330415389651463372805),(473,8523413693229625057414),(480,1071983717189468310),(481,124830113815955903930097689),(486,1031445275443626117),(487,544953148775776276),(488,1400686561704026167),(489,104465886920854),(493,2892057),(495,6641535013599545688116),(497,968378385771675798),(498,126035017979635242799349786),(504,17181909145),(506,1387141674538803220),(520,307041168638461097597651427356),(524,8781690634858510205062),(525,1139514621721690274),(527,139103322169540),(533,125909249327237),(534,9335065917328211648672),(537,125908712800453),(538,9298023808193998979227),(541,14905446628856175190060),(544,10368110554270843461657),(548,8523220013702475161687),(551,210013029621791),(560,860288145685758111),(562,591805161882311353947127013526),(563,58337607564905675761115289),(566,124830114095222513684111382),(567,26296534901074886576562205),(573,36876406926330942429200416),(575,42041521157971883039367104400158097430),(576,4169256927621164466193),(580,116010624778388),(588,1031423831812808851),(589,3800466176181140906025),(592,224307217989731),(593,887298196832829572),(594,896305396087570564),(595,950348591616016516),(596,124804368744580),(598,1459221259950268420),(602,125358017388676),(607,12618036870511105556559),(610,74357129229057803783684231),(613,1711436585126035516),(614,126457663250566),(615,120960775782483),(616,77379554359464781218594973),(619,29319919505392267518197769),(622,9076798003793396162695),(623,15680241429891399680048),(624,15053020595190753755202),(626,1720563079982800927),(628,932334193106534532),(630,435612610616322763330503279049835930656788),(631,986377388634980484),(632,1801492083522560018),(633,119860593524899),(635,1585320401457225760),(638,14020088513049064480837),(640,128452353245149422426816524),(642,1153060607324987597),(644,67707446749699107198189704),(649,3914970570949589667401711255453828),(655,76473081517817778801025186),(658,227056735150159),(660,6235715653377287422097),(661,128452427041132916653998094),(680,123314603042287727034376258),(681,12987070831176427241489),(690,15034097808),(691,130857387475110),(695,563017031751532604),(701,9335052421375286550675),(702,16912810108),(721,8117414157133750182035),(725,999917878962077846),(728,11363464594523139842073),(735,7748727293939270622022410609287230),(744,10330307299411780313096),(745,11806208974138261053457),(746,571986333230560039126578921497),(747,945892588104166464654378917920),(748,124826092304153396034289690),(754,136904298733721),(778,9335169517714511872120),(779,16644276252),(795,1540281106178498585),(806,554661822473859659052858130574),(807,2398346975800010866710),(816,562189010581277082260196719928483504726103),(817,1040457420823257257),(818,12617996332613679366151),(827,16913375373),(829,9076770979996205965462),(840,28412966863738020437475350),(843,125358822563987),(845,16980582625),(848,16711999713),(849,15301738599),(850,15906668685),(851,136901345706137),(855,1139536614974202029),(862,126459138850857),(869,227056332455986),(871,1585329197751697495),(872,1157563659411202240),(873,4058720593213074628633),(874,138555311210682),(881,13429734148748914294828),(885,170982246170686),(886,130307430383788),(887,138554371571884),(892,1720442134777831503),(893,33551491928950896100589612),(894,13503521126143398363182),(896,16040902862),(897,16040706222),(900,1585320401323090000),(902,571986031110001813932322513032),(907,9445872513349314085012),(927,1261025489527685137),(929,1139547611432943809),(940,1121500773102297238),(946,15790975927630359339028),(947,14020088505352482988085),(949,75264155684703895750516887),(950,103374594981762691779411975),(955,2157940066562839418460546124971561884223468247303739539480),(971,1751936540138848260),(972,139104932913345),(973,1769950938648330244),(974,5132068668962635871980456785469597),(975,1540278906014556182),(976,2040023),(977,1751958533056086060),(978,1823994134176776196),(979,1842008532686258180),(980,118759403888787),(981,29319919505397767626555414),(982,4612100397425888780319),(983,16711999703),(984,3547445),(985,16712122521),(986,1135044010799005888),(987,3318029),(988,4058720597062372016160),(989,127008962322565),(990,1769972931565568044),(993,1265541735216627734),(996,10469318684),(998,3514649),(999,3547417),(1000,3219739),(1002,11806353092076257116189),(1003,16711999641),(1004,8191327264457945768071),(1005,3514653),(1006,3547421),(1007,262463237744553761983627837444),(1008,3547423),(1010,3318049),(1011,3350817),(1012,6288274916705936061431373906690088),(1013,3219749),(1014,3252517),(1015,51177306242105847302383458256748167174),(1017,3252519),(1018,252559716987521837668862312452),(1019,945889561694859127416836333655),(1020,3481897),(1021,262472305979671133941301526556),(1022,14794766178158820032578),(1023,117661570228391),(1024,14942340130748496445506),(1025,1819512527466643500),(1026,1842030525603495980),(1027,74357461319989076585472166),(1030,123616797346970017514979344),(1032,15385147558008749203476),(1033,3121461),(1035,51177427936563469212387987540404125700),(1036,62870636653085369849487502),(1038,3449143),(1041,3547447),(1042,77378373745327714468077713),(1043,11363649248705133256724),(1046,3350847),(1047,138003474841748),(1052,3547457),(1053,3252549),(1054,864771401797632064),(1056,8412706204991989383300),(1057,3481929),(1058,3514697),(1059,3318109),(1060,2271904730338006202848682145497134),(1061,14610298737421724516418),(1062,1878068121400131634),(1063,1040424433662099591),(1064,1134987379439861884),(1065,80273342496880),(1066,963850593599782998),(1067,819735405523927094),(1068,1035908187637710950),(1069,1720513061868322878),(1070,554659403773521579766935830664),(1072,537325523583176502069211308166),(1073,14093875475599671697463),(1074,3514711),(1076,1008886589873487968),(1077,9445800424966601416864),(1078,12876304794493026664514),(1079,810728206269186100),(1080,1040435979809554582),(1084,74357461319990176701268134),(1085,100067639189659),(1087,3579060207452061687830),(1088,557135889458790364289495687303),(1092,14610325770565971460142),(1093,999917878961578119),(1096,3481969),(1097,7084373967159050666048),(1098,1860053722890649650),(1099,940903648829938181982963867708),(1100,419245489656340322211106346149969527996422),(1101,8523409190731656716435),(1102,1117012568181407864),(1105,3121529),(1106,3449113),(1109,7268841412844082880644),(1110,9150409303414520447096),(1112,1715933586945458268),(1113,5192923326018621713372723643957405),(1118,1126035161940942995),(1119,1040455772025577638),(1127,124830852181167594860691543),(1128,76171477229694630099386528),(1133,1040432130579267720),(1144,7969961801184122708116),(1146,23112760247152332106032478826508352643934420410389),(1150,136904097587350),(1151,1040455772025577641),(1157,972883632921452694),(1162,7969754636150751002757),(1168,74356907723996135383269511),(1169,120960708944025),(1175,824250001945468991),(1179,1387212592636117028),(1180,711649014467035166),(1185,69822218352273219801628804),(1186,689133764974657566),(1195,139103322169492),(1197,5111776354931606614421562975297691),(1199,1121527164602957921),(1201,1040432131183337631),(1203,1720442135247593559),(1204,1724912745834758166),(1205,1031424932129874068),(1206,562997785868541983),(1207,9224493560170953719986),(1209,972895730301067399),(1211,7969961822626344386713),(1212,66498889887485050399801476),(1213,9445872513899271258316),(1214,1720443784515035223),(1215,9335065917328345809041),(1217,4612194975767178092576),(1219,7564052382712339865754),(1221,14942159953224739758086),(1230,126459139391528),(1232,19647258394216945212882952),(1239,9445872501804441993364),(1245,115767265224433358701256726),(1250,16711606425),(1251,1396163716932083743),(1257,14130629346659406372886),(1261,15238051037014467027031),(1262,99516809379987),(1268,4612109404625479065625),(1272,10604191774),(1273,210014103625815),(1275,544971293200973856),(1276,9076798003793396162710),(1278,544971292596756509),(1279,1031448574045749397),(1280,8523409190178344132761),(1282,119998505593084561080893444),(1284,1116972980930379896),(1285,96718677692073663508422681),(1286,11437373174605322559519),(1291,11363649245956354228265),(1298,36876037964422370969444377),(1304,1400688211173105726),(1309,126457663250575),(1314,1387212592636117012),(1316,125359358943328),(1318,12618009843414642122777),(1322,19647258425752038611853334),(1323,1540287703718486098),(1324,626473226892776309469433274421),(1325,968378385771700374),(1326,76472675473262179528188052),(1327,210015110283326),(1328,1720443783440949279),(1329,6383316631413488566420),(1330,210013029818430),(1331,131406002446470),(1332,28412966809682178847457300),(1333,28412966809682178847457288),(1334,4612122917624860950560),(1335,108313439240333),(1336,1396146124611641369),(1337,869294245831483545),(1338,3383639),(1339,3383607),(1340,18740379584583234373206036),(1341,1720443783642275871),(1342,3416445),(1343,3121505),(1344,37783433354953239219109968),(1345,37783433354953239219109920),(1346,37783433323428041827393568),(1347,77380587498735597725696160),(1348,130857387319462),(1349,10330568524683647590420),(1350,1720442135448969278),(1351,544759509646406076895413289100),(1352,8302007716801951219860),(1353,3468379716618840866835),(1354,1589822349669490710),(1355,1544786353395785750),(1356,74959046136860937992806449),(1357,5132071145447509560596825059434644),(1358,1540282755446104086),(1359,92369446641692),(1360,138003475005588),(1361,1932106369059242016),(1362,1396149973036736534),(1363,26296424243129542303277076),(1364,3383679),(1365,4612235516961863745596),(1366,4612122919272450531357),(1367,4612100397426224365599),(1368,703187724824897537175839735820),(1369,1107986124788383891),(1370,11363568183911840456729),(1372,9076838540038198575238),(1373,1139547610425327680),(1374,8302007698110253547656),(1375,869299742987010207),(1376,7969862721992052097160),(1377,1139534415280095428),(1378,6752269527285920596103),(1379,1013430876531761305),(1380,9150310206077084893214),(1381,140754468380829),(1382,869283249036984350),(1383,65287639638491247896166430),(1384,6567757048903082606739),(1385,3137889),(1386,1724931989905735712),(1387,227057339187262),(1388,4501428928088392564768),(1389,1855536379099480096),(1390,100615985537171),(1391,1400652473018236948),(1392,227065191153758),(1393,544971293066657824),(1394,29319919527919614859722784),(1395,3514721),(1396,29319845686888028388589600),(1397,1445708813008764960),(1398,2629941),(1399,210015110414430),(1400,9076811512392851906713),(1403,571997517344336864187602174111),(1404,71637267518359673010102420),(1405,210015110414398),(1406,12617996332616565071879),(1407,29319919473864323226796064),(1408,139103322169477),(1409,16711876823),(1411,1720443783441031223),(1412,3137857),(1413,633901773084911518938060529812),(1414,2531449),(1415,544971293200875552),(1416,11363649242107861958661),(1417,869283249036443676),(1418,1040432131183288470),(1420,135802303979668),(1421,869296994543542434),(1422,544965795038658580),(1423,1441187618577842208),(1425,1040435979809603753),(1426,1387138925356941332),(1427,16711876791),(1428,139102717714579),(1429,262470492037476332793191841836),(1430,11437373172956055117849),(1431,1153060606586691772),(1432,103366241001619),(1433,12617949331),(1434,12215189558),(1435,9445872513898734166197),(1436,3088693),(1437,120960776331412),(1438,7708078289670807604500906595754034),(1439,15237433991081509568534),(1440,77380587498732848208527522),(1441,1265564827444183072),(1442,29319919473864323361013792),(1443,1139529467074683028),(1444,103366375415956),(1445,139104932602039),(1446,105015844151461),(1447,3416373),(1448,125354527105048),(1449,62870046267194771252543621),(1450,1071983718196240553),(1451,1540287703248216083),(1453,990910678431998085),(1454,279804976653788186213557207060),(1455,869294245496037512),(1456,11342733448),(1457,1724914395572043808),(1459,68010047053911997807755400),(1460,1855516035382657044),(1462,12617996332616565071891),(1463,8302007728899599098006),(1464,210013231210558),(1465,116010759012502),(1467,9335052421375286984858),(1468,1040428282288341127),(1469,77379554490087314904318097),(1470,122113314174702019414425632),(1471,14094852755069543628822),(1472,1860038328989499414),(1473,1589822351347269654),(1474,869290946692694152),(1475,125356540370998),(1477,968374537145335958),(1478,118208439959606),(1480,37783433305389451108917273),(1481,262472003526792244406432153644),(1482,1391681012522254396),(1483,37783433282875301464145940),(1484,136904097587335),(1485,2398346975800010735636),(1486,1711436584387518493),(1487,15302574166),(1488,16711868569),(1489,208915598639164),(1490,208915598770236),(1491,208923115102268),(1492,3121463),(1493,1396151622304153638),(1494,118761349423125),(1495,1855518784765788192),(1496,869298093920936096),(1497,2398346975799809458208),(1498,4612100385331395133472),(1499,7969714102104837128325),(1500,136904701182038),(1501,1400688211777126460),(1502,824251651548455047),(1503,1540284404713799750),(1504,99517749035161),(1506,711652310518341665),(1507,1069683560863718296341002321942),(1508,1139547607002775604),(1509,3449175),(1510,3137879),(1511,972885831676248197),(1512,16711999704),(1513,1441205211434975263),(1514,3449161),(1515,3137847),(1516,1387177408666705956),(1517,5829855722268025618455),(1518,92369178206232),(1519,77682818994189795553878185),(1520,15302393920),(1521,1135033015347019972),(1522,1135037411916849288),(1523,136904701567129),(1524,66499000599473590939918484),(1525,210564866080828),(1526,1589839396126556220),(1527,37783433305410893599178784),(1528,1135033015347019909),(1529,1387141674270367780),(1530,100617461989524),(1531,792726454156796037),(1532,1139531116677685405),(1533,972865490711134229),(1534,1540287703248683030),(1535,1396149973036736550),(1537,1139514621251829917),(1538,4501442454832206561312),(1539,10201374744),(1540,74355690229871275607793812),(1541,896315842521899142),(1542,4612122918174146879519),(1543,1585329197751713884),(1544,2810167),(1545,19647332235247982129479712),(1546,945863570601529265620656586846),(1549,93702598165064096694992915),(1550,208915598770268),(1551,1396151622304178214),(1552,7969808679346279424133),(1553,1585329197751713824),(1554,136354744500320),(1555,17181909223),(1556,1589806406750928928),(1557,29319919527907518889558048),(1558,37783433305411991298629661),(1559,19647332235247982129446932),(1560,1585329197751697440),(1561,12987016787981905698841),(1562,37783433305411993916112928),(1563,1544788004811014176),(1564,14020088513050473963612),(1565,17181909207),(1566,37783433354935644885319712),(1567,37783433354935644281241632),(1568,122060220588185),(1569,117659019386966),(1570,14362001449),(1571,14362673238),(1572,1013416029299310728),(1573,1013429776952729733),(1574,98967321714740),(1575,1108009767241474203),(1576,14020088513050473570349),(1577,105564391481408),(1578,262470492037476332790507159556),(1579,4612194962023282827317),(1580,1139540463197888669),(1581,9445602257235269116061),(1582,99140034721629315506159624),(1583,12987016787982039646225),(1584,1787965337157812228),(1585,1589788262325731348),(1586,1153027620096827559),(1588,15302197361),(1589,1867944),(1590,4503148070054836992469201363058833),(1591,10330613552982870114321),(1592,117658348167263),(1594,1031427681043259561),(1595,9445872513898734256301),(1596,756658069148213257),(1597,981897982156111924),(1598,12080021545),(1600,66497856896837421320347788),(1601,1031427681043259565),(1602,1783483730447679532),(1603,1711436585126035539),(1604,1867817),(1605,869298644079460514),(1606,75566055071195379098968221),(1607,2531609),(1608,15302197360),(1609,12886278208),(1610,8264857501485405077600),(1611,99517749108884),(1612,125357211394112),(1613,124809335308436),(1614,139104933036225),(1615,125356540305462),(1617,810733703222796349),(1618,125356406087732),(1620,1540298698834763846),(1621,168797668150216573936684183442075429158916),(1622,16912449657),(1623,66497856775238581711151237),(1624,12987219449965137100830),(1625,4169256928720676110353),(1626,29319845686869884097691656),(1627,1139536614974136484),(1628,864776896871931929),(1629,138553766936689),(1630,5030515483387044213317892521074713),(1632,15301812336),(1633,1867897),(1634,17181909217),(1636,12987070831177568067609),(1637,16711950529),(1638,26297162157928486959104025),(1640,140754200477849),(1641,19647332212727234408218646),(1642,68727597662268),(1643,4612100385331260874784),(1644,7121298999746992791697),(1645,19949194611137382822494212),(1646,125909249663140),(1647,1013428127618293917),(1648,1445673074249875476),(1649,19647332181193240051105812),(1650,14647012062339038109700),(1651,69823657410009289765077124),(1652,6715326459403781218327),(1653,117661570228358),(1654,8744621485983115149468),(1655,1261025489527668741),(1656,1261037034869563397),(1657,3456759802610970293228846808983953707041439748),(1658,1396146124611698710),(1659,118761685811348),(1660,11806479192864883712025),(1662,1585329197751197713),(1663,136904298913985),(1664,9445602249538486378641),(1665,56826646987983072070380302455355416580),(1666,1720442135448969310),(1667,140754200477921),(1668,105565935476894),(1669,1121523316177813670),(1670,963857191877664901),(1671,74357239914028594649227462),(1672,614085362838499057492575682680),(1673,869298643609600157),(1674,950367834143244420),(1675,74356280534697629862477956),(1676,16040648878),(1677,66497856833789775383339156),(1678,262470492037476332793527459884),(1679,2150175605558518084890695901233196),(1680,1720443782971187231),(1681,77378373722804218773110941),(1682,9445746394416664543327),(1683,118209782243481),(1684,77379554476576516559077533),(1686,17613609726801645310645872814238875652),(1687,1139510222534189209),(1688,1441187618913247257),(1689,9445872497404247711892),(1691,1711436584052072501),(1692,119305065381912),(1693,1697908742404325398),(1694,1139548159779283132),(1695,77378373745326065200660625),(1697,1108009218291196054),(1698,5131994375935777747448446611333268),(1699,117655261208647),(1700,1108012517093875847),(1701,76472859994752709356159124),(1702,972892981387763865),(1703,1031448570488758405),(1704,124807187701924),(1705,68915856128044663374594180),(1706,124806717800596),(1707,118210654806169),(1708,136903761199128),(1709,15302197369),(1710,1040432131183132807),(1711,10330469431197724491796),(1712,4462608014484280901109552730267796),(1713,9298023808193663434908),(1714,1031423832416747653),(1715,614092615175764979025311727736),(1716,12987070831177568362525),(1717,1040435979809628310),(1718,999917878961954963),(1719,37782141889192951520952351),(1720,14094420458438885359667),(1721,9445602261084432236694),(1722,9445872497403912102053),(1723,136904298733751),(1726,1121500773102297223),(1727,1139534415280095380),(1728,1139516821281816738),(1729,972892978166177925),(1730,1112507865954984069),(1731,869295344537821334),(1732,7969817686545936883860),(1733,1720443782971269151),(1734,7896021713497137275014),(1735,125355601207437),(1736,17181909175),(1737,6752319063033396625460),(1738,96768366002309),(1739,77380587377132908953485472),(1741,1013428677173084308),(1742,633901773084789917900367741088),(1743,68916889154720540321357977),(1744,76472970819353782246613160),(1745,77379554481079565961142425),(1746,869298093987987519),(1747,7121262956098378498064),(1748,8412697201091672653972),(1749,1396149973036507155),(1750,1585320401255530525),(1752,77380587498728999716487330),(1753,1153060608667033757),(1754,8744747577974843482260),(1755,108313439338637),(1756,1720435537305067551),(1757,74357461301979076927676551),(1758,9076770979996205637767),(1759,1139529467074879645),(1760,9150589481488032718968),(1761,968389931113570457),(1762,1720545485649223727),(1764,67103020661321796974485639),(1765,869283249304879120),(1766,140754200355032),(1767,154489571754046),(1768,1387190602873348146),(1769,208924121587772),(1770,1711436585461653564),(1771,1711436585461653596),(1772,9150553421901131186296),(1773,210014908588079),(1774,210013029539887),(1775,1139542110049312935),(1776,1396146124343336982),(1777,1139516820879220884),(1778,9076838540038265684103),(1779,119687567288490562035482690),(1780,1139516820879220900),(1781,1040455773166313607),(1782,77380587498732848476881044),(1783,25636462686),(1784,210013029621815),(1785,210013029670971),(1786,120960709066900),(1787,14094897806459651350560),(1788,1441220604597854240),(1789,792726454291079303),(1790,16040706225),(1792,1585320401322639391),(1793,1441187618108071968),(1795,9297974246605583335548),(1796,65893578449967793822720146),(1798,74356870862035935812698271),(1799,1720442134375030846),(1800,210014103388219),(1801,12987016787982039588881),(1802,136354743648297),(1803,554009278781251606),(1804,119687567288493311217205314),(1806,13503521126143398363185),(1808,614083549412826601206813065336),(1809,1117012568180719693),(1811,1400688210098970655),(1812,1026939476390346884),(1814,4612122919274463854624),(1815,1026940575633998021),(1816,557138307421240675575851663511),(1817,14942340134597927993410),(1818,14610298741271156064322),(1819,136903963369620),(1820,123159329734855),(1821,117661570228361),(1822,12617949347),(1823,1265564827913945120),(1824,29319919473846178935898120),(1825,8523395679381877997718),(1826,99515802632220),(1827,869294244891959444),(1828,1031427681311695017),(1830,1108016365720846471),(1831,15237433991081509568537),(1832,1040435979809603750),(1833,4501501003276764282912),(1834,36876406926330942429298720),(1835,66498484090639526938181777),(1836,62870636662092569238446220),(1837,53198639737299335484866695),(1838,7895918079571503816727),(1839,16040730798),(1840,972865490711109768),(1841,130307430326404),(1842,37783101291024869933637685),(1844,1720443784716410942),(1845,9150566960191495512184),(1846,309519165997544756919495245870),(1847,1013416029299212421),(1848,14020088513050138124341),(1849,58337681405932862709162129),(1850,981886983952621719),(1851,1585320401456857105),(1852,1585320401456799761),(1854,515044718053547161499015979150),(1855,15827545123067422515222),(1856,1139547610023387289),(1857,1139534415279980692),(1858,8707894651362471149736),(1859,609136020865042665328319053961),(1861,29319919527919614859411478),(1862,14056855885013754445856),(1863,1040457421293019305),(1864,1540298698834763798),(1865,972865490711019653),(1866,92369446707228),(1867,37782510954696409440813088),(1868,8276094665860639745236720700375072),(1870,129757741858853),(1871,74357424381469331744276614),(1872,972864940955279495),(1873,972865490711117959),(1875,1031432078955454612),(1876,9335178527112722612397),(1877,51180409859335620773749431000971517972),(1878,126045163959114853190877234),(1879,12986944724889504325663),(1880,129757876101284),(1881,5903665252851260727429),(1882,129757876101316),(1883,1108004270018969750),(1884,9187519006128649724039),(1885,1540287703718486038),(1887,1121527164602982497),(1888,6235720159176139391109),(1890,123709823836308),(1891,12617996332616565317651),(1892,1153060608667295932),(1893,118207768846472),(1894,4612122917624860639254),(1896,15089828501747556081668),(1897,3088695),(1899,139102650605721),(1900,544969643463712790),(1901,9224480049372071608498),(1902,1387141674270367764),(1903,1396151622304153622),(1904,9445746397715199426717),(1905,1130525566757953671),(1906,120960776290437),(1908,76472860125378542650794137),(1910,887312492832915590),(1911,7932820615056929751176),(1912,3579082729299630088217),(1913,12654903331561725681686),(1914,10330415389651731947542),(1915,1884281),(1916,563016480183558199),(1918,16980025501),(1919,968373436022988947),(1920,7748497031952146771630088902131764),(1921,120960775782547),(1922,846776247426293908),(1923,15237433991081979469849),(1924,3375225),(1925,1860043277261791294),(1926,1391648023146627120),(1927,855784545655709831),(1928,11806353092076122857501),(1929,11806353092075787296797),(1930,544971293066715168),(1931,9335047858390890127381),(1932,127008962543780),(1934,9335178524913699397813),(1935,10330415389101976133654),(1936,1441187618913443888),(1937,11806353092076257017881),(1938,1585320401456848913),(1939,4990022473165680938140083596443780),(1940,8523368657784919343254),(1941,1031448574247501957),(1942,7969862721992052097172),(1943,1153060608667254995),(1944,9445872513898734166173),(1945,1387207095547764772),(1948,1139548160517439645),(1949,15385147558008279416877),(1950,1950091627557437460),(1951,13909236889828251287559),(1952,14094852756718811070486),(1953,115465033783040500491018262),(1954,135802303979684),(1955,1720443784716410974),(1956,11806479219254303899693),(1957,126035017979635242799374362),(1958,262474118076930293647676858374),(1959,1819512527936544812),(1960,1031445275443699845),(1962,66498188942734347585355909),(1963,1585388572453380183),(1964,2251609936497483573855380341899308),(1965,6936696433977169444957),(1966,103374594995273491332653087),(1967,1072075721353374567144484126761),(1969,9335160512157745709152),(1971,210015110160455),(1972,14020088513049668321325),(1973,869283245211238428),(1974,1720442135247331383),(1975,1711473419906539573),(1976,1387176309222187044),(1977,9076838540037124972679),(1978,9076667379610442629270),(1979,11363487112520941248532),(1980,15053097165180512075842),(1981,1720437186371239983),(1983,9334903781686459678748),(1984,14610298723676822274079),(1986,51177427936563469212387985891740778502),(1987,15089733919010300411908),(1988,981897982156128310),(1989,725166958697775132),(1990,1540340479806816278),(1991,13909236889828251312135),(1992,869295345544487036),(1993,4645149700917404220868956718833800),(1994,14905446628856040955950),(1996,8523287580895186591903),(1997,725163654659670032),(1998,1040457421158785193),(1999,139100368904339),(2000,53199193144132843315757192),(2003,5131994375935408803559223275454609),(2005,1013398437112578076),(2006,10330568524684251570196),(2008,5829873736664723169303),(2009,1040432130579153043),(2010,869299743725289634),(2011,127005875314838),(2012,10847144917140509089798),(2013,6235720160275651002503),(2014,1076462577402609826),(2015,77379554359467529997664415),(2016,8264965591174996852832),(2019,11363685274753373192237),(2020,14094753691269427855407),(2021,8302007711304795758740),(2024,122406949266701350246432772),(2026,7896134314484145922214),(2027,1139536614974136489),(2028,1116971880478351369),(2029,9150301217023463555192),(2030,9150598490336890331256),(2031,9150598493085333971064),(2032,9150233644883486449689),(2033,77380587539282836839481501),(2034,7121298999746992775313),(2036,716156463525953590),(2038,1040427732532756625),(2039,136350717116517),(2040,1002799137054100239357063610372),(2041,10201391128),(2042,9076838540038198575241),(2043,1720442132025958439),(2044,28412155107918484695408660),(2045,8227810854660999667737),(2046,6235688627930359955568),(2047,5866753749204746666096),(2048,1261021641035644935),(2049,1261055726097432583),(2050,127004733988935),(2051,1121523313090568342),(2052,940872213290266487855325290545),(2054,75264155698214694632628375),(2055,135805055565988),(2056,76171071383307859187179668),(2058,12987016787981905371153),(2059,8523220018653901873302),(2062,66499000473372251483439244),(2063,68915413338628502156787877),(2064,9187519004480455884934),(2065,77378373754336008804220956),(2067,4169401061503622692881),(2070,15436283928),(2071,12987016787982039916561),(2072,7084265880767993774144),(2073,14094443012725268029534),(2074,1153058408837726304),(2075,5192923322692747408753945948192913),(2078,1000352269977598010409617891360),(2079,77380587377132908483698833),(2081,1950091627557322772),(2082,126456723021888),(2083,12080439348),(2084,6862963503626974257287),(2085,2292187139941215097370564656316460),(2086,16643981413),(2087,16644866168),(2088,9076838540037124710535),(2089,1040435980078080166),(2090,869296994006646920),(2091,98967321780276),(2092,76473081517817778801025136),(2093,8523265059048020844680),(2094,9445602261084432228505),(2095,16643981415),(2096,1040457420286337199),(2097,1108012517094178982),(2098,76473782489603825087250604),(2099,1117018059967438951),(2100,136354877866025),(2101,16643981353),(2102,136354877866097),(2103,126456723087424),(2104,12885893184),(2105,136352327270441),(2106,16644571200),(2107,9445872513898667016349),(2108,702645111263600673),(2109,8264843959344669401113),(2112,1035951067181613097),(2113,71635791567149200395419796),(2114,8523220015354494574742),(2115,7969817686545936883848),(2116,144290691023950803611259243151416832868356),(2117,9445872513899338244253),(2120,75264081699513687138377782),(2121,75264155477481682472017972),(2123,9445872513899271258321),(2124,136354743648369),(2125,15033172009),(2127,15435956265),(2128,1884201),(2129,126455112409128),(2132,29319919473864323226796049),(2133,11363464594523139973161),(2134,5192923326018621713372723308388502),(2135,28412155116929533650272276),(2136,2398346975800010866708),(2137,136350717116529),(2138,16644374648),(2139,1130507972356915350),(2140,29319661219429147404869652),(2142,77379554490089513927573649),(2143,5192910944804508034723052925460600),(2145,1042470337879146586326182313991),(2146,97019507005258390101475335),(2147,15089945617330784911409),(2148,9334867748498441519252),(2149,544753163818933820264635596944),(2150,123156577591392),(2151,1376377),(2154,124807321936022),(2156,15436906617),(2160,15033376864),(2161,12214804534),(2162,12080586804),(2165,135252212474006),(2167,1720480069204189231),(2168,1720442135448657967),(2169,1040432130780553366),(2170,8117414157133615865989),(2172,512564606734553706001419346056),(2173,1139536614974398628),(2176,14094852751219776282646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de4094843121e5 0x19824c0c8cf08da 0x198632985950b92 0x1b41898fd102f9) (w 0x3dc07f88310f8a 0x254c09a9100956f 0x2adc53a8aa90cc2 0x27b452789a50486)) (q (w 0x23d44eb8a47140e 0x83c07e80f30c2e 0x326a02fc05f0056 0x5c41c8420f8956) (w 0x198607b80ff0272 0x20ba47ac0fd032d 0x7b404e82e3096a 0x300c6a2811f15f2))) (q (q (w 0x2bdc661409d84a2 0x189447a82510b2a 0xb1c0b88072823f 0x5f402785a080e7) (w 0x3dc07f86610f4a 0x20e41898a750f9e 0x227c5548def1152 0x127c2cd42e38e7a)) (q (w 0x148c444449d893a 0x127e2d080a9140a 0x1e941c382951005 0x127c0948139202e) (w 0x75c519809d0662 0x37cc03982e3130a 0x184407b80ff0d1a 0x2aa46f788a90f62)))) (q (q (q (w 0x227c53a80f3093a 0x75c64c40738e7a 0x47c039809d93d6 0x1cf444f8aa914ea) (w 0x1941e9407391ea 0xb8e31d89f0823f 0x25440eb86b51295 0x227c53a8aa9055a)) (q (w 0x2aa453a809d0e7a 0x1cc171873d113e 0xac02f879521c6 0x94457b909880e7) (w 0x1654312863b12a6 0x27607e8933149e 0x197c32084330b25 0x3a3c57b83b3098e))) (q (q (w 0x1654128904f0cf2 0x3cc07e89330c22 0x1bc25e8a6a83af 0x29d4554910085c7) (w 0xb8c3d283131062 0x75c4a981350452 0x281c4f68a4f013a 0x3fc03989d7148e)) (q (w 0x17c3ca802b01ee 0x1ce86790b480bf 0x17245a3405f80be 0x4d431d846c813b) (w 0x8746cb8f6b03af 0x197e2ca8737058e 0x1de458586e7040d 0x187c103cc5904d2))))) (q (q (q (q (w 0x197c48e89cb1efe 0x227c867846b0b2a 0x9a4543465f8e7a 0x3f4079865e9113) (w 0x3ec232fc05f0056 0x23d63fb846d08ba 0x187c3bc87230139 0xe8c48e8f7f156f)) (q (w 0x2bce329846b0b2a 0x3a5255bc429156d 0x2adc39e889f15e6 0x3cc2ca865f0ca6) (w 0x197e02f802b01fa 0x36d45378fb5206d 0x172255bc42903da 0x16445a38ab704d2))) (q (q (w 0x187c6d987790e46 0x275c4c489330852 0x3f407985950cbe 0x361a32fc05f0056) (w 0x75c4a44ab79ac2 0x43344ba82c7156e 0x272c49384290c3e 0x1e2c01580fd01e6)) (q (w 0x1cf444f805f0cbe 0x29d416388f483af 0x247474a862d1552 0x23d639e889f01fa) (w 0x3ce47da84831b69 0xb1c467821d0fee 0x18b45548a750b2a 0x433c39b861f0852)))) (q (q (q (w 0x438c39e889f01e6 0x197c01581d711ea 0x4d423f41d780be 0x28a40608cbd12a6) (w 0x16742b4809c8183 0x42ca10eca750b2a 0x24cc52784290182 0x197c3c581d713ae)) (q (w 0x17e01580fd00be 0x17c060d0e5137d 0x75e09c82e280bf 0x2992171c2cd119d) (w 0x127c054859d067e 0x208c005907088ff 0x127e09d873d1152 0x187c3aa85731919))) (q (q (w 0x282449b85a28cbf 0x68c7f6807f0516 0x19e43dd8fd71a8a 0x26241c486b5146a) (w 0x94440d8b4f0c3e 0x254c312865f1fba 0x232441088652202 0x23a4499800b1046)) (q (w 0x1114527813b1966 0x21942228b7f1452 0x2c41188c91042 0x21944648f430276) (w 0x27b400588211046 0x422232fc13b093e 0xe9403682dd056a 0x29dc32787f91062)))))) (q (q (q (q (q (w 0x2694005836b103e 0x127c52389ed149e 0x1c09d80f30cbe 0x3dc07f80fd077e) (w 0xad609d8f4280db 0xac03685d5137d 0x150c62e406d80be 0xb763c586110ce2)) (q (w 0x189416e809d124d 0x5f452685a1043e 0x3e3c02680550ad2 0x1c2ca82d70fea) (w 0x227c53a87cf077e 0x4ec1e388a7108a 0x208c59684510712 0xa34002409d9152))) (q (q (w 0xe9c49689190522 0xefc00383f70852 0x1e2c811428d8712 0x11fa148d0cd0ca6) (w 0x18b43b681c10d82 0x113404e828d0522 0x2cb44e3843908a2 0x208c3d88a751552)) (q (w 0x3cc39e88a9113e 0xe241df80070276 0xa3607b80ff01fa 0x187c214878b040d) (w 0x70402a8a4c840f 0x18b409d8a75167e 0x208c4648f408523 0x18b409d8b2d152e)))) (q (q (q (w 0x5f487a8fe085bb 0x1fd4024804d1412 0x15a42e4858c874b 0x93c2d183a50d22) (w 0xb74228845312a6 0x4ec2ca82910f8a 0x18b41c483bf000e 0x165416b82071452)) (q (w 0x81e30f84290d1a 0xe96214878b1111 0x23a424683771f4d 0x114c4a98c6f049e) (w 0x10a409d82dd0872 0x262430f83a51452 0x28a4316821d0f8a 0x187c10389a5074a))) (q (q (w 0x1a3414689891266 0x17c036813b01e6 0xac07b80ff01fa 0x2cfc33281c080bf) (w 0x227a036ca750276 0x3020e0c73d03e2 0xe8c493405f80be 0xec3864207923a)) (q (w 0x40843948c9b1ca2 0xb1c4a48fc102c2 0x272c4ba9101200e 0x29d417b85951576) (w 0x424464f421d9552 0x18b41d180a913aa 0x8765548a75043a 0x18b4146caa3106d))))) (q (q (q (q (w 0x270c4e589d50cc2 0x5c4803800713a2 0x1e64079821d0252 0x1ad47b1421d85ee) (w 0x401c3b5867905bb 0x1cbc39d89cb144e 0x34346a9449f85ee 0x1ac728870d11b6)) (q (w 0x1dac0be87290cf2 0xb1c10490070486 0x1e6439d859503aa 0x90c61141d580be) (w 0x752104c9c313aa 0x18b410490070252 0x8743e28873093e 0x17c3cc802b0b2a))) (q (q (w 0x32e410382de83ab 0x7542f5861f124e 0x1e6401580fd05ee 0x1b0c4cc41d580be) (w 0xbdc104ca27040f 0x31aa10ec1d500be 0x18b405486f11d7e 0x198224fcaa914ea)) (q (w 0x26544c989a3051a 0x1e72146c1710c5a 0x32244ed9033059a 0x26144988f1712a2) (w 0x2aa431680fd0d86 0x2aa46f7828d026a 0x196a146c49f0c5a 0x1f14121817d18f2)))) (q (q (q (w 0xa343168c9310e6 0x3e9c17d9084893f 0x24c44a888e7049a 0x17ac2ab8555130a) (w 0x4d40b886570cb6 0xa34439849f0252 0x2cd431680fd01e6 0x8740ea805f0056)) (q (w 0x3e320eac05f0f32 0x287c3c08d0b0e22 0x3fc210ec6b50e16 0xfdc7ca90f50b46) (w 0x193a146c24d1446 0xcc4161828d043a 0x32cc46f824d1f4e 0x1c07b80ff01e6))) (q (q (w 0x249c30f8975077e 0x2324272894901fa 0x2c41088651046 0x4ec3cc89e1088a) (w 0xac02f81d5040e 0x87602f82f7144e 0x293425b8d0b1931 0x408410784d8851b)) (q (w 0xf1c3fa8049097a 0xb0c14688671046 0x23644a08fa70662 0x32e4121822b12ca) (w 0x196c2f5821f02e6 0x3cc2ca85550d9e 0x1e641df80070276 0xa444398e79107e))))))) (q (q (q (q (q (q (w 0x5ce316868d05ae 0x3bcc1218823178d 0x1a340b989eb0016 0xe2409d80f701fe) (w 0x2f5c5bf41738f32 0x18b4222800b1de6 0x5cc09d8c93041f 0x1bfc4ac8fe2851b)) (q (w 0x2c2c75f84330d86 0x7c4439865b043e 0x1de439187550b22 0x155454f861f0852) (w 0x5cc31680fd01e6 0x11fa148c28d0f12 0x254223fca751552 0x8ac81b8db5157e))) (q (q (w 0x31bc0be88e7043e 0x36cc03d847f0f8a 0x24c478b89a30852 0xa343c48291130a) (w 0x3fc07e80f30d1a 0x18b41df80070276 0xac02f821d02e6 0x3c04652407b83aa)) (q (w 0x29d42ce871102e7 0x155432d88731552 0x401c62641d58c5a 0xa360ea821d8252) (w 0x26ac3c48429150d 0x187c146821f0486 0xbdc4d9895d1236 0x1ad484980a88523)))) (q (q (q (w 0x11fe5548a750c5a 0x26cc14882370519 0x117c81b428d85ee 0x23543c484291f4e) (w 0x8ac12089ab127a 0x187c0ea821f0486 0xbdc4d9895d1236 0xa344d4813b01e6)) (q (w 0x196c23f887283ab 0x75411b862d0aaa 0x26cc14689a90276 0x17c01589bd05ee) (w 0x15cc219405f80f6 0x7564b18fa680f7 0x1fd2146c13b19d1 0x307c0a2836b06ba))) (q (q (w 0x208c41c800b1e42 0x141c79785908523 0x17c147447f8a06 0x18d42b5859c893f) (w 0x32143f987e88bab 0x371416c82bc8cbf 0x40c20181c7074e 0x1e5c3cd87bf0fe2)) (q (w 0x2aa43d8883906d2 0x307c2228389113e 0x71e39e88a91046 0xda43cb87bf0205) (w 0x36b42a488008207 0x8f418984f70cb6 0x15262b68ec685b3 0x379a330c24d1f4d))))) (q (q (q (q (w 0x199627b865b1b5a 0x752348c6c5121d 0x87c46588ed0bd6 0x40bc16c86cf11de) (w 0x21cc75781990e52 0x23ec094876b1062 0x1e6480382c70746 0x242447983690b2a)) (q (w 0xbdc48185550c5a 0x23dc48680f317ba 0xae02f802b093e 0x1e141589005177d) (w 0x29d45548bab14ca 0x756222862d14ee 0x23bc0ea88730eed 0x23ec10781290286))) (q (q (w 0x155431685950f32 0xe2448682f71206 0x17c47b802b11f2 0xdac57f402b893e) (w 0x226485741d58aaa 0x440449c42f79eee 0x2c54094815502a2 0x29d455483a9070e)) (q (w 0x1cf4454889f0f62 0x64410f8c2e893f 0xf4c04083870872 0x127c4568a09162a) (w 0x3a84474470b858e 0x170c112823912a6 0x1dde08d810b1412 0x37243368ea10ac5)))) (q (q (q (w 0x189431d895304ae 0x28242e18611022e 0x43ec17b811b0216 0x2d3c33c83af0516) (w 0x11e45ae8833146a 0x2694024836b0eee 0xda435f8a471412 0x170c201870b02de)) (q (w 0xbde079810b0236 0xea47c287131f91 0x227c41c87b11552 0x214c39e80491152) (w 0xbdc5278a431346 0x170c30b84030e16 0x42c079816f06d2 0x43c217bc1170236))) (q (q (w 0x26641d48f850e26 0x227c24f87b11552 0x1cf420180491152 0x249c5118a2710d2) (w 0xbdc0b783691452 0x3cc085811b022e 0x24841d942f78056 0x433c1d9c7370b2a)) (q (w 0x42d42e1872b0e4e 0x163439587270766 0x3eca1d9c6110b86 0xe64676449f8296) (w 0x42dc1ee87790eea 0x1c2e8708a288c2f 0xbde17b802b0766 0x1e2c6b98d81150d)))))) (q (q (q (q (q (w 0x245c48f81550767 0xea23bacfab0042 0xe1c39286630366 0x2dcc1ec83d31586) (w 0x170c3088737058e 0x30520d9c11b01e6 0x18946b990eb1b02 0x20f41378ee90f16)) (q (w 0x1dec33c8e628eef 0xf7421c885b0e5a 0x314a3cbc2d10e6e 0x1e5c39287790f16) (w 0x43bc1ee47978c22 0x264c1c387131f0a 0xfdc75583a913ce 0x12400c87370f2e))) (q (q (w 0x3aac543479785a2 0x2dcc3cb8ac28f7f 0x1dd4079816f06d2 0x22a43d881b3022e) (w 0x227c554877705a2 0x170c085811b0e7a 0x1efa0d9c7370c22 0x6cc4f5826f0f16)) (q (w 0x1ec455487770032 0x1cdc39e88a9113e 0x42c07985c30c22 0x9bc1d941b38236) (w 0x18440d9898913da 0x194414284ee8367 0x18ec13d889f08da 0x24e4774878b0e7a)))) (q (q (q (w 0x5540a88893115a 0x6cc2ca81290302 0x184417b810b0236 0x24820d9c02b0b86) (w 0x2f3c3bb43b38e6e 0x1cf444f8aa90766 0x1cac74186110e6e 0xece2e18d7f0aea)) (q (w 0x170c1d98a9113d9 0x3ba431d89408767 0x9bc10144ef8c4a 0x227c39e89ed115a) (w 0x544277859d14ea 0x3a0c2b483b30252 0x18442e181b31afe 0x16fa0d9c2f70056))) (q (q (w 0x10e422e89490c76 0x1cdc1ec83d30e52 0xece16390cc8407 0x227c5548a750406) (w 0xecc23642038e7a 0x4a40a889490c76 0x278439e889f0406 0xac17b81b31452)) (q (w 0x26fc7db90568367 0x18ec69d42038366 0x3b9449e873d0ad2 0x80c0948d9302a2) (w 0x26cc4df86110b86 0xe120d9c02b0366 0x100c76e42039a12 0x8642b802105ef))))) (q (q (q (q (w 0x24fa1c2c0ab0199 0x247217bc91305ee 0x3cf21d9c4e513fa 0x20486747758712) (w 0xecc17b8abd0eef 0x1ec453a8aa90042 0x1e5e39e88a9113e 0x254c43388c909c9)) (q (w 0x1dd60408abd0eea 0x1dd44d2836b2161 0x275c50489330806 0x46c08b8797149e) (w 0x1dd62e180f30216 0x12408080f9038d 0xecc49c8913127e 0x1e5c44f8a751552))) (q (q (w 0x71e0b7868d0e7a 0x24cc54c846f12a5 0x98c0e389d71412 0x63c2ba8bcf04ae) (w 0x1dd46bf8e83031a 0x71e01585c30366 0x3052237c0ad0195 0x1e2c77483f70c4a)) (q (w 0x215c41e8edd04de 0x1e5e3c58a868eeb 0x25023bbc7770321 0x9bc12b89c3138e) (w 0x1ec455487750eee 0x1cf4454889f1046 0x71c2e186110366 0xac08d810b01e6)))) (q (q (q (w 0x1dde1fb8aa68eeb 0x254c3aa84530ef2 0x9ec2828fdf113a 0x9bc3c58ee90cea) (w 0x3cc3ba89ed13ae 0xac2e186110366 0x9ec2194775838e 0xec41e878b135e)) (q (w 0x15d474186110316 0x1efe2e18d7f0ae6 0x1fa64e184e51281 0x2aa453a826f04ae) (w 0x62c6a487be8ff3 0x170c6bf87270e3a 0x1fe478489ec8317 0x71c3ba818b04de))) (q (q (w 0x62e06081b30056 0x282439e8b390041 0x2aa41d982f68043 0x22a444f87b114ea) (w 0x100c52a41c78e7a 0x275c49989530712 0x45c010814f038e 0x4a4079810b0236)) (q (w 0x71e00588568043 0x5417bc5310d25 0x12dc3368503038e 0x29d42ce859f0c4a) (w 0x71e454889f1046 0x293c50484b32131 0x5b412b81c70e7a 0x3a0c09486110b2a)))))))) (q (q (q (q (q (q (q (w 0x15d439385690e3a 0x170c0108d7f0ae6 0x14c400d41c78056 0x19482843b38a06) (w 0x35fc38e8727038e 0xac2e181b30042 0x1ec452240218316 0xe2410888a90922)) (q (w 0x215c3c58ee90e7a 0x71e0b6883d1412 0xea41fb87970fd1 0x1ec453a8aa9153a) (w 0x84639e88a9113e 0x254c3cb84530eed 0x13bc10889ed13ae 0x6040e38019029e))) (q (q (w 0x1654079810b0236 0x60609485c30c22 0xf1c00a82b110f1 0x270c81885030712) (w 0x189425b8ee90cda 0x208c53a859d0b3e 0x95c09488a9113e 0x1e2c25989ae838f)) (q (w 0x71c39e89ed1412 0x3a0c308859502da 0x15d439385690e3a 0x71e2e18d7f0ae6) (w 0x275c4a98453152d 0x167453a889f0e7a 0x15a40e3814f09de 0x6cc01081811afe)))) (q (q (q (w 0x4a401585c30c22 0xa42010c0c10316 0xe2476e83a7005e 0x208c005813f0f62) (w 0x86010870a8303 0x21c20c5d0170611 0x4043d241b39f6a 0x12d456141c781f2)) (q (w 0xac3eb80208423 0x71e0e381d88043 0x2c2a148cf0d142d 0x62a277c1170c3e) (w 0x1de437387250eae 0x244c0a88f570efa 0xa14459418b922e 0x62c30f8779119e))) (q (q (w 0x35c46e8418b8c5a 0x54439b82c70a52 0x24644668913123a 0x24e40948ec08a53) (w 0x127c562898108da 0x544842470b856e 0x107438589591276 0x1c8440347758862)) (q (w 0x425c71c885d0e32 0x68c1ba80b108fe 0x258415b80890cc2 0x1dd44c8893f11ae) (w 0x187c277841d0862 0x40bc16c8529022e 0x5bc1b4868d0302 0x7f4329846b0f2a))))) (q (q (q (q (w 0x2b9c45487b11072 0x227c5548def114e 0x197a3bac62d0e7a 0xcc44ea8389052a) (w 0x10742188c030e16 0x1a3408b861f09de 0x37bc45487b11046 0x1cf444f8aa91be6)) (q (w 0xa5651989a3130a 0x11144ea82c70fed 0x24c411e84730872 0x18b43ba89a3052a) (w 0x7f4329846b0f2a 0x2aa453a88a91072 0x42b214ac73d113e 0x1c2c4ac893b02a2))) (q (q (w 0x18b40c5841d0862 0x45c4538ae7113e 0x1bfc2b3418b8c3e 0x68c23f85611c72) (w 0x258404d80890cc2 0x62c4c8893f11ae 0xb6429481170c3e 0xda43468181205e)) (q (w 0x20e40fe865302de 0x229c57388a90f62 0x1cf444f8aa91bde 0x3744ea409b8c5a) (w 0x26c4d183a301bb 0x194c2358795052a 0x163204dc73d113e 0x15cc2c541818ae6)))) (q (q (q (w 0x214a0d1c6090317 0xb414c42958216 0x5e46478edc805b 0x29d454e83a885b3) (w 0x5e43e387c5169e 0x208220ec0fd0747 0x11fe0a18b2d1cfe 0x3d72277c29b0769)) (q (w 0x11a2294ca7714ea 0x1d0a234c2fb05fa 0x44731465f8b8a 0x129c09385908e17) (w 0x13cc00f80150036 0x11fa3a1c6e50866 0x187c798447f88a6 0x1dde119873e8eeb))) (q (q (w 0xe8a3dfc0fd1db9 0x1ae44f147e9826a 0x184477282108fef 0x1fe61c787de8423) (w 0x9ea237c07d08dd 0x6ea403c5c304de 0x6ee10d821901ce 0x2cdc15187250769)) (q (w 0x37c093481f8846 0x13bc3768ec8907f 0x18444bd87250846 0x1bb656f8b2c89df) (w 0x42c1bb846f0945 0x16347728d811b6e 0x68c3bc8c770eea 0x158c44e87550ae6)))))) (q (q (q (q (q (w 0x9bc40386750a0a 0x68e4c486110b86 0x2882237ce0903d5 0x1c640e2485b8976) (w 0x1c5e2e08716838b 0x10cc3a18f2f1585 0x13cc25347438c22 0x1c8c845801b10bb)) (q (w 0x1d0c5618b291ea2 0x1de23a1c6110866 0x268a0e2c611038a 0x27aa43cd0a12146) (w 0x3cc0bd4889a08a 0x22ce22688029133 0x232e4958237120d 0x233e2a585f50cb9))) (q (q (w 0x50c54b89bb16fd 0x8dc54548d988a6 0x245e2a4810291eb 0x239a49bc1511b0d) (w 0x38f44ae49398aae 0x258e39b869292b3 0x30224bdc63b11b1 0x21b42ff4981823a)) (q (w 0x1f603e81888bff 0x21b630f8af91e71 0x175e5548a750bad 0x1bf24c0c7371301) (w 0x299437ec77f067e 0xe5473949918e22 0x26be2a584e0932b 0x360214ac11b0529)))) (q (q (q (w 0x26ee7c982ed0586 0x24c44de861f14b9 0xb24073816c938f 0x2241bf89ba82db) (w 0x27f609d8ef49377 0x291607f80f70f4d 0x386432d84d30b41 0x9c07a8c61119e)) (q (w 0x134c2b68cda89a7 0x16742d08027009e 0x13e24e817d02f2 0x241a269c2a31bd1) (w 0x26ec4734a5d8056 0x196c4c285571986 0x2364453895115ce 0x433c51e89d50e7a))) (q (q (w 0x18b435f86ad14ba 0x3dc04e48d9a0e2 0x1cf407980ff01fa 0x1ab44e789b70176) (w 0x17c86782d70e76 0x17c83788d902de 0x1a0a04ec8d902de 0x1cf2281c5070a06)) (q (w 0x1afc06e48d9860e 0x27677b809d0e7a 0x3765548a750569 0xad648380bf13c9) (w 0x13a532c4391705 0x2a5454b87c50d92 0x18b422281f10da6 0x2fc838404f8276))))) (q (q (q (q (w 0x23ec28f8b508da7 0x1ab415a86d311e6 0xad40e08ef6856b 0x27aa0e0c653219e) (w 0xad677b86bf20b2 0x433c15a81c1170d 0x3ff41a041c1813a 0xd0635f890d0932)) (q (w 0x330c77b87bb009e 0x70487183a1219e 0x26ec4a8404f813a 0x8ec35f898511ce) (w 0x5b4176409d844e 0xdfc5b081891f26 0x3ce4372809f0112 0x10a454d81ed03ce))) (q (q (w 0x2740cb861f022e 0x1eec0158fd720e2 0x3bdc66182b50cf2 0x13c10f90cf0b2a) (w 0x26c35f89c6813b 0x2a6c3ca877907ee 0x3f5c0cb861f022e 0x194c39d8cc30cf2)) (q (w 0x8f4235821f05ae 0x433c027809d1dee 0x1eec1a0409b8b2a 0x3bdc04d802b16a2) (w 0x433c027809d0486 0x26e07e84ec809f 0x27682a845720a5 0x3bdc0278449219d)))) (q (q (q (w 0x5b60b083dc809f 0x70609c84c10b41 0x336216bc56d16d9 0x1ffc34a444986fe) (w 0x8477b44578d26 0x11141e144c1809e 0x106c6ba8db08787 0x262c67787a489db)) (q (w 0x1b4e56b889e8a3f 0x40a0b6c2d102d9 0x1a041dd40d981b2 0x43823ffc77b0d03) (w 0x22482d404f809e 0x1e5c2828563082e 0xd1c17447978cea 0xc246a48a8905d3))) (q (q (w 0xad426048f3856e 0x65a15accc3219e 0xf0c4188473046a 0x10bc1fb8341088a) (w 0x23cc251498ba1c6 0x23ce38f8397072a 0x25ac54d898b0ffd 0x13c15a86110b2a)) (q (w 0x13041518f9d11e6 0x19e486787bb1fae 0x1cb2027cef71986 0x1a143b7898b0e6e) (w 0x3f5c1518f9d11e6 0x357c49847ff8cf2 0x4ec1e186bf0f8a 0x31d487180f30682))))))) (q (q (q (q (q (q (w 0x13c09185830ffe 0x433c2608f9d0f76 0x13e15a8ef71986 0x13e02786bf1309) (w 0x83a15ad05f147d 0x1e8c40443418276 0x1ac435e43c386e2 0x3bcc74844c1933a)) (q (w 0x1af6316813b144a 0x112c4eb898112a5 0x23323ffc989088a 0x285a404c23d048a) (w 0x8f4201847915da 0x6340418ffe919b 0x94c75082950326 0x23ce35f8a42852b))) (q (q (w 0x16a24b5c1251ac9 0x39c24c0c5710b6a 0x5946a148a39146 0x1e844798a469317) (w 0x103c61a48f3942a 0xacc696499d8bee 0x212c2f881028567 0x1e024ddc36918c2)) (q (w 0x1ec455488bb2012 0xe241d490b1101e 0x180c33649c78e96 0xdac4664a178c82) (w 0x2896122865a919b 0x3fc1598ce5078d 0xb4a159c38901ee 0xb4e34a869300ce)))) (q (q (q (w 0x2a2e27384eb0ac5 0x1814337825b0cd6 0x1ace3598a189523 0x284a54bc6bf1431) (w 0xfa40da4a998d52 0x1d542b98d7f0bd2 0x19bc3aa87790c0a 0xf720daca910c0a)) (q (w 0x16d40da406780ce 0x286a1f4c78b0c7e 0x1e2c1f48a971b22 0x2a6e34d89329523) (w 0x1fa254fc69b12a5 0x1a6c48747e981fa 0x1fa45e489be9547 0x2a6c54f863b1546))) (q (q (w 0x2cdc329877907ee 0x87c3c587550c0a 0x13c548826f04ba 0x1b0450c47e99522) (w 0x1e2c6cb86c1932e 0x286a548c3e912e2 0xfa45488a9b8d36 0x1a6c15a43e98fd2)) (q (w 0x181459b816f0056 0x18161f4878b0eaa 0x68e3c581a3121d 0x18140d18e811545) (w 0x1d543ba83e9009e 0x365c6ce43e98f16 0x181401584c08c0b 0x1242260c78b1b2e))))) (q (q (q (q (w 0x37a421182a71f6a 0x181401588788c0b 0x13063c58d970982 0x1816027869b1311) (w 0x3c746f482e309d9 0x1f1425d8a3f0042 0x1e2c03c877714d6 0x9c44748611043e)) (q (w 0x243c09a82691266 0x194c2358ac90c76 0x1814260869b009e 0xf5438c8d3c85c7) (w 0x3ed4247838318ca 0xe4c211878b054e 0x1d6c7c8897f1bd2 0x13043088da08983))) (q (q (w 0x107c7318ec88983 0x1ce40af8f75084e 0x13b61cd80110f16 0x1a6c302c6bb1435) (w 0xb8c27689971422 0x2c040938d7e89db 0x284235dc5710b6a 0xe9435d89970c0a)) (q (w 0xb8c27686110d36 0x9ec27943a58982 0x18442148269165e 0x25c42da841f0d76) (w 0xe94276c78b003a 0xe961f482e30982 0x2c0468886430e85 0x181650d85710b6a)))) (q (q (q (w 0x190c4c08d6d1e4d 0x15c42da8b010e86 0x1b0430247e98e72 0x1e2c1f487e90d36) (w 0xfa426084ed074a 0x1fa454b43a585c6 0x1e2c269860509da 0x1a6c1d282e307d2)) (q (w 0x1a6c3598a1a8983 0x134e26082e31422 0x1e2c2118b2f09dd 0x11f4597801e89df) (w 0x57c6b683d70c86 0x13446cb86bb0736 0x16d420f84ef09da 0x1e2c26084d30e72))) (q (q (w 0xb8e1d282e307d2 0xe966ca808b05d9 0x22260cd2712e1 0x56432840098e72) (w 0x8046c0905d1ae6 0x19bc13d86750ac6 0x25fc13783e90f16 0x13c260420185c6)) (q (w 0x5bc2e181a30402 0x68e30882e31d02 0x806296801b0999 0x7c27984a3083d) (w 0xb8e2af8c4b0036 0x18fc17185050ac5 0x18446d1866f04f6 0xb8e2de826f0f16)))))) (q (q (q (q (q (w 0x6d21f4c64316f5 0x103c3df41b58c7e 0x13360a98f2c8983 0x134657790050b35) (w 0x9e0be802702f1 0x29dc4528dab0f4e 0xf8a269c831106a 0x105c0d843e388ba)) (q (w 0xc041c144178eae 0x103485544ed85fa 0xaa46aa842a89df 0x1816605858c89e7) (w 0x3b12328c5ed09c1 0x3b4c6f046b38246 0x1f7a360cb0f0e7a 0x9c0be838f009a))) (q (q (w 0x1f3c36083c50792 0x1cf445488231b56 0x129425385a8809b 0x1efe20181fc8d83) (w 0xb3443883510781 0x10140fe47df85f6 0x1fa6202847083fb 0x5a24bfcd130921)) (q (w 0xec5f24a9181be 0x1bb61c486ec953f 0xbac5de80871285 0x2ff2551c49f058e) (w 0x1f145a78a75156a 0x2a9e07e8d5f0f8e 0x3c1213fc40504fd 0xbc3fa4ab79916)))) (q (q (q (w 0xa0c1438bc09577 0xa241429062957b 0x2ae217fc72f05fe 0xa1614482850032) (w 0x1a1255cc4ff0ff5 0x39da561c2890506 0x1e241f84ac58476 0x2574211895895af)) (q (w 0xa241418cdc92b3 0x2b7e7198f4e8513 0x2162579c6bf1411 0x12e42d04af58d52) (w 0x257472283ba95ef 0x2bfe2268e1095f3 0x341a582c6130b25 0x102457c4b178f1a))) (q (q (w 0x6414383f7080a 0xbfc57a42878506 0xbfe00c8013003a 0x11e257cc6030cdd) (w 0x2bca590c36f047e 0x6400e801305fe 0x6630986b28027 0x1e942b5863515f9)) (q (w 0x3fc07e80f70bf6 0x59463642ff908e 0x16f40a98b6e8bf7 0xe2420280ee8d67) (w 0xf1403787f895fb 0x20740be80271b56 0xd3438147f9914a 0x344a40ec6990d26))))) (q (q (q (q (w 0x2d3424b48a58162 0x16d42c54b398922 0x12a4397881c96a3 0x2bd400984e9094a) (w 0x1a241918d1a8953 0x1ecc01543239b6a 0x12a45794af58e5e 0x2c162e18b0495e7)) (q (w 0x2d6632382571b91 0x3825aec64301c1 0x1c442cf4b618c7e 0x9e613c8be28b3f) (w 0x200a5b2c6f515dd 0xeda5b5cf4f1ef6 0x21c42a4b6d823a 0x3dc3cd4b6f8102))) (q (q (w 0x2dd603f8b7896e7 0x2d6a5bcc5f30cb9 0x14cc0654b5b808a 0x2dfe1328b7b81aa) (w 0x27e25c1c3771a25 0x10146094b898c92 0x1fa61b587e8971f 0x2ef631585450f55)) (q (w 0x1bc15d87c302f9 0x2c468984488577 0xf414e80cb157e 0x10ca5e1c37f0072) (w 0x339c2d785db0a6a 0x16a229ac7350ae2 0x2f1e39a86930a76 0x2f3e037805302f9)))) (q (q (q (w 0x18743058b7f0029 0x1874305801496ff 0x1cd42618d0e97cb 0xc641888ae297fb) (w 0x300633c88be8633 0x39e06f80e703c5 0x302607e840f075d 0x9fa605c5df0379)) (q (w 0x92c1944c138712 0x79421a81ec8653 0x27e631f89f8886b 0x163260ac6490865) (w 0x45c5824c178c16 0x30662e2818c960b 0x312e2ba81110b19 0x316602080e30949))) (q (q (w 0xe2411a80fd185d 0x2c1c293878098bb 0x3e40298aa91376 0x3bc2fc8831005e) (w 0x335c2398b8f185e 0x31743a583891766 0x34524ddc409088a 0x3a8c0c9858d0076)) (q (w 0xee1318613160a 0x2846db85150d15 0x16be0a685ae8a2b 0x24f2345c62d1c59) (w 0x189431988fd02ba 0x21bc4d484450f72 0x90c2db8deb164e 0xac37889ab1362))))))))) (q (q (q (q (q (q (q (q (w 0x3afc33c87bb0f32 0x26d44c789bf136e 0x1ad436186bf0d52 0x2e12437c8f70aaa) (w 0x1e4c381808f1c76 0x2e1629d872f103a 0x2ece32d83db073d 0x2c1a62ec4af1b35)) (q (w 0x31ea5f5cca317d6 0x26da632c55f0aba 0x171c633d04717a2 0x2ed62258bb498db) (w 0x26da639c6a9136d 0x2bd64e08af5208e 0x23dc4e0816f10dd 0x26c482389b717ce))) (q (q (w 0xf02437c9bd15ea 0x1f7e2d387df1a32 0x1b0257ac5b71361 0x1b06673816302ba) (w 0x26a2093c00f024d 0x21bc5e44be7888a 0x1ce44c5486f9382 0x27061bf8bf69317)) (q (w 0x1a14343850d153d 0x3c044da4a9f854a 0x21cc53e8aa91872 0x21bc3a586cf10ea) (w 0x21cc5548172936b 0x40820b9c86f0e96 0xadc7f684b50cfe 0x109420a8d130132)))) (q (q (q (w 0x69c2d1859103ca 0x2dd42548575021e 0x8ac46a893d06fe 0x5cc32d8e79043e) (w 0x26d42f585f71236 0x1e843d989b111ee 0x257435489b70e5e 0x25ca212c55510de)) (q (w 0x2fb432a44a98992 0x31bc2ad8e3e8cff 0x2f4463949738482 0x297a5e4c9bd137e) (w 0x6ac10c49d393a6 0x10945e189c097db 0x23546e586c3131e 0x5cc2fb8e791236))) (q (q (w 0x26c447b862d136a 0x2f244ae85b70b8a 0x26fc4378453127a 0x12e45264425937a) (w 0x18b409d89d292bb 0x17144d888f7136b 0x10945e4886f0b6e 0x3e646264425937e)) (q (w 0x8742d084b71383 0x230c1158bcb127a 0x5cc52f89b70cb6 0x21bc4d8862d0d52) (w 0x155421289a9137e 0x16dc5e4421d937a 0x171447b4bc3937e 0x2f244df8bc3043a))))) (q (q (q (q (w 0x2a240b08a66843b 0x1ccc04783d507a6 0x26a410e84391382 0x24f435489b7084a) (w 0x5cc2aa865b0456 0x26f45e485c511ee 0x26fc5e189b10c5a 0x8763788aee811f)) (q (w 0x10966918b831a7d 0x26fc0478ccb1365 0x1cb42f386d4811f 0x6a40f149c1989e) (w 0x2e0e1ce80f094cf 0x38c2d685e10e59 0x3a439640e381be 0x16342c785dd0a6a))) (q (q (w 0x19e439a857101c6 0x3a6631865c81c7 0x16ca071c01101c5 0x318229ac1650e72) (w 0x8622c7c07500de 0x16a22eec48d114a 0x16a639885b70ae2 0x2caa2f0c24d0431)) (q (w 0x385c36944bf897e 0x1b4e22981330e7a 0x2296319844b0f09 0x2f0e319822b0cb5) (w 0x1e0a369c6330da5 0x9342fd46fd8dfa 0x18c42a286548bf7 0x2fde22987b89793)))) (q (q (q (w 0xf6261cc4c91e51 0x313e39c839b02be 0x2d9a631c11b1b05 0x1cd42d64b67822e) (w 0x439458189be98df 0xf7e09083de937f 0x2e6447e80df0949 0x182c64648fd8b52)) (q (w 0x49e00b81269733 0x1cfa63bc60b2039 0x38d4332473f8482 0x31ee689848c98f3) (w 0xddc1be8d131901 0x26fc2db80c086ef 0x31fe2598df4937f 0x16dc77288fd1c6d))) (q (q (w 0x11140db48fd8ae2 0x26763a5899c836f 0x1632640c3ed0685 0xd443814c899a72) (w 0x324e33c8fd6991b 0x18e47a784ff1001 0x2bbc3c087610ec6 0x1ec455488bb13e6)) (q (w 0x2dca64cc74b101e 0x18b42eb4b7381fe 0xf9c18f83428baf 0x240407e89248687) (w 0x1e8a650c9b1193f 0x17f221ec447087a 0xf72223c60109b6 0x1cdc166830506a2)))))) (q (q (q (q (q (w 0xe4c1f383b6860b 0x136c0758d6a89b7 0x57c67540e581ca 0x2d2406f8d6a81d7) (w 0x39439683eb07de 0x3961c986790e6e 0xcac1f5c1110775 0xb3418482a70d0a)) (q (w 0x39400e83930cf2 0xe4c06f83d887df 0xeea26dc73707de 0x17f615386850656) (w 0x17f418480eb0609 0x22fc34a853709b6 0x5c00e80e507de 0x5e1c986790e6e))) (q (q (w 0x76343842b0945 0x1a4c16884a50552 0xa1400b86790d2a 0x2bcc42940e58e6e) (w 0x7600e82a901d7 0x22fc03283051a31 0xe4c33c801d05a2 0x39439b8285002e)) (q (w 0x19e400b801c81cb 0x4e0098984802f 0x13247b94017802e 0x39400b83058e6e) (w 0x190410a40178cf2 0x13ac38140e58356 0x1cdc0b642158daa 0xfbe180870282db)))) (q (q (q (w 0x136e7da8c8b1905 0x33a2fec1551ab9 0x1a0a059c0b30aba 0xc0436a46018866) (w 0x173442446d59a32 0x1e0419b87070a4e 0x22a441c84710f06 0x1d6c6e9889f1552)) (q (w 0x2e8c3a58e7109fe 0x1e8e4508a7d080a 0x214e085811b09d1 0x6ea45fc3991699) (w 0x6ee2768383068a 0x1f21c1c0fd0ba1 0xe5c579407d829e 0x13b61de82a9076e))) (q (q (w 0x195c32d85ed1a3d 0x3ee41e345d189ee 0xc443b04985878a 0x2bba238c40708e2) (w 0x421a641ca5f067e 0x2272653c2570b8e 0x86265ec6030c1e 0x19144c542198352)) (q (w 0x31661418c589317 0x32ba1efc12307bd 0x9547dd4caf84be 0x1c5e3c38716997f) (w 0x13ca0e2c7870389 0x5941f144f3824a 0x105e22c841687c7 0x16ba22cc57716c1))))) (q (q (q (q (w 0x1ce470645778af2 0x16be2e18b668af3 0x136a3c3c5731731 0x315c732445b88b6) (w 0x2d862618bc689b7 0x2ef2360c7350d81 0x9941bb4b678972 0x127624e8a0486ef)) (q (w 0xaea502c22b2171 0xd1405e42bb826e 0x10d205ec0d5019a 0x2c8a5ccc6771b6a) (w 0x101c2e94b239f6a 0x2ef600a80ea8ba7 0x5b25e3c1ab034e 0x18d437e4c5788ba))) (q (q (w 0x331e7bc888d09c2 0x10345d2831717e5 0x228453e88a90f62 0x333e17d8d62862f) (w 0x1294253800910ad 0x2fde3198bf68013 0x33663a685cd0ec5 0x336e6c58b091a61)) (q (w 0x16c266ecfb507a9 0x4641de45b1881e 0x11145b18f6c99d3 0x43c7814ced846a) (w 0x33ee39c89ce99df 0x2bba683c58f1909 0x1cf228dc51d0a36 0x326c343451d862e)))) (q (q (q (w 0x101411689f69937 0x343e2028ae293ef 0x290257cc64115f1 0x346e5288d158d52) (w 0x34ae2e08d1f97a2 0x17a60d586070bd1 0xada303c68f0151 0x6da5afc2ed16be)) (q (w 0x1f7c71d41b79072 0x2c9c47f90550a6e 0xb1c39483991512 0x34d66568a529a5b) (w 0xd4467580650c99 0x34ee68c8537016e 0x34d468fc5c51a3d 0x2fcc0e38b249a6b))) (q (q (w 0x15cc3018ac6838f 0x318c01c84889a7b 0x94c03e4d3f823a 0x2e2e1c98b8a80fb) (w 0x2de204ec2c70139 0x18ac31384e10aa2 0x18b464145519d32 0x350631689e896f3)) (q (w 0x354e1fd838f01dd 0x357657384d30aa1 0x3c8c66988370572 0xae6121813b06ba) (w 0x357609d8d5d106d 0x20142a887f910ed 0x4ec1218d531e92 0x23c4d589a90572))))))) (q (q (q (q (q (q (w 0x26e44d6886f0e76 0x20d48618d5c8573 0x26e412182b91062 0x23c4d5886f135a) (w 0xae64d4813b0e76 0x5e22a8c13b2189 0x4001813b020a 0xf1402a879e820b)) (q (w 0x1f1453b8a750792 0x102417c87c1020a 0x3d2423b847306ba 0x41609d8d530aa2) (w 0x32143f98a8d0579 0x3d2423b871306ba 0x2aa441b83c9078a 0x26e43e287cd14ee))) (q (q (w 0x1cec04789ab1aa6 0x13540be455190de 0x31f44dc81050aa2 0x23c4d589a90276) (w 0xf123e0c86f0e76 0x1e7e53b8a750f3e 0xaf45ab8c11039d 0xd7464287f318c2)) (q (w 0x1f043cf883108ee 0x15440138d53135a 0x4ec63e89b9020a 0x23c4d584071352) (w 0x31920e7c86f0e76 0x184c2c6866d0ae6 0x318416b86250b82 0x2354642886504ce)))) (q (q (q (w 0xf241b7835d1042 0x328c20381cf19a6 0x3cc0138d53135a 0x26e4082855102f2) (w 0x21bc63e82b91366 0x23c4d589a90276 0x336427041cf8e76 0x1e7c53e86db0a42)) (q (w 0x20cc2698c3d1e0e 0x3bc23987131062 0x26b44dc8105039e 0x1cec04789ab10de) (w 0x12d2082c9a90276 0x19403189b71a16 0x319407286a90316 0x1704309866d0abe))) (q (q (w 0x3192072c0ab001e 0x39433683df0302 0x246c7fd86130b82 0x8a411a88d5127a) (w 0x26cc082821f047e 0x26ac43789a90572 0x164a072c73b011e 0x403465241058962)) (q (w 0x263c6398181a00e 0x31b447b80e50d86 0x6045f340e58b2a 0x165439d808f1356) (w 0x26f46268c7301ca 0x3944df89b081cb 0x6060db88c881cb 0x20c441b8ae70bad))))) (q (q (q (q (w 0x10242fb8ae88317 0x60443141b7847a 0x73e2e28c668303 0x26ac12181731845) (w 0x26cc316873b011e 0x1dac803408f81ca 0x23dc04789bc81cb 0x23e6338af5039e)) (q (w 0x3020b9c3191749 0x13e43af408f811e 0x3be2060c5f30caa 0x16c16a41cf8c5a) (w 0xaf609b90008573 0xeda16ac5391475 0x3d621efc3970212 0x113c27b865b061e))) (q (q (w 0x9f44528ddd16e2 0x229c41c8aa915ce 0x8c458788a9113e 0x322c047427d8896) (w 0x13e6417877489a7 0x13f2211c423011d 0x2ccc70344fb89f6 0xb0c4c68c8b156e)) (q (w 0xa9c1de44fd8592 0x148622f8abf1916 0x116622c8b5d0035 0x1d4c1c7844d07c9) (w 0x8ac3178bb28aa3 0x35444ff83bc8baf 0xd2e38e834a8ea7 0xbc09e81410205)))) (q (q (q (w 0xe245c78c2f01de 0xddc7d041038886 0x2a74077413d9a26 0x5061218ef30c5a) (w 0xdde2ae888101a5 0x30ca305c60b17d1 0x344a3b5c2431852 0xef404747c188be)) (q (w 0xb1c3318e50877b 0x1fe661c80ea8cc7 0x2c04437c10b01d5 0x41243bc5711afe) (w 0x55c61c48818c1e 0x23561c98bc0914b 0xeda47bc14901d5 0x246e0918421132a))) (q (q (w 0x3aa347c68f1499 0x2aaa49ec121021e 0x323c1c1498d8e96 0x339471a498f8b62) (w 0x26a67138a70932b 0x26ae3e28a7714e1 0x18b474587111809 0x17a632085e8935b)) (q (w 0x26c613486130cdd 0x26ce5388bd714c1 0x84a4dbceed19ed 0x3aa4dcc2170a7a) (w 0xf4a4dec16702be 0x11ba4dfc05b00b2 0x179c1f985910e16 0xd521f9c1eb0e46)))))) (q (q (q (q (q (w 0x284a056c2cb015a 0x13c50742cb809e 0x179e0278a1088df 0x1c2e3de882908a9) (w 0x16044af86d512dd 0x2f443c689cb103a 0x10141c389c30e82 0x1cbc07983af0756)) (q (w 0x2f8c27184e70cf2 0xa2c151808f0b12 0x3c622c0c9d90cf2 0x1ec42c086d58b12) (w 0x1d2c84889671192 0x1e344ea89d91396 0x2f4461389c90f12 0x1b5636a8bd08b03))) (q (q (w 0x1b4661386d117a1 0x171401545818b02 0x2f4436a82a30b02 0x12bc37745819392) (w 0x27fe78c86850dab 0x2062155c2ab0cf2 0xbec72f87030a7e 0x1a1419590829033)) (q (w 0x3524067432b94c6 0x9dc724838110ae 0xc243a98b330142 0x138c298853f08ca) (w 0x1a6440e834d1bbe 0x4a43888bbf096e 0x29d455480a912ce 0x196c2258873127e)))) (q (q (q (w 0x3bf4279862d0f72 0x2584397846b0486 0x23e44af86f10ca6 0xac35789d50aaa) (w 0x2f442e285b71392 0x32744e140a18cf2 0x272a050c72f0142 0x2f4405080cf8b82)) (q (w 0xe06032821a8143 0x344a067c0cf17a1 0x20642899021069a 0x24fc48e837f16ea) (w 0x2f0c66488d71b4e 0x15544638ae71c26 0x16044ea897d0c5a 0x1bc405089d912c2))) (q (q (w 0x1eec33c80cf12be 0x16dc4e485c511f2 0x2843c9446597a2 0x309c23280cf0ca6) (w 0x47c75c40a1966a 0x144475a40cf85a2 0x19e47958bf10966 0xea407b87ee823f)) (q (w 0x144632987b488cb 0x85445e458188d6 0xbf417d86790e5e 0x30fa10ac0170556) (w 0x1f7c07242ab8e96 0x19e41638b271d1e 0x3aa3efcc4305fb 0x1da43b888bd1e56))))) (q (q (q (q (w 0x2d8438182fb1d0a 0x16dc61d83050ae2 0x1cbc33c801705fa 0xac3ef8a188ee3) (w 0x27143b880170b02 0x2842c0867912be 0x27ac17e8c528b03 0x13a22c0c5810142)) (q (w 0x138c75c8bf1042a 0x4c33c87031a32 0x33aa10acc270f12 0x1bfc1a88d0b019e) (w 0x2f442db8215059a 0x33c6968662819f 0x28433c895f0b02 0x309c3c6909a819f))) (q (q (w 0x856613878d1332 0x33c5e885bb0411 0x283c01587928413 0x16063898e70859b) (w 0x1a342e087932069 0x28aa10ac21517a2 0x33c10a45bb9a56 0x27140158c46819f)) (q (w 0x28400b8209019e 0x8261288434819f 0x28605082fd019d 0x1ca447f85a701c9) (w 0xb1c39783d507a6 0x338479140cf964e 0x8562db8b2681cb 0xbf63c9802b173d)))) (q (q (q (w 0xed42c3831d20c9 0x4c3c982fd2192 0x4c13a83430b82 0x1ca410a872f058e) (w 0x138c68c88ff0e42 0x2c9c0678351191a 0x2c9a10ac0a11b22 0x120c06842fd8b82)) (q (w 0x3c12192cd09064a 0xc9418482af07ce 0x22c4a1815b01be 0x365417382ed00b2) (w 0x36441638013042a 0x2c54646853f1cbe 0xd4468c88ff0e52 0x2d4a02cc0a1019e))) (q (q (w 0xbb44a18203007a 0x60c0c28155013a 0x164551849f02a2 0x14fc47f8729162a) (w 0xd446468d191cbe 0x33c59382c70026 0xf4066820280b3 0x61468b809d05da)) (q (w 0x2a8c24f81510306 0x392045c2c70026 0x2f1404ec9011942 0xbf43c982cd0056) (w 0x9d41ab80cf0872 0x1cbc1638d910026 0x32406380e717c2 0x37c5a482af11b6)))))))) (q (q (q (q (q (q (w 0x34340b482031a12 0xb1c6c882750252 0x33c00983430e5e 0xac404809c818f) (w 0x2f8417e8793059a 0x21401a8c9703c6 0x1c342308d17006e 0x31c0ad820b040a)) (q (w 0x4c1ab82750686 0x4a421c8d91058e 0x33ac29685390116 0x2c9c06780650b4e) (w 0x78442040358e5e 0x1e4a04ece7d01a2 0x27433482731f3e 0xc9459182af076e))) (q (q (w 0xe94252815b01be 0x22c01a8d9505ce 0x364416380130e5e 0x14b42718727019e) (w 0x2c9c2d38ceb0a72 0x1a541e08a8900ca 0x1cbc163805916aa 0x30dc2d040358142)) (q (w 0x43d42d18af280b3 0x27680182968117 0xd44e686b513a9 0x157c33a40358142) (w 0x3260b18c38818f 0x31a2066c4071009 0xea2067c0350142 0xa544a840df8b02)))) (q (q (q (w 0x33c64840e591ce 0x1fe201ac0350142 0x2bac5e940a1937a 0x175a067c2310c66) (w 0x1a941f940e7826a 0x187c3ba8db31616 0x117478741698852 0x23bc12788ec8307)) (q (w 0x196c32e862f0bee 0x8ec4ce4185843e 0x8161148ff883c3 0x282c105cb0914bd) (w 0x9ce1cb83ea842b 0xb9a13ac3891199 0x23a14bc2c306e6 0x48c72340438086))) (q (q (w 0x357a166c08f055f 0xcec3a943258276 0x19e43428f19095e 0xf0657b8d02874b) (w 0x41600a8be50209 0x1daa1d2c2a30749 0x3aba1f3c5f70812 0x6321f5c52910e6)) (q (w 0xdbc85443f391ee 0x51425e85a0880f 0x17b43a6867e8907 0x12963ad8510893f) (w 0x1bc4145836d0efd 0x241433c8ebf0d0a 0xe243a586d70db2 0xc6a1b6c62d006a))))) (q (q (q (q (w 0x91c149809106ce 0x347432d87e70f4e 0x2b9c241854909c2 0x17dc2f98a750a4a) (w 0x114c45788b71172 0xdb44c687611502 0xd41df8007093e 0x15543a5862d1212)) (q (w 0x12341ab870e8123 0x149437a824f111e 0x10e42298d1d11de 0xc6e48483bf000e) (w 0x24142468c8d1d7d 0x1bd438786b506ae 0xf2a1b3c5550a2e 0xd7c19982470286))) (q (q (w 0x2cac3f386f70e1e 0x61432d836709c2 0x231c411889115ce 0xc6c52f88c9118a) (w 0x1c54085ed0be6 0x18b44848035077e 0x23b423585550e96 0x3afc5708872830b)) (q (w 0x1b643ae89050caa 0x10341ff840f030a 0xd41c4809107ee 0x11ac2aa874b0c5a) (w 0x61615187528123 0x2f442e084a51205 0x1a143b9833a8637 0x3e741518185095e)))) (q (q (q (w 0x309c60389050cf2 0x24418d418597a2 0x170448187a11202 0xac488890d17a2) (w 0x1e844808185011e 0x3ba048c72f0f66 0xe744b741858886 0xba434a431b8eae)) (q (w 0x289a174c2b70612 0x55c075435f8d6a 0x24340488bdc86cf 0xdb61c48f5e8123) (w 0xbc41ac82910dc5 0x149c4008849110a 0x2c1c3c085cd09fe 0x1f5c04842918ec2))) (q (q (w 0x2e8c6e982908123 0x1d2c1b688bb1192 0x10141c483bf000e 0xbc61b38ce68523) (w 0x339a1acc9b7011d 0x3012178c2f1029a 0xd9e3198453044e 0xdb6261864b0b51)) (q (w 0xa42241c573182d 0xedc0474291888a 0x14464bd894a894b 0x94c7508c2107e5) (w 0xfae2aa83ea87e7 0x3972148c75b0521 0x5442e45178276 0x90c22289ac802b)))))) (q (q (q (q (q (w 0xb7e0f882de8a4f 0x14a639585830d01 0x2ef217bc52d05ed 0x4ec29345498036) (w 0x7e00f85488a4f 0x7a063c267018d 0x99c0638d2907d2 0x79404a8562818f)) (q (w 0x1ee21f4c00f178e 0x170451345498dea 0x1704103858197a2 0x19e45ef420797a2) (w 0x81c3a082dd0b07 0x2f44047872f0e76 0xb4a103c6d10b02 0x1a52169c6951762))) (q (q (w 0x287a16ec6991a76 0x426c4cc835f074a 0x81c3cc808f17a2 0x23c1d28bd086bf) (w 0x44416480ea874b 0x4c55b9063024a 0x4c14b8c8b1aa2 0x16a62db8a0e8b03)) (q (w 0xd7c2ebc78d184d 0x35245af4207840e 0x3ac18083730e52 0x48c5988ab7076e) (w 0x160415080130842 0xe945cf43018e5e 0x2f445dc87990b6e 0x394c228884886bf)))) (q (q (q (w 0x3b345b38a85135a 0x290c49882370bee 0x1c346874b0d6a 0xc0401a813b077e) (w 0x81c048835f0c5a 0x8dc0cc4581811e 0x294427e89350aaa 0x11347368a808333)) (q (w 0x3b345b389ad08a2 0x24a42aa82370bee 0x6643a585811466 0x1e641d283010c5a) (w 0x4ec04783bf000e 0x81c048835f006a 0x24ec48d88d28333 0x3ef416943019232))) (q (q (w 0xedc18e8729072a 0x1cbc21082af091a 0x1f240098035077e 0xe7c7d6821f01e6) (w 0x10e439f8cc90602 0x7c44e987c510e6 0x1e642be862d12f6 0xd7c09d808f0026)) (q (w 0xd40488199040e 0x194c77e87b50333 0x23a157c08f040e 0x48c04742d39dfa) (w 0x5600d80148247 0xabc65c8441073d 0x24409d82070332 0x374103401b806a))))) (q (q (q (q (w 0x6644c980350122 0x5f407a858e81bb 0x212c06e87c5064a 0x81c65c83bf000e) (w 0x264c01a80910276 0xabc48c899f0332 0x189c2f7820c81bb 0x3742fa8526841b)) (q (w 0x264c48c8b67041a 0x32e401a813b0036 0x81c0488199055e 0x6e5e885b7188e) (w 0x3760f8862d0605 0x5e2106c9df13d6 0xb7c41887c5039a 0x2e7c222813b03e2))) (q (q (w 0x249406e8930839b 0x16dc65c820d039a 0x81c5e88091006a 0x1e4c2c182af0332) (w 0x664103865317a2 0x6c397808f0e82 0x1bc457f80348037 0xe8402f8b9e81bb)) (q (w 0x666048816f0036 0x37f440e834d1fa9 0x15d418d41cd8e06 0x342c18482c909d2) (w 0xa940e685370dfe 0x1cbc36189971926 0x286475f867912e2 0x17c0cc85c1141e)))) (q (q (w 0x2440b7801b0742 0x128c1648c42840f 0x1bfc68583090636 0x286475f89710a6e) (w 0xe8402f85c1141e 0x10ac048816f0036 0x3c642bf8679196e 0x310a106c199040e)) (w 0x5bc00d83a100be 0x2af8122 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(3,1491011),(4,534855082711522775972787028022),(5,1396151622304178198),(6,1805979735667294212),(9,163),(10,981900731069595794),(11,127008962437301),(12,123709488013469),(13,16711999540),(14,8449626698791435518086),(15,14631420108),(16,1139537711398125655),(19,1261025489527685125),(21,1139537711398584407),(22,10773348923201055662093),(26,16711999542),(29,8302007699759789449364),(33,77681453790995006733983796),(35,76170776127303093832450181),(38,20106723535092572172617941517043179542),(39,16979533911),(44,29319919527919614054105110),(47,9335092931777203462169),(48,117661570228367),(51,74356280566225577106915463),(52,59847953106111429574983815),(54,1022569303526504009374862876676),(57,2031784),(59,34155733495824480477544465),(61,125908243038405),(62,716156463324733575),(69,544750442702763470776028938353),(70,11437373174605322559513),(71,1474612),(72,16711999512),(73,386605299501656585157741767432309592686596),(77,53175367506875337320618076055888175129),(78,3434695894438987097817200238263217387271823380),(80,69823436044574058253271172),(81,389300641935207681905832873525591345864708),(82,14020088513050473963580),(84,14094852763866106617878),(86,71938096854073946101915783),(89,68009715098090362155139208),(91,74357461319992923332534415),(93,299612320325443395514253123604),(94,515045321926098099812703469702),(95,1008912431551160473),(96,114860939934234693262360653),(99,77379554481080116186423441),(100,8523368657784919023751),(102,123617277219031559224901678),(103,436893148682518559),(108,1033125767164584837124),(110,1720511962894098491),(111,940927521757171778295085572116),(112,9076798002144061571207),(113,69823915677937673893593235),(114,972861639667990544),(115,3579060207450451075097),(116,29319845686869884097708052),(117,9798992004),(118,118761350340756),(119,19647332235249081641074710),(129,2535462150797482577205063485456408),(130,8043753306917111496837),(134,968373436358566035),(143,1135034115060072581),(145,10537312308),(147,810733705035423879),(158,36557684857128993526488914619855372424),(160,240186664156296377263158665238),(163,1004420378809450654),(180,9445872501802294026388),(181,945889561694426729069674815510),(182,8523251546600273862791),(185,114852565094379492051623968),(186,15532302638996890222600),(192,37782510923156366763040785),(193,869295344537821319),(194,19647258425752038678978582),(195,711654512695975969),(197,1445708812538994720),(203,10469974044),(204,1139547610426409174),(205,389300641935232441916208542080267184160785),(208,10201538584),(209,139103321989303),(210,1270082716897075218),(216,75564874335441879278280851),(217,8523265057398753345686),(218,9445872500154771898583),(219,4612122911576070422557),(221,36890498918795727779632172291293675664),(224,12618036868861837647879),(226,139104932864188),(227,6247244621162348395399592877989894),(230,74357756490422700509610153),(231,4612231007314452684855),(234,34155733495837676966060064),(235,423386195876323335),(236,14905446626656480772125),(237,125358352932996),(239,136904298922177),(240,4612122919271846354961),(248,15238050989730165088281),(252,5760439563852157033776580529463316),(253,14020088513050473668653),(254,563003284097769503),(256,1035947775090065607),(257,864796143695151248),(258,28412155107918484628250644),(259,9335174024612405756069),(260,41875245954137323988826706779428782220),(261,176480005636158),(262,9335174024612405756111),(263,3579060199205053571094),(264,9335079445721628950732),(266,37782510954681564624494617),(268,67102393593621030745907342),(270,210022760947806),(273,26296534923593984560586777),(313,103366241058963),(314,279804977834402326029422370845),(316,1135033015347060932),(317,9445746396616225054880),(318,933443363538366714278230630431),(319,4612230989719984816164),(320,218259904036963),(322,135255434117283),(323,89618586804285),(324,15369609379),(326,819741999438700567),(327,16644243480),(328,37783064393032572460245033),(330,972864940955279472),(331,1040437628540100772),(332,10773348923201055662084),(341,4612172442924828983328),(342,544983388029968409),(343,9335174024612204052593),(345,540419908405385789073630399235132445892629),(346,16644882552),(347,1040433780048076967),(348,1035927981531652233),(349,3800277004653611393031),(350,1261038133911388167),(357,1139537163924217958),(358,106113879220276),(361,16979828788),(362,15436669071),(363,1540282755445891091),(364,18135916674775919785852948),(365,96725429056282854917668884),(366,609136323133427085377342275743),(369,1139534415212847257),(372,4990044759107632541712051183304840),(376,69823657410009289765101700),(377,544953148775759880),(379,1108012517094465743),(380,1806001728584532012),(382,16711950519),(383,67299104108408413215215053980158861333),(385,1855545175393943584),(386,1040455773166428295),(387,13909885416423077429303),(388,102266259734690),(393,122113314206249757130006560),(395,1697925782686834733),(396,544995482657988640),(401,567044850418962585529831628948),(404,8191345248066774179987),(405,69219341880469543971930260),(406,16643915877),(413,138554371571901),(416,3579060199205053571097),(417,105016045478050),(421,7785390790851347792020),(428,7969961817126437175348),(432,1000289707808124493122297569312),(434,8412706209390170570900),(435,4501442453730211651613),(436,548888),(438,1121523315238363295),(443,4564054720894298257203219592708231),(446,869296994543485073),(448,67102725648525156399825031),(449,10330415388002196004872),(450,62870046294216368882516103),(456,53171412006145085557749886066492489732),(465,232759023736076107084845989908),(472,10330415389651463372805),(473,1076480171736342663),(478,103365100077108),(480,56826646987983072070371289755791048708),(481,277330607474187983474303238160),(486,1031445275443626117),(487,544953148775776276),(488,1400686561704026167),(489,104465886920854),(493,2892057),(495,103366240968851),(497,968380035039117471),(498,126035017979635242799349786),(499,37783101264002722212061209),(500,4462647634006995484622141202268293),(501,4169401057655331938335),(503,16040706235),(504,17181909145),(505,7969808678796523634833),(506,1387141674538803220),(515,34155733495845923638968337),(520,307041168638461097597651427356),(523,9334921798841399500947),(524,8781690634858510205062),(525,1139514621721690274),(526,232759023736076107085114449942),(527,139103322169540),(529,139101174472756),(530,77378373722796522057474193),(533,125909249327237),(534,9335065917328211648672),(537,125908712800453),(538,5111711971772587458231506138464396),(541,14905446628856175190060),(542,14352044306644888551455),(547,1567320846489067548),(548,7121298999746523029649),(551,210013029621791),(555,9076870067985174937806),(556,74357239914028594649202823),(557,8449478085502700003490),(560,860288145685758111),(562,51177306242105847302383458256748224518),(563,58337607564905675761115289),(564,105015575683230),(566,124830114095222513684111382),(567,1139533865389334624),(568,114859759342613973703311405),(573,36876406926330942429200416),(575,3209981195944106106905),(576,4169256927621164466193),(577,120411020042388),(580,116010624778388),(588,1031423831812808851),(589,3800466176181140906025),(590,14648255077280829849604),(591,4612122919274396909628),(592,224307217989731),(593,887298196832829572),(594,103366039601204),(595,950348591616016516),(596,1040450275608289415),(598,1459221259950268420),(602,125358017388676),(607,3813571725788089097428966604677465285943738412),(608,11363757329598631878681),(610,74357129229057803783684231),(613,1711436585126035516),(614,7969961819875954598036),(615,120960775782483),(616,945889561694751009135110316114),(617,869298643609600052),(619,29319919505392267518197769),(621,4612194981814492127285),(622,9076798003793396162695),(623,15680241429891399680048),(624,15053020595190753755202),(626,1720563079982800927),(628,932334193106534532),(630,8449455562004655816817),(631,11363757328498919055401),(632,1801492083522560018),(633,15369412741),(635,1585320401457225760),(636,77380587498737247328641172),(637,1711436586065436741),(640,128452353245149422426816524),(641,125909249695949),(642,1153060607324987597),(644,67707446749699107198189704),(648,1026907583170666551),(649,3914970570949589667401711255453828),(650,8449383495065305981060),(651,963857185367072791),(653,210015110176847),(654,563016477566214189),(655,1002816059063645395572853194758),(656,69218124476437017641869460),(658,227056735150159),(660,8744788131264694026421),(661,128452427041132916653998094),(666,8191322758108935544991),(676,34155733495845924578508832),(680,1878034033922203674),(681,12987070831176427241489),(690,15034097808),(691,130857387475110),(695,563017031751532604),(699,9076770979995400216723),(700,7932955736241568268447),(701,9335052421375286550675),(711,1787965337627672585),(719,1540298698364862486),(721,8117414157133750182035),(724,1121519467080974422),(725,999917878962077846),(727,1013396238090027144),(728,11363757328498918924313),(733,138555176222816),(735,7748727293939270622022410609287230),(744,58488567378209363114481932416573603872),(745,11806479192864682352657),(746,188022595969046),(747,136904701649089),(748,124826092304153396034289690),(750,36889991858555333887445759131617804433),(752,67102393467518591576449166),(754,136904298733721),(755,1139536064412590180),(756,9224385467181551575197),(765,549710363957796167558068674705),(766,1040432131183157383),(767,307041169708493860410606764060),(768,1062975421309206734),(770,66498890018109782437937286),(771,945889556972060246200029601814),(773,8080520668986331078804),(778,9335169517714511872120),(779,348491185552425198702022601028300457607318),(795,1540281106178498585),(806,554661822473859659052858130574),(807,2398346975800010866710),(808,1010196854899879905402200621122),(815,1139547611432755353),(816,626464157218677831915835392145),(818,980554900497293909559236362269),(827,16913375373),(829,9076770979996205965462),(837,4612122918174616682528),(839,846784538363160590171068751897),(840,136349642727448),(843,125358822563987),(845,16980582625),(848,16711999713),(849,15301738599),(851,136901345706137),(855,1139536614974202029),(857,1013428126947205273),(861,76472860093831350999777426),(862,3800466176181140906009),(864,69823657410009289765150852),(869,227056332455986),(871,1585329197751697495),(873,544988884917018649),(874,1135037413594800300),(881,13429734148748914294828),(885,170982246170686),(886,26296424243129542303227924),(887,138554371571884),(892,1720442134777831503),(893,33551491928950896100589612),(894,115465919339359775612452942),(896,16040902862),(897,16040706222),(900,1585320401323090000),(901,262462633466165444101101944862),(907,139104932864148),(927,1261061223655587857),(929,5192923325414011220623764684701848),(937,1031443624297406628),(940,1121500773102297238),(946,15790975927630359339028),(947,14020088505352482988085),(949,34155733486830477845692441),(950,103374594981762691779411975),(954,1153060609606557853),(955,1261023840260243473),(963,1126021967331451037),(971,23386847556020356850079917758045280797811241386137),(973,1769950938648330244),(974,5132068668962635871980456785469597),(975,15237402456538739040278),(976,2040023),(977,113945870644100677342052405),(978,1823994134176776196),(980,118759403888787),(981,29319919505397767626555414),(982,4612100397425888780319),(983,16711999703),(984,3547445),(985,16712122521),(987,3318029),(988,4058720597062372016160),(989,127008962322565),(990,1769972931565568044),(991,436884901539864605),(992,7121303503895436451997),(993,1265541735216627734),(998,3514649),(999,3547417),(1000,3219739),(1002,11806353092076257116189),(1004,8191327264457945768071),(1005,3514653),(1006,3547421),(1008,3547423),(1010,3318049),(1012,96718677764131257546350633),(1013,3219749),(1014,3252517),(1015,51177306242105847302383458256748167174),(1017,3252519),(1018,252559716987521837668862312452),(1019,125357211459648),(1021,262472305979671133941301526556),(1022,14794766178158820032578),(1023,74961924027104715891810367),(1024,14942340130748496445506),(1025,1819512527466643500),(1026,1842030525603495980),(1027,9445746396615620960409),(1030,123616797346970017514979344),(1032,15385147558008749203476),(1033,3121461),(1035,51177427936563469212387987540404125700),(1036,8818336395886077386897),(1038,1108012517094441158),(1039,77380587539282838114705577),(1041,3547447),(1042,77378373745327714468077713),(1043,11363649248705133256724),(1046,3350847),(1047,138003474841748),(1052,3547457),(1053,3252549),(1054,864771401797632064),(1055,6641530511650326749316),(1057,3481929),(1058,3514697),(1059,3318109),(1060,2271904730338006202848682145497134),(1061,14610298737421724516418),(1062,1878068121400131634),(1063,1040424433662099591),(1064,1134987379439861884),(1065,932334193576419462),(1066,963850593599782998),(1067,819735405523927094),(1068,1035908187637710950),(1069,1035951066040688711),(1072,537325523583176502069211308166),(1073,14093875475599671697463),(1074,3514711),(1076,1008886589873487968),(1077,9445800424966601416864),(1078,76473782489586229948162196),(1079,84122639843460),(1080,1040435979809554582),(1083,9335065929974876938374),(1084,1884328),(1085,100067639189659),(1087,3579060207452061687830),(1088,1013428677172691077),(1092,15436611648),(1093,999917878961578119),(1097,7084373967159050666048),(1098,1860053722890649650),(1099,940903648829938181982963867708),(1100,1261089810957910024),(1101,8523409190731656716435),(1102,1117012568181407864),(1105,13909408048607880814645),(1106,8523368657784918974599),(1109,7268841412844082880644),(1110,9150409303414520447096),(1112,1715933586945458268),(1113,14905446627756126617644),(1119,860288146155643045),(1125,8486204919017993150497),(1127,1585320400316006429),(1128,76171477229694630099386528),(1130,100617461989529),(1132,8522940750940877602871),(1144,7969961801184122708116),(1145,876630),(1146,84628386433217747979804692),(1147,716156463525970052),(1150,1121518367771648162),(1157,972883632921452694),(1162,7969754636150751002757),(1163,6936816843472422781061918690951172),(1168,74356907723996135383269511),(1169,120960708944025),(1175,824250001945468991),(1179,869295344537821337),(1180,79172354187345),(1182,10537312390),(1186,689133764974657566),(1195,139103322169492),(1196,139101174259764),(1197,5111776354931606614421562975297691),(1198,12618009843415246102553),(1201,1071983720075411639),(1204,1724912745834758166),(1205,125906229543045),(1206,562997785868541983),(1209,34155733495824480477560849),(1211,7969961822626344386713),(1212,66498889887485050399801476),(1213,5838921759),(1214,1720443784515035223),(1215,77378373754328316653076637),(1216,1108009218291196102),(1217,4612194975767178092576),(1218,767611684168060962188527058950),(1219,7564052382712339865754),(1221,123709488029855),(1222,563009333357953084),(1223,37780887443024900887027720),(1224,115465919294318281243648078),(1226,2150175607069490846926199471661060),(1230,4612122919271846379549),(1232,19647258394216945212882952),(1236,4612122897831369629721),(1237,1265541735417896985),(1239,123314344747334449559617602),(1240,9445746397715736567965),(1241,4612109387032487518233),(1242,4612122915424159850521),(1244,7637807818416556556438),(1245,37782842865465004040388637),(1246,118209782145156),(1247,104465886683271),(1248,9298267022916855414939),(1250,16711606425),(1251,309519164374105167747145441300),(1257,4612109404625277739030),(1261,15238051037014467027031),(1262,99516809379987),(1268,4612109404625479065625),(1272,10604191774),(1273,210014103625815),(1275,37783396267791063617626129),(1276,9076811514592278274198),(1278,84628017354219986402648089),(1279,9298199470572785991844),(1280,8523409190178344132761),(1282,3579060207449779937300),(1284,1116972980930379896),(1285,96718677692073663508422681),(1286,11437373174605322559519),(1291,8302021240248908120223),(1298,12986944728737795022865),(1304,1400688211173105726),(1314,15089733919008555704326),(1316,125359358943328),(1318,12618009843414642122777),(1322,19647258425752038611853334),(1323,1540287703718486098),(1324,626473226892776309469433274421),(1325,968378385771700374),(1326,9334863232799689334808),(1327,210015110283326),(1328,1720443783440949279),(1330,1589875678131183638),(1331,56826413324834500674486412),(1332,28412966809682178847457300),(1333,28412966809682178847457288),(1334,4612122917624860950560),(1335,108313439240333),(1336,1396146124611641369),(1337,869294245831483545),(1338,3383639),(1339,3383607),(1340,18740379584583234373206036),(1341,1720443783642275871),(1342,3416445),(1343,3121505),(1345,37783433354953239219109920),(1347,77380587498735597725696160),(1348,130857387319462),(1349,14698553488),(1351,544759509646406076895413289100),(1352,7895918115861831000198),(1353,3468379716618840866835),(1354,1589822349669490710),(1355,14362288214),(1356,126458199416918),(1357,1139534415145140310),(1358,1540282755446104086),(1359,1135033015346733189),(1360,138003475005588),(1362,1396149973036736534),(1363,31133049881308641494245398),(1364,3383679),(1366,4612122919272450531357),(1367,4612100397426224365599),(1368,703187724824897537175839735820),(1369,1107986124788383891),(1370,11363568183911840456729),(1372,269902968640626434001976442908),(1373,2068969201561778894193766430818310),(1374,12148039833),(1375,869299742987010207),(1376,7969862721992052097160),(1377,15839568035),(1378,1585320401456832529),(1379,1013430876531761305),(1380,9150310206077084893214),(1381,140754468380829),(1382,869283249036984350),(1383,65287639638491247896166430),(1384,6567757048903082606739),(1385,3137889),(1386,1724931989905735712),(1387,139104932602009),(1388,4501428928088392564768),(1389,1855536379099480096),(1390,100615985537171),(1391,262472608284849956900842233900),(1393,544971293066657824),(1394,29319919527919614859722784),(1395,3514721),(1397,1445708813008764960),(1398,2629941),(1399,210015110414430),(1400,9076811512392851906713),(1404,9445746396066468855967),(1405,210015110414398),(1406,37781330218940160975044630),(1408,139103322169477),(1409,16711876823),(1410,123708212748441),(1412,3137857),(1414,2531449),(1415,544971293200875552),(1416,11363649242107861958661),(1417,869283249036443676),(1419,136905708282049),(1420,135802303979668),(1421,869296994543542434),(1422,544965795038658580),(1423,1441187618577842208),(1424,11806425149670160539665),(1426,1387138925356941332),(1427,16711876791),(1428,139102717714579),(1429,262470492037476332793191841836),(1430,11437373172956055117849),(1431,1153060606586691772),(1433,12617949331),(1435,9445872513898734166197),(1436,9445602263833949544608),(1437,120960776331412),(1438,7708078289670807604500906595754034),(1439,15237433991081509568534),(1440,77380587498732848208527522),(1441,1265564827444183072),(1442,29319919473864323361013792),(1443,1139529467074683028),(1444,103366375415956),(1445,139104932602039),(1446,105015844151461),(1447,3416373),(1448,1013430876867543236),(1452,8301967165713808564359),(1453,120960775921797),(1456,8523413694331284504783),(1457,1724914395572043808),(1458,1720443784716337231),(1459,436896997912608790),(1460,1855516035382657044),(1461,1000371008327802053104945807404),(1462,103366241173657),(1463,7895967656007152246870),(1465,14499438108649850052614),(1467,9335052421375286984858),(1468,1720443783642538031),(1469,7637744768020833730696),(1470,122113314174702019414425632),(1471,547227834528895546174341185669),(1472,1860038328989499414),(1473,7748474768760792842387),(1474,349852148927503761762194933691601900609633),(1475,125356540370998),(1476,9076784491345179041942),(1477,968374537346662550),(1478,118208439959606),(1480,37783433305389451108917273),(1481,262472003526792244406432153644),(1482,1391681012522254396),(1483,37783433282875301464145940),(1484,623993416772076007855203000468),(1485,2398346975800010735636),(1486,1711436584387518493),(1487,15302574166),(1488,16711868569),(1489,208915598639164),(1490,208915598770236),(1491,208923115102268),(1492,3121463),(1493,1396151622304153638),(1494,118761349423125),(1495,1855518784765788192),(1496,869298093920936096),(1497,29319919473851127208026134),(1498,4612100385331260686367),(1499,7969714102104837128325),(1501,1400688211777126460),(1505,1585320400517324825),(1508,193520556802127),(1509,3449175),(1510,3137879),(1511,1261029338288168967),(1512,16711999704),(1514,3449161),(1515,3137847),(1516,1387177408666705956),(1517,5829855722268025618455),(1521,1135033015347019972),(1522,121509860581509),(1525,54407417829810946884247607),(1526,67103463518288104782012558),(1527,37783433305410893599178784),(1529,1387141674270367780),(1530,100617461989524),(1531,4058720589364112654367),(1532,1139531116677685405),(1533,972865490711134229),(1534,8523409190731657134287),(1535,1396149973036736550),(1536,1040457421293019302),(1537,1139514621251829917),(1538,4501442454832206561312),(1540,11363757328497979400217),(1541,995397782834733202),(1542,4612122918174146879519),(1543,1585329197751713884),(1544,2810167),(1545,4612230989720119058468),(1546,8449613206687204286623),(1548,1121484278414360724),(1549,93702598165064096694992915),(1550,208915598770268),(1551,1396151622304178214),(1554,136354744500320),(1557,29319919527907518889558048),(1558,37783433305411991298629661),(1559,19647332235247982129446932),(1560,1585329197751697440),(1561,12987016787981905698841),(1562,37783433305411993916112928),(1564,8523368657784918950023),(1565,17181909207),(1566,37783433354935644885319712),(1568,122060220588185),(1570,14362001449),(1571,14362673238),(1572,1013416029299310728),(1573,120960776052883),(1575,118209782268051),(1576,14020088513050473570349),(1578,262470492037476332790507159556),(1579,8523265057399155974279),(1580,896314743211597958),(1581,9445602257235269116061),(1582,1031448024223162516),(1583,12987016787982039646225),(1584,1787965337157812228),(1585,972892978501722245),(1589,1867944),(1591,8523395679932775022742),(1592,117658348167263),(1594,1031427681043259561),(1595,8080394567646874599564),(1596,980554900497293899663631712285),(1597,58337681351883070110957725),(1599,1031445275376517253),(1600,860284847150874779),(1601,210015110283311),(1602,1783483730447679532),(1603,1711436585126035539),(1604,8117513229725864738840),(1606,16040706239),(1609,1139537714687090857),(1610,8264857501485405077600),(1612,6267574085787558647063809985314860),(1613,1031445274101579924),(1615,7895909108658213396501),(1619,9187491959239500570760),(1620,1540298698834763846),(1621,168797668150216573936684183442075429158916),(1622,16912449657),(1623,8117414155484079988869),(1624,12987219449965137100830),(1625,4169256928720676110353),(1626,29319845686869884097691656),(1627,1139536614974136484),(1629,138553766936689),(1630,1117016417478754424),(1631,7121204408210355814535),(1632,15301812336),(1633,1867897),(1634,17181909217),(1635,8276168938333729681868740755030082),(1637,16711950529),(1638,26297162157928486959104025),(1639,1135012671898640540),(1640,140754200477849),(1642,68727597662268),(1643,4612100385331260874784),(1645,4612077867333123825689),(1646,74356059173768746019111074),(1647,1013428127618293917),(1649,19647332181193240051105812),(1650,14647012062339038109700),(1651,69823657410009289765077124),(1652,846776246755074181),(1653,117661570228358),(1654,36876296074709370749034521),(1655,120960775856275),(1656,1261037034869563397),(1657,3456759802610970293228846808983953707041439748),(1658,1396146124611698710),(1659,118761685811348),(1660,11806479192864883712025),(1661,1112515566226948150),(1662,1585329197751197713),(1663,136904298913985),(1664,9445602249538486378641),(1665,56826646987983072070380302455355416580),(1666,1720442135448969310),(1667,262463237744553761984097697801),(1669,1121523316177813670),(1671,4612230989719984799776),(1672,614085362838499057492575682680),(1673,869298643609600157),(1674,138553901154417),(1677,16913318012),(1678,262470492037476332793527459884),(1679,138555176460412),(1680,1720443782971187231),(1681,77378373722804218773110941),(1682,9445746394416664543327),(1683,118209782243481),(1685,138555177050236),(1687,1139510222534189209),(1688,1441187618913247257),(1689,9445872497404247711892),(1690,16912687228),(1691,1711436584052072501),(1692,119305065381912),(1694,123709756448921),(1695,972877035583119493),(1696,4612122915424361177113),(1697,1108009218291196054),(1698,5131994375935777747448446611333268),(1699,117655261208647),(1700,1108012517093875847),(1701,76472859994752709356159124),(1702,972892981387763865),(1703,1031448570488758405),(1704,124807187701924),(1706,124806717800596),(1707,118210654806169),(1708,136903761199128),(1709,15302197369),(1715,614092615175764979025311727736),(1716,12987070831177568362525),(1718,999917878961954963),(1719,37782141889192951520952351),(1721,9445602261084432236694),(1723,136904298733751),(1726,1121500773102297223),(1727,1139534415280095380),(1728,1139516821281816738),(1730,1112507865954984069),(1732,7969817686545936883860),(1733,1720443782971269151),(1734,7896021713497137275014),(1735,125355601207437),(1743,68916889154720540321357977),(1746,869298093987987519),(1748,8412697201091672653972),(1749,1396149973036507155),(1754,8744747577974843482260),(1756,1720435537305067551),(1757,74357461301979076927676551),(1758,9076770979996205637767),(1759,1139529467074879645),(1760,9150589481488032718968),(1761,968389931113570457),(1762,1720545485649223727),(1765,869283249304879120),(1766,140754200355032),(1767,154489571754046),(1769,208924121587772),(1770,1711436585461653564),(1771,1711436585461653596),(1772,9150553421901131186296),(1773,210014908588079),(1777,1139516820879220884),(1778,9076838540038265684103),(1782,77380587498732848476881044),(1783,25636462686),(1784,210013029621815),(1786,120960709066900),(1787,14094897806459651350560),(1788,1441220604597854240),(1789,792726454291079303),(1790,16040706225),(1792,1585320401322639391),(1793,1441187618108071968),(1799,1720442134375030846),(1801,12987016787982039588881),(1802,136354743648297),(1806,13503521126143398363185),(1808,614083549412826601206813065336),(1809,1117012568180719693),(1812,1026939476390346884),(1815,1026940575633998021),(1816,557138307421240675575851663511),(1817,14942340134597927993410),(1818,14610298741271156064322),(1819,136903963369620),(1821,117661570228361),(1824,29319919473846178935898120),(1825,8523395679381877997718),(1830,1108016365720846471),(1831,15237433991081509568537),(1833,4501501003276764282912),(1834,36876406926330942429298720),(1835,66498484090639526938181777),(1836,62870636662092569238446220),(1837,53198639737299335484866695),(1840,972865490711109768),(1841,130307430326404),(1844,1720443784716410942),(1845,9150566960191495512184),(1847,1013416029299212421),(1848,14020088513050138124341),(1849,58337681405932862709162129),(1850,981886983952621719),(1852,1585320401456799761),(1857,1139534415279980692),(1859,609136020865042665328319053961),(1862,14056855885013754445856),(1864,1540298698834763798),(1865,972865490711019653),(1867,37782510954696409440813088),(1870,129757741858853),(1871,74357424381469331744276614),(1872,972864940955279495),(1873,972865490711117959),(1875,1031432078955454612),(1876,9335178527112722612397),(1878,126045163959114853190877234),(1879,12986944724889504325663),(1880,129757876101284),(1881,5903665252851260727429),(1883,1108004270018969750),(1885,1540287703718486038),(1887,1121527164602982497),(1892,1153060608667295932),(1893,118207768846472),(1894,4612122917624860639254),(1896,15089828501747556081668),(1899,139102650605721),(1900,544969643463712790),(1901,9224480049372071608498),(1902,1387141674270367764),(1903,1396151622304153622),(1904,9445746397715199426717),(1905,1130525566757953671),(1906,120960776290437),(1910,887312492832915590),(1911,7932820615056929751176),(1912,3579082729299630088217),(1915,1884281),(1919,968373436022988947),(1922,846776247426293908),(1925,1860043277261791294),(1928,11806353092076122857501),(1929,11806353092075787296797),(1930,544971293066715168),(1931,9335047858390890127381),(1935,10330415389101976133654),(1936,1441187618913443888),(1937,11806353092076257017881),(1938,1585320401456848913),(1945,1387207095547764772),(1948,1139548160517439645),(1949,15385147558008279416877),(1951,13909236889828251287559),(1954,135802303979684),(1955,1720443784716410974),(1957,126035017979635242799374362),(1958,262474118076930293647676858374),(1959,1819512527936544812),(1960,1031445275443699845),(1962,66498188942734347585355909),(1963,1585388572453380183),(1965,6936696433977169444957),(1971,210015110160455),(1972,14020088513049668321325),(1974,1720442135247331383),(1975,1711473419906539573),(1976,1387176309222187044),(1984,14610298723676822274079),(1987,15089733919010300411908),(1988,981897982156128310),(1989,725166958697775132),(1991,13909236889828251312135),(1997,725163654659670032),(2000,53199193144132843315757192),(2006,10330568524684251570196),(2010,869299743725289634),(2015,77379554359467529997664415),(2019,11363685274753373192237),(2020,14094753691269427855407),(2021,8302007711304795758740),(2028,1116971880478351369),(2029,9150301217023463555192),(2030,9150598490336890331256),(2031,9150598493085333971064),(2033,77380587539282836839481501),(2034,7121298999746992775313),(2036,716156463525953590),(2039,136350717116517),(2041,10201391128),(2042,9076838540038198575241),(2043,1720442132025958439),(2055,135805055565988),(2056,76171071383307859187179668),(2058,12987016787981905371153),(2063,68915413338628502156787877),(2064,9187519004480455884934),(2067,4169401061503622692881),(2070,15436283928),(2071,12987016787982039916561),(2075,5192923322692747408753945948192913),(2078,1000352269977598010409617891360),(2079,77380587377132908483698833),(2081,1950091627557322772),(2084,6862963503626974257287),(2085,2292187139941215097370564656316460),(2086,16643981413),(2087,16644866168),(2095,16643981415),(2096,1040457420286337199),(2097,1108012517094178982),(2099,1117018059967438951),(2100,136354877866025),(2101,16643981353),(2102,136354877866097),(2105,136352327270441),(2106,16644571200),(2107,9445872513898667016349),(2108,702645111263600673),(2109,8264843959344669401113),(2112,1035951067181613097),(2124,136354743648369),(2125,15033172009),(2127,15435956265),(2128,1884201),(2129,126455112409128),(2139,1130507972356915350),(2142,77379554490089513927573649),(2143,5192910944804508034723052925460600),(2147,15089945617330784911409),(2149,544753163818933820264635596944),(2151,1376377),(2154,124807321936022),(2156,15436906617),(2160,15033376864),(2161,12214804534),(2170,8117414157133615865989),(2172,512564606734553706001419346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693017 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc15b8ff505d1 0x81c65b820d055e 0x17045078ebf1432 0x1cbc4b881990cf2) (w 0x5bc00d83a100be 0x188400f41998122 0x16dc0cc42078c1a 0x182430d801e8333)) (q (w 0xabe54a8bc2841b 0xb7e099863308a6 0x3d34174c33120c5 0x2f42180c68d0562) (w 0x8d44dd41998332 0xc762fb89248637 0x283c4a4863b1365 0x1d2c1e8800a864b))) (q (q (w 0xd7e22280ee869b 0x343e981a51721 0x4cc0968137004a 0x5fc0bc8ab103a2) (w 0x17dc40a87cd0fb6 0xefc00385b1081e 0x6c07e80350712 0x38ba006c091046e)) (q (w 0x38c4301860f0866 0x1cbc4c08d4311fa 0x962b88bfd0026 0x25442578dd51295) (w 0x7c3078a710b16 0x2ff401286450c7e 0x6c04880350ae2 0x69637a8d1c804b)))) (q (q (q (w 0x37343c6831b13bd 0x1ec445d8025142a 0xe242d8880f14ee 0x6c2078091006a) (w 0x1b043248600804b 0x1d8433c811f0dae 0x22ec20786b5143e 0xdb43a589750f62)) (q (w 0x203c53b8a711292 0xe240cc85bb0b62 0x289c048801b006a 0x6642dd8025141e) (w 0x942e085a8804b 0x6640068a1c804b 0x5e2012c7af004a 0x407c14b411f9356))) (q (q (w 0xc6e17d82c306e6 0x11147b68b091415 0x283c75f86f10e96 0x6643d78a1d0d42) (w 0xdb601a80910036 0xd400d89a9128d 0x1a845078199143a 0x168a1cfc7af0122)) (q (w 0x2f8c68988550b0a 0xb7427186ff0592 0x1cbc5e88a9f039a 0x3afc33c89710332) (w 0x249412786a1141e 0x1ebc1b689df004a 0x963d7839f188e 0xdb63b088131db9))))) (q (q (q (q (w 0x963d78025173d 0x1e347df897b129d 0x6c1fb840513ce 0x1fd21cfc025006a) (w 0x208c3e783c7179e 0x374c1b688bb01ee 0xbd4511899f073e 0xefc003868d0d9a)) (q (w 0xd409d81990712 0xbd604880250036 0x29dc1e383391e99 0x3dc53c81790f8a) (w 0x2b6a001c3890006 0x24401a81f10c5a 0xede2aa83a5804a 0x1ef21e8c6a11331))) (q (q (w 0x2aa476e80dd081a 0x5e43e387c5169e 0x1244c287f116e6 0xac419c90210d2a) (w 0x1cbc3468b2d078e 0x6c1c483bf000e 0x244012813b0b2a 0x32121f7c679006a)) (q (w 0x3742cf8c5105d2 0x19e46858695096e 0x219440d8a7d0e5e 0x3dc63088231192) (w 0x1c0be806f02f2 0x20843e68027077e 0xd409d801b07de 0x247a06ec091004a)))) (q (q (q (w 0x17040ef858d0c26 0xa7c55f832485d3 0xdfc13282ef091a 0xd449388df13c2) (w 0xfdc01285950122 0x3aa192c01b080a 0xc943dd82e90aea 0xba6009801b080a)) (q (w 0x2fcc185828b13fd 0x37416482e90fde 0x1e403780f301ee 0x16c40be817900d6) (w 0x206c4108b4f0f9a 0xe241df800707de 0x9401a813b0332 0x1ad41db83d10122))) (q (q (w 0xdb206ec6790036 0x288c17a839f01fe 0x6c01a86c70d9a 0xd7c4f142e98122) (w 0x6c1c485c103be 0xd404880250276 0x1e347df851083bf 0x77c1fb840513c6)) (q (w 0xf4417480dd143e 0x6c0098035076e 0x37636180250d6a 0x24b42e08613099d) (w 0x22bc07980fd0d96 0x2441cf8dd306da 0x6c01a81990712 0x8620efc6cd0d8e)))))) (q (q (q (q (q (w 0x2e1440c82b70a7e 0xdfc16e81cd0872 0x253c47289b50e82 0x90475f892d13ce) (w 0x288c11b82430456 0x28bc4cf867903be 0x66404880350e5e 0x87c00980250b2a)) (q (w 0x2cac5e5895c83bf 0x11344618c510bda 0x22bc43986550182 0x18b44da845112fa) (w 0xefc003874b03e2 0x77c75f86f10aaa 0x9401a801b0d86 0x11220efc09101ba))) (q (q (w 0xc6c4da8d130872 0x24a44f1894b11c2 0x8ac12081df1336 0x6c1d082370486) (w 0x9406e8013006a 0x2eea0efc6c30122 0x193c046834d0e0e 0x8663a5813b080a)) (q (w 0x1cbc10c8b1713c5 0x9404880350036 0x278215bc1df143e 0xcac28942e98d42) (w 0x249c689895b021e 0x206c2ba8b4f0b62 0xb2416183c701d6 0x2a7c4a482dd0562)))) (q (q (q (w 0xefc39787410f1a 0x66400d83890742 0x244012813b0b2a 0xf4433c8013006a) (w 0x43e012803512f6 0xadc087821905d1 0x6c01a86c303be 0x24401280dd043e)) (q (w 0x3f4207836c81bb 0x37635a80dc821f 0x1bfc1648d130115 0xb7449a88eb0bd6) (w 0x9044aa8709039a 0x25ec439821f046e 0x83c0f889ef074a 0x19e475f86c3134e))) (q (q (w 0xd409d801b0e5e 0x942ca8d2b0026 0x3742dd85550122 0x66406e8cbb0332) (w 0x3740cc8a5081bb 0xacc608849c8333 0x4ec1df8007190a 0x3747d68a4301fe)) (q (w 0x24401a80250036 0xe243e2880f09de 0x7c40cc80350036 0x26d4228844d0c5a) (w 0xd40488199004a 0xe9c1458296839b 0x239c22483f71a26 0x27ac49889a30e7e))))) (q (q (q (q (w 0x37401a813b0712 0x664048800d0036 0x942ca872f050a 0x10347e38760801b) (w 0x1f14407800c83bf 0x26d421c81cd03e2 0x9404880351a82 0x2c5c4f5400d8332)) (q (w 0x6c397868d0522 0x3745138199006a 0x22340ef880c839b 0x387411f8b4f14fa) (w 0x2bf440d8639066e 0x111404689e9069a 0x175c4f584050c9e 0xe243468a27039a))) (q (q (w 0x37401a813b0036 0x9400681990e96 0x25ec4a8400d8122 0x3406e8025006a) (w 0x6e08889dc801b 0x28c2012c61319dd 0x2bf201aca7108a6 0x58c41e4091888a)) (q (w 0x3485140dd82ba 0x9340a88eb28333 0x6660cc89a2839b 0x162a10cc421011d) (w 0x1b7c42542858866 0x40479f8c610fde 0x132c388874d01f2 0x103c79d856f1dba)))) (q (q (q (w 0x29f445487b10712 0x146465440f99142 0x29d420780f90ade 0x3fc0bd4291913e) (w 0x18cc13e429780ea 0x5ce0b98f4e84fb 0x31fc2588c7706c9 0x9345f280951bea)) (q (w 0x6600c808e8567 0x1c541c58335097d 0xb6c2f68a0b08f2 0x204453a88370752) (w 0x1f1c3e287cd169e 0x23a15bc243080a 0x1d640474115822a 0xadc2f9881085d3))) (q (q (w 0xe5c04742b78f8e 0xc6e74b8ae485eb 0x2692192c40519ad 0xb6a0ccc1990d7e) (w 0x3dc21afc23501fa 0xc6423c8e71061a 0xa6c04743198802 0xd96539808e8537)) (q (w 0x23a1b6c3b5011d 0x104c04743978772 0x47608e808e873f 0x23a1d2c3bb011d) (w 0x44404741098212 0x46608c808e8223 0x23a092c125011d 0xe4c04742a18542))))))) (q (q (q (q (q (q (w 0xe561ca808e8727 0x23a151c2a3011d 0xaa404742a7854e 0xed6217808e8553) (w 0x23a1dbc3a110f5 0x355c04743b99a9a 0xf4620d808e8777 0x23a1f7cd51011d)) (q (w 0x36fc04744139aaa 0x436086808e8837 0x23a210c979011d 0x296c047442f9b1a) (w 0x11266f1808e8883 0x23a25fcb49011d 0x37b404744cf8d2e 0x13f66be808e89df))) (q (q (w 0x23a288ceed011d 0x2b1c0474513966e 0x149e77f808e8a33 0x23a2becbf5011d) (w 0x126404745819246 0x160e58c808e8933 0x23a2c5c6a7011d 0x2b2c04740bf817e)) (q (w 0x175e3d4808e8b53 0x23a301cf45011d 0x3a9c04746099b3e 0x186e63a808e8c1b) (w 0x23a216c42d011d 0x34cc04746219a96 0x1976697808e8c4f 0x23a331c6af011d)))) (q (q (q (w 0x2db404746699e0a 0x1a0640f808e8cff 0x185a02fc3a100bd 0xe8401046178742) (w 0x1a5e1d08a5c8043 0x23a350c3a10e85 0x13cc04746a58ffe 0x1816302808e89e7)) (q (w 0xaa353cabd011d 0xe8441f402b8742 0x1aee1d086ba8d5f 0x10d2363cc4b011d) (w 0xe845f544358742 0x1b46599808e8d97 0x23a22dc45b011d 0xe84093401d803a))) (q (q (w 0x13b6276808e824f 0x23a36fc96b011d 0xe845cc4017802e 0x1c3669e808e8e0f) (w 0x23a387cb8b011d 0x33a404744898912 0x1c9e69f808e8e23 0x23a397c8d5011d)) (q (w 0x1484047434b8696 0x1d063a9808e8a43 0x822139c273011d 0xf7c04742098742) (w 0xf7e1f9808e8743 0x23a1f9c529011d 0x1ab4509401b8036 0x14a66b9897e811f))))) (q (q (q (q (w 0x284a03cc0790705 0x2a623a1c00d0d62 0x1aa450c474d801a 0x17dc07c873c8ea7) (w 0x18ac148865481f3 0x229c3668ae701f2 0x1c2fb873d0ade 0x6e207cc40f077e)) (q (w 0x15c414241b98bbe 0x1d8c2f582918b6a 0x303a2efc4e709c6 0x1d2c2ef8a290bee) (w 0x375451a88c715ce 0x177e52f88c114fa 0xea315c4130d0d 0xfec066403b8b86))) (q (q (w 0x17dc7468b9c819b 0xf3608d83cc87f7 0x37a32ac0f51525 0x28fa06fcb4f14fa) (w 0x81448746cd8d3e 0x5ac2d0475992a6 0x5ae5548a75167e 0x10ca3aec7a30e79)) (q (w 0x16d420f867b13f2 0x3483a47718ae2 0x1e0638f83968eff 0x3ba3c9c2271c01) (w 0x33b23ccc3890806 0x1e9e22280ef0e26 0x1d8c73884ff0dc5 0x37dc59546e3880a)))) (q (q (q (w 0x1ebe00690a08f53 0x343a9c7531425 0x2f23ddca1b0f6b 0x2a3c27584e70ac2) (w 0x3c08981cd012a 0x2b42008c25f0022 0x12cc30640bd85ea 0x2154427808e8227)) (q (w 0xa8c24c8b6f0226 0x23e62387bb023a 0x15ba089c27d0e79 0x17dc40841cd8bee) (w 0x145c4e4427d881e 0x15cc00a428d851a 0x4ec16c40158aea 0x19e03280668933))) (q (q (w 0x393c526860700d9 0x2aa453a862d0276 0x2f6a2b7c0ff00db 0x25ec4a945178a2e) (w 0x5e415887c28c0f 0x29d455480a88c1b 0x1b6c6438ef08f87 0x18bc27b8a7f0be6)) (q (w 0x1f263ca8fe289ef 0x2aa453a862d0151 0x6660cc89a28153 0x11cc4508a7d02e5) (w 0x5ce39e88a91072 0x20b42ce813b08a9 0x1f4e4248cc70ad6 0x1ea23ebc5571449)))))) (q (q (q (q (q (w 0x17cc2f683111bf2 0x39c41218fc915c6 0x20e43a584051746 0x2b9c44f8aa91152) (w 0x195a188c73d114e 0x113a3d4c6290bda 0x187472b444f8c66 0x1f9e2aa87b88fbf)) (q (w 0x1ec464c88bb18a1 0x50c3cc47ef8e96 0x112c5b147998886 0x2fca3fcc2251b16) (w 0x100c5cd430d861a 0x2ffc0298aa48fff 0x87c1fb82d880a7 0x202612e83bf051a))) (q (q (w 0xac41aa837300e5 0x1f1421c8a77078e 0x2036184817914f2 0x71437387570026) (w 0xa344048ec90ef2 0xefc321853d0a76 0x9ec12e821f0712 0x203229ec78b0c22)) (q (w 0x1de40e286e70eae 0x18441c4878b1d92 0x18341aa480d8026 0x203423e84851b02) (w 0x87c1c483bf051a 0x16aa23ec01304ba 0x11f458085ab8d5e 0x19ac29985310a5a)))) (q (q (q (w 0x9ec13488070a7a 0x11f6079878b0c22 0x1c8c2b888090ef1 0x138c079847d0422) (w 0x8463c5861104f6 0x24ca23ec21f05b1 0x11f407e8c9f009e 0x1de414683f70d36)) (q (w 0x8442c687230ae2 0xefc13d826904ba 0x8463c58611100e 0x201c50d805f0569) (w 0x17042da878b0c22 0x191c85e405f8422 0x11f60278a96851b 0x17e10885b500be))) (q (q (w 0x16aa108cebb1435 0x26c4335858d0a5a 0x190c58085710b6a 0x1a6c487804f1202) (w 0x1e2c308880700be 0x14ce0278a1880bf 0x16d40da86a11985 0x1e2c35f853305c6)) (q (w 0x1a84827453380be 0x1e2c2da8c3b036a 0x3f641c141b585c6 0x17c29981b48707) (w 0x14cc34d904e836b 0x16ae3c58cc48a7b 0x324c13785c30f2d 0x286c3548a3f0056))))) (q (q (q (q (w 0x16ac30a8a4f00e6 0x17c3c580130a7a 0x227202fc533036a 0x47431041b58c7e) (w 0x14ce02f826f12b2 0x10b476486e718d5 0x1e2c02f842304ba 0x7c3728c6a8a7b)) (q (w 0x124c81b81bb0c8e 0x16a4009853d157e 0x144c3aa84231d92 0x974216878b0c22) (w 0x18ec6e741bb80be 0x243c4a98fd902ee 0x286a0bbc04f0a2e 0x10e40bb825d9986))) (q (q (w 0x1a6c313848f01e6 0x1a0458d821f04e2 0x1d242118533085a 0x17c30885130eae) (w 0x5de00981bb0f16 0x181a216c6c51535 0x664216804f038a 0x6ec02f842302ee)) (q (w 0x1b1c22c84a282ef 0x107c58085b5165e 0x1c64391801302ee 0x108c3c586110a26) (w 0x108c252405f80be 0x6ee15083bc82ef 0x1a6c12e804f209d 0x97609d8a68838b)))) (q (q (q (w 0xd2a216c723168d 0x14645ad85931156 0x1e621a5c72f023a 0x848364513844a) (w 0x8ac099811e8a2f 0x2aa47fb8bfe823f 0x2822299c45114ee 0x14f60cc808500fe)) (q (w 0x16ae1ab836b0196 0x241a159c1210565 0x1d8a306c00d0d52 0x186c0cc4615975a) (w 0x70c2a880048c37 0x14cc76e8bf30202 0x228444f88230f62 0x335439e851d1152))) (q (q (w 0x70e20783890e96 0x22ca2a8c4450f45 0x31e2310c4510a3a 0x5e4467807519ca) (w 0x189e3e68ae702fe 0x2a42335c6b10331 0x13f417480eb02b6 0x18f405381fe82b7)) (q (w 0x7fe0478900814f 0x5cc0668ddb1c05 0x154c3d4880109c2 0x22a441c874b048a) (w 0x229c573889f1552 0x23c5cf40cd8e7a 0x1e046688c2482e7 0x318c02280431892)))))))) (q (q (q (q (q (q (q (w 0x15c42dc811d1c52 0x149a021c1730776 0x128c10c839f0372 0xeec2c086a70a22) (w 0x11608e85b9099a 0x176c2c184230c45 0x9bc02e888b1d6e 0x55c751818f1216)) (q (w 0xeec28585b9023a 0x12cc02141b98b02 0x5cc1dd81b9008a 0xba617781988087) (w 0x1292177c2190779 0xa8c0cc44fd8e52 0x45608a82ee8547 0x42608482f5072d))) (q (q (w 0x3bba177c5551271 0xd9c4a8450b84aa 0x1c42288c9d51262 0x116c22042a98552) (w 0x16e40dc83588883 0x2fc8674359823a 0x2fa22dc0430ca6 0x20407545278ca6)) (q (w 0x149e29380428aa7 0x125c24883951699 0x456130811506ca 0x5ca1b2c1590881) (w 0x6e4022435986b2 0x8ec2ab8bee808b 0x17dc285808311d2 0x6e41b389528373)))) (q (q (q (w 0x11408c874b0bee 0x108c10c8d351266 0xd944eb835907ee 0x26240218173146a) (w 0x116c7f7404388b6 0x2822021c5270086 0x10a022c14d02ae 0x1a72021c1731742)) (q (w 0x1b0c0cc4119859e 0x356c0b9ca4f017e 0x1244027878e8373 0x10c12a81b90a42) (w 0x5cc05f83bd0506 0x6e639284a482e7 0x78e0f18c0b0c11 0x10a051c7e10145))) (q (q (w 0x46418442cf809e 0xa9c27686f1096e 0x31ac51f8bf70f56 0x13f42c186a90aaa) (w 0x89c0a1862d0506 0x28a44a9893313ae 0xe542c180bf0cbe 0x11241de82cf02ee)) (q (w 0x293a08ccd350086 0x34d416781190cbe 0x17dc28841198b06 0x5de51389310e96) (w 0x275a153c5830f65 0x2532167c95314c2 0xb3c00689cf1a42 0x17dc1538932859f))))) (q (q (q (q (w 0xb3c4638ae70d9e 0xa9e021862d0d52 0x34167c6a91441 0x5dc1538a2906b3) (w 0xe4c33f42a78232 0x1afc0bb42a7854e 0x46608c82a7097e 0x2c6c0758bb11bf5)) (q (w 0xef414181bb0cd2 0x12941ca83a104c2 0xef46c781e282ef 0x171475141e384c2) (w 0x5dc0f182a901d6 0x1e3c25283a1072a 0xb4c08c811504c2 0x10bc25241158232))) (q (q (w 0x10c2ca8ea3031a 0x4542e1811504de 0x2c6c17a81b08087 0x32fc55f846701d6) (w 0xa0c0dc829b0376 0x1cc08ac043077a 0x12941ca8b390f1a 0x4660218255077a)) (q (w 0x66408c87af02e5 0xd9a021c043022a 0x275c4a989330bee 0x179403941158e96) (w 0x175c39385528233 0x46608c8c490b86 0x46405f83f100e5 0x3405f887880e7)))) (q (q (q (w 0x108c03981190f1e 0x1aa451340438086 0x10a05fca2100e7 0x2040cc4043823a) (w 0x4661c985fc8103 0x273a0b9c5e51441 0x18cc1fd41778d52 0x6e656b8d1e8363)) (q (w 0x6ee3b18bad0759 0x2d3c53e86151db9 0x1b3c3d087ba83c7 0x2e742fb88b915ce) (w 0xa0e0dc873b0086 0x52442c8d850f65 0x98408b8ea31216 0x3435482831256))) (q (q (w 0x25a453d42a78b8a 0xa9c4a682a988a6 0xa0c495890b0252 0x10c1c485c50372) (w 0x1aa400689c5139e 0x5ce00686a902e6 0xa0e0b9800d1479 0x9ac49882ef07f5)) (q (w 0x9ae021821f04c2 0x18cc3a58c2d0085 0xa9e0dc817312a2 0x29d447388731e49) (w 0x351c07585a10106 0x4a40ac814b0f76 0x27541c482a88107 0x4a40c98ea30106)))))) (q (q (q (q (q (w 0xa9c498890b022e 0x10c4a8863304d6 0xa0c0b985c50e76 0x245433540838372) (w 0x45c0a4814f01d6 0x95414185c51216 0x784498426b8106 0x10c14a826b11ce)) (q (w 0x1eec31685c50372 0x5cc39d80831742 0xee08b803a8107 0x5cc04185e5144d) (w 0x215c69380088107 0x28fc041905e8013 0x6620b9c083114a 0x229477b41b985d6))) (q (q (w 0x1f9c527417382e6 0xd7c19a881683c3 0x12c41c87b108e6 0xbcc1e78ae31152) (w 0x9ae07e84030e7a 0x2a9206cc02f01b1 0x1afc51f42838dd6 0x41ec48142a78d52)) (q (w 0x8a448742a9a0f2 0x8d448742eb92a6 0x13c49243659266 0xe86354893086cf) (w 0x3aca1d6c04f1391 0x29f45d343cf84be 0x1cf414388a11586 0x128c4b2804f10a2)))) (q (q (q (w 0xfc630f84f8850f 0x1f621cec39d082d 0x48408243fb8c96 0xa3612d828c820b) (w 0x21da20bc2650849 0x4c17844258b86 0x10be399892085e3 0x72220c00d0d49)) (q (w 0x11140a0401d8026 0x22e126808a8283 0xdda224c09516fd 0x101406f40b5816a) (w 0xd2e021834a81bf 0x3f221bbc405138d 0x96409e445b8e96 0x101e2ad8406827b))) (q (q (w 0x1772233c22b09ed 0xde40cc44a384b2 0xdee1bd819886f3 0x66214ec29d0331) (w 0xdcc0cc429b8536 0xdfe1bf819886e7 0x6621bac3750331 0x21c0cc40898112)) (q (w 0x2160428198810f 0x66203fc07f0331 0xafc0cc42a18542 0xb061608198857f) (w 0x662161c2c30331 0xb1c0cc42c98592 0xa7e14f8198858f 0x662152c2a50331))))) (q (q (q (q (w 0xb140cc42e185c2 0xb9e1738198858b 0x662172c2e50331 0x4b4001419985da) (w 0xade20282b68007 0x2c3c239830f0099 0xbb61518686809b 0x31ea187c2c70d31)) (q (w 0x1c4c45144bf9f6a 0xc3a276c27f0e7a 0xb1c1e9430f8e6e 0x123415f8d1289ef) (w 0x59422e8b8d07a6 0x174c5be44f9877e 0x376c1e144fd847e 0x37c429187d28787))) (q (q (w 0x2de44be8a4d0182 0x1d2c3168d41136a 0xa5c3fa40c189ca 0xeaa285c0550976) (w 0x144607f817b0052 0x157c075812107d1 0x32c05980d50156 0x313c07540b38c26)) (q (w 0xa482140cb810e 0x1cf413582f31152 0x8d4135c0fd0806 0xd9407e82d885e7) (w 0xb66202890f1266 0x14863aa842920ed 0x2792291c0b10bc1 0x149e00689070106)))) (q (q (q (w 0x914499842913d9 0x101476e423b8476 0x294c20287588aa7 0x6d632181b48b07) (w 0x15c425881210b21 0x174e2b88b508963 0xe1c39b82c719b9 0x175e59283ab21c6)) (q (w 0x6f42538c5721c5 0x1054395857517e6 0x7940f6859107ee 0x24c413485d701e6) (w 0x13b43bf8b0d1812 0x19dc374828b054a 0x1a0c34382ed0dae 0x2434027867914a2))) (q (q (w 0x1afc3628a19147a 0x12bc2e984e70d5a 0x6f614485c30c1e 0x1fd44eb84b71999) (w 0x124198816d103a 0x3ac5478d1306a2 0x15d413481ed08ae 0x24cc38e872b0ad2)) (q (w 0x3f407f80f70b22 0x286c14484e301e6 0x243c503860f0ba6 0x1b9433b868d0b86) (w 0x1a1c15182a50d06 0x293c36184af0cf2 0x10562e081bd09ce 0x1ac7ec837f01a9))))))) (q (q (q (q (q (q (w 0x1f340bc817b043e 0xe2409d83ab102a 0x33ac0328870894f 0x129a032c30f1f6a) (w 0x138c03289d7082a 0x183c2e98a1b0512 0x19dc28185c3121e 0x1a1c151828b0dd2)) (q (w 0x1a0c3728a4f0d86 0x6f42e084af0cf2 0x39c426a859e8513 0x1f3445d80f302f6) (w 0x20543d8820914ea 0x2fcc16c8953101e 0x1014487813b0446 0x3ccc033417b94a6))) (q (q (w 0x33ac3788c8d0fde 0x275c39b830f08ae 0xa243bf840502f6 0x1ba414582a314a6) (w 0x1b0c36b86e50cee 0x19e452786830d0e 0x174c50d8a4709c6 0x170c503860f095e)) (q (w 0x6f415a85c1037a 0xdc64d40678b82 0xdd472c40378072 0xf141be8da48073) (w 0x3420bdc387072a 0x27c202bc0d500ae 0x34654b90e312f6 0x34450d860713ad)))) (q (q (q (w 0x3a740dd40d18f1a 0x1d8451a86d70cf2 0xa020ddc74b1baa 0x15a425a88950cfa) (w 0x1634642850f007e 0x6f61fb83ff03da 0x39ba104c10b0319 0x5540754223810e)) (q (w 0x822144ce610322 0xe6c07542098296 0xafc04b84be85b3 0xc3e1bf82e501aa) (w 0xf6421c87290b7d 0xb1c236812907a6 0xdf65548a750e6e 0xf16144808101d5))) (q (q (w 0xa661d4802f0531 0x1ef41ff838b17b2 0x36f474f44158fd6 0x56439c83d31b86) (w 0x129e22587a288db 0x1e0a25ac0890321 0x74438981f503ee 0x53c47b41f58752)) (q (w 0x6b60d68b82829f 0x7de30e84af0b25 0x1cac2ba842f01d5 0xa86150872e885f) (w 0x10ae33c82a50855 0x2b3a25fc4b319ed 0xb5410d44d58102 0x5ce2b8817285ab))))) (q (q (q (q (w 0x3d32271c4b30775 0x3a4c14444e7867a 0x13b61ab81988513 0x3a7a287c2a30b15) (w 0xb1c065458b8ae2 0xbd415183968197 0xd6451344cf899e 0xf6445f819886b3)) (q (w 0xafc18445bf87a6 0x6a482480ea8baf 0x177610b821b034e 0x6e22f0c2a30af9) (w 0x52c4348a49054a 0xb1c1ac8a2902aa 0x25220aac0731442 0x1cf425387a3125e))) (q (q (w 0x129e51082c713ea 0xf640a582a110d1 0xb1c39b83930232 0x66208cc0731442) (w 0x25d40aa81b306f2 0x129c4f08a21058e 0x11bc51580730232 0x4661ac8a290b2a)) (q (w 0x21c075814b1565 0x1cdc16381190102 0x28a436280731442 0x2dc109411986b2) (w 0xcac38f8abf0612 0x15d40d381ad01e2 0x45c0c4808110d2 0x1fc460d81c3124e)))) (q (q (q (w 0x426c2158415192a 0x14cc2a889e1159a 0x288c4ba89f50a3a 0x25ec4a4889f0e96) (w 0x1cf445487b11046 0x11bc51581191396 0x19f41ac8a290b2a 0x2de0398a210cf2)) (q (w 0x4243c08e4d050d 0x19e421582a305da 0x1bc4362811d0086 0x2dc02189e11eda) (w 0x2aa40398a210e96 0x4644e5873d113e 0x28a42ca846f1456 0xd645148a4906b2))) (q (q (w 0xcc0188b2480e7 0x2de1ff83f48063 0x396a08cc2c71801 0x16fc0dc415580fe) (w 0xf541a182e6835b 0xc2414d82e88387 0xa1e17382c100b6 0x9bc10482230789)) (q (w 0xdec19742098b86 0x1a1214dc29f012e 0xb0637382a1853e 0x21e040808701d5) (w 0x1e9481e43598736 0xb140b3870e878b 0xfd60398a0e82cf 0xf12237d0c709c1)))))) (q (q (q (q (q (w 0xf161df80071b56 0x1c22181330099 0x3dbc525404d877e 0x136114804c8887) (w 0x34c04c80af003d 0x157400f405780ae 0x15e02b80af8abe 0x67c3a7838f07c9)) (q (w 0xdc440587d10f7a 0x8a61308bb6833f 0x132a14dc6e70535 0x3f921b8c84b0db6) (w 0x141c2b043e586fe 0x25c06a8b7b065e 0x129e1fa8902865f 0xb1c0ac80cb0359))) (q (q (w 0x21a283c679060a 0x1a20a4c1930292 0x1324164807f02c6 0x1fcc60d8c608abb) (w 0x1586286833a8abf 0x2542262c1630989 0x3aa026c90d009a 0x55203fc07f010a)) (q (w 0xacc00f80eb0132 0x16fe13285088567 0xbc22f2c55d0115 0xb246f245fd8b72) (w 0x73620781cc8c13 0x31fa30acce519e9 0x46c075461d8242 0x197e76581930c47)))) (q (q (q (w 0x197a334c4331be9 0x16e410f81870112 0x197e62780a0830f 0x15c42dc811d01d9) (w 0x290c02689ea8cd7 0x37e406683c2809b 0xcfe19f870a819b 0xf0e1d484110755)) (q (w 0x18cc2278b651655 0xc2c1cc85d68823 0x1522185c3d707a6 0x1ee482585498c62) (w 0x20e43d882da8baf 0x19fe00987c885b7 0xaba0bbc17713a9 0xa0a157c6330266))) (q (q (w 0x16945bb46818c4a 0x3ac2c68669035e 0x1a6426184c9127a 0x19e433f87350586) (w 0x293c82782a70856 0x194c23585eb0ae2 0x189c41b41af8f42 0x295233fc23d1e22)) (q (w 0x1a0e20183890266 0x20e43e787b10135 0x163c23789a08137 0xe2e425838d0716) (w 0x147c3db80db0125 0x1f7416d831302f2 0x1bc03a88390f9e 0x8f432d8e4110fa))))) (q (q (q (q (w 0x155420180fd0902 0x189468889d68127 0x281c52380930cfe 0xb1c30b438d8806) (w 0x254c4eb8dd908c2 0xb043ca87bf0cfe 0x413c39a842b0cf2 0x165469c80fd054e)) (q (w 0x281c523865308d6 0x4c52789330806 0x42c45280ea88df 0xe3448744818ae2) (w 0x1634079906d0902 0x15c4527846f1dca 0x6bc2f589330bea 0xe861d0892a871b))) (q (q (w 0x1ecc35781270b15 0x15c42db8e371dca 0x6bc1c6800d0e62 0x101408141278bd6) (w 0x61609981848207 0x6be69c81170b19 0xe362b88595121e 0x24410a80ff1329)) (q (w 0x90c20284451736 0x11be258889c842b 0x12c4474855d01d5 0x12c63128dc1080e) (w 0x1e1c261846f01d5 0x42dc25885351b76 0x59456e87390ae2 0x19e4150446f858e)))) (q (q (q (w 0x30f436b86d9146a 0x4c237843908c2 0x1d2c10a89d720da 0xe3412181fd12a6) (w 0x293c2028a07148e 0x294c2fb85f31266 0x3452093c1270bd6 0x3d3a10aca51001a)) (q (w 0xc2e00984390616 0xf5a093c7a1024d 0x4c23083090732 0x24ac08b8906871b) (w 0x11be3258c1487af 0x33a081c2310205 0x49a067c36b0aaa 0x428409344b1a0d6))) (q (q (w 0xa6a093c4b1001a 0x104197429b8862 0x5540d3807f01d6 0xbec126866103d2) (w 0x4c04b837b0862 0xb0415f838c8083 0x3ba0f4d0d507a6 0x18941c4844506c2)) (q (w 0x3844eb82eb0252 0x28442380c91872 0x2ca422380eb149e 0x6fc523875b1602) (w 0x1e8451485b50ae2 0x419a064c735024e 0x2c0439c89bd0ee2 0x32415340ef949e))))))))) (q (q (q (q (q (q (q (q (w 0x1162064c7a1149e 0x3ac25789d70e72 0x3d4467785d303c6 0xaac41986d9146a) (w 0x23a411f836f1642 0x1d2c5278791018e 0x15c4487846b0bd6 0x10140938a290b6a)) (q (w 0x3263d080c914a6 0x41841528d4f05c9 0x19e4182906301d6 0x3aa155c2c70e72) (w 0x99c5bd8057012a 0x26400f405780fe 0x99c7ee805701aa 0x15c40d7405780fe))) (q (q (w 0x17ac064816f0b2a 0x32616383dc8133 0x1894322820512a5 0x24cc48780fd0806) (w 0x26ec4c589d681ab 0x24cc52381271452 0x5d20d7c7a10132 0x34c42d688350252)) (q (w 0x6bc4eb89530e72 0xd942018a471376 0x28a406a890f01fa 0x2644998571024e) (w 0x3e1c27041758f42 0x160c225863d185e 0x6bc03a806f12a6 0x294c2f885f902ea)))) (q (q (q (w 0x262c3ff89d682eb 0x24cc48780fd06ca 0x275c6b686ba835f 0x243c0d789530d06) (w 0x28a404c80d51266 0x291c0ba87a1024e 0x3f41b28403140e 0x1e8404c8933121e)) (q (w 0x1e840938a290b6a 0x81613684b482eb 0x41b2133c0f312ad 0x16f42b88425114a) (w 0x1e845148175149e 0x112c2ef4361824e 0x189432281b512a6 0x26ea0daca4f0806))) (q (q (w 0x310433789d7043e 0xd845298791036a 0x24cc523846b0bd6 0x28a40ba85bd0132) (w 0x222204cc1270f42 0xdd47d04127801a 0x86c2d3854082eb 0xd141a385650c96)) (q (w 0x1b942499037003e 0x3f8c127877d08be 0x6d600984290a42 0x11740b2824f0a51) (w 0x1ec41e143458026 0x196c3dc887d08a2 0x1e8483543478712 0xf0e16f895286c3))))) (q (q (q (q (w 0xaae15582c7189d 0x10c652783dda0da 0x3aa1a3c6f3068d 0x17fa223c93d18fe) (w 0x18a431884c51c46 0x15c45038a470c4a 0x3f642ae8a3e88bf 0x15545238e41068e)) (q (w 0x2afc87c82b2868f 0x93c14d837f00fe 0x36ea14dc01317f2 0x3cc8368df508de) (w 0x15c42f5845f1c82 0x23a41208fd90aaa 0x2afc6e085dc88bf 0x1c643bd8ea90dca))) (q (q (w 0x3c0b1829b08be 0x93c5fc85a3088e 0x10a40df875b0bd6 0x275c1e18013149e) (w 0x293c2aa89ed0862 0x37d2007ca290132 0x58e49e80eb1eaa 0x12b2007c00f209d)) (q (w 0xebc26c80338066 0xcc43e581d91086 0xe742c7830902fe 0x20ec07584b701ae) (w 0x38cc71a8dbb0b66 0x3f411b85710c4a 0xc2214dc0130e6a 0x142407580b1073a)))) (q (q (q (w 0x9641bf855d21f2 0xa6c720806b1fb2 0x19e46ec82c1157e 0x189c40a906d0856) (w 0x8dc5038a4713da 0x293c2aa867d01fa 0x3aa214dc0131452 0xe6415f83091b02)) (q (w 0x5941f183d30e4a 0x275a1ccc01308ba 0x24cc2fa83990536 0x2644f68a29001e) (w 0xf744eb429b8bd6 0x293c14d8953023e 0x3c49980fd1452 0x1e844878361209e))) (q (q (w 0x168c3e08216801f 0x111c6ec829b834e 0x1cd46dd824f0856 0x413c1b0c0130ae2) (w 0x27b42f586a9147e 0x18cc4a98a4f0132 0xe6631285f71266 0x314457781a514bd)) (q (w 0x21d44398a7d1552 0x24f433441a58e96 0xd842ae864b0c92 0x2644f685eb20da) (w 0x26a44a985f71266 0x17b40d28e1311d2 0x293c5238a070be6 0xd54554821c86c3)))))) (q (q (q (q (q (w 0x375405882c3115e 0x22c1fb8d130f82 0x1b34009837f0aba 0x384c4748361146a) (w 0x17ac4d48953034a 0x281c523809913da 0x17dc49985ed0be6 0xc14223408b949e)) (q (w 0x313c827821d8cf2 0x156c23d8a3f058e 0x105c4a988e90456 0xe6404589d7068a) (w 0x24cc04c89ed0bd6 0x4c527874b0bee 0x57414d408b94a6 0x22a0aec013049e))) (q (q (w 0x243c007878f20d6 0x3aa007c7a11452 0x1cd46dd808b8856 0x2b5437c429b8ae2) (w 0x33940be43058a8a 0x254042813c868b 0x4f6009824f21ea 0x36ea1b0c24f09f1)) (q (w 0x3fc1d543998e6a 0x275a019c4ad0066 0xa421e1c05f0346 0x1632148c63f0c86) (w 0x10ac1488d430d5e 0x16d4836904f0e6a 0x293c00785eb0ae2 0x38842f4820087bb)))) (q (q (q (w 0x1cd451f803512a6 0x12bc4eb80e11dc6 0x16342e98d11127a 0x16d42b88a4f0c3a) (w 0x17ac336904f006b 0x27b413483c314a6 0x197a100c5b50132 0x275c34f8a3f058e)) (q (w 0x4144a98a351366 0x190c31f86450522 0x15c42da82010c4a 0xf0c5298a4f0bd6) (w 0xc3a082c09913da 0x21600982a5010a 0x3c487810507b9 0x313c1638e86820b))) (q (q (w 0x16d430e8d108403 0xd4336430f8ae2 0x1b0c08240358b6a 0xde47da4105949e) (w 0x4121eec0131a46 0x264093800f19fe 0x5cc437400f820a 0x15c469c8c891dca)) (q (w 0x27b4082c16f0b2a 0x2e842f5800f0132 0x1f3c1c1400f801e 0x964474901510fa) (w 0x3f4007811f12a6 0x2664878933149e 0x43e418480b10a11 0xb040758abf073a))))) (q (q (q (q (w 0x4c1bf86790856 0x1ac094855d209e 0x1e40bf817911d2 0x30c44a9887d0f9e) (w 0x3f411b800f023e 0x243c4998099149e 0x21d461840999452 0x3c04c8a5304fa)) (q (w 0x3f45148237149e 0x413a04cc90f1266 0x2644eb81798556 0x19a48274099856a) (w 0x1894325834701e6 0x2fe42d181631b76 0x208c5388953049e 0x11ac0078c3110fa))) (q (q (w 0x10a43ad81bf149e 0x58e39a861f0ae2 0x9044a985e511d1 0x293c15a81630456) (w 0x58e514861f0852 0x58c4eb817920d9 0xdcc1c64163949e 0x1ce41b0816506f2)) (q (w 0x2640b1890e82cb 0x163c1d8834482c7 0x1f3c2998003190a 0x21f443983ff081a) (w 0x1d2c2aa8c3117de 0x23a2001ca07148e 0x1a3400182411a02 0x26a43c78953056a)))) (q (q (q (w 0x58c5298099001e 0x4c4878a29149e 0x1d2c3198e548007 0x254c1158a4f001e) (w 0x2a0a0bcca3f02ca 0x1d2c3198a350db2 0x8ac0078a4f0556 0x275c0b2895302f2)) (q (w 0x2640b18a530006 0x3b72001ca29121e 0x155c65a4099972a 0x32120b1c8e91fb2) (w 0x40f20b2c3ff081a 0x4b403a87a50876 0x3a416d817f057a 0x1f3c41c85550486))) (q (q (w 0xf12096cc3310fa 0x3fc222800b026e 0x30cc43e88391046 0x27b4527812d0486) (w 0x3c5238a071452 0x341a096c003121e 0x5fc19a83e101b6 0xd7c0e8847901d2)) (q (w 0x90c20180fd0faa 0xdd46018b4081b7 0x1042fd864b0566 0x4c126861f17f2) (w 0x10469b8a528083 0x1e9406b812b12a6 0x281c52383130f2a 0x29f443e88390486))))))) (q (q (q (q (q (q (w 0x28a45278c3310ea 0x12c03a800f13da 0x90c0b180e902fe 0x1ec43ee80db1266) (w 0x30cc43e88390f9e 0x28a44f68a4f0aaa 0x1060078a47140e 0x2b7451a808b20d9)) (q (w 0x5f409889530d6a 0x3dc1c8804900de 0x275c121804101fe 0x1ec43ee80db1266) (w 0x30cc43e88390f9e 0x28a44f68a4f0aaa 0x4b40078a47140e 0x2b7a001c90f0006))) (q (q (w 0xd7c3ea8657119e 0x1f3c5a7883710fa 0x100c12187c70f9a 0x293c36180028083) (w 0x39a40fc8d048007 0xaac4a98a3f0442 0x275c3ee8aa91316 0x1d8c04c88bb115e)) (q (w 0x3f4527800f0e96 0xf0c529840f121e 0x3c7a025c9330006 0x1ec43e780fd03ea) (w 0x22bc55488bb0fba 0x22e110840f0996 0x15c403f815f0401 0x254a06bc7390b6a)))) (q (q (q (w 0x3b744eb898b0116 0x22ec48780fd0f62 0x103c52786d90996 0x3c00183c314a6) (w 0x12e499804b146a 0x243c82782910069 0x184c13483c314a6 0x41ac4f6804b0006)) (q (w 0x12e0098308806b 0x316a045c013157d 0x4c60140db8026 0x4b600988608257) (w 0x344a098c01309a5 0x4c6c0415f8026 0x5e600983d082c7 0x13a20fac0131681))) (q (q (w 0x4c73941f98026 0x88600988248403 0x2802126c01319cd 0x4c230427d8026) (w 0xc26009903e8567 0x1e7219ac0131fc5 0x4c6a243458026 0xd7e0098660868f)) (q (w 0x6ca1b0c013150d 0x4c30241b38026 0xe3600984168707 0x38a1c8c0130d81) (w 0x4c25140e38026 0xf460098852878b 0x32021a1c0130685 0x4c21043e38026))))) (q (q (q (q (w 0xee009803a882f 0xd2a210c0130a51 0x4c032434b8026 0x5ee009817a80cb) (w 0x70a143c013050d 0x1d2c04c40138026 0x6140d789528387 0x100c1b2890f0006)) (q (w 0x6161c480351266 0x255c58086af0ee1 0xc0c289d70e72 0xb43a58b96830b) (w 0xd741f08c850fda 0x7440e98cf908e6 0x20444c187db1066 0x19f40c28a530eca))) (q (q (w 0xd945278a47001e 0x24cc201890f01fa 0xb65279099006a 0x3840c2c735054d) (w 0x16d44ab8291127a 0xc30c8a4f0ae2 0x3b8a0d7c02d01c3 0x4cc52c87490d02)) (q (w 0x3cc2da890f1736 0xd4225800312ae 0x2840778a3e8267 0x254c175813313ae) (w 0x24f473181db19be 0x255c580841f1652 0xd400185710b6a 0x275a077c1af005a)))) (q (q (q (w 0x163418780f30386 0xd4202800f0522 0xc30985b50ae2 0x23a43c880c68267) (w 0x1d9c45d88391642 0x184c0998a350db2 0x3bc52984050b6a 0xc0078a4f005a)) (q (w 0xb6487803508d6 0x2ed44eb898b12a5 0xc523800f1376 0xd4499840306ca) (w 0x5c419240c794a6 0x262c4eb85530016 0x208c3d88d3112a6 0x3c5d188bb1072))) (q (q (w 0xd4202890f0006 0x934834400b94a6 0x255c58086af01aa 0x31c00185b5006a) (w 0xb470a80e1005a 0x1bcc6dc40038016 0x21cc51f89d71552 0x19ec32c87350e72)) (q (w 0x293c25f80450c66 0x16540b78d390ae2 0x13344a98187209e 0x34e40b9820d07a2) (w 0x5bc0078595020a 0xc527855513da 0x834142400b9452 0xb62b8867b1712)))))) (q (q (q (q (q (w 0x8346d48ee50901 0x15c439a867b1712 0x54c2ca816f1a72 0x2e835800a806b) (w 0x1334063c10b010d 0x6c206ac1531582 0x5cc06a8953030e 0xc0b785951a72)) (q (w 0x28a452985551266 0x2e00589ed149e 0x2a070c11b097d 0x34e2005ca4f0d86) (w 0x3be001816f0b2a 0x54c69c802d0069 0x1efc4dd895314a6 0xc0b78a470b2a))) (q (q (w 0x2c4998735047a 0x4262016c2b51452 0xc01689d70a0e 0xb615a8735149e) (w 0x3844eb82751469 0x196431285fd1882 0x11e4077883715ce 0x155415a802d06d6)) (q (w 0x8f45278003001e 0x28a400589330806 0x1acc0a982d48017 0x11b44eb845312a6) (w 0x39a47a384390c4a 0x1d2c3b188af1552 0x9bc2de800f147e 0xb600182e314a6)))) (q (q (q (w 0x2984312822305e1 0x2aa413e89530b7a 0x3c3a58763115e 0xc1718a53081e) (w 0xd410489d6806b 0x294c2078a4f005a 0x1b0c00189ed05c6 0x894192402d949e)) (q (w 0x2bc4212895314a6 0x16f40078571114a 0xb44eb87350006 0x63c62c82e4801f) (w 0x25dc04382030992 0x81462783d307b2 0x3c0ac82c704fa 0xc2de82b50e6a))) (q (q (w 0x24cc005802d08d6 0x1242005ca4f0d86 0x41c043400f8116 0x8a2016c191031a) (w 0xb40a68045010e 0x3bc001800b04c2 0x23c44a9403593da 0x3b5c08b8a5303fa)) (q (w 0x2822022c00b0006 0x12a03ec07d079e 0x3860ba812b14ce 0x4ac1bd829d065d) (w 0x25604a817501c2 0x28a407780450069 0x45c59d4035a0d6 0xd400585bd0c26))))) (q (q (q (q (w 0xde400740038006 0x28b2005c0db049e 0x7a007c6a90d6a 0xd632182910c1e) (w 0x19ea022c6a31479 0xa070c1f902ae 0xae417440038f42 0x1efc49540ef85ce)) (q (w 0x15d40dd4105929a 0x16fc457880f00fe 0xd5437886ff0f86 0xfdc0af82c30162) (w 0x93c474837f0926 0x6944a984391c26 0xe244d4813b13a6 0x18b43298a47140e))) (q (q (w 0xc50d86a9147e 0x21cc7094107949e 0x275c1c6837d11d2 0x17cc2fb8933020e) (w 0xac529878f0bda 0x1aa431685c9147e 0xc50d8a4f0ca6 0x149468e4107921e)) (q (w 0x43c376880f0dba 0x3f42f885f90b62 0x33aa087c3890e96 0x323438183530702) (w 0x46e17b8457103a 0x24cc504815f0b45 0x159c4c782c90586 0x14c429688e91fb2)))) (q (q (q (w 0x10ac1e18a53051a 0x43e207810e8257 0x4ac38c85e90865 0x19e400186710236) (w 0x4ce1db89c08257 0x22c0af852314dd 0x5c619581e703ca 0x1bfc0258db50541)) (q (w 0x227426380b90a82 0x69c0d481ab01d6 0x15fc095866702e2 0x19c5f18fdf0b12) (w 0x2e61e186790856 0x413a095c1dd0789 0xe242f5906d0172 0x43c499897b12a6))) (q (q (w 0x41c51483c314a6 0xc50d890f149e 0x3f7a0b8ca07148e 0x5d633a866f0a06) (w 0x158c1d9852d0acd 0x19e413c85031516 0x7dc3e288988353 0x19b43128fdf02d6)) (q (w 0x254c09d8fd90352 0x3d4401280eb12f6 0x17a438c811a8353 0x15c3208a170ae6) (w 0x3ac16481a906fe 0x3d4483680250cf2 0x24cc4bd89530bd6 0x28a41e18a53021e)))))))) (q (q (q (q (q (q (w 0x291c0018a1b149e 0x2b240b8904f140e 0x243c0018a1b12f6 0x192012c9ed020e) (w 0x418c34a82fb0dfe 0x15e33c8737058e 0x413c5278003054e 0x27b401289d700cb)) (q (w 0x41b2012ca4f0d86 0x286c015ca530056 0x2f5c57d41078006 0xe2c2d84171965a) (w 0x6a6202823501fa 0x8d40d48aed0625 0x46a0d4c8010ff6 0x542f4811b8e42))) (q (q (w 0x275c1468fdd0e6e 0x208c590808d11d2 0x22ec12890bf1072 0x13fc2fc8e711266) (w 0x18b451481a909ea 0x291c50386250b9a 0x1e443a58a4f0bd6 0x336c4a9846b0eb6)) (q (w 0x560018a1b080a 0x15541218aeb0625 0x2ca0d4c8010352 0x1fc5f680c50186) (w 0x1b0c47484391fba 0x20e45548b2114be 0x3f7c1288add217e 0x28a449988bb115e)))) (q (q (q (w 0x13fc2f985f91ce2 0x1d2c52785eb09ea 0x275c2028cdb12a6 0x2ce0018a1b13d2) (w 0x5d426380671139 0x19e42158c011412 0x2aa426840c3858e 0x28d46ea88af14ea)) (q (w 0x1e4452782c70186 0x2b74128846b0eb6 0x336c4a989e913ae 0xc8c01e84348187) (w 0x3ac38384b30d12 0x82c3f4403d927a 0xb440b083d30872 0x1adc51a8679007a))) (q (q (w 0x24cc1288add0186 0x17b42f885cf1452 0x275c05981a90b96 0x291c503801513d2) (w 0x101466d89530bd6 0x41b448780031436 0x41c235875b0f22 0x119200aca4f004a)) (q (w 0x166c02887150d86 0x12e42a3852b0b42 0x2940018a1b140e 0x231453e8bcb03f6) (w 0x1fbc57788c11186 0x1d2c00a86f50c72 0x281c0128107080a 0x286c527890f148e))))) (q (q (q (q (w 0xac52740158006 0x1152012c0031436 0xa5c76e80b7026a 0x320c52f8d0301fe) (w 0x1362015c7fd1056 0x163c5e782490ab2 0x26142d880330a16 0x2cb422883c71836)) (q (w 0x15c4eb83890276 0x27b4015863b0d86 0x1ec43e78823147e 0x2f545548a751176) (w 0x212c41d87f3116a 0x291c50387fd0fc6 0x286c52788af0a4a 0x243c8268a350006))) (q (q (w 0x1d8c45c8ae70d9e 0x293c00a80250e96 0x12015c0031436 0x113407f80f7062a) (w 0x264596845117e6 0x12ac4eb85010712 0x281c3618be300ae 0x1d6c0018a1b148e)) (q (w 0x22ec3d88823116e 0x1b6c27a874b0ec6 0x28d433c8a4f0a9a 0x275c09d816a8067) (w 0x27b201eca1b00ae 0x28fc01586b50066 0x293c00a8025121e 0x347437b81708057)))) (q (q (q (w 0x10341ff86391726 0x12745e68aee8067 0x114414b86f502ca 0xf414187c51a3a) (w 0x15c4eb813b0066 0x286c5238a070d86 0x28fc4f6874b149e 0x243c51a840d0006)) (q (w 0x293c35a802b004a 0x3d34024893c8067 0xf1c4a980b9037a 0x18ec1c4813b0a66) (w 0x15c01e8be313ae 0x1d6c0018a1b148e 0x9a420683ff0e96 0x19e420789330c26))) (q (q (w 0x22bc27a86c3147e 0x1b3c51488bb1046 0x1b6c3af88b915ce 0xc50d8a4f0e96) (w 0x413c0128015121e 0xae01589ed0066 0xce4eb86c300ad 0x1e6c0ce82931811)) (q (w 0x115438588290fa2 0x320c1f0813b0272 0x175431b82d714be 0x1ec453a8aa90bb2) (w 0x291c50388bb115e 0x286c2b586350e96 0x3ab40b2403d8006 0xa0c2ea845110be)))))) (q (q (q (q (w 0x18d43a583890276 0x1d8c51a80330ad6 0x243c523803d1bae 0x943a58a4f002a) (w 0x286c0158a3f13da 0xae52786a90006 0x3b84057811b0f0d 0x1e44163809b1266)) (q (w 0x275c39b875b08d6 0x28a412d8823011a 0x23a445c8ae71866 0x2e8c45d88391642) (w 0x286c2028aaf12a6 0x293c3618a4f0006 0x3fc4138a348067 0x340c4008b6b00ce))) (q (q (w 0x32f427a843f0cea 0x191c7ef8a5f1fba 0x281c01986250c82 0x1d6c2358791148e) (w 0x14945548a750f62 0x30cc514825b115e 0x2c8447488b915ce 0x293c5d188bb1072)) (q (w 0x286c2028aaf12a6 0x1ca406440338006 0x19c51a89630d6e 0x26e47ef8cbd0cea) (w 0x4a421c84b7042e 0x297c2cd86f1032a 0x27cc2ec85d51fba 0xcc2e586350ad6)))) (q (q (q (w 0x1d2c6198a2904b6 0x254c3ad846b0f22 0x22bc5548a75155e 0x2c8447488b915ce) (w 0x275c39b8a4f1072 0x2e8c45d8823011a 0xa9c0018a1b080a 0x243c0128015149e)) (q (w 0x14441e040158056 0x20845a787cd10ca 0xdfc0cc40259036 0x138452283a28057) (w 0x3ac2019c1d716ce 0x100c20e403d8dae 0xb1c34a40498486 0xf6c73c40518cf2))) (q (w 0x57c24640678e7e 0x21940e0409b849e 0x200c67987a51042 0x1b4457880f03be) (w 0x1d2c1c480ff01ee 0x26d422684510c5a 0x1bec2068f68814b 0x2ce3a5897d089e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14429388853),(2,28317776298909169624835092882556359134184931999748),(3,1491011),(4,65289927048272686871511094),(5,9445602263832137539624),(6,2040039),(7,15436906609),(8,554663635272144648000980975749),(9,74355911599816155940028456),(10,136349643374645),(11,127008962437172),(12,123709487816756),(13,11007057972),(14,1031448569280774196),(15,14631420108),(16,1139537705760907317),(18,423328878627360956931023154373296054804502),(19,1261025489527685125),(21,869285997279510568),(22,7969714102104837242920),(24,1387146622072692741),(25,1182071540700742933386845876225243530068697110),(26,1031448024693031127),(27,1031445274101358725),(28,62870599701049876713406504),(29,15100780697),(30,127008962281581),(32,5699619571234293513585089361190937),(33,12953264180),(34,15436906608),(35,76170776127303093832450181),(36,240188780588150949056281255958),(37,12483674284),(38,96721149830546950573654071),(39,16979533911),(40,9076870067985376010280),(41,1396149973036736519),(43,8523427204029178372136),(44,29319919527919614054105110),(47,139103321989175),(48,117661570228367),(50,9150454355901387546664),(51,436900842579345425),(52,59847953106111429574983815),(54,124825169935404168776982532),(57,123155570753623),(59,34155733495824480477544465),(60,1261037034668236817),(61,125908243038405),(62,5030431294094090815248404235559032),(63,80274080735272),(64,84121834545192),(65,16711688345),(66,4645186840629998270677375729573928),(67,84122438541352),(68,84122371432488),(69,106115691282591),(70,11437373174605322559513),(71,1031441972680376372),(72,4611978782643293782038),(73,18777495616068703964158302768075087897),(74,42041379022638055620353483556439236648),(76,37783433282875301598502932),(77,7121298993149788807325),(78,3434695894438987097817200238263217387271823380),(80,69823436044574058253271172),(81,589386673684719498422297142695471054200836),(82,170158797820741757707318491162363591598101),(83,86441110967250403264249873),(84,1860047125753815062),(86,71938096854073946101915783),(87,123709689569425),(89,4259959582888345618919480863233043727368232991),(90,557135586046667267725002342535),(91,1387177408666705940),(93,299612320325443395514253123604),(94,5866771763054439981108),(95,15436873824),(96,34897589212037427647589559943127665949418885406745),(99,84122639867944),(101,69823399006939383589814312),(102,2341892650290680522525739097537393172471103919272363360288),(103,508960088569225247),(104,9482639881463565566110),(106,7969961819875954597928),(107,8302003207704228732968),(108,1365185175439756402694),(109,1153027619291390109),(110,7932964730244871258176),(111,15385147566805177770004),(112,609131789255712106652380577924),(113,8523427206779501207699),(114,972861639667990544),(115,3579060207450451075097),(116,29319845686869884097708052),(117,9798992004),(118,118761350340756),(119,8486322025807276703784),(124,309521583406448604964677025821),(129,309514328670795180183153508376),(130,69519064501586093236822069),(132,90170222338100),(134,968361341596360756),(135,20771479608895922216717286404197163033),(136,10000425012),(137,4464589500728956428319),(138,74960116142604350529667169),(140,1040457421293019176),(142,10268876852),(143,3578916077418297106452),(145,10537312308),(146,10000310324),(147,16711680064),(149,4503172834296785084578104985395341),(150,65591494578022825948487814),(152,106115557081140),(153,76171403451734879827615797),(158,66498041238175718642327592),(160,29319661151890547767713814),(163,1004420378809450654),(164,65287897933450026016735272),(167,87421443301508),(170,53198639737299335484858408),(173,616558824106055749874933071924),(174,67103500524384384827236499),(175,106115557081245),(177,139101174472878),(178,14610384314609596538926),(179,968374534258720808),(180,9445872501802294026388),(181,15238050988080897646614),(182,8523251546600273862791),(185,972895729965277319),(187,15436529718),(188,139100905914420),(189,6288024878813300165131376854990870),(192,37782510923156366763040785),(193,869295344537821319),(194,136356019495025),(195,532361975218661571473181048865),(197,1445708812538994720),(203,10469974044),(204,96768164429864),(205,389300641935232441916208542080267184160785),(207,20941177720838433315653920793839609133152794196611666154766352),(208,10201538584),(209,139103321989303),(210,58654720895016358231792461351343284277),(214,9076622334266440745000),(217,1040437629076996246),(218,42540427881791277761686461482924236957),(219,4612122911576070422557),(220,91270472073256),(221,4237560856807618633883179134246054605510582322),(226,139103523578070),(227,6247244621162348395399592877989894),(230,4612235524108890578973),(231,4612231007314452684855),(234,34155733495837676966060064),(235,423386195876323335),(236,14905446626656480772125),(239,114859316620756203868667949),(240,74957828530133990757613600),(241,1032507282506461867226973003829),(244,626472017265773289097361801256),(248,15238050989730165088281),(250,9445872497403912134830),(254,563003284097769503),(255,1031441968183803928),(256,7121298999747663880337),(259,139103053660317),(260,1013416031312617512),(262,16980353230),(263,3579060199205053571094),(264,103372308125947652242915350),(266,16913473660),(268,106115556941876),(270,69823915682440721617625234),(272,9445602263833949479057),(273,1013416029299187752),(276,7969862720892540354693),(285,76473708526932162018287633),(302,28412966809694823700963348),(307,139103322169365),(309,299613528476544795043363528729),(313,103365100068916),(317,9445746396616225054880),(319,4612230989719984816164),(320,218259904036963),(323,6862981519123384008744),(324,972878135564640392),(326,9445746396615620681873),(327,16644243480),(330,972864940955279472),(331,1261037034399776773),(332,6247705145133016491029139992936485),(333,69823915691447919261663272),(335,125905692565544),(337,125905154768936),(338,125905155432488),(339,16644882545),(340,1008892088639037473),(341,1040457422433869864),(342,544983388029968409),(343,3579028672358394355737),(345,105015642783903),(346,16644882552),(347,382498151756759435198178190410558245904404),(349,3800277004653611393031),(350,1261038133911388167),(351,100617059360808),(352,1139536614974136360),(353,127005338427432),(354,100616522227752),(355,127005875298344),(356,127004801294376),(357,1139537163924217958),(358,106113879220276),(359,126458870505568),(361,16979828788),(363,1540282755445891091),(364,100617327526020),(365,15975173130948329078804),(366,609136323133427085377342275743),(367,436893148011290649),(368,91820295004200),(370,792724804889280552),(371,96768164659240),(372,96768030212136),(374,1031448572635545640),(375,9664471121),(377,36573917050359472051167257),(378,12013690932),(380,1806001728584532012),(382,16711950519),(383,67299104108408413215215053980158861333),(384,4990044759104680549181172335566854),(385,1855545175393943584),(386,4501469478079372582944),(387,13909885416423077429303),(388,9445872482560169468049),(389,1000329907432677491013017133096),(390,11363464595622852960301),(392,7707625170971373296140291330711577),(393,122113314206249757130006560),(395,1697925782686834733),(396,7708108024104677745792057365340192),(397,309514329740872988338835390496),(398,7895909093815544946774),(404,8191345248066774179987),(405,69219341880469543971930260),(406,16643915877),(407,4543725269871864853119043906969736),(410,9445872502353861918877),(413,138554371571901),(415,274854727617041208801543684126),(416,3579060199205053571097),(417,12819341489),(418,626473226191728011716364329117),(419,626464157218722868461999202452),(421,8302025743846857711668),(422,4612181450124217982998),(428,824257148368265256),(431,76472675441731484377055377),(432,9445872497404247769248),(434,9150287705672744706081),(435,1139528363938881564),(436,548888),(438,103366039732276),(440,65804493416521889230372855713733558332),(441,106114751782952),(442,97318524297256),(443,37783101119885884399198228),(444,106114751766568),(446,15238051037009635106856),(447,106114751537192),(449,8117540285413791416372),(450,62870046294216368882516103),(456,8523395679932774604932),(457,12282388532),(458,12550823988),(459,97867541938228),(460,8523395679382683246727),(462,1139516821147476115),(463,106115557187636),(464,15436316700),(466,846774597487591476),(470,1139528365683712054),(472,10330415389651463372805),(474,139100905775156),(475,100067571884085),(476,972892981387534388),(477,118210654576692),(478,103365100077108),(481,1139547060267655288),(486,1031445275443667077),(491,1035909834756816920),(494,77378373758836863948529704),(495,7969709596305851031604),(497,105015240130715),(498,7121298999745717608488),(499,37783101264002722212061209),(500,4462647634006995484622141202268293),(501,4169401057655331938335),(503,124807187562548),(504,9445872484210107981972),(505,8744788131264694026292),(506,123159664861280),(509,972895730904850567),(515,4169401061503622676497),(520,519972228134802869303289662563260574302239),(521,124805576818740),(522,7971749583082149293950498632990760),(523,8117540254073347932212),(524,8781690634858510205062),(525,1139529467074682932),(527,139103322169540),(528,77378373754333264321159318),(529,139101174472756),(533,127008962027560),(534,1139548708930822292),(535,75263602214810645609742468),(537,125908712800453),(542,14352044306644888551455),(544,8523084878771860791348),(545,1711506409751666741),(547,8449599695885033422982),(548,66800272769640569601327237),(556,74357239914028594649202823),(557,14094753692918695297071),(563,37783101264014817846616089),(564,105015575683230),(567,1031446924644360351),(568,114859759342613973703311405),(573,36876406926330942429200416),(574,16980295801),(575,3209981195944106106905),(577,120411020042388),(580,116009483796532),(588,26296350433634148407255060),(589,3800466176181140906025),(591,4612122919274396909628),(592,224307217989731),(594,103366039601204),(595,123159664394264),(596,1040450275608289415),(608,11363757329598631878681),(615,972858893237911592),(618,534836343918515799165768106014),(619,29319919505392267518197769),(621,4612194981814492127285),(622,9076798003793396162695),(623,15680241429891399680048),(624,15053020595190753755202),(625,1031442522436575284),(626,1720563079982800927),(627,274854729018971232707811794950),(630,91268592312360),(631,77380587498732847335899188),(632,1801492083522560018),(633,15369019444),(635,1040435979809374248),(637,1711436586065436741),(638,1000352270420319868178512683025),(642,1153060607324987597),(643,74357461333504272507281448),(644,67707446749699107198189704),(645,381130707746119746003516050035947564351506),(647,1121522211564716072),(649,3210026233041367851037),(650,8449383495065305981060),(651,76473708216179939372359733),(652,1013430876531531828),(653,210015110176847),(654,563016477566214189),(655,1002816059063645395572853194758),(658,227056735150159),(659,136896043286552),(665,1860053720004730927),(670,9150242665829321605160),(676,4169401053807980822560),(680,113945870644100677341995061),(681,11363757335096324431892),(687,8052884166304888524987180295176196),(688,138554371514557),(691,130857387475110),(695,1022567792110830957768873287701),(699,9076770979995400216723),(700,7932955736241568268447),(701,9335052421375286550675),(702,100616321007668),(704,120960708714548),(711,1787965337627672585),(719,1540298698364862486),(721,8117414157133750182035),(724,140754468184116),(725,41209313416391296599083807866649845809),(727,1013396238090027144),(733,138555176222816),(735,554659404400796448865003880584),(744,58488567378209363114481932416573603872),(747,1260136399559350903653513161179808075677532192),(752,1031424929914322984),(755,1139536064412590180),(766,1040453574142926980),(768,1062975421309206734),(769,135802303840308),(771,1116979577060253751),(772,9076838540038265430056),(773,8080520668986331078804),(774,136899399131160),(778,983018085378830016879719030788),(781,1031427681042202664),(784,122106120012089807289638965),(785,84122639941766),(787,8701416192573781456079710201258004),(789,1031432077814431796),(806,554661822473859659052858130574),(807,2398346975800010866710),(808,1010196854899879905402200621122),(810,3468379716619109343251),(814,1139500876215558196),(817,1139536614974136372),(818,980554900497293909559236362269),(820,8449599697538193670292),(821,118211258556468),(827,16913375373),(829,9076770979996205965462),(831,2150175598304372799328918849134612),(837,4612122918174616682528),(839,846784538363160590171068751897),(840,136349642727448),(843,9334737104521325355032),(845,16980582625),(849,15301738599),(862,3800466176181140906009),(869,47152719074377912071675957),(871,1585329197751697495),(872,12617670708),(873,544988884917018649),(874,1135037413594800300),(879,125906027847732),(881,7708216907519667890909367100678188),(886,26296424243129542303227924),(887,138554371571884),(894,115465919339359775612452942),(896,16040902862),(899,623993416772075996859885322293),(900,1585320401323090000),(902,123709756219444),(907,139104932864148),(928,1031443624297267252),(929,136903559659561),(934,136903559880790),(937,15436791894),(942,37783396434426449659150389),(949,34155733486830477845692441),(950,103374594981762691779411975),(954,1153060609606557853),(955,1261023840260243473),(959,15503720512),(960,135800693096500),(969,1585320401322631197),(975,15237402456538739040278),(976,2040023),(977,113945870644100677342052405),(978,1823994134176776196),(979,272366455901209402620680282134),(981,29319919505397767626555414),(982,4612100397425888780319),(983,2039849),(984,3547445),(986,16711860310),(988,4058720597062372016160),(989,14362280022),(993,1860047125552488470),(999,3547417),(1003,1585320401457127441),(1007,7564011834922329342097),(1008,3547423),(1010,3318049),(1014,3252517),(1018,252559716987521837668862312452),(1019,125357211459648),(1020,4612077867333123825693),(1023,2398324456700952944660),(1024,14942340130748496445506),(1025,1819512527466643500),(1026,1842030525603495980),(1041,3547447),(1047,138003474841748),(1052,3547457),(1058,3514697),(1062,1878068121400131634),(1066,963850593599782998),(1069,1035951066040688711),(1073,14093875475599671697463),(1074,3514711),(1077,9445800424966601416864),(1078,76473782489586229948162196),(1087,3579060207452061687830),(1088,1013428677172691077),(1092,15436611648),(1097,7084373967159050666048),(1099,940903648829938181982963867708),(1101,8523409190731656716435),(1106,8523368657784918974599),(1110,9150409303414520447096),(1112,1715933586945458268),(1125,8486204919017993150497),(1128,76171477229694630099386528),(1132,8522940750940877602871),(1145,876630),(1146,84628386433217747979804692),(1163,6936816843472422781061918690951172),(1179,869295344537821337),(1186,689133764974657566),(1195,139103322169492),(1206,562997785868541983),(1209,34155733495824480477560849),(1213,5838921759),(1214,1720443784515035223),(1218,767611684168060962188527058950),(1219,7564052382712339865754),(1221,123709488029855),(1222,563009333357953084),(1224,115465919294318281243648078),(1230,4612122919271846379549),(1236,4612122897831369629721),(1239,123314344747334449559617602),(1242,4612122915424159850521),(1245,37782842865465004040388637),(1247,104465886683271),(1250,16711606425),(1257,4612109404625277739030),(1261,15238051037014467027031),(1268,4612109404625479065625),(1272,10604191774),(1275,37783396267791063617626129),(1278,84628017354219986402648089),(1282,3579060207449779937300),(1284,1116972980930379896),(1286,11437373174605322559519),(1314,15089733919008555704326),(1318,12618009843414642122777),(1323,1540287703718486098),(1327,210015110283326),(1328,1720443783440949279),(1330,1589875678131183638),(1332,28412966809682178847457300),(1333,28412966809682178847457288),(1334,4612122917624860950560),(1336,1396146124611641369),(1338,3383639),(1341,1720443783642275871),(1342,3416445),(1345,37783433354953239219109920),(1348,130857387319462),(1355,14362288214),(1358,1540282755446104086),(1360,138003475005588),(1363,31133049881308641494245398),(1364,3383679),(1366,4612122919272450531357),(1367,4612100397426224365599),(1370,11363568183911840456729),(1372,269902968640626434001976442908),(1373,2068969201561778894193766430818310),(1378,1585320401456832529),(1385,3137889),(1388,4501428928088392564768),(1390,100615985537171),(1395,3514721),(1397,1445708813008764960),(1399,210015110414430),(1404,9445746396066468855967),(1408,139103322169477),(1409,16711876823),(1410,123708212748441),(1416,11363649242107861958661),(1417,869283249036443676),(1422,544965795038658580),(1423,1441187618577842208),(1427,16711876791),(1428,139102717714579),(1429,262470492037476332793191841836),(1430,11437373172956055117849),(1438,7708078289670807604500906595754034),(1439,15237433991081509568534),(1441,1265564827444183072),(1442,29319919473864323361013792),(1443,1139529467074683028),(1445,139104932602039),(1447,3416373),(1452,8301967165713808564359),(1456,8523413694331284504783),(1459,436896997912608790),(1460,1855516035382657044),(1468,1720443783642538031),(1472,1860038328989499414),(1475,125356540370998),(1481,262472003526792244406432153644),(1486,1711436584387518493),(1488,16711868569),(1489,208915598639164),(1490,208915598770236),(1492,3121463),(1493,1396151622304153638),(1495,1855518784765788192),(1497,29319919473851127208026134),(1505,1585320400517324825),(1508,193520556802127),(1511,1261029338288168967),(1527,37783433305410893599178784),(1529,1387141674270367780),(1532,1139531116677685405),(1533,972865490711134229),(1534,8523409190731657134287),(1535,1396149973036736550),(1538,4501442454832206561312),(1540,11363757328497979400217),(1542,4612122918174146879519),(1543,1585329197751713884),(1545,4612230989720119058468),(1548,1121484278414360724),(1549,93702598165064096694992915),(1550,208915598770268),(1551,1396151622304178214),(1557,29319919527907518889558048),(1559,19647332235247982129446932),(1560,1585329197751697440),(1562,37783433305411993916112928),(1570,14362001449),(1576,14020088513050473570349),(1578,262470492037476332790507159556),(1582,1031448024223162516),(1583,12987016787982039646225),(1591,8523395679932775022742),(1592,117658348167263),(1599,1031445275376517253),(1601,210015110283311),(1602,1783483730447679532),(1615,7895909108658213396501),(1619,9187491959239500570760),(1621,168797668150216573936684183442075429158916),(1622,16912449657),(1623,8117414155484079988869),(1624,12987219449965137100830),(1625,4169256928720676110353),(1627,1139536614974136484),(1630,1117016417478754424),(1632,15301812336),(1633,1867897),(1637,16711950529),(1639,1135012671898640540),(1642,68727597662268),(1643,4612100385331260874784),(1645,4612077867333123825689),(1647,1013428127618293917),(1649,19647332181193240051105812),(1653,117661570228358),(1654,36876296074709370749034521),(1655,120960775856275),(1656,1261037034869563397),(1658,1396146124611698710),(1661,1112515566226948150),(1662,1585329197751197713),(1671,4612230989719984799776),(1677,16913318012),(1680,1720443782971187231),(1682,9445746394416664543327),(1688,1441187618913247257),(1690,16912687228),(1692,119305065381912),(1696,4612122915424361177113),(1699,117655261208647),(1700,1108012517093875847),(1708,136903761199128),(1715,614092615175764979025311727736),(1716,12987070831177568362525),(1719,37782141889192951520952351),(1723,136904298733751),(1727,1139534415280095380),(1732,7969817686545936883860),(1733,1720443782971269151),(1762,1720545485649223727),(1765,869283249304879120),(1783,25636462686),(1784,210013029621815),(1786,120960709066900),(1790,16040706225),(1799,1720442134375030846),(1821,117661570228361),(1825,8523395679381877997718),(1830,1108016365720846471),(1833,4501501003276764282912),(1845,9150566960191495512184),(1850,981886983952621719),(1857,1139534415279980692),(1864,1540298698834763798),(1872,972864940955279495),(1879,12986944724889504325663),(1880,129757876101284),(1894,4612122917624860639254),(1896,15089828501747556081668),(1899,139102650605721),(1900,544969643463712790),(1901,9224480049372071608498),(1902,1387141674270367764),(1903,1396151622304153622),(1915,1884281),(1925,1860043277261791294),(1929,11806353092075787296797),(1930,544971293066715168),(1931,9335047858390890127381),(1936,1441187618913443888),(1937,11806353092076257017881),(1938,1585320401456848913),(1948,1139548160517439645),(1957,126035017979635242799374362),(1958,262474118076930293647676858374),(1959,1819512527936544812),(1960,1031445275443699845),(1963,1585388572453380183),(1965,6936696433977169444957),(1971,210015110160455),(1974,1720442135247331383),(1984,14610298723676822274079),(1988,981897982156128310),(1989,725166958697775132),(1991,13909236889828251312135),(1997,725163654659670032),(2021,8302007711304795758740),(2029,9150301217023463555192),(2030,9150598490336890331256),(2031,9150598493085333971064),(2036,716156463525953590),(2041,10201391128),(2055,135805055565988),(2056,76171071383307859187179668),(2067,4169401061503622692881),(2070,15436283928),(2071,12987016787982039916561),(2087,16644866168),(2095,16643981415),(2096,1040457420286337199),(2097,1108012517094178982),(2100,136354877866025),(2101,16643981353),(2102,136354877866097),(2105,136352327270441),(2106,16644571200),(2112,1035951067181613097),(2124,136354743648369),(2127,15435956265),(2128,1884201),(2149,544753163818933820264635596944),(2156,15436906617),(2160,15033376864),(2161,12214804534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693017 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3c53a8ab514ad 0x3c2a05cc7c70f8a 0x21f443982db1e9e 0x5fc28f858f0cca) (w 0x3f4121862d0172 0x2e6553812f0272 0x291403a82b70761 0x17cc27080331da2)) (q (w 0x18b4345830503ae 0x29b420282430e96 0x3dc0ef819e8067 0x1bb419b8b4f14fa) (w 0x1114327834d1036 0x10141c4813b011a 0x2ae43b040758e96 0x2cfa061c74b1746))) (q (q (w 0xea41d3856d1576 0x2a742ce89d70dee 0x1ec453a837d0f86 0x196c25e887d10e6) (w 0x1aa43168a3f0f56 0x15540018a1b140e 0xe7407540c58d86 0x32dc16182c90096)) (q (w 0x32621586790ace 0x159c7ed82e10311 0x32612a842b0192 0x2da2062c0c5149d) (w 0x1aa451f838902d6 0x41e0018a1b149e 0x1644499823b2195 0x17ac0e4857511d2)))) (q (q (q (w 0x62436780870112 0x5ac7ed82c110e6 0x294c00a842b0cf2 0x286c3548a3f043e) (w 0x41c82780f30006 0x293c0018a1b0c5a 0x275c1638936820f 0x1aa451f8015020e)) (q (w 0x22b40c44107949e 0x10a430f8089195e 0x275c49988e9022e 0x254c4bd8227045e) (w 0x286c5298015020e 0x3aa083c21f0006 0x3242b3810b0592 0x14e403040c98856))) (q (q (w 0x41c06240618c9a 0x7d2062d06b13da 0x41e2458373090a 0x45612a82610229) (w 0x2e7208dc42b2131 0xaa0b0c5f71162 0x33f41e588e90562 0x17cc46481a51046)) (q (w 0x254c6068a6108a6 0x291c50381891fb6 0x1aa451f811b093e 0x15540b08933022e) (w 0xefc08a83890c5a 0xae00a80031436 0x36c005837302bd 0x29845698f248017))))) (q (q (q (q (w 0x54015808911d2 0xae0018a1b0c5a 0x275c45683dd0841 0x2c4a9802b04c2) (w 0x28fc08d81611266 0x5431686a90f1e 0x194c0018a1b0eb6 0xae4f680c5149e)) (q (w 0x29f453a8e910ec5 0x316607887510e6 0xaa06dc1170311 0xdcc0b1402ba0d6) (w 0x180208dc491092a 0x1bfc10d82130bc6 0x19e40b1877306a6 0x14fc29d821a82c7))) (q (q (w 0x46c0b1848d1bfa 0xb0404580610192 0x18682782550cf2 0x1aa451f814312a6) (w 0x4a45298a1b149e 0x22e00180150ca6 0xcba0b1c0870311 0x21c4748933064e)) (q (w 0x87c11782270ef6 0x254c392839b0bd6 0x109c1bc8c0f0cb6 0x6cc439845d07b2) (w 0xdf416384f70e6e 0x1aa451f808b13ae 0x194c0948a4f0aaa 0x286c00a8a530c5a)))) (q (q (q (w 0x22e01589ed0006 0x18b40b0800b1265 0x293c3ad86530f1e 0x27b40b0c0031436) (w 0x1b644c6416b8116 0x13dc02b8439146a 0xc52786a9147e 0x254c317814313ae)) (q (w 0xc50d808b02d6 0xae015812913da 0x22e37286e7013d 0x21ca015d06b0055) (w 0x17bc32d88010a4a 0x18b40e581d90bea 0x11442eb409f8aaa 0x27c0e585f50bde))) (q (q (w 0x155431683fd0816 0xfc417886c813f 0x58a01fc1ed0856 0x5408b85a31fb6) (w 0xd3c27585be82d7 0x6241f6804b1cea 0x2241bf83e5012e 0x21cc67e404b84c2)) (q (w 0x12c0a18b8111d2 0xfc0b5895308a6 0x98408b81ed03ce 0x281c2f5809f1266) (w 0xfdc4f68015148e 0x28fc31686530056 0xc50d8a4f0d52 0x12dc064904e812f)))))) (q (q (q (q (q (w 0x5405485a10de2 0x18b452786a9147e 0x286c55484e512a6 0x18204fca750006) (w 0x13944a9809f0252 0x28fc4398a751552 0x5432989ed0d52 0x286c52780970d9e)) (q (w 0x3d6c60640618006 0x254c23483e3022e 0x58424884971266 0x294c3c7840f022a) (w 0x54527855500c2 0x194c01583f713da 0x1c946b34061877e 0xb1c08b886d007e))) (q (q (w 0xf7424840978e6e 0x72c49980970f1e 0x1b3c32d85eb043e 0x28fc02b837d10e6) (w 0xfdc52785550d52 0x275c50d862d0ca6 0xac4f6801500c2 0xae52786c30006)) (q (w 0x18611e8aeb1e25 0x14bc034832901d5 0xb0c06985090a5a 0x94c044809506ea) (w 0x45c361835f0162 0x23a403089330c3e 0x409c51f89530252 0x1aa42aa83eb041e)))) (q (q (q (w 0x294c222862d002a 0xac52780031436 0x1d4462a40698ca6 0x2b640c5854b0202) (w 0x100c78980610ffe 0x4fc222862d047a 0x36204ac20f028a 0x83c2a983a7028a)) (q (w 0x218c55688c90f62 0xe242228069080a 0x18b4015801502de 0xdf2034c0031436) (w 0x100c32d887303aa 0x25e2aa862d047a 0x254c044815101b5 0x40bc75788e91f36))) (q (q (w 0x1554316837d10e6 0x24cc50d86a9147e 0x1aa451f80970d86 0x275c0158015149e) (w 0xae0018a1b00d2 0xb1c1ec83590359 0x42c31140698e6e 0x27e30f835e812f)) (q (w 0x32675080970325 0x3f6c26a80970319 0x88c2e1826f03de 0x6ea069c9ed1452) (w 0x29f4337827b028e 0x232446085eb0f62 0x286c69087ad20da 0x294c13783890006))))) (q (q (q (q (w 0xac51485c30786 0x293c0688953002a 0x27b41e18a53081e 0x5401580d31452) (w 0x346499800313ae 0xac068803b1451 0x3f742b140d1802a 0x184433a827b0a0a)) (q (w 0x1b2c0578d2481a7 0xddc11c81c911d2 0x2be40698a531376 0x254c12b8a4f148e) (w 0xc50d89330a26 0xac51485c3088a 0x145c3c840af802a 0x11ac50d8a4f015e))) (q (q (w 0x275c068802b0006 0x19d413d8e6a815f 0x3f6c2d740d395f2 0x7145948f51010e) (w 0x11ac00180d30f22 0x184c2e1826301a2 0xac51480af160a 0x275c50d8607002a)) (q (w 0x31c14440af8006 0x3462e182571f96 0x662032c065015d 0x170c0c78097058a) (w 0x8c051886681a7 0x34c09488ad0422 0x20c423a835706c6 0x112c31d8a3f1e16)))) (q (q (q (w 0x286c5238a070042 0x87c06889530006 0x24cc201826d11d2 0x2bc2e1828904c6) (w 0x27b400a802b1452 0x13b46b7402180ca 0x254c4f680031436 0x3440c78097058a)) (q (w 0x98c4998403043e 0x28a405785c30512 0x1944f680150056 0xd8c3f0819a8147) (w 0x2abc6b788c90bf2 0x4a42258d8b0c76 0x100c0108a530146 0x9b413188e91266))) (q (q (w 0x291c5038289043e 0x1944f680031436 0x2bc06889530b86 0x8600a802b1452) (w 0x1f840538f4b1655 0x17c42fc835b06c6 0x1d2c6b788c91182 0x8b42258d8b155e)) (q (w 0x6541318933080a 0x35fc078818d14a6 0x15d40a5839b11d2 0x8404380890216) (w 0x281c2e180d112a6 0x28a40018a1b148e 0x27b400a80af0056 0x5652786c300ca))))))) (q (q (q (q (q (q (w 0x1bba010c2391375 0xae174868506f2 0x19620785f717dd 0x24c4495862d08f5) (w 0x8543a58065124a 0x54006800305de 0x149c4fe89ce8147 0x1aa449540a7801a)) (q (w 0x24344fe89d4815f 0x21f43e780a70d52 0xbbc1d0862d0cb6 0x3400187b5017e) (w 0x9dc235821f002a 0x239c35488e2814f 0x3c65a5801481a7 0x29c05f821f0146))) (q (q (w 0x28e00a800d04ee 0x273c4a680fd023d 0x2542053c00d0a4e 0x3fcc35489d508fe) (w 0x29e00683a1014e 0x249c4e5847f1291 0xc3da80a7094e 0x26741d040a7802a)) (q (w 0x11ac12c80a68203 0x2e44e740a38146 0x1c07e87ff13a2 0x242404a88f8814f) (w 0x29e0038889014e 0xe82085c13b154d 0xc3da80bf014e 0x87c0518015001a)))) (q (q (q (w 0x25342aa8a048147 0x29e07e800d147a 0x12ec4a8813514d1 0x45607e80a70d52) (w 0x104615851f0615 0x28f40ea80930bea 0x1ccc00689fb1472 0x290c05c40418806)) (q (w 0x4a402086a91406 0x18b40248139025e 0x344448041a05a 0x87c00683a101e2) (w 0x5400187b50146 0x12600a800d017e 0x24e00a800d0201 0x2864492855500c9))) (q (q (w 0x24c31680658e96 0x5410f8003042a 0x5400680bf0092 0x10600680408093) (w 0x346a032c0651439 0x54006862d0126 0x34a032c00300ca 0x1aa40828253080e)) (q (w 0x20c44484030c5a 0x1eec039800d0742 0x24e00a80490006 0x290c04a89c513a9) (w 0x5bc1b48093012b 0x1cc1d080831112 0x3400180490f76 0x1dc0694049802a))))) (q (q (q (q (w 0x29c22e83090236 0x273c02089e50f12 0x3f443e87cf13fa 0x1aa42aa86970cb6) (w 0xc3da862d001a 0x1ac408d4041802a 0x9744ea811508ba 0x3f405c89eb0f12)) (q (w 0x280c521890d1a8e 0x18b40068041147a 0x10600a80030f6a 0x1de11b8ff31195) (w 0x341d080490082 0x5400680bf002a 0x341d0807700ca 0x43c04c4041802a))) (q (q (w 0x1263a5840f01fa 0x540068041017d 0x1844e289ce8083 0x5400686a90aaa) (w 0x25400187bb0c5a 0x54041800d1112 0xc3dd816f06d2 0x1cc00a800d0742)) (q (w 0x10600180410f76 0x18604485c50191 0x19600a80030e99 0x5400680030ea5) (w 0x194c34d85ba80ef 0x25600a80410127 0x12666589e70091 0x1c0248ccb1385)))) (q (q (q (w 0x2663d780148093 0x8cc24a837f11cd 0x1e3424c8439043e 0x1244ea89eb0dda) (w 0x5404a840f0132 0x126020807701fa 0x344448d770029 0x1260208049002a)) (q (w 0x12400a80830c19 0x2540938014812b 0x27ac041890c812b 0x5402480950107) (w 0x1aa424c89ce8093 0x100c00a800d00ee 0x1de024823501fa 0x28f450c810b13a9))) (q (q (w 0x54006800300ee 0x24c00a40778092 0x5417e80768127 0x8447140778082) (w 0x144c4a6825700c2 0x3451c8907139e 0x3404990a10d52 0x1eec0248041002a)) (q (w 0x2c9a030c00300ee 0x5400689070b8e 0x9b40448288812b 0x25635480948147) (w 0x182053c387185d 0x18603b8041012a 0x100c01087f901c9 0x24c00a85c71486)))))) (q (q (q (q (q (w 0x1dc3dd8061121a 0x8602080490006 0x16c21c80a707b1 0x3cc04b8239137e) (w 0x54414a8fcb11ce 0x100c3fc8951194e 0x844ea87330b8e 0x1eec030890d0126)) (q (w 0x54001804900ee 0x3405740218082 0x8601080151262 0x4d45e18a65091d) (w 0xd84316894d020e 0x10a430f87890016 0x290429389e50aaa 0x1aa43da800d1442))) (q (q (w 0x10600180150042 0x39c4a6824f06c1 0x1554214861f0f12 0x345108a410a4e) (w 0x10400187b50042 0x1aac0204049802a 0x5400688890092 0xbbc09a87aa8083)) (q (w 0xd841108951043e 0x1ac43c484290016 0x1e243ba87570c5a 0x20c52884bb0c3e) (w 0x10451e8a2713d6 0x543da8021001a 0x33c43d240418006 0x1f3c53a831305ae)))) (q (q (q (w 0x196c43e88731072 0x1554121862d03ae 0x1260068a3913f6 0x92c2aa887f1299) (w 0x21c0c781930252 0x241c1eb85c51652 0x345108a410092 0x843da86a9037e)) (q (w 0x16e0208003002a 0x18612581490059 0xc3da86ab0091 0x4204020805b002a) (w 0x1de02d8015001a 0x25344e7824b1b11 0x25600680cf041e 0x2534094824b1831))) (q (q (w 0xf5c2e280cf012a 0x6fc00a800d120e 0x1aac0108003094e 0x543da804100b6) (w 0x28f202dc0770006 0x29aa03bc00d0d7a 0x256121862d09ae 0xa7c65b87210689)) (q (w 0x1ccc0f482b308c6 0x4a409a89510d46 0x3451e8d47012a 0x8430f807713aa) (w 0x1ed40208a2714a2 0x1de00a805b0006 0x16c00a800d213d 0xbbc43f407780ee))))) (q (q (q (q (w 0x25440c7825f0252 0x45c03080870326 0x2c9c24d89d4812b 0x24346ac8b29012a) (w 0x28f45138a5100ee 0x84006804100b6 0x24c00180150f6a 0x12cc01b80468083)) (q (w 0xe201bc121054a 0x1c04298853b0256 0x941e382b106aa 0x2c424f80c50be6) (w 0xdfc1f2809b07ee 0x253421c88e31b96 0x4ec4d489b500ce 0x18b451c89fb0712))) (q (q (w 0xb140c140258aaa 0x1042023cadd01d6 0x29f45548c511906 0x2f0c766887510e6) (w 0x1d2c09a822b08ce 0x1fc224405b8c5a 0x2a0a033c37f027a 0xdc57785eb0e0a)) (q (w 0x317c439800f1552 0x11c03380d30482 0x273c02d894d15ba 0x27943168555004a) (w 0x344fd8a391442 0x1943ad8021002a 0x11a012c0410e96 0x19c0234037827a)))) (q (q (q (w 0x1aa4012405b95ba 0x1940248014804b 0x3416786a9004a 0x29144d74025802a) (w 0x97415d8b670f56 0xf52024c3890276 0x57c15f80ad05b2 0x10e451983e5010a)) (q (w 0x2bbc52f80b30de2 0xdc53e88c712a2 0x217c432826506fe 0x1eac2d0854305de) (w 0x17cc2f58a6d1406 0x25440118046806f 0x138401b81351da2 0x1244ea874b060a))) (q (q (w 0x17cc5018a4314da 0xffc206833e806f 0x30d46028e53026a 0x1ccc3a5803700b2) (w 0x280c536804913aa 0x18b40068a3d1486 0xfdc76e403793d6 0x10e443383e50f62)) (q (w 0x27544da80a5149a 0x9044a888e700b6 0x28f44f580370456 0xde5218a03001a) (w 0x351c01b82430065 0x290c50180410042 0x286400a800d147a 0x2640128a270006)))))))) (q (q (q (q (q (q (q (w 0x25342e28060804b 0x6fc006890707ae 0xde35485268067 0xdc35481fd0065) (w 0x129c0208021002a 0x348508003004a 0xbbc3d54033802a 0x10bc0c780110252)) (q (w 0x17ac677858d010e 0x18bc081831b13aa 0x6fc03089510462 0x10404184051ab2) (w 0x351c010890d022e 0xcc00a800d147a 0xc01284a70f76 0xcc0068a3d0d62))) (q (q (w 0x332c4444011802a 0x9600a800d0022 0x3400184db1425 0x30a019c041002a) (w 0x18d431c808d1752 0x6fc0068a3913d2 0xefc00384050ca6 0x84008803309b6)) (q (w 0xce0208025002a 0x17040068b27139d 0x5400880330d52 0x3426d89068067) (w 0xdc17e88f8806f 0x5401280330076 0x9600880410042 0x1d2019cccb13d5)))) (q (q (q (w 0x27a40488635047e 0x6fc09d840519b6 0xcc01d890d1486 0xcc59389d48067) (w 0x940018a190b82 0x10400a80210022 0xe00a800d2142 0x29d4054868f167d)) (q (w 0x25ec4ec40118c5a 0xb0c721401592aa 0x7c4f280dd0986 0xcd45fc81b508de) (w 0xa010c4af0c3e 0x15ec22340259dee 0x130c26485a50cd2 0x1cd433c82c30d32))) (q (q (w 0x65c30f8335004a 0xcac36a40338006 0x4cc3438685049e 0x1b4c39a867912aa) (w 0xcc4f789351482 0xce2b883bf0006 0x278c51b81691251 0x10ac0108948806f)) (q (w 0x28ac49383f114e2 0xdc01989e11442 0x1cf4454882301fa 0x17240d080f30006) (w 0xa2c1c483a90e76 0x1cf445487b117e6 0x2d1c0cb40218006 0xce0798cad0ae2))))) (q (q (q (q (w 0x327c50e842d0ee9 0xca01bc0f313be 0x1632019c00301fa 0x244433c8b61041a) (w 0x15c40198907120a 0xea40798021006e 0xe2439e88a90f62 0x99404540218006)) (q (w 0x1cb41db81eb03ce 0x1cd433c86850ed2 0x10a430f8c7f004a 0x1e5407983bf032e) (w 0x15c4001873b0f1e 0x168c14d403381fa 0xcc661403788de 0xe241d481a10006))) (q (q (w 0x22a43d88bf30516 0xb72019c0030e7a 0x215438e824f0592 0x19e45948b47128e) (w 0x179c64f86d30856 0x17244808a0f1426 0x1cec3ca878f0066 0x22a43d883a901e6)) (q (w 0xce00183890e7a 0x7aa020c1970005 0x161425786770676 0x19e409986870d0a) (w 0x10401285710e6a 0x3cc5f9828b077e 0x17243ad83890752 0x22a43d884c10e76)))) (q (q (q (w 0xc66180030e7a 0x1260d08002808f 0x15c4012867916c1 0x120c2198003152e) (w 0x228453e88970082 0x13041c483a901e6 0x2fcc1458049008e 0xc39e88a90f62)) (q (w 0xc66180330042 0x29447ab8a2a8043 0x167c2b481e30b1a 0xce43fa80551f1e) (w 0x4ec59685c9078e 0x19f40108595009e 0x22841df80070e76 0x2b9c44f8a751046))) (q (q (w 0x3cc5f9802f114e 0x22a43d883a901ee 0x8600183890e7a 0x84012ccc30005) (w 0x189a010c0030342 0x16140ae8931046e 0x1a1c237829b0722 0x28644f5842b0cf2)) (q (w 0x1afc77b89f11486 0x1c1c483ab0516 0x22a43d888a7077e 0xce00186d30e7a) (w 0x24c46fa8f8b006d 0x28f450c8f1712a2 0xcc35f80fd01e6 0xce00186d307ee)))))) (q (q (q (q (q (w 0x2ea01bc003195a 0xc39e889f0ade 0x1bbc21c886a8083 0x1a143438bff130e) (w 0x3d342b887350266 0x28644f586791f16 0x3bdc4f881971486 0xaf41d5828b0d7e)) (q (w 0x1f3c4118389077e 0x1ec426080410da6 0x1d2c29983171152 0x11e001873d113e) (w 0x17ac2788bc91321 0xa0444681e7109a 0x20142b887350266 0x19e47c58c8505f2))) (q (q (w 0x27c40cb8a431432 0x3cc07b86bf1dee 0xffc3c78533008e 0xcc26083170e96) (w 0x1cec3698041006e 0x1ec44508389077e 0x2b9c44f8aa91152 0xfdc001873d114e)) (q (w 0xc87080031986 0x32147a686148067 0xca01bc3bf000e 0x840d080030d72) (w 0x3c5400140218006 0x1060298f4c8067 0x307c4798b1f1b8a 0x208c41c8341088a)))) (q (q (q (w 0x1cf444f8aa91152 0x10041fc82430006 0xc87082430066 0x1ab400180210342) (w 0x1cdc02840218006 0x11e15580568067 0x3bdc66190e313d6 0xc01080498d7e)) (q (w 0x81c1cd821c80ab 0x25444988a190af2 0x276c1a8853714a2 0xc44089826b20c6) (w 0xb1c33c80510232 0x438c5018a430e6e 0x90c35f8ef71986 0x228444f8a7d00aa))) (q (q (w 0x438400180210e7a 0x1b1400181a10006 0xb2c52040218006 0x1561b3893480a3) (w 0xfa202bc73519f5 0x35c17240599102 0xa02dc2c706fe 0x68c4ea40618d7e)) (q (w 0xbcc001405f80be 0x10041fc830080cb 0xe245d58edd057a 0x22a43d887cf1046) (w 0x19e33c80030e7a 0x28203ac98b12a1 0x16d42b88b011652 0x99c661806713aa))))) (q (q (q (q (w 0x17c4f580651262 0x290c501802114a2 0xc0308a3d0e6a 0x239c145805a80bf) (w 0x130403c8c0913aa 0x1cf445487b10f9e 0xe64075405b8006 0x85c2b481a700cf)) (q (w 0x2ffc094884d0872 0x8c14b8b110942 0xdc4028f4d0c8a 0x29c415e853312a2) (w 0x228451e8a430712 0x1ec43e78823113e 0x8e001873d1152 0xde23580490005))) (q (q (w 0x22a43d880b70045 0x16c49882690e96 0x1cf451e8037062e 0x1641c840238006) (w 0x15c43098cdf17fa 0x191401180f30b6a 0x9a401b8a7112a2 0x208c51e805b1262)) (q (w 0x8e001873d1152 0x1544698807513a9 0x17c01189eb080a 0x22a441c8a030042) (w 0x8e00180610e7a 0x8c01bc6c50005 0xc05d80488047 0x153c26c404988d6)))) (q (q (q (w 0x2e4c3f284fb0492 0x7cc0ef8621089a 0x16842cf806f179e 0x33d419c850b0fea) (w 0x194c1c4813b165a 0x13c5288a431406 0x22a43d887cf1046 0x227c53a88a114fa)) (q (w 0xc39e88a7108a 0x3f407b80ff08d6 0x11c66040498092 0xc51e804913aa) (w 0x28cc22d809c8093 0xebc36b828b1d62 0x1f3c41c8a3d01be 0x2aa445088a90f62))) (q (q (w 0x280c521873d113e 0xc0278a51080a 0x1c1c7588cc280b3 0x304c026828b04a2) (w 0x1cf44548839147a 0x24c4309804f14a2 0x3cc5018a4300ca 0xc02489eb00b2)) (q (w 0x8403080231432 0x4640b68cea80b7 0x239c5198387051a 0x3d3c27e86e103be) (w 0x254421c84ff05fe 0x1e8c66a8ba50f22 0x194c39d874b055a 0x22a43d88839147a))))))) (q (q (q (q (q (q (w 0x227c53a88a114fa 0x13c52884050e7a 0x27ac03289310c26 0xc50c8a031486) (w 0x27ac02c805b13aa 0x8c50c80210092 0x1ab400186c500c2 0x8600181a10006)) (q (w 0x16d4322889b0535 0x12616389da8047 0x288a02cc51b0df9 0x199202dc6c912fa) (w 0xeb44ec405f8b1e 0x10041868f2080c3 0x165c02c84d880cb 0xa442689850b32))) (q (q (w 0x1414080010062 0xe2458e80b7190a 0x229c4228aa91142 0x10543f88c1b110e) (w 0x1d2c44f85330f62 0xc39e88a91046 0x11140208c1e8003 0xa60238cc2800b)) (q (w 0x1cf2020c5f30ca1 0x840b783690aa2 0x18fc01a40478006 0x289c010842b0bfa) (w 0xd651e8a19004a 0x55c043822901d5 0xd2016c02d029a 0x8201ac0030d7e)))) (q (q (q (w 0x41840cc402d805a 0x46483185371c76 0x19e439b82c70066 0x16687180028067) (w 0xcc02c80471959 0x94001804f0b2a 0x53c5fd4047806a 0x25b428e89510002)) (q (w 0x27ac5218a5104de 0x1cc0b783690006 0x16435f8021006a 0x19f42ca80470066) (w 0x942158003009e 0x8401a80730b86 0xdbc1168d0e8003 0x31c0c840258006))) (q (q (w 0x4362019c021031a 0x9fa023c0030002 0x220c37187130532 0xc647c0843d0fda) (w 0x2534116802513ee 0x28e405180d111c6 0x19f402884050b86 0x29f445487b11072)) (q (w 0x1654023873d1142 0xd4000802100e6 0x53c0c640258006 0x253407984b304ae) (w 0xe245068553167a 0x1ec453e8025139e 0x1cf445488a11046 0x170c0288405008e))))) (q (q (q (q (w 0x1cc2ca80030002 0x2532012c021006a 0xcc4e7814f12da 0x279413782230412) (w 0x402885c3004a 0xc01a859500e6 0x54403440018042 0xda44e48113128e)) (q (w 0xc479802102de 0x564065818e804b 0x229404b8b870067 0x8401285b90ae2) (w 0x25c01940358006 0x3e22023c5b90952 0x2404b80e301da 0x15c5b088a50a0e))) (q (q (w 0x19e401285b90ae2 0x401080350856 0x22406d40098d1a 0x2e7446b8f9b123a) (w 0x24fc0308fe90fae 0x10ac31681130092 0x1654010816f06d2 0x110c4538ae7113e)) (q (w 0x439e88a114fa 0x11ac004804f0d1a 0xdf45c340258006 0x1cf444f80250c5a) (w 0xc004868d0002 0xe9c06c83a88013 0x27a012c02102de 0xc02a88dd022e)))) (q (q (q (w 0x15c463740358042 0xd463840498b72 0x9143128049143a 0xccc19e84770f0a) (w 0x941fc80050662 0x1945d5805311e6 0x208c3d88aa91e26 0x22a444f81291072)) (q (w 0x4010873d1db2 0x111400183890d1a 0x5bc1b4875d0012 0x1114001868d0042) (w 0x422288d90012 0x1600480030d1a 0xba2004c5b90059 0x245a012c08906fe))) (q (q (w 0x208c010816f0eda 0xe9c017889f14ea 0x22a43d883890752 0x102016c0030e7a) (w 0x1c438484d91ece 0xda42e882470aae 0x21144bd802102de 0x1f9440288a715ce)) (q (w 0x14746f78b791006 0x18b444f8aa91be2 0x1cf445487b10062 0xb40b2855f0006) (w 0xda44f780f916f2 0x1db4027802102de 0x29d41c488a91046 0x1cf444f8aa91bde)))))) (q (q (q (q (q (w 0xbe00180010c5a 0x2c4c21c83f711a1 0x1cec07c8a5f005a 0x2aa44bd862d0ca6) (w 0x84001873d113e 0x1543c7800a805b 0x542ca86530e76 0x13c1df8001005a)) (q (w 0x1a34002802f0006 0xa2c22881c6802b 0x5bc1b48025060e 0x208c3b687b10042) (w 0x37bc53a83891152 0x18b439e889f1552 0x23ac001868d0002 0x1cf44538ae7158a))) (q (q (w 0xc34680010c5a 0x14017802d002a 0xc027868d0002 0x10ac4498068802b) (w 0x270c01080030fee 0x162012c015000a 0x9400a80030052 0x96002877e802b)) (q (w 0x249448985b901a9 0x2c00489468053 0x29ec58980290042 0x1cf444f8aa90f1e) (w 0x432980030e76 0x943ad80150d1a 0x1a3400081cd0042 0x2502005c74b0006)))) (q (q (q (w 0x19ec57381530f26 0x1cf42f5820d114e 0x247c45280970b1a 0x3b5c2dc85710e6a) (w 0xc01089ef13be 0x54002868d0002 0x69c0b140258016 0xa60108947128a)) (q (w 0x18cc792804b11b9 0x7b40f3802903de 0x287430f8429007e 0x5434680010ca6) (w 0x1cf44538ae70016 0x8413081170006 0x841308009004a 0x260018197004a))) (q (q (w 0x2e0018015152d 0x16342f587931961 0xc39e88a715ce 0x5cc06a8097030e) (w 0x400585b90ae2 0x6fc01080250d1a 0x11c4e140018012 0xcc871400993be)) (q (w 0x2c2dc8173012e 0x5400080090006 0xc77b8021000a 0x1ec6bf4001806e) (w 0x1f7c00f40039d06 0x1e0407040058c16 0x16e408e82a3099e 0x2600084e30ae2))))) (q (q (q (q (w 0x2294261857701d5 0x1b14004400b8e6a 0x469a8581041a 0x28fc3588008802b) (w 0x160410684e30016 0x45d085b90ae2 0x3ce200acd35002a 0xfca010c001076a)) (q (w 0x960008021076a 0x5469a804f011d 0x428740298002 0x1bc41618a88805b) (w 0x1aa422287b9147e 0x5e411e85550c5a 0x4151865d1266 0x28a43088518805f))) (q (q (w 0xb452789d7005e 0x15f42448397077a 0xbe000811d0546 0x24cc220823d1689) (w 0x155435485a9147e 0x10c527879506d6 0x43168653005e 0x409c1ef88e28063)) (q (w 0x126c4bd8a3d129a 0xce000862d088a 0x171401989c502ed 0xbc08e8031001a) (w 0x181a017c7bb0002 0xd2c01289d716b2 0x35fc55083cd082e 0x184438b80031d06)))) (q (q (q (w 0x47401783f50b86 0x20a001c0010f76 0x27b4012c5270d52 0x34d400a80290006) (w 0xe000816f0086 0xac3688d4901d5 0x10ac176850d0676 0xa8c39a86791d62)) (q (w 0x1dbc76d40158002 0xa600082f504e6 0x3ac401486090039 0xa8c77b87350cf2) (w 0xbe65680010ae2 0xc61648d490371 0x178436f811101d5 0xce000839302ce))) (q (q (w 0xed420d872b0749 0x32b201ac0010246 0x19a017c02f08fa 0xde2b884b308de) (w 0xfea017c6c5005d 0x494075820d0b0e 0x294a01fc0010222 0x2c0a020c02f0f42)) (q (w 0xbc001890f1a72 0x1e8452740478b2a 0xe9401f87788093 0xfe000871f0e32) (w 0x3ec2fa81371955 0xfdc33f876b0f4e 0x1bcc0f08629007e 0x15245238735147e))))))))) (q (q (q (q (q (q (q (w 0x111415789530486 0x42d489330aaa 0x1e841538048807f 0xda027c02f0097) (w 0x19e475882ed0052 0xabc4a9803f009e 0xa8c2b884450f2a 0x194c01989d7000e)) (q (w 0x11c024855513da 0x401787a10082 0x2824018804a8053 0xfbc30183bd024a) (w 0xbc014842304e6 0x43d082a30082 0x293c0c284588053 0x107c0888a09095e))) (q (q (w 0x28a44ab8b010b6a 0x15c401787a10052 0x41aa014c0010082 0xa43d78029005e) (w 0x293c0f883028053 0x417c51f801713ae 0xc6000862d0486 0x141a3807f0169)) (q (w 0xd42d1812d03ce 0x412d8611076a 0x35fc3338384800b 0x13bc1f9807f1412) (w 0x96c30882a304e6 0x55420c40338002 0xb0c1ba80390de2 0xcc1fb81790f4e)))) (q (q (q (w 0x3ac400289330a2a 0x5c4eb842b0546 0x96c33c866305da 0x2ac2d540338002) (w 0x44467185151412 0xa8c01980f30246 0x96c33c86630856 0x275c2228cb311d2)) (q (w 0xce0008a4f002e 0xcc1b281230009 0x25ec659895311d2 0xbb4331813b088a) (w 0xad433c801713ae 0x243c0188a29149e 0x294c0148a1b0006 0x27b400082a3005e))) (q (q (w 0xfcc2c94005805e 0x48c1da8b470042 0x12010c0010c3e 0x23d2002c02f20d6) (w 0x3cc2aa82371686 0xef452789d71266 0x108c151861b006a 0xc600083c31452)) (q (w 0x187c0918aa10041 0x5c4eb40218002 0x1aa45d98a3f0276 0x8dc00085550c5a) (w 0xc452780211266 0x141e18a290b92 0xc4878a531436 0x854002c029005e))))) (q (q (q (q (w 0xc006902c8043 0xd24009402f800a 0x186c2f0815b02f2 0x415187330726) (w 0x29ac439805e8027 0x2754526813b14ea 0x1c35484bb1486 0xc631682370caa)) (q (w 0x21cc3e7802700d9 0x4ec2aa865b10fa 0x8dc01889cf147a 0x2fc013c62d0742) (w 0xc16984f30026 0xa43da802f001a 0x401080050d36 0x1372001c0050f5e))) (q (q (w 0x42400f80eb0bb6 0x16e42c084e30f02 0x7fa002c11d0012 0xa8c00240098002) (w 0xa3c000866b0002 0x14f447440058012 0x4a410f82450312 0x11140e789d315b2)) (q (w 0xfdc83a862d0e96 0xc08e83bd0212 0x23ea004c0010546 0xc004890f039e) (w 0x18c0c74009800a 0xc7c075808105ca 0xee41ca84370966 0x12241cb803b0212)))) (q (q (q (w 0x1d6c08e85c3077a 0xa3c00082a30006 0x142ca8009094e 0x14021828e800b) (w 0x2c21940058002 0x15c445280eb01c6 0x427183bb0b72 0x2436290688013)) (q (w 0x2f2004c005188a 0x408e807d0002 0x4a45738d691266 0x274c463895311d2) (w 0x111443181cf0302 0x41cc001897b0c5a 0x102411c8cd68017 0x184c13d40138006))) (q (q (w 0x23a2010c5c304c6 0x19cc2f58fdd0026 0x254c12b8fdf04f6 0x8449984090ff2) (w 0xc3ad86c50f22 0x47462e870d003e 0x400580730b86 0x1a44002800920e6)) (q (w 0x10c3484009800a 0x1600080050012 0x1d6c75885610d0d 0x2600082a30006) (w 0x3072005c01513d5 0x277c36b82cd063a 0x33479140139d62 0x111412184711c1e)))))) (q (q (q (q (q (w 0x22a441c83bf000e 0x227c55488a114fa 0x2c00fc74b0e7a 0xc3ad8a43147a) (w 0x4a005ca270d5a 0x28545078a13003e 0x29f415186ad0016 0x14001873d1142)) (q (w 0xb32005c6bf0002 0x4406040138002 0x228453e83bf000e 0x2b9c44f8aa914ea) (w 0x289c09d873d114e 0x1cf444f8aa900b6 0x1afc00580050006 0x1340118ef68017))) (q (q (w 0x22a441c816f1432 0x46002800b0e7a 0x4450c80151ded 0x139a008c0030eb6) (w 0xf24364838f097a 0x3db476f879f08e2 0x4ec3a586ad088a 0x29f445488231072)) (q (w 0x1cf444f8aa91142 0x5ec1b6401f8006 0xf451e40218002 0xa8c00186ad174a) (w 0x9c401083f70002 0x4c498877711ce 0x1f3c53e801f13d6 0x1cf445488a11046)))) (q (q (q (w 0xa8c00280110276 0x4042005c0010016 0x1d6c33c8eb10012 0x409182a30006) (w 0x2e35f800a8023 0xdc176401f949e 0x24cc08682a70cf2 0xb7c222895307ce)) (q (w 0x28a400f85550006 0x8600080050016 0x564f68015054d 0xc3ad801f0042) (w 0x32f41c140218016 0x1cd45fe8e4d0d26 0x1bc43798a3f0cf2 0x15c4002874b19da))) (q (q (w 0x24cc00184090b6a 0x286c01080010032 0x7c00a801f0016 0x2c001875b1436) (w 0x546a08002802b 0x660058a29000a 0xdc200dc0010035 0xef40be83f70b1e)) (q (w 0x3cc07a87cf14fa 0x2d9c074887d10ea 0x293c2aa8c311d9a 0x4c49982370bee) (w 0xc514801913da 0x291c15183bf000e 0x1400580150276 0x1e7c5d740078002))))) (q (q (q (q (w 0x6600582b48027 0x15641b786f109bd 0x5f447485670f96 0xb94035807f00ba) (w 0x9cc190801d0592 0xbb436b850d0dde 0x6433c8eb10012 0x4ec15180030eb6)) (q (w 0x2c5278015000a 0x4415340158002 0x5410f83650c26 0x14005816f149e) (w 0x35240154005800e 0xbb400e850d0c06 0x1d6c33c8eb10012 0x4151801b0006))) (q (q (w 0x144f68a4f054e 0x1e36280058016 0x16003906b0009 0xd0c4df4007a1c6) (w 0x2616282e70372 0x186c00d86df01d6 0x2e00083930546 0x2822003c0070d8a)) (q (w 0x186c00d86df0012 0x144eb83930546 0x28fc3588001000e 0x1c00289d7002e) (w 0x1e3d080058002 0x2634284af0675 0x1d14301871b201e 0x14001875b0546)))) (q (q (q (w 0x1d0c00240118002 0x2200ac0070022 0xc3ad862b0826 0xd5c07740098002) (w 0x48c4928ccf036e 0x1d0450c85550012 0x34001875b0546 0x542e08a0f08d6)) (q (w 0x1ac40008007000a 0x1400680071426 0x121c1cf8286800f 0x43a287470c06) (w 0x4c41b98286802b 0x543a08017873e 0x6c4ef84f301d6 0x400282a30f42))) (q (q (w 0x663d78004802b 0x3562003c007002a 0xb400689070d52 0x2200ac011000a) (w 0xa8c01682a90246 0x4a00ec001000a 0x4ec222814110b6 0x541fb8007001a)) (q (w 0xa8c3a085c1003a 0x5dc00080050022 0x4e00c8005001a 0x5600980250009) (w 0x1c00a800d004d 0x443a080090246 0x2600080050546 0xe54100401d8d62))))))) (q (q (q (w 0x232c0918219094a 0x25cc5d9843911c6 0x4ec0b7862d136a 0x342aa80e7129a) (w 0x7451e89e50002 0x3400180150012 0xe0098007000a 0x1704075801713c1)) (q (w 0x4400d874109e6 0x428400080050546 0x4c002800d0006 0x400681768003) (w 0x640054001800a 0xe02280018002 0x1619680011465 0xe002800d0005))) (q (w 0x16000904f0d7e 0x4006800f0005 0xa 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h36 h44 h52 h58 h59 h63 h64 h92 h100 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z749,Z4092,Z749,Z749⟩,Z1511,(R Z2355 u42 42)⟩,⟨⟨Z175,Z3774,Z175,Z175⟩,(R u21 (R u1 Z849 1) 21),Z1641,Z2586⟩,⟨⟨Z476,Z3930,Z476,Z476⟩,(R u85 Z1066 85),Z1931,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z592,Z4008,Z592,Z592⟩,(R Z1230 u120 120),(R u106 Z2147 106),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z778,Z4134,Z778,Z778⟩,Z1538,Z2375⟩,⟨⟨(R Z298 u69 69),Z3859,(R Z298 u69 69),(R Z298 u69 69)⟩,Z923,(R u37 (R u1 Z1678 1) 37),(R u52 Z2649 52)⟩,⟨⟨(R u106 Z503 106),Z3947,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨(R Z642 u5 5),Z4029,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z795,Z4152,Z795,Z795⟩,Z1558,Z2412⟩,⟨⟨Z372,Z3882,Z372,Z372⟩,Z968,Z1785,(R u52 Z2665 52)⟩,⟨⟨Z529,Z3966,Z529,Z529⟩,(R u85 Z1156 85),Z2009,(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z674,Z4048,Z674,Z674⟩,(R Z1362 u28 28),(R u106 Z2261 106),Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,Z815,Z1591,Z2468⟩,⟨⟨(R u65 Z437 65),Z3910,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1018,(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨Z555,Z3986,Z555,Z555⟩,Z1193,(R (R Z2058 u100 100) u120 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z717,Z4070,Z717,Z717⟩,(R u21 Z1461 21),(R u101 Z2316 101),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z761,Z4098,Z761,Z761⟩,Z1516,(R u106 Z2361 106)⟩,⟨⟨Z184,Z3821,Z184,Z184⟩,(R u85 (R u65 Z875 65) 85),Z1648,(R Z2592 u122 122)⟩,⟨⟨Z488,Z3934,Z488,Z488⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1935 101),(R u52 Z2865 52)⟩,⟨⟨(R Z612 u92 92),Z4012,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u57 Z1239 57),(R u106 Z2158 106),Z3303⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z783,Z4138,Z783,Z783⟩,Z1542,(R u63 Z2385 63)⟩,⟨⟨(R Z323 u5 5),Z3864,(R Z323 u5 5),(R Z323 u5 5)⟩,Z929,(R u101 (R u65 Z1704 65) 101),(R u52 (R u36 Z2653 36) 52)⟩,⟨⟨Z512,Z3953,Z512,Z512⟩,(R u85 Z1110 85),(R u37 Z1974 37),(R u121 Z2943 121)⟩,⟨⟨Z647,Z4034,Z647,Z647⟩,(R (R Z1311 u28 28) u58 58),Z2217,Z3328⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨Z801,Z4157,Z801,Z801⟩,(R u63 Z1562 63),Z2421⟩,⟨⟨Z396,Z3886,Z396,Z396⟩,Z972,Z1811,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z539,Z3972,Z539,Z539⟩,(R u85 Z1166 85),Z2019,Z3105⟩,⟨⟨Z684,Z4055,Z684,Z684⟩,(R (R Z1366 u28 28) u59 59),(R Z2274 u100 100),Z3434⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,Z819,(R Z1605 u127 127),Z2480⟩,⟨⟨(R u65 Z446 65),Z3915,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1038 u116 116),(R u101 Z1894 101),Z2798⟩,⟨⟨Z560,Z3990,Z560,Z560⟩,Z1199,Z2064,Z3186⟩,⟨⟨Z721,Z4074,Z721,Z721⟩,(R u85 Z1481 85),Z2325,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z769,Z4125,Z769,Z769⟩,Z1524,(R u106 Z2367 106)⟩,⟨⟨Z259,Z3829,Z259,Z259⟩,Z898,(R Z1655 u92 92),Z2636⟩,⟨⟨(R u106 Z495 106),Z3938,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨(R Z616 u92 92),Z4018,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u57 Z1251 57),(R (R u106 Z2168 106) u122 122),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z787,Z4143,Z787,Z787⟩,Z1546,(R u63 Z2390 63)⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,Z936,(R u106 Z1756 106),(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨Z517,(R Z3957 u120 120),Z517,Z517⟩,Z1129,(R u101 Z1987 101),(R u121 Z3028 121)⟩,⟨⟨Z656,Z4040,Z656,Z656⟩,Z1319,Z2221,Z3339⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z807,(R Z4163 u120 120),Z807,Z807⟩,(R u63 Z1571 63),(R Z2434 u127 127)⟩,⟨⟨Z403,Z3898,Z403,Z403⟩,Z982,(R u52 (R u36 Z1824 36) 52),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z544,(R Z3977 u120 120),Z544,Z544⟩,(R u85 Z1170 85),Z2025,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z694,Z4059,Z694,Z694⟩,Z1387,(R u37 Z2285 37),Z3443⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3756,(R u36 Z154 36),(R u36 Z154 36)⟩,Z823,(R (R Z1628 u28 28) u64 64),Z2485⟩,⟨⟨Z455,Z3920,Z455,Z455⟩,(R u21 Z1044 21),(R u101 Z1901 101),Z2806⟩,⟨⟨Z566,Z3998,Z566,Z566⟩,Z1205,(R u121 (R u106 Z2093 106) 121),Z3198⟩,⟨⟨Z727,Z4083,Z727,Z727⟩,(R u85 Z1490 85),Z2339,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z774,(R Z4129 u120 120),Z774,Z774⟩,Z1532,Z2371⟩,⟨⟨Z288,Z3840,Z288,Z288⟩,Z906,Z1659,(R Z2644 u116 116)⟩,⟨⟨Z499,Z3943,Z499,Z499⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z621,Z4025,Z621,Z621⟩,(R u121 Z1274 121),Z2185,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z791,Z4148,Z791,Z791⟩,Z1553,(R u63 Z2399 63)⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,Z953,(R u36 Z1770 36),(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨Z521,Z3962,Z521,Z521⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u121 Z3041 121)⟩,⟨⟨(R Z668 u69 69),Z4044,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2253 106),Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,Z811,Z1582,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3903,(R u1 Z408 1),(R u1 Z408 1)⟩,Z990,(R (R u36 Z1840 36) u44 44),Z2764⟩,⟨⟨Z548,Z3982,Z548,Z548⟩,Z1187,(R u36 Z2030 36),(R Z3155 u127 127)⟩,⟨⟨Z702,Z4063,Z702,Z702⟩,(R Z1391 u92 92),Z2299,Z3454⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3762,(R u36 Z159 36),(R u36 Z159 36)⟩,Z830,(R (R Z1632 u28 28) u64 64),(R u121 Z2516 121)⟩,⟨⟨Z465,Z3924,Z465,Z465⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u63 Z2823 63)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4003,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1219,(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨⟨Z740,Z4087,Z740,Z740⟩,Z1501,Z2349,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z754,(R Z4095 u120 120),Z754,Z754⟩,Z1512,(R u106 Z2356 106)⟩,⟨⟨Z178,Z3810,Z178,Z178⟩,(R u85 (R u65 Z862 65) 85),Z1642,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z481 u42 42),Z3931,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1068 85),(R u101 Z1932 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z598,(R Z4009 u120 120),Z598,Z598⟩,(R Z1231 u120 120),(R u106 Z2152 106),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z779,Z4135,Z779,Z779⟩,Z1539,Z2379⟩,⟨⟨Z305,Z3860,Z305,Z305⟩,Z924,(R u101 (R u65 Z1692 65) 101),(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨(R u106 Z504 106),Z3948,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨(R Z643 u5 5),(R Z4030 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1293,(R Z2196 u59 59),Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z796,(R Z4154 u120 120),Z796,Z796⟩,Z1559,Z2413⟩,⟨⟨Z383,Z3883,Z383,Z383⟩,Z969,Z1808,(R u52 (R u36 Z2666 36) 52)⟩,⟨⟨Z531,Z3967,Z531,Z531⟩,(R u85 Z1157 85),Z2011,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z678,Z4050,Z678,Z678⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2262 106),Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,Z816,Z1596,Z2469⟩,⟨⟨(R u65 Z440 65),Z3911,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1027,(R u101 Z1889 101),Z2776⟩,⟨⟨Z556,Z3987,Z556,Z556⟩,Z1196,(R (R Z2060 u100 100) u120 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z718,Z4071,Z718,Z718⟩,(R u21 Z1467 21),(R u101 Z2317 101),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z762,Z4099,Z762,Z762⟩,Z1517,(R u106 Z2362 106)⟩,⟨⟨(R Z189 u100 100),Z3823,(R Z189 u100 100),(R Z189 u100 100)⟩,Z883,Z1652,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u106 Z489 106),Z3935,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1076,(R u101 Z1936 101),(R u52 Z2866 52)⟩,⟨⟨Z613,Z4013,Z613,Z613⟩,(R u57 Z1242 57),(R (R u106 Z2164 106) u122 122),Z3306⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3610,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z784,Z4139,Z784,Z784⟩,Z1543,Z2387⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,Z930,Z1712,(R u52 Z2654 52)⟩,⟨⟨Z513,Z3954,Z513,Z513⟩,(R u85 Z1111 85),Z1983,(R u121 Z2944 121)⟩,⟨⟨Z648,Z4035,Z648,Z648⟩,(R (R Z1312 u28 28) u58 58),Z2218,Z3331⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z804,Z4158,Z804,Z804⟩,(R u63 Z1563 63),Z2426⟩,⟨⟨Z400,Z3895,Z400,Z400⟩,Z979,(R Z1813 u100 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z541,Z3973,Z541,Z541⟩,(R u85 Z1167 85),(R u36 Z2022 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z687,Z4056,Z687,Z687⟩,(R Z1367 u59 59),Z2276,Z3436⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,Z820,Z1606,Z2482⟩,⟨⟨(R u65 Z447 65),Z3916,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1895 101),Z2799⟩,⟨⟨Z562,Z3991,Z562,Z562⟩,Z1200,(R u57 Z2076 57),Z3187⟩,⟨⟨Z722,(R Z4075 u120 120),Z722,Z722⟩,(R u85 Z1482 85),Z2329,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,Z4126,Z771,Z771⟩,Z1527,(R u106 Z2368 106)⟩,⟨⟨(R Z270 u5 5),Z3830,(R Z270 u5 5),(R Z270 u5 5)⟩,Z900,Z1656,(R Z2641 u116 116)⟩,⟨⟨Z496,Z3940,Z496,Z496⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R Z617 u92 92),Z4019,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u121 Z1265 121),(R (R u106 Z2169 106) u122 122),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z788,(R Z4144 u120 120),Z788,Z788⟩,Z1547,(R u63 Z2392 63)⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,Z941,(R u106 Z1758 106),(R u52 Z2658 52)⟩,⟨⟨Z518,Z3958,Z518,Z518⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R u121 Z3029 121)⟩,⟨⟨Z660,Z4041,Z660,Z660⟩,Z1331,Z2222,Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z808,Z4165,Z808,Z808⟩,(R u63 Z1572 63),Z2435⟩,⟨⟨Z404,Z3900,Z404,Z404⟩,Z983,(R u36 Z1825 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z545,Z3978,Z545,Z545⟩,(R u85 Z1171 85),Z2026,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z697,Z4060,Z697,Z697⟩,(R Z1388 u92 92),(R u37 Z2287 37),Z3446⟩⟩,⟨⟨⟨Z155,Z3758,Z155,Z155⟩,Z826,(R (R Z1629 u28 28) u64 64),Z2486⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,(R u21 Z1049 21),(R u101 (R Z1904 u69 69) 101),(R u63 Z2811 63)⟩,⟨⟨Z576,Z3999,Z576,Z576⟩,Z1213,(R u121 (R u106 Z2096 106) 121),Z3199⟩,⟨⟨Z734,Z4084,Z734,Z734⟩,(R u85 Z1493 85),Z2343,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z775,Z4130,Z775,Z775⟩,Z1533,(R u106 Z2372 106)⟩,⟨⟨Z290,Z3841,Z290,Z290⟩,Z920,(R u37 (R u1 Z1666 1) 37),(R Z2645 u116 116)⟩,⟨⟨(R u106 Z500 106),Z3944,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1102,(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨Z622,Z4026,Z622,Z622⟩,(R u121 Z1277 121),(R (R Z2191 u44 44) u59 59),Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z792,Z4149,Z792,Z792⟩,Z1554,(R u63 Z2401 63)⟩,⟨⟨Z346,Z3879,Z346,Z346⟩,Z956,(R u36 Z1773 36),(R u52 Z2662 52)⟩,⟨⟨Z522,Z3963,Z522,Z522⟩,(R u21 Z1141 21),(R u101 Z1998 101),Z3052⟩,⟨⟨(R Z669 u69 69),Z4045,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1339 u122 122),Z2255,Z3390⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R u65 Z117 65),(R u65 Z117 65)⟩,Z812,Z1584,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z417 1),Z3904,(R u1 Z417 1),(R u1 Z417 1)⟩,Z992,(R u37 Z1875 37),Z2767⟩,⟨⟨Z550,Z3983,Z550,Z550⟩,Z1190,Z2031,Z3158⟩,⟨⟨Z703,Z4065,Z703,Z703⟩,(R Z1392 u92 92),(R u101 Z2304 101),Z3456⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3763,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 (R u1 Z836 1) 21),Z1634,Z2537⟩,⟨⟨Z470,Z3925,Z470,Z470⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u63 Z2824 63)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4004,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1220,(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨⟨Z745,Z4089,Z745,Z745⟩,Z1504,(R Z2351 u42 42),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3525,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z756,(R Z4096 u120 120),Z756,Z756⟩,Z1513,Z2358⟩,⟨⟨Z179,Z3816,Z179,Z179⟩,(R u85 (R u65 Z868 65) 85),Z1646,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z484 u42 42),Z3932,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1069 85),(R u101 Z1933 101),(R u52 Z2860 52)⟩,⟨⟨Z600,(R Z4010 u120 120),Z600,Z600⟩,(R Z1232 u120 120),(R u106 Z2154 106),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z780,Z4136,Z780,Z780⟩,Z1540,Z2382⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,Z925,(R u101 (R u65 Z1698 65) 101),(R u52 Z2651 52)⟩,⟨⟨(R u106 Z505 106),Z3951,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨(R Z644 u5 5),Z4031,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1305,Z2201,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z797,(R Z4155 u120 120),Z797,Z797⟩,(R u63 Z1560 63),Z2415⟩,⟨⟨Z389,Z3884,Z389,Z389⟩,Z970,Z1809,(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨Z532,Z3968,Z532,Z532⟩,(R u85 Z1158 85),(R u36 Z2016 36),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z681,Z4051,Z681,Z681⟩,(R (R Z1364 u28 28) u59 59),(R u106 Z2265 106),Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,Z817,(R Z1601 u127 127),Z2471⟩,⟨⟨(R u65 Z441 65),Z3912,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1036 u92 92),(R u101 Z1890 101),Z2796⟩,⟨⟨Z557,Z3988,Z557,Z557⟩,Z1197,(R (R Z2062 u100 100) u120 120),(R Z3182 u64 64)⟩,⟨⟨Z719,Z4072,Z719,Z719⟩,Z1470,(R u101 Z2320 101),Z3473⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3551,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z763,Z4100,Z763,Z763⟩,Z1518,Z2365⟩,⟨⟨(R Z190 u100 100),Z3825,(R Z190 u100 100),(R Z190 u100 100)⟩,Z894,(R Z1653 u92 92),Z2594⟩,⟨⟨Z491,(R Z3936 u120 120),Z491,Z491⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z2869⟩,⟨⟨(R Z614 u92 92),Z4014,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u57 Z1245 57),(R (R u106 Z2166 106) u122 122),Z3309⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3612,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z785,Z4141,Z785,Z785⟩,Z1544,(R u63 Z2388 63)⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,Z932,(R Z1737 u42 42),(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨Z515,Z3955,Z515,Z515⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z650,Z4036,Z650,Z650⟩,(R Z1313 u58 58),Z2219,Z3333⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z805,Z4159,Z805,Z805⟩,(R u63 Z1566 63),(R Z2429 u127 127)⟩,⟨⟨Z401,Z3896,Z401,Z401⟩,Z980,(R Z1814 u100 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z542,Z3974,Z542,Z542⟩,(R u85 Z1168 85),(R u36 Z2023 36),(R u57 Z3111 57)⟩,⟨⟨Z690,Z4057,Z690,Z690⟩,Z1381,(R u37 Z2278 37),Z3437⟩⟩,⟨⟨⟨Z149,Z3746,Z149,Z149⟩,Z821,Z1609,Z2483⟩,⟨⟨(R u65 Z449 65),Z3918,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1896 101),(R Z2802 u120 120)⟩,⟨⟨Z564,Z3992,Z564,Z564⟩,Z1201,(R u57 Z2080 57),Z3188⟩,⟨⟨Z723,Z4076,Z723,Z723⟩,(R u85 Z1487 85),Z2332,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,Z4127,Z772,Z772⟩,Z1529,Z2369⟩,⟨⟨Z284,Z3833,Z284,Z284⟩,Z901,(R Z1657 u92 92),(R Z2642 u116 116)⟩,⟨⟨Z497,Z3941,Z497,Z497⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,(R u121 Z1268 121),Z2170,(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z789,Z4145,Z789,Z789⟩,Z1548,(R u63 Z2394 63)⟩,⟨⟨Z336,Z3876,Z336,Z336⟩,Z944,(R Z1761 u100 100),(R u52 (R u36 Z2659 36) 52)⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u121 Z3039 121)⟩,⟨⟨(R Z665 u69 69),Z4042,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2250 106),Z3372⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R u1 Z104 1),(R u1 Z104 1)⟩,Z809,Z1574,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z405,Z3901,Z405,Z405⟩,Z988,(R u52 (R u36 Z1828 36) 52),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z546,Z3979,Z546,Z546⟩,Z1180,(R u36 Z2028 36),(R u121 Z3137 121)⟩,⟨⟨Z698,(R Z4061 u120 120),Z698,Z698⟩,(R Z1389 u92 92),(R u37 Z2291 37),Z3447⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3759,(R u36 Z156 36),(R u36 Z156 36)⟩,Z827,(R Z1630 u64 64),Z2487⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,(R u21 Z1052 21),Z1905,(R u63 Z2814 63)⟩,⟨⟨(R Z586 u28 28),Z4000,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1214,(R u121 (R u106 Z2100 106) 121),(R Z3205 u122 122)⟩,⟨⟨Z736,Z4085,Z736,Z736⟩,Z1496,Z2344,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z776,Z4131,Z776,Z776⟩,Z1536,(R u106 Z2373 106)⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,Z921,(R u37 (R u1 Z1672 1) 37),Z2646⟩,⟨⟨(R u106 Z501 106),Z3945,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨⟨(R Z639 u5 5),Z4027,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u121 Z1280 121),(R (R Z2193 u44 44) u59 59),Z3320⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z793,(R Z4150 u120 120),Z793,Z793⟩,Z1556,(R u63 Z2402 63)⟩,⟨⟨(R Z352 u69 69),Z3880,(R Z352 u69 69),(R Z352 u69 69)⟩,Z959,(R u36 Z1774 36),(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨Z524,Z3964,Z524,Z524⟩,(R u21 Z1142 21),(R u101 Z1999 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4046 u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2256,Z3408⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,Z813,Z1585,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z429,Z3908,Z429,Z429⟩,(R Z1010 u28 28),(R u37 Z1878 37),Z2768⟩,⟨⟨Z551,Z3984,Z551,Z551⟩,Z1191,Z2046,Z3178⟩,⟨⟨Z705,Z4066,Z705,Z705⟩,Z1393,(R u101 Z2310 101),Z3458⟩⟩,⟨⟨⟨Z172,Z3764,Z172,Z172⟩,(R u21 (R u1 Z842 1) 21),Z1635,Z2541⟩,⟨⟨Z471,Z3926,Z471,Z471⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z2829⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4005,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1222,(R u106 Z2144 106),(R Z3210 u122 122)⟩,⟨⟨Z747,Z4090,Z747,Z747⟩,Z1506,(R Z2352 u42 42),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z757,Z4097,Z757,Z757⟩,Z1515,Z2359⟩,⟨⟨Z181,Z3820,Z181,Z181⟩,(R u85 (R u65 Z873 65) 85),Z1647,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z486,Z3933,Z486,Z486⟩,(R u85 Z1073 85),(R u101 Z1934 101),Z2863⟩,⟨⟨Z609,Z4011,Z609,Z609⟩,Z1235,(R u106 Z2156 106),Z3302⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z781,(R Z4137 u120 120),Z781,Z781⟩,Z1541,Z2383⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,Z927,(R u101 (R u65 Z1703 65) 101),(R u52 Z2652 52)⟩,⟨⟨Z506,Z3952,Z506,Z506⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨Z645,Z4032,Z645,Z645⟩,(R (R Z1310 u28 28) u58 58),Z2205,Z3327⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,⟨Z798,Z4156,Z798,Z798⟩,Z1561,Z2417⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,Z971,Z1810,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,(R u85 Z1159 85),(R u36 Z2017 36),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z683,Z4052,Z683,Z683⟩,(R (R Z1365 u28 28) u59 59),Z2268,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,Z818,(R Z1603 u127 127),Z2478⟩,⟨⟨(R u65 Z443 65),(R Z3914 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1891 101),Z2797⟩,⟨⟨Z558,Z3989,Z558,Z558⟩,Z1198,(R (R Z2063 u100 100) u120 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z720,Z4073,Z720,Z720⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z766,Z4124,Z766,Z766⟩,Z1519,(R u106 Z2366 106)⟩,⟨⟨(R Z191 u100 100),Z3826,(R Z191 u100 100),(R Z191 u100 100)⟩,Z897,(R Z1654 u92 92),Z2613⟩,⟨⟨(R u106 Z492 106),Z3937,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1078 21),(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨(R Z615 u92 92),Z4017,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u57 Z1248 57),(R (R u106 Z2167 106) u122 122),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z786,Z4142,Z786,Z786⟩,Z1545,Z2389⟩,⟨⟨Z333,Z3873,Z333,Z333⟩,Z934,(R u106 Z1755 106),(R u52 Z2656 52)⟩,⟨⟨Z516,Z3956,Z516,Z516⟩,Z1128,(R u101 Z1986 101),(R u121 Z3027 121)⟩,⟨⟨Z651,Z4037,Z651,Z651⟩,(R (R Z1314 u28 28) u58 58),Z2220,Z3337⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z806,(R Z4162 u120 120),Z806,Z806⟩,(R u63 Z1569 63),(R Z2432 u127 127)⟩,⟨⟨Z402,Z3897,Z402,Z402⟩,Z981,(R Z1815 u100 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z543,Z3975,Z543,Z543⟩,(R u85 Z1169 85),(R u36 Z2024 36),(R u57 Z3112 57)⟩,⟨⟨Z692,Z4058,Z692,Z692⟩,Z1384,(R u37 Z2281 37),Z3439⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3747,(R u36 Z150 36),(R u36 Z150 36)⟩,Z822,(R Z1627 u28 28),Z2484⟩,⟨⟨(R u65 Z450 65),Z3919,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1898 101),(R Z2803 u120 120)⟩,⟨⟨Z565,Z3997,Z565,Z565⟩,Z1202,(R Z2086 u42 42),Z3193⟩,⟨⟨Z724,Z4077,Z724,Z724⟩,(R u85 Z1488 85),Z2333,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z773,Z4128,Z773,Z773⟩,Z1530,Z2370⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,Z903,(R Z1658 u92 92),(R Z2643 u116 116)⟩,⟨⟨(R u106 Z498 106),Z3942,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u21 Z1083 21),Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z619,Z4024,Z619,Z619⟩,(R u121 Z1271 121),Z2183,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z790,Z4146,Z790,Z790⟩,Z1550,Z2395⟩,⟨⟨Z343,Z3877,Z343,Z343⟩,Z945,Z1765,(R u52 Z2660 52)⟩,⟨⟨Z520,Z3961,Z520,Z520⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨⟨(R Z666 u69 69),Z4043,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1337 u92 92) u122 122),(R u106 Z2252 106),Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,Z810,Z1580,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z406,Z3902,Z406,Z406⟩,Z989,(R u52 (R u36 Z1837 36) 52),Z2753⟩,⟨⟨Z547,Z3981,Z547,Z547⟩,Z1182,(R u36 Z2029 36),(R u121 Z3138 121)⟩,⟨⟨Z701,Z4062,Z701,Z701⟩,(R Z1390 u92 92),(R u37 Z2296 37),Z3452⟩⟩,⟨⟨⟨Z158,Z3760,Z158,Z158⟩,Z829,(R (R Z1631 u28 28) u64 64),Z2511⟩,⟨⟨Z462,Z3923,Z462,Z462⟩,(R u21 Z1053 21),(R u37 Z1907 37),(R u63 Z2815 63)⟩,⟨⟨(R Z587 u44 44),Z4001,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1216,(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨⟨Z737,Z4086,Z737,Z737⟩,Z1500,Z2345,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z777,Z4133,Z777,Z777⟩,Z1537,(R u106 Z2374 106)⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z296 u69 69),(R Z296 u69 69)⟩,Z922,(R u37 (R u1 Z1677 1) 37),(R u52 Z2648 52)⟩,⟨⟨Z502,Z3946,Z502,Z502⟩,(R u85 Z1104 85),(R u37 Z1962 37),(R u121 Z2938 121)⟩,⟨⟨(R Z640 u5 5),Z4028,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1282,(R (R Z2194 u44 44) u59 59),Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z794,Z4151,Z794,Z794⟩,(R u63 Z1557 63),Z2409⟩,⟨⟨Z363,Z3881,Z363,Z363⟩,Z967,Z1782,(R u52 (R u36 Z2664 36) 52)⟩,⟨⟨Z528,Z3965,Z528,Z528⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z671,Z4047,Z671,Z671⟩,Z1341,Z2259,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,Z814,Z1587,Z2467⟩,⟨⟨(R u65 Z434 65),Z3909,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1016,(R u37 Z1882 37),Z2770⟩,⟨⟨Z554,Z3985,Z554,Z554⟩,Z1192,Z2052,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z707,Z4069,Z707,Z707⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3460⟩⟩,⟨⟨⟨Z173,Z3769,Z173,Z173⟩,(R u21 (R u1 Z847 1) 21),Z1640,Z2577⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,(R u85 Z1065 85),(R u37 Z1913 37),Z2851⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4006,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1225,(R u106 Z2145 106),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z748,Z4091,Z748,Z748⟩,Z1507,(R Z2354 u42 42),Z3521⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
