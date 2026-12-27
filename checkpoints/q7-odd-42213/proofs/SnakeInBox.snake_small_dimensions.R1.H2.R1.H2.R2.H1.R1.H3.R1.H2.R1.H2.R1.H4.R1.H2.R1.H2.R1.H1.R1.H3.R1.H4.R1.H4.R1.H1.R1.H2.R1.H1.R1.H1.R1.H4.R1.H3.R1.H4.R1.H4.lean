import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s1885730 : Store4 := (node (node (node (node (node (lf 57349) (lf 51132995624981) (lf 3244301) (lf 57349)) (node (lf 14966841487) (lf 69825364418639) (lf 116557896908816) (lf 14966841487)) (node (lf 1378133375302656018) (lf 15638241449) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 125358554316997) (lf 8523800679) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 2751537157) (lf 423386199232135190) (lf 3260715) (lf 2751537157)) (node (lf 55528894308389) (lf 17114587351) (lf 105564391079976) (lf 55528894308389)) (node (lf 12953526453) (lf 16040911055) (lf 12953526453) (lf 12953526453)) (node (lf 181425459019852) (lf 16980599003) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 172051) (lf 8255152219) (lf 3211591) (lf 172051)) (node (lf 127555698294953) (lf 59930162520133) (lf 126456722931776) (lf 127555698294953)) (node (lf 4362575917) (lf 1007699) (lf 4362575917) (lf 4362575917)) (node (lf 6375989319) (lf 572024230805094462) (lf 6375989319) (lf 6375989319))) (node (node (lf 1543675913) (lf 68725718556749) (lf 3178861) (lf 1543675913)) (node (lf 7449468967) (lf 4353900032388126785574) (lf 7449468967) (lf 7449468967)) (node (lf 1581121) (lf 958517) (lf 1581121) (lf 1581121)) (node (lf 15101206733) (lf 141304224555201) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 4630585349) (lf 522468140014780436) (lf 3326231) (lf 4630585349)) (node (lf 794657) (lf 123710025195735) (lf 138548129792016) (lf 794657)) (node (lf 522450545680990228) (lf 68726792429613) (lf 522450545680990228) (lf 522450545680990228)) (node (lf 1468229558850871302) (lf 17114783959) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 11275468937) (lf 9076798002144061571270) (lf 3211569) (lf 11275468937)) (node (lf 10773348927599370608644) (lf 53332690051105) (lf 138549740404776) (lf 10773348927599370608644)) (node (lf 105565532881064) (lf 1153052362330144976) (lf 105565532881064) (lf 105565532881064)) (node (lf 5436448837) (lf 563017031416119388) (lf 5436448837) (lf 5436448837))) (node (node (lf 696341) (lf 1810525) (lf 3195211) (lf 696341)) (node (lf 163831125229612) (lf 4280131071041755430948) (lf 125358553464916) (lf 163831125229612)) (node (lf 8389107757) (lf 679987) (lf 8389107757) (lf 8389107757)) (node (lf 7449731087) (lf 9445881521099734106334) (lf 7449731087) (lf 7449731087))) (node (node (lf 1476558856) (lf 139103322218715) (lf 3342701) (lf 1476558856)) (node (lf 35737416622097) (lf 1108016365787996358) (lf 35737416622097) (lf 35737416622097)) (node (lf 35738289045536) (lf 7852564565) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101206673) (lf 3195139) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 4764803079) (lf 8117540287063797563540) (lf 3309861) (lf 4764803079)) (node (lf 6509830161) (lf 140202833862871) (lf 1572928) (lf 6509830161)) (node (lf 134153036562613) (lf 16980484301) (lf 134153036562613) (lf 134153036562613)) (node (lf 126458200178887) (lf 2023639) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 26939175837705) (lf 9076798002144061472918) (lf 3309875) (lf 26939175837705)) (node (lf 1384489) (lf 53332488618016) (lf 123157382692916) (lf 1384489)) (node (lf 4228341787) (lf 1153051262549885104) (lf 4228341787) (lf 4228341787)) (node (lf 6241755205) (lf 563013732344234044) (lf 6241755205) (lf 6241755205))) (node (node (lf 5704687637) (lf 68725718605909) (lf 3342667) (lf 5704687637)) (node (lf 4094009381) (lf 134156258181349) (lf 126458870415456) (lf 4094009381)) (node (lf 69823350956091) (lf 2007251) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040845519) (lf 9445881518900173848766) (lf 16040845519) (lf 16040845519))) (node (node (lf 6241624091) (lf 139103053717709) (lf 3309935) (lf 6241624091)) (node (lf 11215841098488869093392) (lf 7047274537) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1613893) (lf 16980549845) (lf 1613893) (lf 1613893)) (node (lf 5704933395) (lf 3293443) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 4765048839) (lf 9003002018649834291348) (lf 3326247) (lf 4765048839)) (node (lf 15101075617) (lf 17114603743) (lf 1867876) (lf 15101075617)) (node (lf 16510337208) (lf 69826438291503) (lf 16510337208) (lf 16510337208)) (node (lf 972891882010476680) (lf 8389615675) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 1543675923) (lf 15101272277) (lf 3178821) (lf 1543675923)) (node (lf 468400752277372964) (lf 9445746397715736690848) (lf 139650057355316) (lf 468400752277372964)) (node (lf 8389107771) (lf 1007735) (lf 8389107771) (lf 8389107771)) (node (lf 15906480325) (lf 9445872513899808129212) (lf 15906480325) (lf 15906480325))) (node (node (lf 5838659591) (lf 6510321749) (lf 3342673) (lf 5838659591)) (node (lf 3288719399) (lf 1892455) (lf 139653278580836) (lf 3288719399)) (node (lf 1581247) (lf 137455464251602) (lf 1581247) (lf 1581247)) (node (lf 1513254010252525584) (lf 17249067233) (lf 1513254010252525584) (lf 1513254010252525584))) (node (node (lf 6241624077) (lf 53332690001999) (lf 3219847) (lf 6241624077)) (node (lf 12953460881) (lf 1908967) (lf 12953460881) (lf 12953460881)) (node (lf 1459221259950268420) (lf 16443416757) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 14430150867) (lf 3211529) (lf 14430150867) (lf 14430150867))))) (node (node (node (node (lf 155655) (lf 51132995510293) (lf 3326221) (lf 155655)) (node (lf 1318945) (lf 12913153249393756520526) (lf 123154966773776) (lf 1318945)) (node (lf 1482805) (lf 1908905) (lf 1482805) (lf 1482805)) (node (lf 1630279) (lf 8523800663) (lf 1630279) (lf 1630279))) (node (node (lf 2751602697) (lf 531476438915366934) (lf 3309867) (lf 2751602697)) (node (lf 55528088969221) (lf 17114587343) (lf 117659019165736) (lf 55528088969221)) (node (lf 12416622761) (lf 17114718415) (lf 12416622761) (lf 12416622761)) (node (lf 1695949) (lf 2072701) (lf 1695949) (lf 1695949))) (node (node (lf 5704425491) (lf 6241869851) (lf 3227975) (lf 5704425491)) (node (lf 127555161366664) (lf 55531981545509) (lf 138551351017536) (lf 127555161366664)) (node (lf 68723839311917) (lf 1007667) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449731143) (lf 572024230804963390) (lf 7449731143) (lf 7449731143))) (node (node (lf 2214780937) (lf 6241820749) (lf 3195245) (lf 2214780937)) (node (lf 7449600047) (lf 1108016365787996358) (lf 7449600047) (lf 7449600047)) (node (lf 35738356260897) (lf 8389566565) (lf 35738356260897) (lf 35738356260897)) (node (lf 1843409) (lf 17248821441) (lf 1843409) (lf 1843409)))) (node (node (node (lf 4630683653) (lf 522464291522641940) (lf 3244315) (lf 4630683653)) (node (lf 4362346513) (lf 140202833862875) (lf 139647641436176) (lf 4362346513)) (node (lf 522446697188851732) (lf 1639370194458083372) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 14430101703) (lf 2089207) (lf 14430101703) (lf 14430101703))) (node (node (lf 1155085) (lf 8191327264458147414166) (lf 3326257) (lf 1155085)) (node (lf 56627600613383) (lf 436900847076114464) (lf 139649252048936) (lf 56627600613383)) (node (lf 4228358203) (lf 1153052362330144944) (lf 4228358203) (lf 4228358203)) (node (lf 6241787981) (lf 563017031416119356) (lf 6241787981) (lf 6241787981))) (node (node (lf 3556941829) (lf 53332555817045) (lf 3244363) (lf 3556941829)) (node (lf 3288703013) (lf 4280113054993776934948) (lf 138552693194836) (lf 3288703013)) (node (lf 139101174472885) (lf 4501537042519412064306) (lf 139101174472885) (lf 139101174472885)) (node (lf 4058707078566841466894) (lf 9445881521099734106302) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 2147663880) (lf 123709890928845) (lf 3162479) (lf 2147663880)) (node (lf 35737416605737) (lf 1908841) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738154827808) (lf 7852564533) (lf 35738154827808) (lf 35738154827808)) (node (lf 1728595) (lf 3227907) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1543626759) (lf 9003002018649834406036) (lf 3162407) (lf 1543626759)) (node (lf 6510092321) (lf 15101321431) (lf 1736788) (lf 6510092321)) (node (lf 1098981675520925844) (lf 138554371768524) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027382981) (lf 2056315) (lf 14027382981) (lf 14027382981))) (node (node (lf 2951623176328392572936) (lf 123709622509781) (lf 3211583) (lf 2951623176328392572936)) (node (lf 26940786663461) (lf 9445746397716005191888) (lf 125356405981236) (lf 26940786663461)) (node (lf 1548349) (lf 1007733) (lf 1548349) (lf 1548349)) (node (lf 7315497029) (lf 9445872513900345131228) (lf 7315497029) (lf 7315497029))) (node (node (lf 1474709) (lf 6241869909) (lf 3211601) (lf 1474709)) (node (lf 3020201997) (lf 129757943210180) (lf 138553498501216) (lf 3020201997)) (node (lf 69823350956079) (lf 2056439) (lf 69823350956079) (lf 69823350956079)) (node (lf 1712209) (lf 17249067261) (lf 1712209) (lf 1712209))) (node (node (lf 6241624097) (lf 1826911) (lf 3342703) (lf 6241624097)) (node (lf 11215908654132681342992) (lf 7047258153) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 55531042086981) (lf 16980549813) (lf 55531042086981) (lf 55531042086981)) (node (lf 6107619411) (lf 3326211) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 1122313) (lf 1761367) (lf 3162411) (lf 1122313)) (node (lf 123708011454609) (lf 140202699612375) (lf 1884262) (lf 123708011454609)) (node (lf 135252682408086) (lf 1648378493358686254) (lf 135252682408086) (lf 135252682408086)) (node (lf 1044949476048404616) (lf 8523833435) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 5570207763) (lf 123159866687700) (lf 3195205) (lf 5570207763)) (node (lf 468396903785332744) (lf 9445746396616225063072) (lf 116561118134336) (lf 468396903785332744)) (node (lf 35738221977645) (lf 974931) (lf 35738221977645) (lf 35738221977645)) (node (lf 5436465223) (lf 9445872510601273245884) (lf 5436465223) (lf 5436465223))) (node (node (lf 1252047976952643590) (lf 68725987057741) (lf 3162451) (lf 1252047976952643590)) (node (lf 4228259887) (lf 61029808136231) (lf 138553901154406) (lf 4228259887)) (node (lf 17114341567) (lf 1024117) (lf 17114341567) (lf 17114341567)) (node (lf 15101206735) (lf 17249067201) (lf 15101206735) (lf 15101206735))) (node (node (lf 270233571573268492) (lf 69825498701911) (lf 1179664) (lf 270233571573268492)) (node (lf 3959857203) (lf 15638257833) (lf 3959857203) (lf 3959857203)) (node (lf 14295867589) (lf 1040503) (lf 14295867589) (lf 14295867589)) (node (lf 14698586323) (lf 3326217) (lf 14698586323) (lf 14698586323))))) (node (node (node (node (lf 141838207991812) (lf 64327135043605) (lf 3227927) (lf 141838207991812)) (node (lf 270353) (lf 12913288357932669026382) (lf 125353990062096) (lf 270353)) (node (lf 270245118056103956) (lf 1941613) (lf 270245118056103956) (lf 270245118056103956)) (node (lf 56630687948871) (lf 7986798679) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 9740061023700435124228) (lf 531472590289027094) (lf 3326251) (lf 9740061023700435124228)) (node (lf 55528894341157) (lf 1843297) (lf 123156577386536) (lf 55528894341157)) (node (lf 12953526441) (lf 139654017630414) (lf 12953526441) (lf 12953526441)) (node (lf 14631420108) (lf 68727732019293) (lf 14631420108) (lf 14631420108))) (node (node (lf 172037) (lf 6376087635) (lf 3342663) (lf 172037)) (node (lf 385069) (lf 59930162274341) (lf 139650862661696) (lf 385069)) (node (lf 8389140541) (lf 811091) (lf 8389140541) (lf 8389140541)) (node (lf 5302181903) (lf 572024230268092478) (lf 5302181903) (lf 5302181903))) (node (node (lf 17593662603272) (lf 8389369941) (lf 3244397) (lf 17593662603272)) (node (lf 1450033) (lf 135255904026855) (lf 1450033) (lf 1450033)) (node (lf 35738289143856) (lf 8389566549) (lf 35738289143856) (lf 35738289143856)) (node (lf 15101206673) (lf 3162371) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 4630814725) (lf 522468140014665748) (lf 3277083) (lf 4630814725)) (node (lf 6510092321) (lf 15101321435) (lf 1376296) (lf 6510092321)) (node (lf 522450545680875540) (lf 1639378441399271468) (lf 522450545680875540) (lf 522450545680875540)) (node (lf 15503843527) (lf 16577781975) (lf 15503843527) (lf 15503843527))) (node (node (lf 1140957189) (lf 9076798002144061571222) (lf 3227955) (lf 1140957189)) (node (lf 1324083581899038726) (lf 53332622934048) (lf 105565196386356) (lf 1324083581899038726)) (node (lf 4094124083) (lf 1071986469257216176) (lf 4094124083) (lf 4094124083)) (node (lf 7315529805) (lf 563017031415988284) (lf 7315529805) (lf 7315529805))) (node (node (lf 5704425477) (lf 68725987057755) (lf 3260747) (lf 5704425477)) (node (lf 4094042157) (lf 4280131071041755185188) (lf 139652204838996) (lf 4094042157)) (node (lf 16913006781) (lf 2023669) (lf 16913006781) (lf 16913006781)) (node (lf 16040730831) (lf 9445881521099733975230) (lf 16040730831) (lf 16040730831))) (node (node (lf 2147647496) (lf 139103322218709) (lf 3211631) (lf 2147647496)) (node (lf 35737416605713) (lf 7047274597) (lf 35737416605713) (lf 35737416605713)) (node (lf 106115557171377) (lf 7852433461) (lf 106115557171377) (lf 106115557171377)) (node (lf 5839167571) (lf 3252619) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 2617434119) (lf 9002984002601856041108) (lf 3211559) (lf 2617434119)) (node (lf 53330676293649) (lf 140202833862863) (lf 1753174) (lf 53330676293649)) (node (lf 134153036538004) (lf 1957999) (lf 134153036538004) (lf 134153036538004)) (node (lf 15637995717) (lf 8523849851) (lf 15637995717) (lf 15637995717))) (node (node (lf 7674638256168252850312) (lf 14564384981) (lf 3277119) (lf 7674638256168252850312)) (node (lf 26940786663433) (lf 8302034753247350751392) (lf 126455917625396) (lf 26940786663433)) (node (lf 4362575931) (lf 958547) (lf 4362575931) (lf 4362575931)) (node (lf 7315628109) (lf 9445872513900345131196) (lf 7315628109) (lf 7315628109))) (node (node (lf 1237015) (lf 53332555767885) (lf 3244369) (lf 1237015)) (node (lf 7315234853) (lf 134155989721284) (lf 139653010145376) (lf 7315234853)) (node (lf 1432179870104240174) (lf 2023635) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 53331750412305) (lf 141304359002337) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 6241296397) (lf 53332690034775) (lf 3252619) (lf 6241296397)) (node (lf 12953460905) (lf 15638257893) (lf 12953460905) (lf 12953460905)) (node (lf 55531042021381) (lf 16443547861) (lf 55531042021381) (lf 55531042021381)) (node (lf 5839151123) (lf 3350935) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 2751537159) (lf 52232641372183) (lf 3195179) (lf 2751537159)) (node (lf 29140078370853) (lf 17114587355) (lf 2064508) (lf 29140078370853)) (node (lf 16510288022) (lf 1648386740299874350) (lf 16510288022) (lf 16510288022)) (node (lf 1044953874094915720) (lf 8523833403) (lf 1044953874094915720) (lf 1044953874094915720))) (node (node (lf 1812127763) (lf 6376104027) (lf 3227973) (lf 1812127763)) (node (lf 468400752277372936) (lf 6913040483) (lf 123158187999296) (lf 468400752277372936)) (node (lf 4362575925) (lf 974899) (lf 4362575925) (lf 4362575925)) (node (lf 6376005711) (lf 2089087) (lf 6376005711) (lf 6376005711))) (node (node (lf 1761431) (lf 6510321741) (lf 3211615) (lf 1761431)) (node (lf 7449485359) (lf 4353927054535982596166) (lf 139653412798566) (lf 7449485359)) (node (lf 17114341567) (lf 958565) (lf 17114341567) (lf 17114341567)) (node (lf 15101206735) (lf 17249050849) (lf 15101206735) (lf 15101206735))) (node (node (lf 414348759649124364) (lf 69825498701903) (lf 98965710602256) (lf 414348759649124364)) (node (lf 3557187603) (lf 1908965) (lf 3557187603) (lf 3557187603)) (node (lf 15369609413) (lf 974951) (lf 15369609413) (lf 15369609413)) (node (lf 14698602707) (lf 3178765) (lf 14698602707) (lf 14698602707))))) (node (node (node (node (lf 1409359877) (lf 522468140014780484) (lf 3277079) (lf 1409359877)) (node (lf 532513) (lf 12913288357382577635406) (lf 126453501706256) (lf 532513)) (node (lf 522450545680990244) (lf 68726792429645) (lf 522450545680990244) (lf 522450545680990244)) (node (lf 56630687883271) (lf 17114783975) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 11342585993) (lf 531476438915268630) (lf 3178801) (lf 11342585993)) (node (lf 55528894275589) (lf 53332690051153) (lf 126455112319016) (lf 55528894275589)) (node (lf 106115288703145) (lf 15906709681) (lf 106115288703145) (lf 106115288703145)) (node (lf 1679437) (lf 68727731888189) (lf 1679437) (lf 1679437))) (node (node (lf 434197) (lf 6376087579) (lf 3162443) (lf 434197)) (node (lf 483373) (lf 4280131071041755430980) (lf 117661971955796) (lf 483373)) (node (lf 8389107765) (lf 811059) (lf 8389107765) (lf 8389107765)) (node (lf 7449862223) (lf 572022031244836926) (lf 7449862223) (lf 7449862223))) (node (node (lf 2147663892) (lf 123709890978005) (lf 3309933) (lf 2147663892)) (node (lf 35737416622121) (lf 135255501365446) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738289143840) (lf 8389566517) (lf 35738289143840) (lf 35738289143840)) (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)))) (node (node (node (lf 1543577607) (lf 9003002018649834406084) (lf 3293467) (lf 1543577607)) (node (lf 4362346513) (lf 123710025162959) (lf 1474612) (lf 4362346513)) (node (lf 103366442524820) (lf 16980484325) (lf 103366442524820) (lf 103366442524820)) (node (lf 15503909063) (lf 2023655) (lf 15503909063) (lf 15503909063))) (node (node (lf 9887797121270329483268) (lf 9076770979996205891734) (lf 3277107) (lf 9887797121270329483268)) (node (lf 1324114368627269638) (lf 53332622835744) (lf 116560312827956) (lf 1324114368627269638)) (node (lf 4228341811) (lf 1153052362061512880) (lf 4228341811) (lf 4228341811)) (node (lf 5436448781) (lf 563017030879117372) (lf 5436448781) (lf 5436448781))) (node (node (lf 5704687637) (lf 6510321755) (lf 3293515) (lf 5704687637)) (node (lf 7315267629) (lf 1099008067021611204) (lf 125359358771296) (lf 7315267629)) (node (lf 1564735) (lf 2056437) (lf 1564735) (lf 1564735)) (node (lf 16040714439) (lf 9445881521099197104318) (lf 16040714439) (lf 16040714439))) (node (node (lf 1270064576834265106) (lf 139103322218701) (lf 3285391) (lf 1270064576834265106)) (node (lf 35737416572945) (lf 57731273498665) (lf 35737416572945) (lf 35737416572945)) (node (lf 9445602264933327044768) (lf 16980549861) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6107603027) (lf 3260675) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 4764917767) (lf 9003002017000365523092) (lf 3260711) (lf 4764917767)) (node (lf 15100813457) (lf 15101321423) (lf 1835104) (lf 15100813457)) (node (lf 12752191638) (lf 69826438291535) (lf 12752191638) (lf 12752191638)) (node (lf 1044953874766020804) (lf 8389615707) (lf 1044953874766020804) (lf 1044953874766020804))) (node (node (lf 7674638256168252833928) (lf 15101272279) (lf 3350935) (lf 7674638256168252833928)) (node (lf 26940786647049) (lf 9445746397716005126304) (lf 138550545711156) (lf 26940786647049)) (node (lf 68723839311931) (lf 958515) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832738501) (lf 9445872513900345000124) (lf 14832738501) (lf 14832738501))) (node (node (lf 5838659603) (lf 68725987057749) (lf 3293521) (lf 5838659603)) (node (lf 7315365933) (lf 134156258156740) (lf 138553766936676) (lf 7315365933)) (node (lf 1432213954964701230) (lf 2056403) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 53331750395921) (lf 141304359002305) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 6241624085) (lf 69825498701915) (lf 3187075) (lf 6241624085)) (node (lf 11879653521) (lf 15638257893) (lf 11879653521) (lf 11879653521)) (node (lf 1459212463857246212) (lf 16443547829) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 12470404365078758055954) (lf 3178761) (lf 12470404365078758055954) (lf 12470404365078758055954)))) (node (node (node (lf 1140924421) (lf 531476438915366982) (lf 3244331) (lf 1140924421)) (node (lf 55528357437477) (lf 140202699579599) (lf 2080894) (lf 55528357437477)) (node (lf 16510337174) (lf 17114718439) (lf 16510337174) (lf 16510337174)) (node (lf 1044953874766004360) (lf 17114833147) (lf 1044953874766004360) (lf 1044953874766004360))) (node (node (lf 1220629) (lf 6241869907) (lf 3342661) (lf 1220629)) (node (lf 468400752277356552) (lf 1876069) (lf 125357211287616) (lf 468400752277356552)) (node (lf 68723839311925) (lf 1007715) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449747535) (lf 572024230805094494) (lf 7449747535) (lf 7449747535))) (node (node (lf 2214780949) (lf 8389402717) (lf 3318163) (lf 2214780949)) (node (lf 4228243495) (lf 4353927054535982596134) (lf 139654889193596) (lf 4228243495)) (node (lf 2089151) (lf 958549) (lf 2089151) (lf 2089151)) (node (lf 123709085573265) (lf 17249050817) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 414364153214566412) (lf 69825364451415) (lf 105562780467216) (lf 414364153214566412)) (node (lf 3959840787) (lf 15638241449) (lf 3959840787) (lf 3959840787)) (node (lf 15369674949) (lf 974935) (lf 15369674949) (lf 15369674949)) (node (lf 1744981) (lf 3195149) (lf 1744981) (lf 1744981))))))
set_option maxRecDepth 65536 in
private def p1885730 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88a270c3950785 0xd041e144e383da 0xcec11044e58676 0xde40c04221844e) (w 0xd3c1dc422786ee 0x13c084433b8776 0xe2414f82288773 0xd541ab83c88777)) (q (w 0xa5c14681a489cf 0xcf41a4822289d3 0x8641a8821089d7 0xdc41cf83b28423) (w 0x13b60f682088433 0xeb2277c3890459 0xd5411844f1872a 0xa3c0c5822b8456))) (q (q (w 0x4f402381088463 0x105a1aac349066a 0xc3c264441788de 0x26426144c98996) (w 0xaf416e44f389a6 0xe7c1eb83b689eb 0x13e623c844889ef 0x45a27dc39f076d)) (q (w 0xc0425f44fd82be 0x13f426243018942 0x8be0c7822e89fb 0xefa27fc395077d) (w 0x140e10f85018682 0x964106c35f0419 0x141e0bd820e8a0b 0xf021dac39f0769)))) (q (q (q (w 0xcdc082450986f6 0xdec1e14105821a 0x108c22f844e821b 0x140a19bc0c90342) (w 0xeda0e2c1c50392 0x140e1b981c98296 0x1ec1248133076d 0xfd4212450b80fa)) (q (w 0x7b410544258192 0x143e1a382ca8a1b 0x1022202c4750809 0xe3c174440987ea) (w 0x144e0ac811a8a23 0xcea28ac2bd0595 0xd7c2864517860a 0x14661cd83c28a1b))) (q (q (w 0x32228dc26f0565 0xa6415c44238846 0x73e0e783248a3b 0xb5228fc3910239) (w 0xe7c1e4452182fe 0x148e23a83ea8793 0x112a292c005083e 0x148e0d080050a46)) (q (w 0x87a293c4750895 0xfca294c38304f6 0xd1416343f387ea 0xe541d443f5840e) (w 0x14b602882088a57 0xca2297c36d04b2 0x74c15843138626 0xfb41f580048a63))))) (q (q (q (q (w 0xfb61b283ac87d7 0xfb2299c02300d5 0x109423943ed827e 0x14de02a80668a6b) (w 0x83229cc1b30751 0x1494064453b807e 0x4fc1a181088a4b 0xfb6027836507da)) (q (w 0xea220fc41f0191 0xb1a29ec2090682 0x20c036453f867e 0x112e22581a08a83) (w 0x150e10383410759 0x42a2a2c01b00d9 0xf0a2a3c36d009e 0x95410345498686))) (q (q (w 0xf9c1f280048a97 0xf9e12c82ac87cb 0x8822a6c0890559 0xe7c1e5454f80aa) (w 0xc6c0a885348aa3 0x154e1df83c301c6 0xeb22aac04b00d9 0x12aa2abc1090686)) (q (w 0x13b2251c4a304f6 0x1441b6855984b2 0x15760fc822c8ab7 0x13e60d084f908b9) (w 0x3bc0b54287850e 0x158614982b48abf 0x158e0a2808702d5 0x159608583470591)))) (q (q (q (w 0xd9c028826509d9 0x15a613282088acf 0x10ea2b5c2bd05bd 0x15427e443b88f2) (w 0xc5c18c833689fb 0x9bc0f082ba8633 0x15b614982b883c3 0x15be0ee828f0571)) (q (w 0x13c22b8c31505b9 0xc541df44f186b6 0xe2c0ad81188ae7 0x1576119855c8aeb) (w 0x8222bbc1710595 0x15e613281ed06b6 0x138a2b4c35f0ad1 0xfcc002457b86fe))) (q (q (w 0x15f61c382e487e7 0x87a115c2910455 0xa44277457f8306 0x160615e82e089df) (w 0x45a2c1c26d0425 0x149c21e458582b2 0xf42293c1790342 0x8c21e7c3cf06a6)) (q (w 0xdd42904231846e 0x71614081c486eb 0x121e8c3f10009 0xfbc00243e987d2) (w 0xfbe20d80c8800b 0x3221f8c41d0191 0x10b408040c98842 0x107621781008837)))))) (q (q (q (q (q (w 0x682080c4310201 0x11240d04421888e 0x10be22681a0885b 0x682218c44f0341) (w 0x116c0fb41a188a2 0x104e23b841283ef 0xfba223c47708d5 0x11dc21043ef88ee)) (q (w 0x7de23b81f68843 0x118a1ffc47907fd 0x11e41f4444988f2 0xfc623c83f087d3) (w 0x10f2216c4790859 0x11d4221443d88ea 0x106e23a841a8887 0x322002c46f0009))) (q (q (w 0x11bc21740c988de 0x103e22f840e885f 0xf42226c45f08ad 0x117c21843d188be) (w 0x106621b84188863 0x100a1fdc43707f5 0x10dc2154403886e 0x7161c181c48857)) (q (w 0xb5a21bc0a10ac9 0xb32227c3b1060a 0x143c08344518142 0x3ec29244578142) (w 0xdac22b445b81fa 0x117e09e816a88af 0xcda231c38f05cd 0xb2416580cf0366)))) (q (q (q (w 0xa540ee82b288d7 0x2841b5810688df 0x11d611a8214820f 0x148a23bc13302d5) (w 0x1b223cc1f103de 0x7423c450f8092 0x14961cf83cc8a43 0x1b228cc2770a31)) (q (w 0x101c02d4565808a 0x1241044407800a 0x82401085208b0f 0x148612c804900da) (w 0x4422c4c04900cd 0x174289458b8242 0x14da289c3910242 0x9dc156458d8106))) (q (q (w 0x4522c8c24b0b1f 0x92c1564593807e 0x163e127858e8b2b 0xb1c16480a302ed) (w 0x166619f859786ba 0xeea2cdc04100f9 0x9c428343bb8316 0xf5e1eb85248a0f)) (q (w 0x8b22cec1210235 0x1742cfc1f9046a 0x5be0ac816e8b43 0xa1a109c2350425) (w 0x168e27883ad072e 0x2fc166802102ed 0xe661cc83ac8b4b 0x169e06d80dd0781))))) (q (q (q (q (w 0x16a606d80dd078d 0x1ac05d801507c9 0x8c0268043058a 0x7bc0ec8209040e) (w 0x11842338421089a 0xab40d681bd061a 0xd7406780890562 0x16ae2168452858b)) (q (w 0x2ea2c9c59300d9 0x16b600e806b002a 0x762290c1bd0a41 0x148415645ab8b56) (w 0xfd40b980890562 0x10a2162c35d058a 0x6b4079830d0892 0x118418645af819e))) (q (q (w 0x8405d44218842 0x16ce06784208b63 0xcfc15e831b077d 0x3cc06380cb08d6) (w 0x16d6216842908da 0x16de07983ef084d 0x10fa2dcc0cf0619 0x16ee005817707e6)) (q (w 0x124a089c1210225 0x1ac02a83910b3e 0x6a40d682cd016e 0x167a2dec35d0b56) (w 0x1ac25d80550722 0x9dc2de802301de 0x14922dec1bd04e6 0x13341e985bf82be)))) (q (q (q (w 0x167e1c8805d0b3e 0x2c03645c184e6 0x144c2de85c08017 0x22415682b1058a) (w 0x16c20481a08b7b 0x106c20f44098b5a 0xc6c1e0441b825e 0x9cc1c885a08b83)) (q (w 0x22415685bd0996 0x4e419b42c5858a 0x169c13b82b1037a 0xc1c27880cd06f6) (w 0x4e61ae83950752 0x168618d82bd0695 0xc242dec0cd0761 0xd7429082b08b87))) (q (q (w 0xc1c0b983f48a43 0x14861ae85210b8b 0x171e211844d03b1 0x12ea1ccc1370731) (w 0x43c090811506f2 0x1726036803f021f 0xffc1f4802f0b35 0x8400e81d908a6)) (q (w 0xfac22a81d887ff 0x4cc1ff85c888ab 0xd7414385a3048e 0xea22cdc2b1037a) (w 0xea618381a90a7e 0xac41d485c30b35 0x171a2cdc35d0112 0xe6415883a9037a))))))) (q (q (q (q (q (q (w 0x170c2cd80e706ba 0x43a2cdc35d0112 0xfc1ae85a30266 0x166c01180ef00da) (w 0x6f409c85210752 0xd7416280890562 0x5c170410f8a9a 0x37406c856a8273)) (q (w 0x84026806c81bb 0x148615e82c8858b 0x5cc23c459b86ba 0x147a23cc209041a) (w 0x71c16e45c38242 0x2a2e4c1c10b8f 0xe41f9400b8042 0x2dc051806d00d6))) (q (q (w 0xdcc0a581128b97 0x4e600a81388b9b 0x57c1c482a10799 0x173e26184c5073e) (w 0x137a0bbc1a902ed 0xaf416345d18542 0xf942e585b08ba7 0x12422d8c46108d2)) (q (w 0x52c08845c38b86 0x175609085cb86e6 0x170e03580550b85 0x6d416645d7816e) (w 0x1041f545d98362 0x5541e045db8896 0x169c079831b018e 0xcfc21a842b08e2)))) (q (q (q (w 0xb2421781a10862 0x175c2ec85b30b36 0x8f4154837b06ba 0x1d401940c784fa) (w 0xe405184070026 0x4c2ec84088027 0x8c035806d0072 0xa9c11e827d018e)) (q (w 0x7da009c35d0552 0xce100823f0076 0xee1c8805d023d 0xefc20d81bf0b41) (w 0xe422380330786 0x1ac0368427073a 0x32c05b80f30b6e 0x5da019c5a90206))) (q (q (w 0x16d4236824b0876 0x2c1df81bf0636 0x166c16482cd067e 0x16a41ae85af0066) (w 0xce15781ab06f6 0x170a03ac1f90425 0x4c04480330046 0x80c1634013821e)) (q (w 0x16ca019c35d0b2e 0x97419b40c7836a 0x454099816702a2 0x24c05b806d007e) (w 0x8f41b980eb01ce 0x11b42e040f384fa 0xcfc19b842d02a2 0xd742ec82c90b36))))) (q (q (q (q (w 0x31c079815586f6 0x39c087823d04fa 0x11a2079c01301d6 0xefa0fbc5b9084a) (w 0x6fc0198201867e 0x109421f824f066e 0x4cc0b3815103ee 0x2dc036803f022a)) (q (w 0xabc0d580eb01ce 0x1462109c37b0126 0x8fe0fb80c702a2 0xb242cd833f0aa5) (w 0x8fe1bd835d047e 0x54419f81f70591 0x8fc0df83c7077e 0x8fe0d5837b06ba))) (q (q (w 0xdcc07982af0426 0x3ac0738093021e 0xaf401940f38026 0x5441ce83c10636) (w 0x112c19b846d087a 0x1d2019c37b085a 0x95403ac4cb06f2 0x2dc036803f0066)) (q (w 0x8f413e80c702aa 0x3ac07380930492 0x5441ce810c8067 0xb1c0df8200818f) (w 0x80c06381f7066e 0x1b41bc84cb0b22 0x6ac11f80b70426 0xd740798033055e)))) (q (q (q (w 0x39c049837b021e 0x1312009c01301d6 0xa1a019c3d307be 0x80c2dd40f3847a) (w 0x130c1ed84de82ab 0x144c2e740338066 0x6d416342018066 0x8fe1bc84ca8427)) (q (w 0x8020aac04102a9 0x63c17142018026 0x1d2143c31f05f2 0xfc12482590b3e) (w 0xdf415e813880eb 0xa9e1c8811e8273 0x4cc0b382e3829e 0x1d219fc373022a))) (q (q (w 0xfc02a833f0ba2 0x1ac0368013021e 0x1d61008093016e 0x16c2079c5d901e5) (w 0x55416685b90082 0x16b40358067016a 0x10b20aac35d0bb2 0x16e416681770496)) (q (w 0x764229843b0892 0x166c057433f8bb2 0x11a420a85b907b7 0x1b401c83f307d2) (w 0xcfc15744098176 0x79c0cd40f381e6 0x137424582f9031e 0xbc09a807a867f)))))) (q (q (q (q (q (w 0x16e40fb84690806 0x106e12c859e83ef 0x106c26f828709b5 0xdf42c042878722) (w 0x9cc0e082870837 0x5c4150833e884f 0x176414381f7059a 0x6ec20d8407007a)) (q (w 0x1840798427055e 0x3ac204801b016a 0x5541ae85d90b5a 0x3ce04980ef01ce) (w 0xaf42308413015d 0x2ec16682cb0b72 0x176407980210016 0x43c1ae80750b5a))) (q (q (w 0x80407380930026 0x4e01085648017 0x9f415781bf077d 0x3ce0a8816680eb) (w 0x2a0aac53f0755 0x2e24c810f04be 0xf6a087c0cf0b79 0x27c06b80b90b5a)) (q (w 0x10cc21a83f1082e 0xc342cc807483ef 0x1184127825d0862 0xdec1f784230872) (w 0x5ac09581f702ae 0x106421f415782d2 0x16b42cd85a5015e 0x27c06b80b90bb2)))) (q (q (q (w 0x55e0b5835d02ae 0x7de0518021017d 0x8061cf83d30a15 0x13740fc8235045d) (w 0x12741b98201099a 0xdf42b542018722 0x1c429b8200845f 0x37c03c822f00ee)) (q (w 0x5ac0b480e302a6 0x2c12c825f02ae 0x1de1b9823e80e3 0x1dc2c5814b0939) (w 0x964038825f0922 0x4cc2d140718112 0xfd20abc59300f3 0x1152100c1a9035a))) (q (q (w 0x1b40f8801d0046 0x6f410080490412 0xd7416282b1055a 0x91c1ff420180e2) (w 0x114c2d1842d0292 0xd741d4802303b2 0x1c415882ad037a 0x107c202805a845f)) (q (w 0x540b4839901be 0x1ac0368039017a 0x12ec1bc815680b7 0x6f405f809f00b6) (w 0xd7415883a9055a 0x16e038800b045e 0xbc0ec840308b1 0x14206409f835e))))) (q (q (q (q (w 0x1f401e824700de 0x45401f8067013e 0x164c00e80230282 0x5ac0b481330256) (w 0xac415681bd03ee 0x1c4005849100ee 0x224100851300b6 0xf61e984fa8017)) (q (w 0x126202dc055023d 0xbcc24c400b8016 0x4dc079400b8016 0x39c075842280e3) (w 0x1f60a9816880ef 0xc6a005c00b0929 0xe741e183c50702 0x10b419b846d02a2))) (q (q (w 0x3ce0f78206813f 0x55e1e383390789 0xba20d7c1bd0559 0xac20c6c321031a) (w 0xc8c18941ef83ae 0xc44138821883ef 0x8be06e81688403 0xac211fc5c9055d)) (q (w 0x6ec16e41af835e 0x5aa11fc23f037e 0x13410640ed81da 0x2341f3424782ea) (w 0xa5c0ed82b884e3 0xa861ee83b2850f 0x552166c273043d 0xdfc111415586c6)))) (q (q (q (w 0xf9421c817885d3 0xc4e1c583d682f3 0x138a190c38309c1 0x7140e54339870a) (w 0x72e28984a2838b 0x5aa19fc1e30661 0x1422087c143021e 0x78c15c43c5872a)) (q (w 0x91410443c7846e 0x1242824245847a 0xf6e04682ac87af 0x1432138c27b04e1) (w 0x8dc15943e780a2 0x4f408443f583c6 0x7a60f482b687ff 0x2340b3440387ba))) (q (q (w 0xc8c14a83ce880b 0xffe02883fe852b 0xa8e19182a3079d 0xc8e02381470211) (w 0xae2203c3710b05 0xc3c16842b9812e 0x104e0fc84748813 0x8d420bc3710a0d)) (q (w 0x21c0b3441983f2 0x8c0364427828a 0x10be14b82b48857 0xae20e4c3e10391) (w 0x7f411642b98532 0x8b60f1819e83fb 0xeca219c15f023d 0xdbc1cf830f07a6)))))))) (q (q (q (q (q (q (q (w 0x9b41b8820e8767 0x10ce1c58432841f 0xc4a21ac0490a19 0x7740fb431382b2) (w 0x8920eec3d90346 0x38405641f783da 0x150a056c2dd05c2 0x116c08440e184ae)) (q (w 0x10ee04385448873 0x15e221ec08700cd 0x79c0cf44478092 0x11261af84ec83cf) (w 0x1542229c5010445 0xf5a22ac31f070e 0x4cc28b43d782e2 0xf6e13d83da88b3))) (q (q (w 0x116e0f182390575 0x1d40dd83410a51 0x11c6049816a88db 0xc9220dc2ed0835) (w 0x7361958331039a 0x11ba195c3d308a9 0xbb409c445587b2 0x7261b981c88273)) (q (w 0x166a228c36b08a1 0xd942e2446f85da 0x7de1bf81f688eb 0xea221bc36b086d) (w 0xe0c22943a986c6 0x986130847488a7 0x6821d4c1ab0751 0xb2a23ac24b04aa)))) (q (q (q (w 0xbb415e80a106d6 0x132e1b0810886d7 0xaea226c44d08cd 0x78c15b42bb83ca) (w 0x13b61c585be88cf 0xd6227dc1590b39 0xaca280c39f0716 0x88a282c1e30472)) (q (w 0x614291450780ae 0xce410f80570a13 0x10b422e82848673 0x117606580a8850b) (w 0xb2c16380d50619 0x45a19ac345066a 0x83a289c159024a 0x13c21b420f8466))) (q (q (w 0x3b604780ec8a2f 0xe6e1cd827f077d 0xcda222c4450311 0xee228cc27f0502) (w 0xf5427643b981f6 0xabc0d582ac87ab 0xcf619e85488357 0xfde01283e507ed)) (q (w 0x442291c30f0661 0x9d422545378246 0x1442ab453f84f2 0xdb41ff454384ca) (w 0xffe1c7811c86db 0x110e22584430311 0x153a222c3f30889 0x5a22a2c11f0306))))) (q (q (q (q (w 0x7e41074549811a 0x85e2bb8216841f 0x34606880d70591 0x16a164c14f084d) (w 0xe541d5405b829e 0x3ce12880f2884f 0x2b22a7c3d100ed 0xaf41be8139043a)) (q (w 0x15c0218068815b 0x28c0ba82ca8aa3 0x2ac0c3841a8147 0x154e14081a08157) (w 0xac22abc2370ac1 0x17c22441b5836a 0x1641f945618af6 0x214012456580ae))) (q (q (w 0x5be092816e8aef 0x9212ec25d0561 0x1742ae458181da 0x544211455d8722) (w 0x70c0d0458382a6 0x150e1b085428b17 0x7ba2c8c08d0355 0x38c16f41ef84b6)) (q (w 0xdbc168425b81be 0x7402c806885bf 0x165e2bc84a88b27 0x160a2ccc0870589) (w 0x167e0b5859b8282 0x8921eac29907a9 0x16862b283f3030e 0x404097812d02c9)))) (q (q (q (w 0x5cc10982068203 0x4be20e834a825b 0x15ac20d81c30639 0x11cc2dc846f0166) (w 0x31a06ec0dd08d2 0xc5c21181a104fe 0x16e423780b30ad6 0x16841e8846901ba)) (q (w 0x2ac07380eb06fe 0xce40c285c681bb 0x19c2b281a10427 0xaf4055808704a6) (w 0x5d410481b106fe 0xc761af81ed0416 0xa0410f81c309fd 0xd4c037850a8837))) (q (q (w 0xac26e811f018e 0xdc04082730532 0x103404b80350806 0xf741b98005090e) (w 0x136c02b80590046 0x15a4129806700da 0xc7426881e3010e 0x82c0ba82090492)) (q (w 0x92002c35f03da 0x1054056402b811e 0x4e402b833907d2 0x129c043825300ce) (w 0x8240d8837f000a 0xd7c0f6820b02ea 0x7042d9846e800b 0x138c11280b7048a)))))) (q (q (q (q (q (w 0xdfc06e80570aa2 0x82c0ba82090362 0x112a01ac35f03da 0xde0f683eb0426) (w 0x11ac1d280ff0695 0x89405b81c108de 0xdc02b855109c6 0xaf4055803504a2)) (q (w 0x5d410481b106fe 0x39c1af81ed0416 0xc9c23b833a806b 0x136c00d83dd000a) (w 0x924043856900da 0xc7426881ed0412 0xb34201400586be 0x66c2438183012e))) (q (q (w 0x1b426d801b0046 0xdfc0f180870ad2 0x82410581710492 0x1344002835f03da) (w 0x31c2a74005863a 0x15ec26e805700b2 0x136a040c2730532 0x25c04084030af2)) (q (w 0x3bc01a848709a2 0x5d41048249000a 0x161af81ed0416 0x6740cd81e30475) (w 0xf642c184de806b 0xe1c1e4408187ba 0x160c2458489063e 0x5040408467012e)))) (q (q (q (w 0x120a040c16902d6 0x8c040823b03ce 0x9cc04383d100da 0x89410f805700b2) (w 0x86c0ff80350306 0x5c4104824906fe 0xbe41af81ed0416 0x2b6043806c8103)) (q (w 0x592040c43b0101 0x2bc1a580df074e 0xfa41e884150202 0x2f405f80590586) (w 0x5d40f6855100d2 0x108c06f80b881bb 0xe9c0a1834b0586 0x5a40b581010256))) (q (q (w 0x89402b806307a2 0x6c00e80350306 0x7fc17c808101ba 0x5c4104837f0436) (w 0xd7c0f6820b02ea 0xd2031c10305b2 0x20610d81830876 0x4d40b3813100f5)) (q (w 0xf941fe802f0846 0x15c02c808707a2 0xdfc0ff8081044a 0x5d410481b102e2) (w 0x3bc1af81ed0416 0x18c17c80e701d6 0xd7c2ac4005800a 0x1402a843c80c7))))) (q (q (q (q (w 0x16401b400580c6 0x21c129806700ae 0x82410581b106fe 0x2e615e81ed06be) (w 0xcaa002c0050919 0x12400240dd82be 0x37e18483aa800b 0xd7c0f682530411)) (q (w 0x28c09680370092 0x7b41bf835f057a 0x3be2bd805900ae 0x13dc26e838f0b39) (w 0xf5426240ff82b2 0x52c07f4101897a 0xefa07fc3730202 0xe3c27d413186fe))) (q (q (w 0x12440e484d1026b 0x96407f81310726 0x8241248055000a 0x82c0ba84450386) (w 0x15ec02b805906be 0x7b41bf821f01de 0x136c09a84c28263 0x1409881358af2)) (q (w 0x3be077857b00aa 0x2ec05f80d9015d 0x3be02480ee8263 0x175423f84030979) (w 0x15e426141398492 0x7941f182b683cf 0x79c2b4848909a6 0x8c04182a90272)))) (q (q (q (w 0xdc02b855100ce 0xdfc10482450492 0x2ac0778273000a 0x7b415e812d0146) (w 0x11d201bc04906be 0xaa413c80670aca 0x4b60f6835f0412 0x15941f9801d00d1)) (q (w 0x89400181888273 0x10b42b281390882 0x15407f40038342 0x4b40e08281044a) (w 0x924122837f0006 0x82c0ba82090362 0x4d207fc35f03da 0xdfc0e0822500aa))) (q (q (w 0x5d407f800303da 0x82410582450362 0x3fe0f6837f06be 0x3fa00cc0190175) (w 0x1407780370092 0x12940e484a8806f 0x4842e5859681df 0x12400280370942)) (q (w 0xde1bf839a800b 0x16407fc05702f1 0xbdc17341358362 0x87c0c184c1071e) (w 0x148a0c4c4bf03da 0x11fc0f282fd07ba 0x12fc12c8085097a 0x3405f80e5058a))))))) (q (q (q (q (q (q (w 0x16402b81790012 0x7b410582090362 0x130a0e4c57b06be 0x10cc26281c909fe) (w 0x2400680bb05b6 0x15c02a818902f2 0xdfc10f857b00b2 0xd7c104820b0362)) (q (w 0x166409a418983da 0xd7c104820b0312 0x2ba0c4c57b03da 0x117405480bd018a) (w 0x1240c440a98262 0x4842c240af800a 0x2bc2bd8055017b 0x130c201847e815f))) (q (q (w 0x21c2b48085097a 0xaa4041824904e6 0x164c0d880ff058a 0xd7c10480050416) (w 0x15405e80af03da 0x7040108526817b 0x6c405e822500d2 0xd7c104820b048a)) (q (w 0x2bc00281ed06fe 0x2f627684c4815f 0x11d410381a90561 0x2be02480ae818b) (w 0x2b40c4c00902f1 0x142bd805700b2 0xd7c104820b0362 0x2429341c983da)))) (q (q (q (w 0x79e11280690382 0xaa4109c00900d9 0x7b41058209025a 0x154c255412d86be) (w 0x12a400483d50aca 0x1294043856900da 0x72412281e7025a 0x82c0d8800506fe)) (q (w 0x2bc0f6835f0412 0x138c12281e68393 0x7b4104820b0362 0x15a41a980ee84a3) (w 0x4840ac811b04b2 0x724250825100aa 0xdfc1af82090492 0x16057800503da))) (q (q (w 0x12057c0c50341 0x167c0b440058092 0xf5425c40c580ee 0x412077c4b70962) (w 0x35c186411b80e6 0x145c05081c9820a 0x15ec2b28469091e 0xd7c104820b0362)) (q (w 0x82c2bd813503da 0x15e40f6835f0412 0x46c24741358092 0xb14104820b001a) (w 0x7b41af8135009a 0x2e40014135800a 0xdfc25680ef0502 0x82c10481b1048a))))) (q (q (q (q (w 0x13f2001c35f03da 0x4f40d080670502 0x41407e813900e6 0x6c412280a10a8e) (w 0x7b41af82090416 0x3fc0f340038006 0xdfc00180738b26 0x82410581b1048a)) (q (w 0x4a42bc81ed06be 0x1ca001c005026a 0x82410581b1048a 0x154c077407383da) (w 0x7a423e40b98aca 0x1a403380230106 0x12c425b83e10172 0x6c4124824504e6))) (q (q (w 0xd7c0f682090416 0x4e4234830c8173 0x151c08280fd01a2 0x2e428b80a10582) (w 0x7b4104820b0362 0x15e41af837f00e6 0x12409a80050006 0x1ce04384ac8007)) (q (w 0x4c2002c005091d 0xfc40e3841505ba 0x2ec05f80d9066e 0x4141a380fb019a) (w 0x87405f80050a8e 0x91403481b1001a 0x13401082090416 0xd7c09a80030002)))) (q (q (q (w 0xaba000c1ed06fe 0x17c2b281a10376 0xdfc10f8063009a 0x152a001c57b03da) (w 0xd7c2ca800302e6 0x7b42bd806300be 0xaac0d481788007 0x2a40c28475040e)) (q (w 0xf4420a84110006 0x17c030856507d2 0x15c1af8063009a 0xdfc10f857b00b2) (w 0xe0f6852f03da 0x400180490259 0x4ec05281048003 0x55c120858a8007))) (q (q (w 0x161e88583021a 0x13c0ba80030aca 0x17e02c80570362 0xaa030c0010919) (w 0x89403480670022 0xae1bf83fb0aca 0x1a403380110aed 0x6841fd8565044a)) (q (w 0x8240d8837f0502 0x13c1058175048a 0x1552031c35f03da 0x1594004800d0236) (w 0x2a60a180de814b 0x65a05cc3d908cd 0x33617c80bf83c6 0xe1c18f82990791)))))) (q (q (q (q (q (w 0xc3c17e833081a3 0x161f9800481b3 0x27604e813b0209 0x37e05081c9086d) (w 0x3fe1ce812b0785 0x1242086c38b023d 0xbf4169411b82b6 0x6c40bc412b861e)) (q (w 0x692096c2090416 0xecc25b4131853a 0x6209ac4b90966 0x3c05d40198022) (w 0x5600c8225002a 0x661ee83df0979 0x135205dc3eb08c9 0x9fc2a9413989da))) (q (q (w 0xe2c0ad83cc82af 0x6058800082b7 0x5ce1af81ed0b0d 0x113a0b7c0f502dd) (w 0x48c03041a98266 0x79e181833e8393 0x4620f4c25902e5 0x57e0e4838b02be)) (q (w 0x57c0f4844701dd 0x9cc1e9813881df 0x4e622381e909a6 0xa9427980990201) (w 0x3a422f40b98172 0x34c21c802f01d3 0x1004205806f00f6 0xee4082800d07d6)))) (q (q (q (w 0x15c05c813d010e 0xa140e0822500b2 0xdfc1af81ed0416 0xa9411e824904e6) (w 0x99407780510272 0xbe24f817304c6 0xbc12c85610559 0x4061af852c81a7)) (q (w 0xbec0ba83390981 0x125a09cc1ed0602 0x159c07740d381a6 0x57c14c80b882bf) (w 0xd7c0f682090492 0x2e607780d300a2 0x92069c04f01dd 0xc1fc842301d2))) (q (q (w 0x340c483e907a2 0x21c07d810500da 0x6c402b836d027a 0xd7c06982090416) (w 0xdfc10f80170002 0x3bc05c857b03da 0x1272001c49f005e 0x1244223802f8baa)) (q (w 0x32c0b540b9891e 0x34e04382128197 0x82c0d881a10056 0x40f680490892) (w 0xa0413f835f0172 0x1604056402b8006 0xfa400283f90282 0x7b41bf821f002e))))) (q (q (q (q (w 0x12422481b101a6 0xc05c802b0af6 0x15ec02b84350002 0xae1f380058056) (w 0x2b61f183dd0985 0x94205cc5a702c9 0xdfc1af8063014a 0x68410180050002)) (q (w 0xc140827f0362 0x412031c1730056 0x4b4036800d02c6 0x7b402f80570312) (w 0x5c0d8820306be 0x14001836d067a 0x15ec0f6837f043e 0x21423f400380c6))) (q (q (w 0xd400d802700da 0x5c410d81ff0272 0x7b41bf821f0306 0x13cc056816e801b) (w 0x144c0064027854a 0xdfc10f801700aa 0x15ec001825303da 0x6c410180630002)) (q (w 0x7b408040018056 0x603080050002 0xe18782ff05a1 0x2e2002c02f0921) (w 0x15fc0ce400d82a6 0xbe0c385088057 0xd619d830508a1 0xe7c1e581d10a49)))) (q (q (q (w 0x186048853280bf 0x10da031c0910855 0x1022042c10508b2 0xbcc24c809186de) (w 0x15d2052c2eb091a 0x78c06c40ad8242 0x405880a48173 0x3d409280c081a7)) (q (w 0x34c00082eb091a 0x1434109817881a7 0x364131820881b3 0x16402b835f03da) (w 0x56408c40d980ce 0x24425f40e9824a 0x1242048c2eb05e6 0xbbc29040d381a6))) (q (q (w 0x3ee125842081df 0xf0c1df81510631 0x4b617a82d08203 0x1b209cc52f099d) (w 0x13b20a8c023011e 0x74035415f84e6 0x59609183fe82c7 0x14aa0b7c37b09fd)) (q (w 0xf7405c417386b6 0x5e617c818c8173 0x125a051c3690145 0xd94070418d87aa) (w 0x9e0b0802681c3 0x11e20cec35b0759 0xe142d041c986d2 0x4061c0810083a3))))))))) (q (q (q (q (q (q (q (q (w 0x150a001c36f0005 0x5c416741e9828e 0x66e00d819a840f 0x1432109c05502c9) (w 0x81e00082eb040e 0x20edc1db085d 0x156c25c421d814a 0x90606e84d501ba)) (q (w 0x9041ee80d1093d 0x136417684dc81a3 0x4e4176849a8483 0x12d209cc1ed0002) (w 0x34409c84b305da 0xf5412041398002 0x34600080d10272 0x7dc10f856502ad))) (q (q (w 0x5c40d881750102 0x7fc027850d0412 0x4175835f03da 0x60c173408186fe) (w 0x34a09cc38f0a52 0x1264068848f0102 0x156c0c684d48103 0x36602480d881a3)) (q (w 0x5ac07285310661 0xed41248133011a 0x12e409a84b107a6 0xbac06983a301a2) (w 0xc3c1b782bf0002 0xdbc10340d18102 0x1460408051061e 0x34c06882710961)))) (q (q (q (w 0x22c06c40d180a2 0x14405c80f708fa 0x34c04082bf01a2 0xbb424c4051843a) (w 0x60c23140818936 0x15400082eb03ee 0x20410e805102ca 0xc7c2be40518002)) (q (w 0xc028408b893e 0x2840424051843a 0x2e62c18168810b 0x19a068c05700cd) (w 0xbdc1ba40d380b2 0x3de187812c81b3 0x2f2096c1df0569 0x133205ec27304f6))) (q (q (w 0xbe404540dd81ba 0x55e12483db026b 0x9ec06380770171 0x1de02880dd07a2) (w 0x2de0b580b70209 0xe3c0bc83110349 0x2e61db83a10676 0x1dc1b880b70266)) (q (w 0x274010805702ae 0x123c2c9806d00ce 0x2f41564077891a 0x9ec189849e813b) (w 0x27604e82ad04e6 0x2de0ac832b093d 0xcc405280df0991 0x12041f280f908c2))))) (q (q (q (q (w 0x15ca05ec2f90746 0x5b4084832f0686 0x2f41b880b90266 0x56408b836105f2) (w 0x123c13d837f00a2 0x9ec0d582af03a6 0x8402a8057016e 0x18c2c9806d00ce)) (q (w 0x1dc04e82490922 0x47203bc089091a 0xe3c094806700aa 0x22403b83df013b) (w 0x2de073807c80ef 0x12ea05cc2f3086d 0x3dc25f40bd810e 0x12f4048826d010a))) (q (q (w 0x24605e8371010e 0x1dc04880870031 0x274039809d00a2 0x1ce11c82ba8033) (w 0x13ac11281c10889 0x1282048c34901fa 0x6604e8019010e 0x125a04ec0510925)) (q (w 0xe3c08f407780ee 0x121205ec05502b2 0x42c050807301b2 0x1a401180210122) (w 0xdfc16c8361017a 0x123c2c983e104da 0x1ce00884448047 0x1dc04c80230919)))) (q (q (q (w 0x59a00cc019013a 0x4f4043843d00b6 0x12441c7848f0047 0xc542a2851080ef) (w 0xd0427283bf029e 0x2461c7827b0272 0x641c780e900ed 0x105c1ab82a08033)) (q (w 0x32c08240778622 0xe0c04840bd8276 0x123c02380188123 0x32e02c81628033) (w 0x114c0e181f30b55 0xe0c11080610446 0x9e4039406184f6 0x1ce0358223044a))) (q (q (w 0x84206cc13308ad 0x7ec28040dd807e 0x41407e85ba81bf 0x294001808081cf) (w 0xa8c06f81a48007 0x296100837102ba 0x37e0f58345042d 0xd62056c0ad091d)) (q (w 0x442074c1a503f6 0x41a07bc14b024e 0xc141da813301ce 0x2ac1b5846f0366) (w 0x312055c0510142 0x1592062c58f0862 0x7c1f94045808a 0x34406981a10b56)))))) (q (q (q (q (q (w 0x6ac2c7804700da 0xd2068c27b055e 0x6ac15685bb0492 0x294260403580a2) (w 0x34c08d832a81a7 0x362055c3710156 0x5401c80350b76 0x21401f80df05d2)) (q (w 0x1440d582ad0492 0xdfc1ae82f306e2 0x2ac24f40158142 0x127c05684ac806b) (w 0x124201ac48d006a 0xd424f8103015a 0x9ec0448014806b 0xe60228062802b))) (q (q (w 0x163c11f85ab0342 0x6403084b5057a 0xbcc13d82af0356 0x163c2d5404586fe) (w 0xe4c01f807500c6 0x92402285030b9a 0x9ec0d582af055a 0x123400a808906fe)) (q (w 0x125c24c80350922 0xc5409883ce802b 0x126c07780b30ad6 0x5ac0a7832b0546) (w 0xc14179835d02ce 0xdc41db81330432 0xd60468201073e 0x924046815f0559)))) (q (q (q (w 0x123424f837f006a 0x5040764035802a 0x11b2022c5ab066e 0x6ac062808586fe) (w 0x123413d80c7055e 0x126400a8035011a 0x163c0428044802b 0x9ec06382af0356)) (q (w 0x5600a8496806b 0xc3c1b8817f05ad 0x34200ac015008b 0x9ec055c2af010a) (w 0x2ce088848e815b 0x6ac2c780850861 0x59c0758583055e 0x1282062c27b02d6))) (q (q (w 0x346152801507be 0x2340b5859b0a91 0x54c2d4854881a7 0xf4c25584a3006a) (w 0x54046837f0436 0x16aa068c0d1054a 0x2140d080610072 0x2242c781ab055e)) (q (w 0x541d1803304f6 0x1592019c0d1054a 0x742ed40218042 0xe62b2806700d6) (w 0x682030c085055d 0x5dc19a40398072 0x8842b2843f08d2 0x4c01c81bb043e))))) (q (q (q (q (w 0x6ac15682af049e 0xe6046837f05e6 0xf4c01c827b093d 0xa9400a80510746) (w 0x27a01cc03301a2 0x1840a080b70b1e 0x344046827b018a 0x541e984d90066)) (q (w 0x182042c039054a 0x9ec2c8406184f6 0x541e984d9010a 0x5601c8033054a) (w 0xc6a019c3150659 0x110a01cc3bf01c6 0x21610f8223002e 0x23613a824f0559))) (q (q (w 0x29200ac0450029 0x176a022c49107be 0x6ac11081bb049e 0x972052c2af055a) (w 0x94052853f03ae 0x1041f583e907f2 0x12c1fb4007800e 0xba4033806b03ea)) (q (w 0x176a012c221030e 0xba403381f30096 0x2ac24f404b8356 0x3a2022c48f008a) (w 0x4cc202814f00be 0xdc41e98201007a 0x12a01ec38b073e 0x1ac11081d50022)))) (q (q (q (w 0xba012c2af004a 0x23403685ab003e 0xf200fc185008e 0xbe02282ad0492) (w 0x19c1108011000d 0x15c00f400780d6 0x6ac00a80b1004a 0xdfc1aa821f055e)) (q (w 0x10c42d480d28023 0x6ac1bf808d006a 0xbc00884b900c2 0x2b426e4011808a) (w 0x6400884b5005e 0x127c1e9815e8023 0x12008c01104f6 0x6600880058746))) (q (q (w 0x4cc202814f022d 0xdc409181110246 0x2c400c800700aa 0x462003c011002a) (w 0xe2c0998405029e 0xdc409181110246 0x127c00a8011000a 0x16044800704f6)) (q (w 0x1da003c0470045 0x4611c826d06e2 0x125a00ac09908b5 0x13a42824005800a) (w 0x141ee826d0022 0x460fa8506800b 0x8a200cc0f70921 0x99c15a401f86a2))))))) (q (q (q (q (q (q (w 0xa5c0964023851a 0x9a40f182b2804b 0xbc11c84c6805f 0xf60028492806b) (w 0xd60178237006a 0xd4022c0510929 0xf84144802f046e 0x17e002809c8097)) (q (w 0xa3401a4077892a 0x12e0258494806b 0xf8402580510069 0x8cc0298406806b) (w 0x175424a849303f2 0x17428f403d807a 0xf2046c1250097 0x2360468045808a))) (q (q (w 0x124246842b08f5 0x26c041803d011a 0x23611b856e807b 0xf8401e81e1034a) (w 0xd60228237006a 0x7a017c289005d 0x1634118401f869a 0xccc1d8403d811a)) (q (w 0x3c0e44045875e 0x236123806700da 0xb9a047c08f0abd 0x26e24a838d031e) (w 0xd6204ec0f50181 0x2961cf81f906e2 0x292055c4f90505 0xa7c0d240a58712)))) (q (q (q (w 0xbf41ba40ad8536 0x52c1b980b28183 0xd6c29e40c5891e 0x2642b640d184ae) (w 0x3660a680b281a7 0x69206fc05d0865 0x99c0d24025804a 0x37c24a40e784d6)) (q (w 0x3a60f2855681bf 0x14a075c5890925 0xd0c0ce40538206 0x124207bc4cb01df) (w 0x96c11740f9810e 0xbbc11f4105857a 0x33c0b54107857a 0xa240fe410b81ae))) (q (q (w 0x3360c780cc8223 0x30a08bc1e50571 0xe41e141198606 0x46e1ad84268073) (w 0xe407f80e30a69 0xe5413f80370642 0x16c0fb40378706 0x111c257405b878a)) (q (w 0x6b419b40e3896e 0x5ac0b383b101b6 0xfaa07fc10f0732 0xaca009c0130196) (w 0xa440f183d901ce 0x32e11a81f90776 0x125c087c1450809 0x32e052849d0196))))) (q (q (q (q (w 0x53c0b380830a39 0x8e40a283d90922 0x1274087849703c6 0x53c065849500be) (w 0xb2424840cb8922 0xc3c17e82de823b 0x127402880de823f 0x32e0658493023a)) (q (w 0x123c1bb81a90229 0x5c401f804f0406 0x661b9801881bf 0x3a208ec2930ab9) (w 0x8dc06640e9812e 0x9e01a8026819b 0x135a01ac20501bd 0x127206fc4db05da))) (q (q (w 0x118c0c1805100b6 0x417582e5062a 0x130a02dc135071e 0x622013c051004e) (w 0x1b402b80590362 0x21c21e82090416 0xd7c01381ed0092 0x136c17884a9057e)) (q (w 0x111c028800100b6 0x3b60a180ec80b7 0x143403481710335 0x7dc0c1800105d6) (w 0x422380de80d3 0x12a206fc05b00a2 0x9a096c4d705e6 0x4b2013c161088e)))) (q (q (q (w 0x4013812d888e 0x4b2013c05b00a2 0x16e02d800100a2 0x1c071821300d1) (w 0xe3c02881ff0092 0x78c02884470986 0x1e02d802701be 0x9e1cb823d0759)) (q (w 0x5ba02dc3670645 0x5ba034c1c10386 0xaa06fc1bf037a 0x2412a83eb0a7e) (w 0x82402b80590036 0x14340b8806700da 0x7fc11d82eb03da 0xdfc1af80010436))) (q (q (w 0x176a000c00709a6 0xab400b81bb0496 0x87c0d582af09c6 0x13400384d303da) (w 0x15940e880728013 0x9d4057837f03da 0x134021800904f2 0x1c26981ed0002)) (q (w 0x134c044837f06be 0xbb42e94001800e 0x84036400986ba 0x51407f401780ce) (w 0xab415881bd04ea 0x78c11b80d28043 0xf64282402b87c6 0x1361b180a88087)))))) (q (q (q (q (q (w 0x5202bc10b0235 0x3fc158401587c6 0x1632039c25f028a 0x6f403940a98092) (w 0x1ce0a280270562 0x1272057c1b10a71 0xf7428d40d3800a 0x9ec20d808481c7)) (q (w 0x2360d7808c810b 0x16c0a3825f01dd 0x3be135801480b7 0x3fe24980070929) (w 0xa1a003c0070925 0x69404c823907c6 0x99c00a409981fe 0x69200ac0ff0132))) (q (q (w 0xac00a40998222 0x42e17c809a802b 0x27609283030139 0x5401580ef01fd) (w 0x764226830a802b 0x5cc1588063035a 0x4cc0a48113007e 0x2c0ce82bf06ee)) (q (w 0x9ec13e809d0396 0xef424780890a9a 0x125c24e825f072a 0x15d424f4063802a) (w 0x314247812100c6 0x1252031c48f0242 0xee0ac805f0076 0x123a02fc1430849)))) (q (q (q (w 0xd5c10a400b8016 0x37403640c5869e 0x15e02b858281bb 0x6540c9803309e9) (w 0x93415640338306 0x21c02380bc81df 0x44608a848e81ff 0x123a089c227091d)) (q (w 0xddc247411586f2 0x486093848e8237 0x4a2091c123091d 0x14dc24741038206) (w 0x6600c848e824b 0xf0427081c70155 0xa441e34127872a 0x17e09b805e8253))) (q (q (w 0xc41f5805900c9 0x90c037402d805a 0x103c016807b00fe 0x424211841f01fa) (w 0xd9c0a2856301da 0x79a016c047010e 0x139a018c3e301ea 0x8ac27781830ae2)) (q (w 0x1661ec82370522 0x402000c0510001 0x10400b40518156 0x15c0b340138026) (w 0x1061ec8294802f 0x44202bc27701dd 0xa040e240658a76 0x1f2037c0df062e))))) (q (q (q (q (w 0x68400b805f0b4e 0x2540f780570862 0xca200bc39506f6 0x36c21c405f864a) (w 0x5ac007816701fe 0x4f41b0806d00ce 0x2bc004400f808e 0x68203dc35b060e)) (q (w 0x6b413c853f0026 0x6741cb8045055a 0x97c044848d0562 0x1242a081e08027) (w 0x1161ee84190926 0x1f6144828f0349 0x127a03fc11d01d5 0xa9c02c814f024e))) (q (q (w 0x984043807f00aa 0xbc41be82a5057a 0x124424d848d01e6 0x124c10d810b06be) (w 0x26202cc171023a 0x17403fc2370462 0xe4402c849902fa 0x28c00e80ba80b3)) (q (w 0x69c02281f1066a 0x12640c0820b057a 0x16424e811f0092 0x8dc0b8848d05e2) (w 0x474249835f0936 0x17a00ec21b0216 0x68c1ee80e30522 0xc6403484f480b3)))) (q (q (q (w 0x127c1ca807100a2 0xfd415a83d90106 0x16424e80f30526 0x124428a82c701aa) (w 0xa940b883030062 0xaf41b481e3046e 0x6e40db81a70932 0x124c24d837d0302)) (q (w 0x86c0858081023a 0x741b580628063 0x126c0b88031091a 0x7624c821b0216) (w 0xf6409480a900fd 0x73c00f40318712 0x5cc18282d10652 0xb4200fc2b30492))) (q (q (w 0x5cc1f683050226 0x7c1f1849104ca 0x127403e8031093e 0x7408f817d05fa) (w 0x47411b81e30926 0x10200ec21b0216 0x8c012401f8196 0x924047847b012e)) (q (w 0x12440a2848d09e2 0x5ec11c81e3002a 0xb40898124804b 0x25c038847b029a) (w 0x5ec00e84950106 0xb600a84910746 0x8e401181db0349 0x13c4124800d005a)))))))) (q (q (q (q (q (q (w 0x12541c18395004a 0x12440a281e3003a 0x39a006c17b002a 0x692011c015003e) (w 0x8c02184550516 0x34a011c23902f6 0x1254011849f001a 0x7424a8007003a)) (q (w 0x361b5800a800f 0x124c00383d7092d 0x1244049800e803b 0x3e003849701ea) (w 0xc1400783030399 0x126c28a80a70012 0x3e24c817106ba 0x118413b80c707dd))) (q (q (w 0x6d2011c30d0842 0x41411f8023035a 0xf7c24880238126 0x145406a82bd001e) (w 0x5c424d800906ba 0x127c24c837b093a 0x62007c007092e 0x354246800f0046)) (q (w 0xaf40048515001a 0xd741bd81710936 0x74052849f0932 0x12740038497092a) (w 0x26c00140098216 0xe24e800905d6 0x26175809b0101 0x10a4216802701dd)))) (q (q (q (w 0x4140a2816b01e2 0x3e1ae837d0126 0x127c1c480ad0451 0x3c07280170066) (w 0x24c0a2823f02d6 0x5ec11a809d0922 0x3542468305060e 0xaf428a800d0ba6)) (q (w 0x24085849b06fa 0x125c0b8835d0006 0x12540fc8499000e 0x106c01b4003803a) (w 0xc1c1a28135010a 0x1144165849b01ae 0xdfc050836b08ae 0x1424e806306ba))) (q (q (w 0x1c24b849902e2 0x27a007c01d0006 0xe5413d807500ae 0x12740a28012802f) (w 0x740588003000a 0x3c2488007092e 0x3c04e848c801f 0x6602a810c8027)) (q (w 0x64035801b0231 0x36c1838017093e 0x5540a780e5019e 0x24c0a2810f08e2) (w 0xdfc24e80130922 0x7424c8171000a 0x12340018007092e 0x22c0404005801e))))) (q (q (q (q (w 0x244040400f85d6 0xc00282eb001e 0x192001c007092e 0x1612b80e10266) (w 0x95c002804f0419 0x1e0448496800b 0xe00180c10039 0x125c00581030095)) (q (w 0x4ac246821b041e 0x3a2007c0770006 0xf401781a504de 0x54423d83dd046e) (w 0x6cc07d40138922 0x23408380b9017a 0x125c049800b001a 0x42c24d837d0026))) (q (q (w 0x124c0008049092a 0x4ac24c848d001e 0x36248849d0006 0x30c07282e30a91) (w 0x19c03680550036 0xdc4209400f8126 0x4e01f80490926 0x6c0c580450349)) (q (w 0x78c116802f032e 0x3c24b83dd046e 0x3400183030026 0x127403b849d0922) (w 0x1232006c49d0076 0x111c000400f8606 0x4e08a80d88003 0x123200bc18500dd)))) (q (q (q (w 0x484246401985fe 0x8e091848c803b 0xb52012c0b10051 0x7a400640278236) (w 0xb606084928053 0x97c1ad80930041 0x9a010c497001a 0x86c00440198032)) (q (w 0x9e02d800c8013 0x51c2788299093d 0x14c1088249001a 0x56c24f402f8006) (w 0x3140a3824909e2 0xf8c01780530422 0x3da017c003001a 0x8440238249027e))) (q (q (w 0x1244001800d00a6 0x125a017c239005e 0x124a013c02f004e 0x124a013c0270052) (w 0x1242014c11d0a1e 0xb8405a80150ac6 0x3c17e8499057a 0x67c0c1837d05d6)) (q (w 0x78c11b81990936 0x6c0068003019a 0xac07c400f8052 0x1e003800f801e) (w 0x1e4013801d0165 0x6400484990752 0x97c10d835b0006 0x9c006800f092e)))))) (q (q (q (q (w 0x3040054009837a 0x3c24b821b0012 0xab41588027022a 0x125c006825f000e) (w 0xab2003c493001e 0x3412f835b00e6 0x2624b84910126 0x342003c007001e)) (q (w 0x1416b8305006a 0x12c011800b0236 0x3410d80270006 0x16003800f092e) (w 0x600280010929 0x4a003c239017d 0x341d180630046 0x2e0008493004e))) (q (q (w 0x840ee8191000d 0xe8c00180630922 0x340008493004e 0x127c0458005092a) (w 0x1400f8190800f 0x66408b8024801f 0x8e40f183d9001e 0x1c17c80630012)) (q (w 0x124c0138003093e 0x4ba003c00b0002 0x10c428c81f30022 0xd6c15e801700f6) (w 0x324211839506fe 0x6c07380dc8013 0x124c0018239045a 0xe2001c2f90002)))) (q (w 0xc24b827b00c2 0x2424d838f02f2 0x1c4026842508e6 0x18c2488087016e) (w 0x1424a837f004e 0x1c00683950016 0x401640038932 0x6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885730 : (runProg 5 (evenMask 217) (s1885730,get4 s1885730 0) p1885730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h60 h64 h76 h79 h81 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u78 := (R u14 Z671 14)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885730 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2124,Z3375,(R u1 Z3 1)⟩,⟨(R u79 Z770 79),Z2399,Z3907,(R u79 Z770 79)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u100 Z2689 100),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R (R Z1763 u66 66) u97 97),(R u57 Z3010 57),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z2192 u44 44) u171 171),Z3522,(R u12 Z155 12)⟩,⟨Z898,(R u79 Z2427 79),Z4019,Z898⟩,⟨(R u91 Z1421 91),(R u120 Z2838 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3137 121),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u37 Z2284 37),Z3644,(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R Z1037 u82 82) u83 83),Z2547,Z4072,(R (R Z1037 u82 82) u83 83)⟩,⟨(R u14 Z1514 14),(R u57 Z2924 57),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u37 Z1969 37),(R (R Z3233 u64 64) u191 191),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u12 Z567 12),Z2346,Z3810,(R u12 Z567 12)⟩,⟨(R u21 Z1142 21),(R Z2618 u179 179),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1606,(R u60 (R u57 Z2950 57) 60),Z1606,Z1606⟩,⟨(R u100 Z2048 100),Z3306,(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2140 u44 44) u170 170),Z3430,(R u1 Z39 1)⟩,⟨(R u14 (R u12 Z790 12) 14),Z2409,Z3916,(R u14 (R u12 Z790 12) 14)⟩,⟨(R (R Z1311 u28 28) u154 154),Z2771,(R (R Z1311 u28 28) u154 154),(R (R Z1311 u28 28) u154 154)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u121 Z3037 121),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z2217,Z3546,(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨(R Z908 u17 17),Z2439,Z4032,(R Z908 u17 17)⟩,⟨(R (R Z1446 u76 76) u124 124),(R u120 Z2906 120),(R (R Z1446 u76 76) u124 124),(R (R Z1446 u76 76) u124 124)⟩,⟨(R u37 Z1906 37),(R (R Z3179 u64 64) u190 190),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z2329,Z3663,(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2563 u178 178),Z4116,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u14 Z1520 14),(R u57 Z2928 57),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u37 Z1974 37),Z3258,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2358,Z3817,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1190,(R Z2645 u83 83),Z1190,Z1190⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2954 57),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u120 Z2057 120),Z3319,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2165,Z3495,(R u1 Z92 1)⟩,⟨(R u12 Z795 12),Z2414,(R u81 Z3988 81),(R u12 Z795 12)⟩,⟨(R (R Z1336 u82 82) u89 89),(R u120 Z2793 120),(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u121 (R u91 Z3041 91) 121),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z365,Z2221,Z3560,Z365⟩,⟨Z989,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4041,Z989⟩,⟨(R u21 Z1461 21),(R u120 Z2911 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z1910 37),(R (R Z3184 u64 64) u190 190),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u14 Z478 14),Z2335,Z3670,(R u14 Z478 14)⟩,⟨(R u21 Z1081 21),(R (R Z2589 u82 82) u113 113),Z4134,(R u21 Z1081 21)⟩,⟨Z1557,(R u121 Z2933 121),Z1557,Z1557⟩,⟨(R u101 Z1998 101),Z3262,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u14 Z681 14),Z2372,Z3824,(R u14 Z681 14)⟩,⟨(R Z1205 u56 56),(R u60 Z2656 60),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1712,(R u121 Z2978 121),Z1712,Z1712⟩,⟨(R u57 Z2074 57),Z3325,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2169,Z3506,(R u1 Z104 1)⟩,⟨(R u79 Z813 79),(R u79 Z2418 79),(R u81 Z4002 81),(R u79 Z813 79)⟩,⟨(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2824,(R u91 (R (R Z1389 u83 83) u89 89) 91),(R u91 (R (R Z1389 u83 83) u89 89) 91)⟩,⟨(R u100 Z1866 100),(R u57 Z3112 57),(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u1 Z408 1),(R u100 Z2260 100),Z3632,(R u1 Z408 1)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2486,Z4049,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u14 Z1510 14),(R u57 Z2919 57),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u101 Z1937 101),Z3208,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u12 Z521 12),(R u14 Z2342 14),Z3696,(R u12 Z521 12)⟩,⟨(R u21 Z1130 21),Z2594,Z4147,(R u21 Z1130 21)⟩,⟨(R u91 (R u79 Z1585 79) 91),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,⟨(R (R Z2034 u36 36) u56 56),(R u120 Z3298 120),(R (R Z2034 u36 36) u56 56),(R (R Z2034 u36 36) u56 56)⟩⟩,⟨⟨(R u14 Z691 14),Z2387,Z3868,(R u14 Z691 14)⟩,⟨(R u120 Z1228 120),(R u120 (R u100 Z2679 100) 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z1735 u33 33) u36 36),(R u121 Z2982 121),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u121 Z2093 121),Z3352,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2135,Z3380,(R u1 Z9 1)⟩,⟨Z777,(R Z2404 u15 15),Z3909,Z777⟩,⟨Z1288,(R u120 (R u100 Z2692 100) 120),Z1288,Z1288⟩,⟨Z1765,(R u57 Z3011 57),Z1765,Z1765⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z2193 u44 44) u171 171),Z3524,(R u12 Z158 12)⟩,⟨Z899,(R u79 Z2428 79),Z4024,Z899⟩,⟨(R u91 Z1422 91),(R u120 Z2840 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z1889 101),Z3158,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u12 Z463 12),(R u37 Z2285 37),Z3645,(R u12 Z463 12)⟩,⟨(R (R Z1038 u82 82) u83 83),Z2551,Z4077,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1515,(R u57 Z2925 57),Z1515,Z1515⟩,⟨(R u37 Z1970 37),(R (R Z3234 u64 64) u191 191),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u12 Z570 12),(R u14 Z2347 14),Z3811,(R u12 Z570 12)⟩,⟨(R u21 Z1144 21),(R Z2641 u113 113),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1609,(R u57 Z2951 57),Z1609,Z1609⟩,⟨(R u120 (R u100 Z2054 100) 120),(R u120 Z3310 120),(R u120 (R u100 Z2054 100) 120),(R u120 (R u100 Z2054 100) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2141 u44 44) u170 170),Z3445,(R u1 Z44 1)⟩,⟨(R u14 Z791 14),Z2411,Z3917,(R u14 Z791 14)⟩,⟨(R (R Z1312 u28 28) u154 154),(R (R Z2776 u53 53) u56 56),(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩,⟨(R u100 Z1796 100),(R u121 (R u91 Z3038 91) 121),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z247,Z2218,Z3551,Z247⟩,⟨Z946,(R (R Z2457 u44 44) u176 176),Z4033,Z946⟩,⟨(R u21 Z1449 21),(R u120 Z2907 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1907 37),(R (R Z3180 u64 64) u190 190),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u12 Z473 12),Z2330,Z3665,(R u12 Z473 12)⟩,⟨(R u21 Z1077 21),(R Z2565 u178 178),Z4122,(R u21 Z1077 21)⟩,⟨Z1539,(R (R u57 Z2929 57) u185 185),Z1539,Z1539⟩,⟨(R Z1983 u167 167),Z3259,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2366,Z3818,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1193,Z2647,Z1193,Z1193⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2955 57),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨Z2064,Z3321,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2166,Z3498,(R u1 Z99 1)⟩,⟨(R u12 Z796 12),(R u79 Z2415 79),(R u81 Z3996 81),(R u12 Z796 12)⟩,⟨(R Z1337 u89 89),(R (R Z2804 u86 86) u117 117),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨(R u100 Z1845 100),Z3105,(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩,⟨⟨(R Z375 u136 136),Z2250,Z3608,(R Z375 u136 136)⟩,⟨Z990,Z2482,Z4042,Z990⟩,⟨Z1500,(R u57 Z2915 57),Z1500,Z1500⟩,⟨(R u37 Z1911 37),Z3205,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78),(R u14 Z2336 14),Z3690,(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78)⟩,⟨(R u21 Z1082 21),(R (R Z2590 u82 82) u113 113),Z4139,(R u21 Z1082 21)⟩,⟨Z1562,(R u121 Z2935 121),Z1562,Z1562⟩,⟨Z2011,(R u120 Z3292 120),Z2011,Z2011⟩⟩,⟨⟨(R u14 Z687 14),Z2382,Z3825,(R u14 Z687 14)⟩,⟨(R Z1206 u56 56),(R u60 Z2662 60),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1729,(R u121 Z2979 121),Z1729,Z1729⟩,⟨(R u57 Z2076 57),Z3327,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨Z141,Z2170,Z3517,Z141⟩,⟨Z823,Z2420,(R u81 Z4004 81),Z823⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z2829 u53 53) u56 56),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u100 Z1867 100),(R u57 Z3117 57),(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2272 u76 76) u124 124),Z3633,(R u1 Z415 1)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2487,Z4068,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1511,(R u57 Z2921 57),Z1511,Z1511⟩,⟨(R u37 Z1959 37),Z3210,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z2343,Z3697,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 Z1131 21),Z2613,Z4152,(R u21 Z1131 21)⟩,⟨(R u91 Z1586 91),(R u60 (R u57 Z2947 57) 60),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u100 Z2042 100),(R u120 Z3299 120),(R u100 Z2042 100),(R u100 Z2042 100)⟩⟩,⟨⟨(R (R u14 Z692 14) u142 142),Z2388,(R u81 Z3899 81),(R (R u14 Z692 14) u142 142)⟩,⟨(R u57 Z1242 57),(R u100 Z2683 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z1749 100),(R u60 (R u57 Z3000 57) 60),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2096 121),Z3359,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2137,Z3425,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 (R u12 Z788 12) 14),(R Z2406 u15 15),Z3910,(R u14 (R u12 Z788 12) 14)⟩,⟨(R (R Z1309 u28 28) u154 154),Z2753,(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩,⟨Z1782,(R u57 Z3013 57),Z1782,Z1782⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z2194 u44 44) u171 171),Z3525,(R Z164 u36 36)⟩,⟨Z901,Z2435,Z4025,Z901⟩,⟨(R u91 Z1425 91),(R (R Z2858 u87 87) u117 117),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3166,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u37 Z2287 37),Z3651,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u21 Z1044 21),Z2560,Z4078,(R u21 Z1044 21)⟩,⟨(R u14 Z1516 14),(R u57 Z2926 57),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u37 Z1971 37),(R (R Z3235 u64 64) u191 191),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u14 Z2348 14),Z3813,(R (R (R u12 Z586 12) u28 28) u140 140)⟩,⟨Z1182,(R (R Z2642 u83 83) u113 113),Z1182,Z1182⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2952 57),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨(R u100 Z2055 100),Z3317,(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2143 u44 44) u170 170),Z3446,(R u1 Z45 1)⟩,⟨(R u14 Z793 14),(R u79 Z2412 79),(R u81 Z3982 81),(R u14 Z793 14)⟩,⟨(R (R Z1314 u28 28) u154 154),(R (R Z2777 u53 53) u56 56),(R (R Z1314 u28 28) u154 154),(R (R Z1314 u28 28) u154 154)⟩,⟨(R u100 Z1797 100),(R u121 Z3039 121),(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u14 Z258 14),Z2219,Z3557,(R u14 Z258 14)⟩,⟨(R (R Z957 u17 17) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4035,(R (R Z957 u17 17) u27 27)⟩,⟨(R u21 Z1452 21),(R u120 Z2908 120),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1908 37),(R (R Z3181 u64 64) u190 190),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u12 Z474 12),Z2332,Z3666,(R u12 Z474 12)⟩,⟨(R u21 Z1078 21),(R Z2567 u178 178),Z4123,(R u21 Z1078 21)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u93 93),(R u121 Z2930 121),(R (R (R Z1550 u78 78) u86 86) u93 93),(R (R (R Z1550 u78 78) u86 86) u93 93)⟩,⟨(R u101 Z1987 101),Z3260,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2367,Z3820,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1196,(R u60 Z2649 60),Z1196,Z1196⟩,⟨Z1643,(R u57 Z2956 57),Z1643,Z1643⟩,⟨(R u57 Z2067 57),Z3322,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2167,Z3500,(R u1 Z102 1)⟩,⟨Z797,Z2416,(R u81 Z3998 81),Z797⟩,⟨(R (R Z1339 u82 82) u89 89),Z2806,(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨(R u100 Z1847 100),(R u57 Z3106 57),(R u100 Z1847 100),(R u100 Z1847 100)⟩⟩,⟨⟨Z404,(R u100 Z2251 100),Z3610,Z404⟩,⟨Z995,Z2483,Z4043,Z995⟩,⟨(R u14 Z1503 14),(R u57 Z2917 57),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u37 Z1913 37),Z3206,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z512,Z2340,Z3691,Z512⟩,⟨(R u21 Z1083 21),(R (R Z2591 u82 82) u113 113),Z4140,(R u21 Z1083 21)⟩,⟨(R (R Z1574 u15 15) u27 27),(R u121 Z2937 121),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,⟨Z2020,Z3293,Z2020,Z2020⟩⟩,⟨⟨(R u14 Z689 14),Z2383,Z3854,(R u14 Z689 14)⟩,⟨(R u120 Z1226 120),(R u120 Z2674 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1732,(R u121 Z2980 121),Z1732,Z1732⟩,⟨(R u57 Z2080 57),Z3328,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z2188,Z3519,(R u12 Z149 12)⟩,⟨Z894,(R u79 Z2424 79),(R u81 Z4014 81),Z894⟩,⟨(R u91 (R (R Z1391 u83 83) u89 89) 91),(R (R Z2830 u53 53) u56 56),(R u91 (R (R Z1391 u83 83) u89 89) 91),(R u91 (R (R Z1391 u83 83) u89 89) 91)⟩,⟨(R u100 Z1868 100),(R u57 Z3118 57),(R u100 Z1868 100),(R u100 Z1868 100)⟩⟩,⟨⟨(R u1 Z417 1),(R u37 Z2278 37),Z3635,(R u1 Z417 1)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2490 57),Z4070,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u14 Z1512 14),(R u57 Z2922 57),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u37 Z1960 37),Z3211,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R u14 Z2344 14),Z3752,(R u91 (R u79 Z557 79) 91)⟩,⟨(R u21 Z1133 21),(R Z2615 u179 179),Z4153,(R u21 Z1133 21)⟩,⟨(R u79 Z1589 79),(R u60 (R u57 Z2948 57) 60),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u120 Z2045 120),(R u120 Z3304 120),(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨(R (R u14 Z693 14) u142 142),Z2390,Z3901,(R (R u14 Z693 14) u142 142)⟩,⟨(R u57 Z1245 57),(R u120 (R u100 Z2685 100) 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z1750 100),(R u60 (R u57 Z3001 57) 60),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2102 121),Z3372,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z2138 u44 44) u170 170),Z3427,(R u1 Z37 1)⟩,⟨(R u14 (R u12 Z789 12) 14),(R Z2408 u15 15),Z3911,(R u14 (R u12 Z789 12) 14)⟩,⟨(R (R Z1310 u28 28) u154 154),Z2770,(R (R Z1310 u28 28) u154 154),(R (R Z1310 u28 28) u154 154)⟩,⟨Z1785,(R u121 Z3036 121),Z1785,Z1785⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z2195 u44 44) u171 171),Z3545,(R u100 Z186 100)⟩,⟨Z903,Z2437,Z4027,Z903⟩,⟨Z1431,(R u120 Z2898 120),Z1431,Z1431⟩,⟨Z1905,Z3168,Z1905,Z1905⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u37 Z2291 37),Z3661,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u21 Z1046 21),(R Z2562 u178 178),Z4114,(R u21 Z1046 21)⟩,⟨(R u14 Z1519 14),(R u57 Z2927 57),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u37 Z1972 37),(R (R Z3236 u64 64) u191 191),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2356,Z3816,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1187,(R (R Z2644 u83 83) u113 113),Z1187,Z1187⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2953 57),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨(R u120 (R u100 Z2056 100) 120),Z3318,(R u120 (R u100 Z2056 100) 120),(R u120 (R u100 Z2056 100) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2164,Z3447,(R u1 Z90 1)⟩,⟨(R u12 Z794 12),Z2413,(R u81 Z3984 81),(R u12 Z794 12)⟩,⟨(R (R Z1335 u82 82) u89 89),(R u120 Z2790 120),(R (R Z1335 u82 82) u89 89),(R (R Z1335 u82 82) u89 89)⟩,⟨(R u100 Z1799 100),(R u121 (R u91 Z3040 91) 121),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R Z270 u5 5),Z2220,Z3559,(R Z270 u5 5)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4039,(R (R Z962 u17 17) u27 27)⟩,⟨(R u21 Z1458 21),(R u120 Z2910 120),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u37 Z1909 37),(R (R Z3182 u64 64) u190 190),(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩,⟨⟨(R u12 Z475 12),(R u14 Z2333 14),Z3668,(R u12 Z475 12)⟩,⟨(R u21 Z1080 21),(R Z2588 u113 113),Z4133,(R u21 Z1080 21)⟩,⟨Z1553,(R u121 Z2931 121),Z1553,Z1553⟩,⟨(R u101 Z1996 101),Z3261,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z2369,Z3823,(R (R Z644 u5 5) u15 15)⟩,⟨Z1199,Z2651,Z1199,Z1199⟩,⟨Z1657,(R u121 Z2977 121),Z1657,Z1657⟩,⟨(R u57 Z2070 57),Z3323,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2168,Z3503,(R u1 Z103 1)⟩,⟨(R u79 Z812 79),(R u79 Z2417 79),(R u81 Z4000 81),(R u79 Z812 79)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2823,(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,⟨(R u100 Z1865 100),(R u57 Z3111 57),(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩,⟨⟨Z405,(R u100 Z2254 100),Z3613,Z405⟩,⟨Z1001,Z2485,Z4048,Z1001⟩,⟨Z1504,(R u57 Z2918 57),Z1504,Z1504⟩,⟨(R u101 Z1936 101),Z3207,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u12 Z516 12),Z2341,Z3694,(R u12 Z516 12)⟩,⟨(R u21 Z1085 21),(R (R Z2592 u82 82) u113 113),Z4146,(R u21 Z1085 21)⟩,⟨(R (R Z1579 u15 15) u27 27),(R u121 Z2940 121),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2026,Z3294,Z2026,Z2026⟩⟩,⟨⟨(R u14 Z690 14),Z2385,Z3866,(R u14 Z690 14)⟩,⟨(R u120 Z1227 120),(R u100 Z2676 100),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R (R Z1734 u33 33) u36 36),(R u121 Z2981 121),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R Z2086 u33 33),Z3351,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z2191 u44 44) u171 171),Z3521,(R u12 Z152 12)⟩,⟨Z896,Z2425,(R u81 Z4016 81),Z896⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),(R u120 Z2837 120),(R u91 (R (R Z1393 u83 83) u89 89) 91),(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩,⟨(R u100 Z1870 100),(R u121 Z3132 121),(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩,⟨⟨Z459,(R u37 Z2281 37),Z3641,Z459⟩,⟨(R (R Z1015 u28 28) u148 148),Z2541,Z4071,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1513,(R u57 Z2923 57),Z1513,Z1513⟩,⟨(R u37 Z1961 37),(R (R Z3232 u64 64) u191 191),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u12 Z566 12),(R u14 Z2345 14),Z3756,(R u12 Z566 12)⟩,⟨(R u21 Z1140 21),(R Z2616 u179 179),Z4167,(R u21 Z1140 21)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u60 (R u57 Z2949 57) 60),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2046,(R u120 Z3305 120),Z2046,Z2046⟩⟩,⟨⟨(R (R u14 Z697 14) u142 142),Z2394,Z3903,(R (R u14 Z697 14) u142 142)⟩,⟨(R u57 Z1254 57),(R u120 Z2686 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z1752 100),(R u60 (R u57 Z3002 57) 60),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2117,Z3373,Z2117,Z2117⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885730 ok1885730)
