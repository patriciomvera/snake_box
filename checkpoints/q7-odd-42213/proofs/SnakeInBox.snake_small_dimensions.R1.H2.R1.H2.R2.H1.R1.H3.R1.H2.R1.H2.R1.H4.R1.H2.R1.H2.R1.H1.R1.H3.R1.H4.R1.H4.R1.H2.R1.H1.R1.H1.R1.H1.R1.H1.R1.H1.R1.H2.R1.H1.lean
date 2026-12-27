import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1968621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (lf 2287540397372235497486) (lf 35738356211759) (lf 15101313232)) (node (node (lf 110511187370117) (lf 123155772080156) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 12027736550504854511622) (lf 132506789159081)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 4228243471) (lf 13893165199) (lf 9224480056518695862450)) (node (lf 118209782210711) (lf 1499191) (lf 119311441764553) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (lf 35736342749209) (lf 860289795624386718) (lf 130307766132901)) (node (node (lf 918828892453732493) (lf 1294366) (lf 918828892453732493) (lf 918828892453732493)) (lf 468396903785332744) (lf 468418346611163204) (lf 132507057627309)) (node (node (lf 117108525670547) (lf 1867876) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 123709085573265) (lf 16980598971)) (node (lf 972861642219094152) (lf 9076653868811560468630) (lf 6241869851) (lf 3162411))) (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (lf 55528357437477) (lf 1613893) (lf 131407143297191)) (node (node (lf 26939175837705) (lf 123157382692916) (lf 26939175837705) (lf 26939175837705)) (lf 385069) (lf 1794253) (lf 131407076245678)) (node (lf 1237015) (lf 132504104607913) (lf 14430134419) (lf 1024113)) (node (lf 120409073885339) (lf 4228358203) (lf 53332555702301) (lf 3326269))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 810742502202318980) (lf 117111478853765) (lf 62129454227497)) (node (node (lf 225194276496244755) (lf 123158187999296) (lf 225194276496244755) (lf 225194276496244755)) (lf 4094009357) (lf 1062963875027648652) (lf 8188084274)) (node (lf 47832446984199) (lf 837769598330101906) (lf 1761367) (lf 3350935)) (node (lf 51129237020685) (lf 68723570860085) (lf 123710025195735) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 87421577519247) (lf 34638307647519) (lf 6913040483)) (node (node (lf 7379454317793297612932) (lf 138548935098396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127004935774343) (lf 118210990497927) (lf 1080992018976014504)) (node (node (lf 29138736029701) (lf 1736788) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 1712209) (lf 16443547861)) (node (lf 7896026205551422750854) (lf 34088551858214) (lf 119311441666201) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (lf 18143888220177) (lf 35738221944865) (lf 9003074085041039229092)) (node (node (lf 25840603750407) (lf 117659019165736) (lf 25840603750407) (lf 25840603750407)) (lf 101716705222823) (lf 119311039013061) (lf 1135039063399170220)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446953) (lf 132506252353741) (lf 8389615677)) (node (lf 972878684850651272) (lf 106115288719529) (lf 549490837760466970) (lf 3309867))) (node (node (node (lf 13355786375) (lf 109960827043856) (lf 13355786375) (lf 13355786375)) (lf 55528894341157) (lf 46734143692805) (lf 9076843046387410583718)) (node (node (lf 2951695242168969052172) (lf 138550545711156) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1433773) (lf 5436448837) (lf 132507192107185)) (node (lf 17044108140551) (lf 1466419) (lf 51132995510293) (lf 925761)) (node (lf 837756402579759250) (lf 8254906427) (lf 105181121531399715726917660) (lf 3277119))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 1026919682631049348) (lf 1026937276964864197) (lf 7584161865)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 15906250925) (lf 5436465167) (lf 2007251)) (node (lf 100615582834835) (lf 33538661720085) (lf 5839044630) (lf 3178765)) (node (lf 86321998758028) (lf 35738221912093) (lf 123710025097375) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 999903581552459926) (lf 106115691405495) (lf 59930162520133)) (node (node (lf 24740957921293) (lf 100066161770526) (lf 24740957921293) (lf 24740957921293)) (lf 819750800968704134) (lf 127008023044231) (lf 13429734148748914294828)) (node (node (lf 46731190509573) (lf 125359358771296) (lf 46731190509573) (lf 46731190509573)) (lf 12819226767) (lf 62128917192777) (lf 16577781943)) (node (lf 18143619751945) (lf 105015777091751) (lf 123709622395033) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 53328528777233) (lf 292768064666468384) (lf 9003074085041038983332)) (node (node (lf 113809185431687) (lf 131952670539816) (lf 113809185431687) (lf 113809185431687)) (lf 101716168319113) (lf 8560262138234951729288) (lf 1648379043718676558)) (node (lf 99516339626117) (lf 132503030849705) (lf 123709085524113) (lf 68726792364093)) (node (lf 10404368998033204142098) (lf 106115288703129) (lf 53332555817045) (lf 3244337))) (node (node (node (lf 11208417415) (lf 131951059927056) (lf 11208417415) (lf 11208417415)) (lf 99517413531813) (lf 55530505150469) (lf 7047274597)) (node (node (lf 936845489248256140) (lf 116560447045686) (lf 936845489248256140) (lf 936845489248256140)) (lf 1417261) (lf 7315497029) (lf 1085498367919587536)) (node (lf 47830433718279) (lf 3959873587) (lf 50583239688212) (lf 3187075)) (node (lf 1286173) (lf 12819325083) (lf 53332690034719) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 1245208) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 30239321546759) (lf 1630279) (lf 128108608659657)) (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 7449862223) (lf 2023635)) (node (lf 100615582834823) (lf 32988905898004) (lf 135804653068439) (lf 3260687)) (node (lf 10537304204) (lf 68723570745373) (lf 53332690051105) (lf 3211601)))) (node (node (node (node (lf 4630618117) (lf 3195245) (lf 4630618117) (lf 4630618117)) (lf 18144022470681) (lf 106115691307167) (lf 486445941139456068)) (node (node (lf 86321394720901) (lf 123155906297886) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 1646665) (lf 132507057823949)) (node (node (lf 83418980840616371454885892) (lf 1835104) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 101553901350691461298487312) (lf 8389615675)) (node (lf 17593863929864) (lf 9076653869361651925158) (lf 1008925627905540248) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3178881) (lf 2617319431) (lf 2617319431)) (lf 87046201075363972919820312) (lf 12953567416) (lf 495453140528414790)) (node (node (lf 927837190414786694) (lf 105565196386356) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118009301034123428) (lf 745549) (lf 132507192058031)) (node (lf 6641530511650192507012) (lf 97318390276241) (lf 14430150867) (lf 16980590836)) (node (lf 87421711769747) (lf 833265998702641304) (lf 51133398294557) (lf 3178813))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 125906229469349) (lf 117111747322053) (lf 7047274569)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 15906513101) (lf 1085497268139327664)) (node (lf 47832446984211) (lf 12550840499) (lf 1098997070630109332) (lf 3260675)) (node (lf 33537319477269) (lf 1126004372998078618) (lf 52232909938719) (lf 3162439))) (node (node (node (lf 110511187370119) (lf 105563585773596) (lf 110511187370119) (lf 110511187370119)) (lf 56628540137479) (lf 47833655336967) (lf 128108608430249)) (node (node (lf 29138736029715) (lf 138551887888456) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 16040730831) (lf 2056371)) (node (lf 118208171532435) (lf 1098979476296319124) (lf 9076770979996205891734) (lf 3277077)) (node (lf 52231030448159) (lf 95509714830349899516968988) (lf 436900847076114464) (lf 3244381))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (lf 3468132018089646800910) (lf 35738356211743) (lf 123709958062288)) (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (lf 127005338443943) (lf 118211393167559) (lf 1080992019110461608)) (node (node (lf 15944596496389) (lf 126458065109076) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 16040845519) (lf 16980549861)) (node (lf 118209782145159) (lf 34638307680279) (lf 119311441764505) (lf 3178785))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (lf 53328528793625) (lf 1581121) (lf 128108474179749)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 468400752277372936) (lf 468414498119122952) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (lf 26941055115281) (lf 132505178595473) (lf 16846119099)) (node (lf 972878684850667668) (lf 106115288719541) (lf 8255168603) (lf 3195179))) (node (node (node (lf 9597689991) (lf 92368640737296) (lf 9597689991) (lf 9597689991)) (lf 29139809902597) (lf 46734412161093) (lf 9076870068535266394310)) (node (node (lf 26940249612297) (lf 125356405981236) (lf 26940249612297) (lf 26940249612297)) (lf 483373) (lf 1794255) (lf 1974385)) (node (lf 17044108140563) (lf 132503030800529) (lf 14698569875) (lf 1024097)) (node (lf 120407194820755) (lf 4094124083) (lf 68725718556749) (lf 3162431))) (node (node (node (lf 40133852209157) (lf 116558433779736) (lf 40133852209157) (lf 40133852209157)) (lf 1026919682631073957) (lf 125907571875973) (lf 7047258185)) (node (node (lf 10134659219) (lf 125357211287616) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 1695823) (lf 2023669)) (node (lf 84022336846697872777953286) (lf 1482805) (lf 52232641372183) (lf 3178761)) (node (lf 51131384569877) (lf 68723570860061) (lf 123710025195679) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (lf 105014032031895) (lf 11732417495893935570990) (lf 194620404039779)) (node (node (lf 7379454317793767399558) (lf 1277980) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 127005875364007) (lf 127007083520135) (lf 1941613)) (node (node (lf 46730922074117) (lf 125358687682646) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 53331750412361) (lf 16443547829)) (node (lf 1253401) (lf 34088551858198) (lf 123709622493385) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 35736342732825) (lf 4362575921) (lf 8707908163813707907236)) (node (node (lf 9961593105864873598982) (lf 123156577386536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 101716705222821) (lf 8560262142083443769540) (lf 1135037413527748780)) (node (node (lf 99516071190661) (lf 1966192) (lf 99516071190661) (lf 99516071190661)) (lf 62125695639569) (lf 123709085556881) (lf 68727731888189)) (node (lf 17044376608787) (lf 106115288719513) (lf 14967070875) (lf 3326251))) (node (node (node (lf 10134610055) (lf 116557896908816) (lf 10134610055) (lf 10134610055)) (lf 55528894275589) (lf 55530236715013) (lf 9076870068535266164902)) (node (node (lf 2951695242168969035784) (lf 1474612) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1532077) (lf 6241787981) (lf 132507191877809)) (node (lf 30238650343447) (lf 3691421747) (lf 6174711876) (lf 794689)) (node (lf 981886983952629915) (lf 3959840795) (lf 105181121517887267174711324) (lf 3326271))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 954875284611965060) (lf 7584161833)) (node (node (lf 10403111059) (lf 1572928) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 6375989319) (lf 2007219)) (node (lf 118207768879251) (lf 32988906012708) (lf 51682885550102) (lf 3244301)) (node (lf 10537353364) (lf 33538661785629) (lf 122610245099679) (lf 3293515)))) (node (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (lf 999903581552459918) (lf 106115691405471) (lf 59930162520101)) (node (node (lf 42333143965709) (lf 105563719991326) (lf 42333143965709) (lf 42333143965709)) (lf 1035923583082487942) (lf 963883583378350214) (lf 13429788193594314162220)) (node (node (lf 46732801187861) (lf 126458870415456) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 53331750363153) (lf 16577650871)) (node (lf 17593863946260) (lf 105015777091735) (lf 1008925627905638600) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3277179) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 53328528744465) (lf 106115691389105) (lf 1892455)) (node (node (lf 113810124972175) (lf 138549740404776) (lf 113810124972175) (lf 113810124972175)) (lf 128105521160357) (lf 8560262142083443769480) (lf 1648379043718479918)) (node (lf 117108525670533) (lf 106114751783057) (lf 132505178546321) (lf 563017030879117372)) (node (lf 10404369013426501156891) (lf 101716973658265) (lf 68725987057755) (lf 3260721))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (lf 95119098552453) (lf 55531042021381) (lf 57731273498697)) (node (node (lf 936845489248256136) (lf 123157516910646) (lf 936845489248256136) (lf 936845489248256136)) (lf 3288703013) (lf 5167947789) (lf 1085498367919587504)) (node (lf 47832447000599) (lf 3691405331) (lf 119311307415701) (lf 3195139)) (node (lf 33537051025429) (lf 16845889723) (lf 53332690001999) (lf 3260741))) (node (node (node (lf 92918464454791) (lf 86871887822876) (lf 92918464454791) (lf 92918464454791)) (lf 56628540153895) (lf 47834058006599) (lf 128108608659625)) (node (node (lf 7748434236364146507923) (lf 125357748158536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 6375989263) (lf 2023603)) (node (lf 118207768879239) (lf 101716973625493) (lf 9076798002144061571270) (lf 3326223)) (node (lf 1302559) (lf 95509714830349899919687708) (lf 6510338129) (lf 3244369)))) (node (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (lf 35736342749213) (lf 105015911309471) (lf 486445941139456036)) (node (node (lf 95118293082253) (lf 125354929586206) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 44535120453701) (lf 132507057823917)) (node (node (lf 99516071190675) (lf 126459138850916) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 123709085573321) (lf 8255135803)) (node (lf 119307280490633) (lf 9076653869361651925142) (lf 1794139) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3342721) (lf 4764803079) (lf 4764803079)) (lf 87046201075363972919820304) (lf 12953567408) (lf 495453140528414758)) (node (node (lf 927837191354318991) (lf 109963242962996) (lf 927837191354318991) (lf 927837191354318991)) (lf 8560081976655523119240) (lf 745551) (lf 132507191861423)) (node (lf 7822230220957885309074) (lf 132503030833321) (lf 14698586323) (lf 16980590828)) (node (lf 102815008792731) (lf 864792845495894168) (lf 53332555767885) (lf 3244349))) (node (node (node (lf 22541129293831) (lf 98966247473176) (lf 22541129293831) (lf 22541129293831)) (lf 125905424130181) (lf 125907840344261) (lf 7047274537)) (node (node (lf 1812111379) (lf 1490998) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 15906480325) (lf 1007715)) (node (lf 30238650327047) (lf 12148170899) (lf 9002984002601856041108) (lf 3285391)) (node (lf 51129505521685) (lf 35738222026805) (lf 52232641437727) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 109961632350236) (lf 92918464454789) (lf 92918464454789)) (lf 10846928735012546469894) (lf 56630687948871) (lf 132506789388489)) (node (node (lf 46730922074131) (lf 1638472) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 14027448463) (lf 1859795)) (node (lf 118209782145171) (lf 9002839869819446395028) (lf 9076798002144061472918) (lf 3277079)) (node (lf 34636696870935) (lf 1564735) (lf 123709958062288) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3244383) (lf 155655) (lf 155655)) (lf 3468267126628559306766) (lf 35738356146207) (lf 15101264080)) (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707719) (lf 127007486189767) (lf 1049465172316979368)) (node (node (lf 29139004497941) (lf 131955623329876) (lf 29139004497941) (lf 29139004497941)) (lf 4058562945784431820814) (lf 16040714383) (lf 16980549845)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 123709622509769) (lf 3211553))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 35736342749201) (lf 35738356162593) (lf 130307497435301)) (node (node (lf 1171471) (lf 109962437656616) (lf 1171471) (lf 1171471)) (lf 468400752277356552) (lf 468418346611163144) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 138553901154406) (lf 86321931657349) (lf 86321931657349)) (lf 62125695672361) (lf 123709085556937) (lf 2072701)) (node (lf 7969822186296669536392) (lf 101717107974313) (lf 6376087579) (lf 3244331))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 55528894308389) (lf 55530505183301) (lf 9076870068535266394278)) (node (node (lf 2951623176328392572936) (lf 126455917625396) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 483375) (lf 14631420108) (lf 7584194609)) (node (lf 30238247673875) (lf 132504104607889) (lf 981902380739747986) (lf 1024065)) (node (lf 120409073901723) (lf 8254890043) (lf 51132995575837) (lf 3211583))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 1026915284316102788) (lf 125908377247941) (lf 7047258153)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 3984766962290204639244) (lf 5436465223) (lf 2056437)) (node (lf 84023517438318590189256710) (lf 33538661834773) (lf 6308945990) (lf 3227913)) (node (lf 2213753419977885646860) (lf 35738221977645) (lf 123710025162959) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (lf 105014032031887) (lf 11732417495893935505438) (lf 15504023779)) (node (node (lf 7379454317793767399556) (lf 92369580261406) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 127005338427527) (lf 127008023109831) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 131955757547606) (lf 46732801155093) (lf 46732801155093)) (lf 11745419407) (lf 53331750412305) (lf 16443416757)) (node (lf 18143619768341) (lf 30239925518358) (lf 123709622493337) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3162491) (lf 11074183301) (lf 11074183301)) (lf 53328528777241) (lf 4362575905) (lf 9003056068993060733092)) (node (node (lf 87420906365063) (lf 125355600674856) (lf 87420906365063) (lf 87420906365063)) (lf 97318121808009) (lf 7969930299079227113608) (lf 1957999)) (node (node (lf 117108257235077) (lf 2064508) (lf 117108257235077) (lf 117108257235077)) (lf 91882494649641645491191824) (lf 132505178579089) (lf 8389501021)) (node (lf 32437673631771) (lf 101717107875993) (lf 14698569883) (lf 3178801))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 10773348923201055662084) (lf 55531042086981) (lf 9076870067985174806694)) (node (node (lf 792713258540826760) (lf 105565330604086) (lf 792713258540826760) (lf 792713258540826760)) (lf 1532079) (lf 7315529805) (lf 132507057856721)) (node (lf 47830836387863) (lf 3959857203) (lf 6174711828) (lf 1729450434148171840)) (node (lf 981886983818403986) (lf 8254873627) (lf 1826911) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 131951596797976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 30239724216359) (lf 1026932878649892996) (lf 7047028777)) (node (node (lf 14161207443) (lf 116561655005256) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 7449731143) (lf 2056439)) (node (lf 87421443301511) (lf 32988906012692) (lf 122610110881991) (lf 3211535)) (node (lf 10537353356) (lf 68723570810925) (lf 1843297) (lf 3342667)))) (node (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (lf 999903581552427150) (lf 106115691372719) (lf 55531981545509)) (node (node (lf 9887797121270329483268) (lf 109961766567966) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1384489) (lf 1035941177416278150) (lf 13429788191944442740780)) (node (node (lf 46732801122309) (lf 131956428636256) (lf 46732801122309) (lf 46732801122309)) (lf 16040452239) (lf 101553901350691461298487368) (lf 2056315)) (node (lf 13745371906056) (lf 101717107859607) (lf 1008925627905638552) (lf 3162407))) (node (node (node (lf 1105927) (lf 3309947) (lf 1105927) (lf 1105927)) (lf 53330676293657) (lf 106115624272048) (lf 61029808365639)) (node (node (lf 113811198828687) (lf 1376296) (lf 113811198828687) (lf 113811198828687)) (lf 128104447385737) (lf 8560262142083443753096) (lf 1648378493358686254)) (node (lf 117110136348821) (lf 132504104607919) (lf 132506252353681) (lf 139105000128748)) (node (lf 10404369013426366930962) (lf 106115288604825) (lf 53332555816989) (lf 3326257))) (node (node (node (lf 13356032135) (lf 1179664) (lf 13356032135) (lf 13356032135)) (lf 125905692598437) (lf 11953868503918762827780) (lf 57731273498665)) (node (node (lf 936845489248239752) (lf 125356540198966) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094042157) (lf 7315628109) (lf 1085498367919390896)) (node (lf 30238650327059) (lf 11289668611578937106450) (lf 1098997070630109380) (lf 3227907)) (node (lf 51129237069845) (lf 12550824091) (lf 53332690001951) (lf 3293509))) (node (node (node (lf 110510650499207) (lf 98966515908636) (lf 110510650499207) (lf 110510650499207)) (lf 56627600613383) (lf 56630151028807) (lf 132506789404873)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 14027448519) (lf 2056419)) (node (lf 118209782161559) (lf 828761849185206420) (lf 8191327264458147414166) (lf 3178773)) (node (lf 18144022454295) (lf 95509714830349899919622172) (lf 6510338081) (lf 3342673)))) (node (node (node (node (lf 4630683653) (lf 3260781) (lf 4630683653) (lf 4630683653)) (lf 53328528793629) (lf 105015642808479) (lf 468429893160960036)) (node (node (lf 112710479126669) (lf 126454441230366) (lf 112710479126669) (lf 112710479126669)) (lf 26940786647049) (lf 40136939708425) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 131956697071716) (lf 117108257235091) (lf 117108257235091)) (lf 26941189333009) (lf 132505178595529) (lf 1702428837122097210)) (node (lf 119309428007049) (lf 9076626847213796245654) (lf 6376104027) (lf 3309863))) (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 1351717) (lf 106115624272048) (lf 468430992672604198)) (node (node (lf 927837191354310790) (lf 116560312827956) (lf 927837191354310790) (lf 927837191354310790)) (lf 8560118005452542083208) (lf 181425459019852) (lf 131407143362735)) (node (lf 7822230218758660702340) (lf 106114751766673) (lf 14295916691) (lf 139105000128748)) (node (lf 120407194837147) (lf 864792845361676440) (lf 68725987057749) (lf 3277117))) (node (node (node (lf 22541666164743) (lf 100065759117336) (lf 22541666164743) (lf 22541666164743)) (lf 125906229502117) (lf 112713432342661) (lf 57731273269289)) (node (node (lf 3422724115) (lf 109964048269376) (lf 3422724115) (lf 3422724115)) (lf 3020201997) (lf 13758931085) (lf 1007667)) (node (lf 47830836371463) (lf 12550856883) (lf 1098995421161226388) (lf 3293443)) (node (lf 51131384602653) (lf 35738222026781) (lf 12913153249393756454942) (lf 3227975))) (node (node (node (lf 110510650499205) (lf 116558702215196) (lf 110510650499205) (lf 110510650499205)) (lf 10847144907794660253702) (lf 56630687883271) (lf 132506789388457)) (node (node (lf 29139004465171) (lf 117661971955796) (lf 29139004465171) (lf 29139004465171)) (lf 3154436111) (lf 14966972615) (lf 1859763)) (node (lf 100615985488007) (lf 1098977826827436180) (lf 9076798001593970114710) (lf 3244315)) (node (lf 34636696838159) (lf 35738356244535) (lf 123709958062288) (lf 3293533))))) (node (node (node (node (node (lf 141838207991812) (lf 3277151) (lf 141838207991812) (lf 141838207991812)) (lf 3468267126628559273998) (lf 34638576148511) (lf 1859683)) (node (node (lf 110512261243017) (lf 131951865233436) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 127008023060679) (lf 1080992019110232232)) (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 8781650092566125265038) (lf 16980549813)) (node (lf 7895918115861830975622) (lf 34638307581975) (lf 123709622509721) (lf 3244321))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (lf 53328528793617) (lf 4362592305) (lf 9003074085041039229124)) (node (node (lf 25840603766799) (lf 116559507521576) (lf 25840603766799) (lf 25840603766799)) (lf 92919941079177) (lf 468418346611146760) (lf 1080994217999302828)) (node (node (lf 99516339658901) (lf 1884262) (lf 99516339658901) (lf 99516339658901)) (lf 35737416572945) (lf 132505178579145) (lf 8389615709)) (node (lf 972878684850667656) (lf 101717107974297) (lf 8255135771) (lf 3260715))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (lf 55528088969221) (lf 55531042054213) (lf 8781695141208057757862)) (node (node (lf 2951695233922430500872) (lf 131953475846196) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 163831125229612) (lf 1679437) (lf 4169459615997977296944)) (node (lf 47830433718291) (lf 8855234388183685070992) (lf 1744981) (lf 925793)) (node (lf 120409073868947) (lf 4228341787) (lf 68725718556701) (lf 3244351))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 1026919682362613892) (lf 125908377182341) (lf 57731139051561)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 6376005711) (lf 2007267)) (node (lf 87421443301523) (lf 29140480991253) (lf 6308945942) (lf 3326217)) (node (lf 3394471143134332141580) (lf 35738221977629) (lf 123710025162911) (lf 3244363)))) (node (node (node (node (lf 9798992004) (lf 3195235) (lf 9798992004) (lf 9798992004)) (lf 122608365592719) (lf 11732412989545260630046) (lf 1876069)) (node (node (lf 1155085) (lf 98966650126366) (lf 1155085) (lf 1155085)) (lf 127005875298439) (lf 127007486173319) (lf 68726792429613)) (node (node (lf 29139004465157) (lf 1753174) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 53331750395921) (lf 16577781975)) (node (lf 13745439023113) (lf 34088551759894) (lf 119311307448473) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 35736342732817) (lf 4362477601) (lf 9003074083391570215076)) (node (node (lf 96216999387271) (lf 126455112319016) (lf 96216999387271) (lf 96216999387271)) (lf 128104984289445) (lf 8560226109437932765320) (lf 62129856897071)) (node (lf 117110136316053) (lf 106114751783081) (lf 132506252353737) (lf 8389369917)) (node (lf 50029859676187) (lf 106115288703145) (lf 1126021967331868826) (lf 3211569))) (node (node (node (lf 13355835527) (lf 125353990062096) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370608644) (lf 46734412128261) (lf 1908841)) (node (node (lf 7674638247921714299016) (lf 109963377180726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12483674284) (lf 6241755205) (lf 132507057660081)) (node (lf 30238247673863) (lf 3557187603) (lf 5704810516) (lf 3162371)) (node (lf 981886983952621714) (lf 4501284810151336230938) (lf 53332690034775) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 138548666662936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628003282983) (lf 1026937276964839556) (lf 132506789404901)) (node (node (lf 12013756563) (lf 117661166649416) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 5302181903) (lf 2023651)) (node (lf 100615985504407) (lf 29140413874196) (lf 119311441649815) (lf 3244303)) (node (lf 86321998758028) (lf 68723570810909) (lf 6510338141) (lf 3178833)))) (node (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (lf 8191210140077751713934) (lf 106115691372703) (lf 59930162274341)) (node (node (lf 9887797121271134789636) (lf 116558836432926) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786663461) (lf 1035945575865442438) (lf 139104396091621)) (node (node (lf 83417800140907063963435012) (lf 138553498501216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8781505959783715618958) (lf 101553901283135817486237712) (lf 8389615707)) (node (lf 17593863946248) (lf 7010591510958326464662) (lf 977398781112287384) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3342715) (lf 1543577607) (lf 1543577607)) (lf 87045020344130017658339344) (lf 106115624272048) (lf 56631493189671)) (node (node (lf 927828394321764486) (lf 100067638165556) (lf 927828394321764486) (lf 927828394321764486)) (lf 6789194545579406164104) (lf 647245) (lf 132507192058063)) (node (lf 117110136283269) (lf 106114751766697) (lf 8855378520966094717072) (lf 139105000128748)) (node (lf 10404369013426501148690) (lf 864792845495992488) (lf 68725718605909) (lf 3309875))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517145063557) (lf 11953940561512800755716) (lf 7584161895)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 3288702989) (lf 14027432133) (lf 1085498367650955440)) (node (lf 47830836371475) (lf 12282405043) (lf 972894631594852500) (lf 3252619)) (node (lf 51131384569883) (lf 16845856923) (lf 53332689936415) (lf 3342661))) (node (node (node (lf 92919001325703) (lf 100066027552796) (lf 92919001325703) (lf 92919001325703)) (lf 56628540203047) (lf 56630687899719) (lf 132506789404841)) (node (node (lf 15944596496403) (lf 131954818023496) (lf 15944596496403) (lf 15944596496403)) (lf 3288719375) (lf 14966989007) (lf 2056403)) (node (lf 100615985488019) (lf 1098979476296319140) (lf 9076798002144061571222) (lf 3227925)) (node (lf 52229017165847) (lf 95509714816837451367415836) (lf 6510321697) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (lf 18144022437905) (lf 864796144299262110) (lf 486445941139210276)) (node (node (lf 918828891648401540) (lf 138549069316126) (lf 918828891648401540) (lf 918828891648401540)) (lf 468400752277372964) (lf 44535120453641) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 132506252353743) (lf 16980599003)) (node (lf 828746454143238280) (lf 9076653869361651826838) (lf 8255152219) (lf 3326247))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 29140078370853) (lf 12953518256) (lf 495453140528185382)) (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 1695949) (lf 131957436039342)) (node (lf 7822230220957885309060) (lf 132504104607917) (lf 14698602707) (lf 16980541676)) (node (lf 120407060603027) (lf 1531963) (lf 53332555767837) (lf 3309885))) (node (node (node (lf 40134925950983) (lf 105563317338136) (lf 40134925950983) (lf 40134925950983)) (lf 125906229436549) (lf 125908377215173) (lf 7584161893)) (node (node (lf 3422740499) (lf 116561118134336) (lf 3422740499) (lf 3422740499)) (lf 7315234853) (lf 15906480269) (lf 811059)) (node (lf 47832447049751) (lf 12282388627) (lf 1098997070629994644) (lf 3326211)) (node (lf 33537050976269) (lf 33539064504349) (lf 12913148743045081579550) (lf 3260743))) (node (node (node (lf 92919001325701) (lf 117658213859356) (lf 92919001325701) (lf 92919001325701)) (lf 10847144912193109417990) (lf 12027736546106405347334) (lf 128108474212521)) (node (node (lf 46731190509587) (lf 123159530176596) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 16040714439) (lf 1728691)) (node (lf 118208171532423) (lf 1098979476296204436) (lf 123709622509781) (lf 3277083)) (node (lf 52228882882575) (lf 35738356244511) (lf 15101313240) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1592497c4770ac9 0xe7a498c47b0ba6 0xdfa1cbc3970de6 0xe6a1bac3750dd6) (w 0xbac0f4439f86ae 0x24d626e809e9267 0x1cee39f86e50e75 0x1cfe1a5810d06d9)) (q (w 0x64a49bc3b106f1 0x1b9c3184939821a 0xc5405c462b8c56 0x1bcc37e8644862b) (w 0x1bce0a981928c63 0x131405180b1019d 0x1a5c017846c8147 0x1c7c39a85550ab2))) (q (q (w 0x155a058c53b0e0a 0xe2a2abc55f0dd2 0x24ee0af855f8696 0xac61be82b106f1) (w 0x15d62ba86f10af5 0x156a2bdc5e50906 0x1e6a49ec13708c2 0x1064167479b904e)) (q (w 0x182431c44138826 0x250641887e4927f 0x20763fd88271039 0x15a4a1c52f0bf5) (w 0x121c32449458912 0x169c1e681b6928f 0x252624385788b4f 0x23824a5c4590aa9)))) (q (q (q (w 0x24624a6c8dd0b22 0x1dc24a7c8fb0b22 0xcdc167475b8eb6 0xc0417e83888ee3) (w 0x254e22c855692a3 0x18124aac341087d 0xd2c1b749578a5e 0x256e34b873a92b3)) (q (w 0x2576465812f1211 0x12f43d488090fd5 0xa141ce495f858e 0x258e1a0843692c3) (w 0x1ce24b2c25106e9 0x1d843d549678e0e 0x14e42ac47ab858e 0x25ae142839692d3))) (q (q (w 0xb3a4b6c6df0c39 0x1c142ac496f8e42 0x25ce17382ce92e3 0x15e24bac69d0e75) (w 0xe5a4bbc6ed0912 0x1a2c39d49798502 0x1bc437f839c92f7 0x25fe38f85ae92fb)) (q (w 0x1cd23d4c7a9058d 0x6fc2d749818dd6 0x1d2443641bf8a86 0x1a7c19d86d89307) (w 0xd5c3838378930b 0x5c40b4800e930f 0x1214477416991b6 0x2140d048ef891a))))) (q (q (q (q (w 0x49609281a89313 0x20f24c5c45f0c59 0x20ac3aa498d80d2 0x264600387a5131f) (w 0x189c31682ed0d51 0x1c4c787e69327 0xd2c1b5498f897a 0x265e41587e6932b)) (q (w 0x189a4ccc1bd0b5d 0xd2c1c4499b8d46 0x1d7e3b0875e933b 0x1c023b0c35b01e5) (w 0x91414f499f86ba 0xb3a330c6611343 0x1c7c38049a386ba 0x16fc089854c934b))) (q (q (w 0x26a62088438934f 0x26ae471844711b9 0xaa618382a90521 0x21d24d6c4470a95) (w 0x1d5400349af820e 0xc1c21b47558eae 0xc1c21d47578616 0x199c25149b18616)) (q (w 0x111c46149b380d6 0x111c46748c39176 0x268c1cd49b591aa 0xd5c1bb49a38516) (w 0x26e614182ce936f 0xb1a4ddc10d12b1 0x9744db49919322 0x1e963d282c6937b)))) (q (q (q (w 0x12f24dfc6df0711 0xca433047e78fce 0x22601180889383 0x24e24e1c10d06dd) (w 0x4344d749c58296 0xd860778360935f 0x210a4e3c34906f9 0x18a2421c06b00ce)) (q (w 0x52c1c749c98d4a 0x8d411688789397 0x1d443a78006939b 0x1d460a781968e9f) (w 0xe3a4e7c35d07b1 0xd2c1c649d18806 0x119e233862c93a7 0x275612286670541))) (q (q (w 0x27524ebc09b01a1 0x6f40f549d580d6 0xf5c1ea8700837b 0x276602c819e87af) (w 0x177c25e89411005 0x2e618680b89283 0x186a4edc0870351 0x277e1b789dd8dbe)) (q (w 0x278636b84d90da5 0xa8a4f1c30d0179 0xb9c13249e580d6 0xb9c1bb49e78262) (w 0x27a617487370df2 0x257a4f5c5c70a99 0x61a0d7c1ad035e 0x15ca0c3c00b0012)))))) (q (q (q (q (q (w 0x17842b949ed8bca 0x15042bc49ef8a7e 0x153a4f8c71302f6 0x19442449f3888e) (w 0x26ac2a749f580d6 0xd64132837693ef 0x1541ce49f98596 0x13fc35f49fb80a6)) (q (w 0x27fe306864493fb 0xb3a500c047034d 0x10fc19f83351352 0x280e29286049353) (w 0x10e421f833f0825 0x281e461854e940b 0x282628f85e50c05 0x492505c5e10bfd))) (q (q (w 0x5041ce4a0d8102 0x1cb430f4a0f84d6 0x69c01081a29423 0x10fc19e84129427) (w 0x1be41bc4a158872 0x285e2a780f50e72 0xf6250cc411059d 0x8c1ba4a1b8376)) (q (w 0x6ec0f54a1d8042 0x19b432d88f4943f 0x288e34b87369443 0x10fc4b9c30912e5) (w 0xde41bf8359144b 0x289e097855a86ff 0xdea514c4210869 0x289a515c6e70dfa)))) (q (q (q (w 0x1812516c70d0a72 0x1d7c0034a2f89b2 0x28c62f085748ebf 0x19bc519c70f0c91) (w 0x1a42534a358c1a 0x19ac332891c946f 0x28ee05680d29473 0x28f6385825f06f5)) (q (w 0xd5c1cf830b0739 0x28fe28f86d68617 0x1bb4390830b059d 0x2906304863a8617) (w 0x18f21cfc711073d 0xbb439d4a438c12 0x11c02680cc948b 0x1a6422d8626948f))) (q (q (w 0x292e08989ea9493 0x115c25e89970fa1 0x29363a4892a932f 0x293e3a287491251) (w 0x2946336866b11ed 0x294e44f815f11b1 0x18be39a86f50c5d 0x24b21bfc37f0871)) (q (w 0x111c48f4a558e82 0xbac1324a5791f2 0x141418a4a598052 0x24d60158934862b) (w 0x2e24f1c04d13c5 0x16142bd40b9809a 0xd861ea83608af7 0x24da516c5831459))))) (q (q (q (q (w 0x1c244c54937824e 0x272638189c89317 0x289a233c70908cd 0x57c4e84a278e1a) (w 0x18be381862e93a3 0x285a4d1c7111345 0x1d740034a178e0e 0x1d4e3a980068ebb)) (q (w 0xb1a003c759000d 0x1e8c16347598f42 0xb1e3d382c68f43 0x12f21aac7b706a9) (w 0x1f9425e47a38fc6 0x1ede3f484bc8f4f 0x12f23f1c7eb0979 0x204430544bd8fda))) (q (q (w 0x1fa640a860a8fcb 0x182a3f5c80f0c15 0x203430547ed9026 0x2036419871c8c17) (w 0x1c72407c8370e39 0x20b438e4811906a 0x1f0e41787c28e3b 0x1f623cac82f0f29)) (q (w 0x20bc40047d9905e 0x204e41788229003 0x1e8a3acc82f0eb1 0x20bc30547a3905e) (w 0x1c76417871c8c17 0x20623c5c8310f15 0x20c43a948159062 0x1e8641887a08ea7)))) (q (q (q (w 0x1faa3d3c8310f4d 0x20ac3b247eb9062 0x1dde41587768ecb 0x1e623c6c82b0f19) (w 0x20ac3e847999056 0x1f7641587dc8fa3 0x1e3a3f2c82b0fc9 0x209c3e9478f904e)) (q (w 0x1ece41387b28fa7 0x1a3efc8270fbd 0x209c1634007904e 0x1ede41387b6858f) (w 0x1ff23eac8090fa9 0x20243ae47fd9012 0x1f8e40487e28ebb 0x1dca3e5c7cd0f95))) (q (q (w 0x1f343c947738f9a 0x1e063e687808f27 0x1d9a3cfc7cd0f3d 0x1f343e047678f9a) (w 0x1ed63e687b48f83 0xe5a3e6c70713d1 0x130405848099346 0x28e00480a28163)) (q (w 0x187a40cc24513bd 0x25b41b54823848a 0x19944794827848a 0x57c1c5482b8cda) (w 0x1c44324482d8806 0x153a418c287105f 0x1a0425948338226 0x11dc46248358a5e))))))) (q (q (q (q (q (q (w 0x17643f148379176 0x111c47d496d8bb6 0x95c1bd49a39242 0x24aa12bc70706ae) (w 0x24824efc9210cbe 0x22524f4c8fb0cc6 0x23ca52dc89b0cc6 0x23b252ec65f0cd2)) (q (w 0x24b252fc9010cc6 0xcf450c4a618e8a 0x286621f84390666 0xe2a531c4410ab9) (w 0xb41bb4a658692 0x27e64fc835914cf 0x10e43e68309059e 0x7c23e6c37f087e))) (q (q (w 0x29ae1ba8a6994b2 0x1ce24eec9dd0715 0xba44b74a6d8dda 0x26424b7c73b0e72) (w 0x1f32537c26f04ea 0xbb413247cd8e0e 0x1be41bb8379005a 0xde2538c73b0e72)) (q (w 0xb3a4fcc35913f2 0x352539c33d0666 0x8f452c82a500b2 0x5143aa4a75852a) (w 0x1a9c37c873c94ef 0x296404d809d06fa 0x290204ec70703e2 0xd6450d4a7984e6)))) (q (q (q (w 0x29ee21d8a730e42 0x29f60cb83870545 0x266253fc145131d 0x266638f85eb0a7e) (w 0xd6c2a0817901e5 0x2112540c11f0372 0x29941be4a8394e6 0x1d7a532c0f5031a)) (q (w 0x42c07d8a85829e 0x64a543c199032e 0x1d7a544c14501f6 0x2a24543806100ba) (w 0x2a2e1a9838a950f 0x105c1cd4a8d828a 0x1c4c1ab83a30302 0x2a4613f829e951f))) (q (q (w 0x283e14f8a0f0325 0x2282549c01f0aa1 0x64a54ac8db082e 0x26da54bc0fb0286) (w 0x52c0c94a998746 0x2a7639087389537 0x1de254fc0ad001d 0x91c22a4aa1800e)) (q (w 0x283a551c6190c36 0x26dc1bc823d01ea 0x283e38983570746 0xdf4552c03108d9) (w 0x157437c858109b6 0x4d439c873b0ab2 0x64a553c5390e0e 0x1562554c14501ee))))) (q (q (q (q (w 0x129a555c707026a 0xe32556c06b088e 0x1f406a4aaf84e2 0xe8c21a40998132) (w 0x276098809c9563 0x2ace056809b0199 0x2ac255ac3a30735 0x5240cb4ab1882e)) (q (w 0x53c53b4ab780ba 0x2ae60a5838a94ef 0x2aa40cb81031509 0x8240f44a858332) (w 0x42c07d875483d3 0x103416387c88413 0x9fa55ec3c11577 0xfec21d4abf8c12))) (q (q (w 0x1374015846c9583 0x1c3409a81f10aba 0x2b162c085589587 0x21e446e8ac7826a) (w 0x1e42564c5390e1a 0x2b361278acb8eba 0x291a49ec70d1279 0x2b40bf89450136)) (q (w 0x29ec007841300ea 0x24ac42a85330132 0x26c2094a7b9502 0x5fc4a28a47042a) (w 0x2740078075015a 0x263a04eca8110a2 0xd5c1dd4a478292 0xa821ddc37506fa)))) (q (q (q (w 0x2b3e02e8197007a 0x1eba568ca8f113d 0x2b4e1968693102a 0x1a4a56ac2d9099a) (w 0xa8256bc7a3102e 0x11541798ad980c2 0x207c3da87d5065a 0x185c26886931042)) (q (w 0x2a9c44b4adb85b2 0x2b7e209843a95bb 0x27656e809d0d3e 0x212c209820f13ad) (w 0x83e56e8aa70876 0x1eb256ec2d915ad 0x187a570c32d0eb2 0x1e8c3f74ae3803a))) (q (q (w 0x1b7c14b838895cb 0x1a4a573c6190c3e 0x1d7c3eb4ae985b2 0xde2575c01d08aa) (w 0x222a576c3570746 0x2a1429c85811556 0x2a1634988211212 0x2aae29c85810aed)) (q (w 0x2bbe0cb829b0719 0x187c578c01d0331 0x53c3a9824700c2 0x8f44e34af3828a) (w 0x2bde30d86e115eb 0x3a57cc6df0c79 0x250257dc18302f6 0xe8c46d4a47948e)))))) (q (q (q (q (q (w 0x2bfe54a843515fb 0x2c0617a82f3071d 0x145a581c2f50711 0x11342a54b05935a) (w 0x5241238754960f 0x1ac0cb82a10286 0x1e8c3f387ef0a2e 0x2a8655081189613)) (q (w 0x23ec493870f1555 0xa8455f861c9557 0x23ac54788a0957f 0xfc31e4b0b91b6) (w 0xbe41798a40961b 0x1d4c0a78aee961f 0xcb457087af06a2 0x23ec53d888a9623))) (q (q (w 0x1c1c1be4a7b925a 0x18408581989627 0x2c5e304861a962b 0x41c53dca7b1141) (w 0x152c22388eb0a9a 0x2c1c25e4b198632 0x153407d875f1637 0xdd258ecab7162a)) (q (w 0xa5c58b4b1f8746 0x1acc25c8a4115d2 0x18e2590cb0f0bbe 0x2c842758b2389e2) (w 0x1eb440a88011026 0x1824587832d0f5e 0x91c228861c964b 0x177c40289410eaa)))) (q (q (q (w 0x25065748ae6900b 0xe240a786df1009 0xbd41798a8d071e 0x177c40387b3065a) (w 0x2bbc5748af28f67 0x2b843d78351102a 0x2a8a402c4b9065a 0x20842408ae9094a)) (q (w 0x91c3af87d70fc2 0x1ac56d4aa3853a 0x2bce30d861d0542 0xe240a786df1546) (w 0xbd41798a8d071e 0x2c943d984b9100a 0x6642528aea8f67 0x1d4c12380610c3e))) (q (q (w 0x2bbc574814f028a 0x2b843d78351102a 0x20844a04805865a 0x664252875f15d6) (w 0x2bcc546829d048e 0xe3c1c4814f0dbe 0x13ac40282f505e6 0x1ece58587b3096e)) (q (w 0x664402c06b08a9 0x20563af8aa10fae 0x20524a0c06115e1 0x250425c85a503ce) (w 0x79c25b88148b4b 0x1df42d281b70bbe 0x25043af87551016 0x187c36f8aef028a))))) (q (q (q (q (w 0xb545858acf0c36 0xb0c16c82d705a6 0xb5e1b18b190f66 0x6640cb80d90ebd) (w 0x20122d2c29d048e 0x169430f82a11282 0x1f443da832d05e6 0x1ece56b87e7097a)) (q (w 0x3d43dacb1f11b5 0x201611e829d0332 0x24b440ac70715d9 0x2a8e0c980f511b6) (w 0x1e540308451157d 0xcb43d787ad0ea6 0x2aae555890888a3 0xbcc58782a100d6))) (q (q (w 0x2a8c0a0814308a2 0x114655b87b3100a 0x20541bb802d04c9 0xd5c1d1892d0e0e) (w 0x23ac22882d111b6 0x2b6c30d4451852a 0x1b7c035829d0c3a 0x11440a58aef032e)) (q (w 0xb5c2e885d7163a 0x1d0c2e685f30bea 0x2c3216bc7470e96 0x25c0624451807a) (w 0x177c05584b90f67 0x12dc27987b2900b 0x202c3b5876f100a 0x2c540838a870eaa)))) (q (q (q (w 0x65c0a2814f0332 0x2ac06247b380ca 0x201c3a9875b002e 0x1294555475b9006) (w 0x20943f08b210902 0x17343aa875f1036 0x2082402c31d0eb6 0x31434980ab0ee6)) (q (w 0x91c00e80170c3e 0x1d6c2ef84b9100a 0x2aaa2efc31d0646 0x13ac27884a514f2) (w 0x53c0a287b30bbe 0x2c2c0cb81990282 0xc7419180650b9a 0x50c5838a468bbf))) (q (q (w 0x1d6e0328197162a 0x5c5508093148d 0x6640ff8143018a 0xd8c3ad8ab7032e) (w 0x17442eb85df00ca 0x17d42f982d70bbe 0x5e3a1874b0e8e 0x24b4049caa71115)) (q (w 0x10344ee41ff9212 0xcb416182d905a6 0xb5e58087c70f62 0x7fa104c2090a99) (w 0x1f0c3d641ff845a 0xb4c1a8832d081a 0x9c41c782a1071a 0xb5c2a682090322)))))))) (q (q (q (q (q (q (q (w 0x6342a641919602 0x64611981ff0322 0xa7436f8ad50c35 0x7fe0cb8aef1602) (w 0x2ba2104c4c908a9 0x1f5c104861f099a 0x8263aa875f1036 0xb5e0358061053a)) (q (w 0xe22266c7431259 0x1ec419682f5138e 0xb4c14b82470eaa 0x2b7c45045d1847a) (w 0x2c442f9c2d10bbf 0xbcc56a861f1282 0x24b438385d10542 0x5140a7831911d6))) (q (q (w 0x3d43a5874303fe 0x53c58c82d70332 0x1d0c0c881ff028a 0x1c6c57b45d18e96) (w 0x24b438387e70f4a 0x121c519475b8c2a 0x24ac47d89270cea 0x186c13586070ee7)) (q (w 0x10323adc75b0542 0x29e43ad47ad8792 0x20a457486b30a96 0x2c5454387551042) (w 0x3d40cb8145029e 0x182430c475b8332 0x201654288fa8f67 0x12f43d283c70b51)))) (q (q (q (w 0x91c2d286db0eaa 0x201430f8ae70c32 0x5143ad8aeb125a 0x143c0cb8199029e) (w 0xc8c18e85130a1a 0x6442fc85d100ca 0x6463a1874b1616 0x13a420581b50409)) (q (w 0xcb428b82c30976 0x14362a584c9088e 0x6d425d84b91609 0xb1417a82f7040a) (w 0x1df43d887f30a1a 0x3ec08387550f8e 0x143658a8ab70a9a 0x64c0cc814305ad))) (q (q (w 0x1ac15042d7956e 0xb4c58b820904fe 0x1d4c3d88797065a 0x2b8a104cad50eaa) (w 0x16a4584450f848e 0x186c30f86db0992 0x80c14e829b09d2 0x82406d8143032e)) (q (w 0x2b5416b850f156e 0x1d3c2d28ad881b7 0x23a2104c8171042 0x236c1ab8b1f1626) (w 0x3d40c782a1047a 0xbcc17b820705ae 0x17e428680db05ea 0x1c1c4db40db8446))))) (q (q (q (q (w 0x23ac49682d78746 0x14361d188ea89d3 0xa8228bc357073a 0x13a411e851704d6) (w 0x236c38981970282 0x36e06d80650446 0x65c2fc806503fd 0x64411180db0296)) (q (w 0x1d1c3a58743002e 0x133c26a861e802f 0x3ec07b85ca81b7 0x1f9c3db87550ff6) (w 0x7fe04d82ce8323 0x224a2d2c2d915a5 0x14e456245d18746 0x250453f8aee8eb7))) (q (q (w 0x2b7430d861f0dbe 0x25a3d8cacf01b6 0x1a7c209480583c2 0x250637c8738902f) (w 0x20824e3c70706fa 0x4624eecae90f56 0x201208cc5b10b6a 0x2c443aa80c50ed6)) (q (w 0x65c0cc80d9029e 0x20162a48aea818b 0x237a519c5f7002d 0x13a446d4a479592) (w 0xbd417b820689d3 0x2a1626a861894ff 0x12f42dd85c11541 0x1d7c00387790232)))) (q (q (q (w 0x65c0cc8145029e 0x1de64e3892c8233 0x8f414e819901ea 0x2a9e38689069547) (w 0x2aae523881515da 0x2aaa55fc5b10b6a 0x2afc0c885bb0b82 0x1ac030805d01ea)) (q (w 0x2b42555c1970326 0x172a562c8eb102a 0x115407b87d10ff2 0x187a07bc549100a) (w 0x1d6a22aca7f0b4a 0x3dc22a45a58e1a 0x3d425b84bb158a 0x1ac030805d00ca))) (q (q (w 0x236c0cb81931556 0x23ac54a8ab481ef 0x10fa22ac3570e26 0x16d455f8a4706e6) (w 0xe8c21f475b8b62 0x12f42dd85c1148e 0x1ac030875f0eb6 0x115455b81430542)) (q (w 0x14cc067475b8282 0x19449588fb10aa 0x278c150805900d6 0x9ac18c875b09c6) (w 0x7cc38984e90a2e 0x296446d814108aa 0x2a8c14a80f709d2 0x201430e40cf8bde)))))) (q (q (q (q (q (w 0x64c36f835300d6 0x36c5678aef032e 0xf3c3e083f881ef 0xb6457489dd1042) (w 0x143c08185a10b3e 0x66406d81190f62 0xa841c2838705e6 0x17cc062411981ee)) (q (w 0x201428584a509de 0x1d5440d8ae90c3e 0x51406d8acf0632 0xbcc0cc80f70296) (w 0x20742e540c58542 0x2c54287810315d2 0x66408c84bb018a 0x31647580db06c6))) (q (q (w 0xbd420682c31621 0x2ba430d86df0712 0xa6c00382090f92 0x52c062806100ca) (w 0x2b3c06d80f7028a 0x5c5198aa3019e 0x121c32140178e8e 0x33e3048450818b)) (q (w 0x79207bc5390ab9 0x1d2c00b410387ba 0x46603584a4802f 0x2b1a104c68f0c3d) (w 0x2ad214dc70d0a72 0x364550445586ae 0x145e018800e89d3 0x225444b829b10e5)))) (q (q (q (w 0x23442d288ce8537 0x144e28984a68b4b 0xe8200bc743002d 0x1743a845cb8516) (w 0x1d4600d82a08be7 0x3da00bc0171241 0x184152475b8882 0x16044a447b1848e)) (q (w 0xf427447d18a72 0x13a615181970332 0x21dc46881350b49 0x20763838aa68b4b) (w 0x21de4838137001d 0x1d0c475881d141d 0x225e3a5801711b6 0x14e42ac85811585))) (q (q (w 0x12bc26e846e93bb 0x19d424381f10132 0x212c4818533068a 0x9cc4ee890511da) (w 0x3d45508353071a 0x278e2f983630326 0x2772507ca81153d 0x83c04e49dd826a)) (q (w 0x241c29983450e76 0x277448288ed1096 0x207414a89e30296 0x48c051800e813b) (w 0x252c2ac869f0e3e 0x14e439d8739127a 0x22242c08533068a 0x221c43d883f10fa))))) (q (q (q (q (w 0x1ac0328a47013a 0x1ec41b184e900b2 0x17ac449409d903a 0x13140a0814b0aea) (w 0x48c00781930912 0x24f44a5855901ea 0x1d6a107c5390b02 0x142c0cc84a701ea)) (q (w 0x138c10788dd00d6 0x17cc46f87550fce 0x160447d420f903a 0x14e440e84e98ab2) (w 0x14cc1a28a3a8eb7 0x24a44298877113e 0x14cc1a280a290ef 0x2154007871f0d3e))) (q (q (w 0x21dc39c873b1256 0x23ec2c0855508b2 0x4dc0918539103a 0x3d40c9814b0eb6) (w 0x16403580650eb6 0x1202051c20f1212 0x129c251820f8a16 0x9cc07b875b0882)) (q (w 0x28c0cc82a301ea 0x2aa43a987db1212 0x2740e885b50b82 0x17cc3d88743103a) (w 0x1d2c00b8747112e 0x10ec18882ce813b 0xd14390869f01a6 0x259c39d80a38a66)))) (q (q (q (w 0x235c46c88cf108a 0x105420881fe8903 0x14cc1a2843501aa 0x24a444488f910a6) (w 0xb4522826483ff 0x7fc285c81505ae 0x1ac03284810746 0x23620ffc29500b2)) (q (w 0xa92240cb1f138e 0x66407a8481047a 0x5c3a388eb03fe 0x2742df85bd0e96) (w 0xb3c057800e8b6b 0x227a057c35906b6 0x64c007814b015a 0x2bc1be80f5023e))) (q (q (w 0x29d406980d50136 0x214c29983450132 0x19402c89291112 0x47e53489c6815f) (w 0x29ec19ac335059d 0x1cec4b3869f0e42 0x3d40c9814b1256 0x2bc0328295023e)) (q (w 0x1706445806b11f6 0x80c10383c70369 0x283c44f814b0bae 0xd1404c80d3014a) (w 0x23e442987e70a66 0x170438389291112 0x1d5402c806b00ca 0x2c5454480070efe))))))) (q (q (q (q (q (q (w 0xf3c3d240a58be6 0xfe434986190db6 0x90413683850362 0xa94151814b0a92) (w 0x29453e81970332 0x1d543bf87bd1036 0x2c5454488eb000e 0x16fc2d885b50be6)) (q (w 0x1d2c04e85bd0b76 0x27600b874706c6 0xd1404c8a0f01a5 0x212c04cc8ed0a66) (w 0x2a7a052c9dd120a 0x24f42ac80d30246 0x160429983450a72 0x221c43d883f10fa))) (q (q (w 0x26443e40a5814a 0x29438689051096 0x164035829b0133 0x1d403e800e814b) (w 0x2774540884b11da 0x80e091800e8363 0x1f403a85390ab2 0x21ec41f887d0b02)) (q (w 0x19d44a341b18362 0x1c3448288ed1206 0x9cc0d886e30dce 0xa6c54780990b4a) (w 0x29a41dd409984d6 0x34c183896e8363 0x5fc03a8533128a 0x6c4098800f015a)))) (q (q (q (w 0x23a446e8a810e0e 0x27344738893108e 0x8cc11182350316 0x2762fb809c80eb) (w 0x2b61d080550af9 0x23aa069c09503cd 0x1d0c40e41b18e96 0xa6e11e861e840f)) (q (w 0x3a183c53909d1 0x1604496873912ee 0x64c0a0853911f6 0xc1c091813701ea) (w 0x1de2183c9090e86 0x3d415283bb847a 0x1ac3a183f98332 0x81e1038017060e))) (q (q (w 0x23a2183c4c90a95 0x24aa274c74b0e86 0x1ce439d88550146 0x1640ff88fb015e) (w 0x41c2a640a380ca 0x24b2051c3f90146 0x1d1c3a180a30e0e 0x6c4103809d002e)) (q (w 0x1f84139820e8147 0x2a1c1518aad0946 0x8f43a184810be6 0x111c0cc82a501ea) (w 0x81c0d880a300d6 0x26415140a3802e 0x211204cca47014a 0x2b0a052c8d7068a))))) (q (q (q (q (w 0x2be48388890a72 0x1d0c05780931211 0x5c3a380990932 0x8cc1118235045a) (w 0x1d0c03a40178146 0x24aa03ac9ad052a 0x29ec049c855068a 0x8cc111822d0e86)) (q (w 0x28c00b89ad00ea 0xe3200bc09d0e8e 0x5c49040758296 0x10ec40b86d8802f) (w 0x5c33289208133 0xc6c19087a8802f 0x1ae41458644813b 0x5e00b890e8147))) (q (q (w 0x1c4c24481830af1 0x7fe0e985a8815f 0x1872103c7210e79 0x9cc150420f8c12) (w 0x12061a2843a87f3 0x2661a285330131 0x192a2d2c1230ab1 0xcfc19a45b58d72)) (q (w 0x170624184c4866b 0x1924321830f0521 0x12cc01284aa8baf 0x11be23784aa804b) (w 0x12b2259ca6706f1 0x1504007475b808a 0x296437f837c8ef3 0x144e03385128f63)))) (q (q (q (w 0xe2240bc4db08d9 0xe32425c40104ee 0x1e943ae8a7704f2 0x42c2a842798f52) (w 0x3ac0e7487788a6 0x1c3bd8162839f 0x225e09383789127 0x17a4482c51b0c05)) (q (w 0x24f627e84969253 0x2516040812b0351 0x22ca1bfc70706fd 0x111c25148b38e8a) (w 0x1a6436c494788ee 0x22b432f88b092ef 0x5d44be8578939b 0x15dc27e849492fb))) (q (q (w 0x57c2b349dd8af2 0x229432c88ae93c7 0x68c02281a8915f 0x28ae515862c941f) (w 0x28ce3a787cf08ad 0xde251dc53b0ab9 0x9743144a458e1a 0x19a44584a478d36)) (q (w 0x129c07a89d894cf 0x183431449d98a9e 0x29d629c857894d3 0x1d7a149c0510525) (w 0x159c53dc14702a2 0x14e42aa4a7d897a 0x162c22f855494ff 0x25a62bf89689503)))))) (q (q (q (q (q (w 0x2412543c96f087d 0x16742a649058bca 0x2a3e0a985689513 0x25ca54fc3af12a9) (w 0x25ce21f843907a2 0x2a8e2aa802f0ab1 0x145a092c07f0249 0xd6e1ba837906b6)) (q (w 0x153a553c1050325 0x1c1439c4aa9821a 0x4cc23085569557 0x15dc37185588267) (w 0x2ade29a8600956b 0x31255fc4850c85 0xec421c40c58e1e 0x25ce4b98374958b))) (q (q (w 0x15e2563c11306d9 0x17343004ac98e1e 0x2b462848600959f 0xdd24a4c70f1291) (w 0x1572569c259075e 0x16042584ad58c4a 0x96012846e95b3 0x10f2237c34b1571)) (q (w 0x14c2bb4adb87f6 0x136c3534add8ae6 0x2b9e34b862895c7 0x11b2575c0510af1) (w 0x65a577c6970d3a 0xed415f4af180ce 0x1c144a54af380ee 0x156257bc5390b02)))) (q (q (q (w 0x14e42c187050252 0x2c261d8837e960b 0x1cea511c7031445 0xd2c3704a2f945e) (w 0x2c361a5836c9617 0x2552588c3410db1 0x1a5c1034b13876a 0x2c7607a81a09633)) (q (w 0x25fa58fc60d0c59 0x2b74007497f8bc2 0x155437b87349643 0x1c1426b84d9164b) (w 0x1c3c243864a964f 0x2cae2a089489653 0x1b4a596c1270345 0x1b4a597c6d909f2))) (q (q (w 0xa543424b318d76 0x2cce09381ea8d0b 0xa8a22fc45f14fd 0x14fc2bb4a7f84d6) (w 0x2cde29784b4966b 0x5c459cc079034d 0x2cf638983a09677 0x1aca59fc3ab1351)) (q (w 0x9ac31e4b4185fe 0x2d1638285549687 0x25f25a3c2870739 0x11e38980470092) (w 0x25f61ab870b06f5 0x9825a4c087034d 0x9644be4b4b85d6 0x1f4256497d874a))))) (q (q (q (q (w 0x15dc248877880fb 0x26422bac70f0aea 0x212c1c683fd01b2 0xd641bb47798712) (w 0xcbc3b8484b84b2 0x2d3638883988ee3 0x1914323870f0925 0x13542ce84bc969f)) (q (w 0x1f4638787d096a3 0x9824cfc711133d 0xbfc13d4b538062 0x20c213dc6390c7a) (w 0x81c1674b558c1a 0x40408a875e840f 0x25fe29f897e96af 0x2d6632c86691245))) (q (q (w 0x2a9a5adc1530acd 0x5bc05b4b5d8432 0x2e41d583970096 0x2de384845e8097) (w 0x67c0d180850b25 0xd3c00f8892810b 0x15241b683710696 0x2d563398b5488bf)) (q (w 0x1e340b08aaf0499 0x2abe3d487a50eba 0x5841c680410ad1 0x2d86272847e96bf) (w 0x95a4b0c18312c1 0x12d212bc3a50256 0xa2c4ff44b58a66 0x11e02381a68a67)))) (q (q (q (w 0x27224ffc5350c09 0x136c2354b6384ba 0xa0e14185b496cb 0x2d3a2dac1410af9) (w 0x212a5a7c64709ea 0x662425c3af0e16 0x13fc2494b678452 0x1dc0cf4b698c8a)) (q (w 0xc6421d4b6b82e2 0x2da65b4883096db 0x14bc5b7c58b0c09 0x255e2c8895696e3) (w 0x1a9a5b9c3ab0871 0x276a5bac4df05de 0x21c2c949db8b22 0x15725bbc1a3033e))) (q (q (w 0xed421c4b798dee 0x2df604381a096f7 0x2dfe2ff84f70c09 0x14ca5c0c71f0e71) (w 0x1fc0d445338e22 0x5ac5954b83876a 0x1b6427c86c09657 0x14a436c4b858da6)) (q (w 0xc6421f4b878d3a 0x25262c489489713 0x18125c5c5350c05 0x160405b4b8d8a52) (w 0x2cae2c48b2a816f 0x33a521c6511485 0x1c2c4de40cf8ca2 0x2a063848a80937b))))))))) (q (q (q (q (q (q (q (q (w 0x258258cc7031631 0x19dc14149618e26 0x2dae1d68b6a8507 0x169258bc651162d) (w 0x161448245a58e1a 0x2e3e1d189a8920b 0x29c2556c6671559 0x19541074a718e0e)) (q (w 0x22c004808c9723 0x4ec005813e8117 0x191c377864a811b 0x4fe32a8a788277) (w 0x2c1a2d2c53d0b49 0x132c18346478b86 0x16c42dd84bc860f 0x1824122861c8c97))) (q (q (w 0x271c37b8ad48ddf 0x4d453cc7390e76 0x1b5c35d84c495ab 0x11b415982ab0952) (w 0xc426d82650d4e 0x15642ae8379059e 0x1be4390871f05da 0x259c4e3873b0dee)) (q (w 0x22ba155c705026a 0x263443042b39442 0x25ec41144a993ea 0x7c24c6c663115f) (w 0x2e5639d8b9396ea 0xf0406c84511321 0xa7c1b7836b05ea 0x9cc1a5899d071a)))) (q (q (q (w 0xa7c16a836a9323 0x2646139834b1322 0xd2c4c8801306dd 0x182413986550542) (w 0x1e9434686b28cab 0x92c1b74991904a 0x2e5e38f89668497 0x18125ccc4db0e75)) (q (w 0x14bc2cb4b9b8a62 0xe225cec5ff0c02 0x18ea5cfc3c10786 0xbe417a89bf937e) (w 0x182423b863885f3 0x2e8e0a981949743 0x1cea5d2ca551255 0x162c2fd4ba78d3e))) (q (q (w 0xecc44b4ba98a5e 0x2eae511892a912f 0x5ac0074bad8e8e 0x199445a4baf82e6) (w 0x2ece3a3892a9763 0x15940a3847b131d 0x200c2ee4bb58ace 0x11dc2b44bb78f4e)) (q (w 0x80e09b82029773 0x12f45ddc5b70a95 0x5641a9838c977b 0x2f0617f86b4977f) (w 0x2f0e3a78775022d 0x11cc2b284e70949 0x2f1e169824e978b 0x2f2619283230a31))))) (q (q (q (q (w 0x42c08680fb1599 0xa8c150819505a6 0x46c0d14acd80d6 0x4bc522416b82d6) (w 0x2f2e2c681a8948b 0x243a5e6c3411749 0x23da5e7c8a10baa 0x297652e891d0cc6)) (q (w 0x54c0ac81611785 0x2f4e294860097a3 0x20625eac57f1689 0x5e42ba4bd7821a) (w 0x27ba005c00b0bce 0x1f24f7c70f090e 0x17642b3407d88c2 0x1f8423f4bd9829a))) (q (q (w 0xec0858bdb8ebe 0x2f7654b81970326 0x1d4c085844f0a9d 0x10423f87db0f4e) (w 0x2f740fc838f151a 0x5342b385d9151e 0x1b9c37d855c889f 0x534110819697bb)) (q (w 0x1d743ce827c97bf 0xa1c339864497c3 0x13443494be38c1a 0x91430486ef0c36) (w 0x1be4140839c8ddf 0x81e39e82070dda 0x932140c74f0ec5 0x5ec2bb4acb9596)))) (q (q (q (w 0x1b625f2c5410e26 0x9141b74be78d2e 0x260637c898097d3 0x21ca5f5c2191389) (w 0x1812439c21f0452 0xbbc0f84bed8b0e 0x3c42d681cc85df 0x5d41d5839a839b)) (q (w 0x10ea378c6ff0de2 0xec44a24bef85d2 0x11e45ab87e897e3 0x5340c94bf388ee) (w 0xe944db42218442 0xa242488648936f 0x3645e14bf58e1e 0x174c2e787e697ef))) (q (q (w 0x2b1e1f38ac697f3 0x2fee3a4874111d1 0x44407f8443131d 0x11e423989eb0a96) (w 0x2d1e3888b4697fb 0x1184096858f0aad 0x155c01084ac8b1f 0x54c1c54bff88c2)) (q (w 0x1c445f14c018696 0x301602484929807 0xde41ad86ff144d 0xd6e386812f141e) (w 0x289e3f387dd08fd 0x301e1a582730711 0x64a4e5c2731395 0x87c0cb4c0981ea)))))) (q (q (q (q (q (w 0x303608681949817 0xe6a607c2730545 0x189a149c3990526 0x3a5a9c62916a6) (w 0x1445004c11823a 0xbc072800e9403 0x16e42e287e681cb 0x2f5629c8bd49827)) (q (w 0x305638285391545 0x21c2c8816f034d 0x290c2b1838e982f 0xb6c171861a9833) (w 0x307637583989837 0xa9260fc41f0741 0xa040374c218486 0x11f40b085688503))) (q (q (w 0x9cc57c83889847 0x9cc60c8b5a95f3 0x15340a08b1c9833 0x1ac1524b1d8ace) (w 0x309e537829e984b 0x20a202ac05515d5 0xdaa3d5c6b30f56 0x13c24a4aeb848a)) (q (w 0x30ae08689f29853 0x2eea616c4170875 0xc841524bbb888e 0x2b9428c4c2f8482) (w 0x158c0a9827a95cb 0x652618c609019e 0x1872619c14701f6 0x290a61ac24708a6)))) (q (q (q (w 0x129a13ac27508fa 0x14c42fe4c3780d6 0x1e9413887548bfb 0x30ee02984929873) (w 0x2a3a21ec3a90879 0x1043af4c3d8076 0x6ce1e381b2987f 0x1b52620c3ab087d)) (q (w 0x1b6c31d4c438a6a 0xbec181863a988b 0x267414b836a988f 0x1740a881949893) (w 0x313602082a29897 0x2fda627c47f0076 0x31462b38565007e 0x15a2629ca330a95))) (q (q (w 0x315653d875f08fa 0x12f422b859d0a95 0xf2c2d44c578fae 0x1864370880518b3) (w 0x18245da86930e36 0x3ec0858c551042 0x1134542854a900b 0xa8c4028a6e950b)) (q (w 0x42c2b3818f185e 0x14bc300480581f6 0x126440285cd1232 0x249c13a8609150a) (w 0x13b43594c5b8e8a 0x2c5c14b8a411486 0x2c3c410882915d2 0x3ec0858c5518bb))))) (q (q (q (q (w 0x2ef262fc609150a 0x13125dec7d708ae 0x25d44508c618bd2 0x14bc3008a6118c7) (w 0x1ffc2e4859b1232 0x20043fb4c6598aa 0x2a2427585c90bba 0x31940a385670ad2)) (q (w 0x114c2a684cf0442 0x167c37048018a9e 0x2ed423d8b2298cb 0x64c53d84bd1647) (w 0x1d14400822b0b72 0x1534267860904ea 0x3182400c54f08a6 0x31a65ce8c6792ea))) (q (q (w 0x1d144924b97972e 0x1f9a492c547172e 0x1722591c7551646 0x2932635c7b70ff6) (w 0x158449248019002 0x2276110889d0316 0x244c44e87491245 0x1ffc2e448019002)) (q (w 0x15a42b28a7b1512 0x22762a6854f099e 0x12c4257852f0b29 0x15842a38b9c9227) (w 0x165425a884c9247 0x8ac0cc80651246 0x11c42b2889d0b9a 0x62c2b085471226)))) (q (q (q (w 0x12d633a854f0882 0x313c2cac4bb0b91 0x1f843ff889d109b 0x6540cc8a7b0456) (w 0x153c26784b500b2 0x111c3a286330a9a 0x213225ac54f08a6 0x2932426c7e10ffe)) (q (w 0x2e7448c44b5896a 0x11c42b285cd1247 0x10bc0cc80591226 0x249633a818b0ac2) (w 0x31b62e484bb08fd 0x29ec11587e10ffe 0x1640ca819902a2 0x62c2b084711226))) (q (q (w 0x11042a3892498df 0x31b444e49258a9e 0x29ec11587e10ffe 0x133c0ca819902a2) (w 0x2932636c54d0a9e 0x12d640084b5124a 0x2c8c2cd8c631739 0x62c2b085471866)) (q (w 0x15342a784cf0442 0x27fc4fa480191e2 0x1d1452b8801124b 0x15842cb84530c1e) (w 0x111c47885470316 0x293413a86090a9e 0x23c44928c6c9003 0x15842cb84530e8a))))))) (q (q (q (q (q (q (w 0x153c22385470316 0x1d2c25a8801149a 0x151c5cb88b2896b 0x884446818b0ac2) (w 0x12d44558a4d096a 0x271c52b44b58e96 0x12d407a860f18b6 0x2c5c11e87450d86)) (q (w 0x1b841aa82c30d26 0x20142ce85a30a96 0x20843ae86c30c66 0x3ec3a28b2318aa) (w 0x2a1425a810b04ea 0x251a400c3630c12 0x1d1462f480580d6 0x201425a86c31002))) (q (q (w 0x1746264801949a 0x223653d875f0ad2 0xb1417d83f70861 0x63c61782a304fe) (w 0x13ac23f43f7831a 0xfdc2b388ab8ad2 0x1d543a987bb0f2e 0x3ec44687e1020e)) (q (w 0x13ac62748b38216 0x22ca478c5670ad2 0x1f8447881510e8a 0x22ce07d810b111a) (w 0x16dc2ce83f70acd 0x1d4c25e87bb0f2e 0x26cc23c84730eaa 0x2ab422389ad060e)))) (q (q (q (w 0x41c1b1888d1166 0xa821fbc0fb0216 0x159c1ddc18f0776 0x3d41dd48b381ea) (w 0x1e5c13f88b31156 0x42c3af87530fc2 0x65a1ddc31b01f6 0xeec0a8805d085e)) (q (w 0x14621ddc74507ee 0x11e4239875f0fea 0x2ab422383071366 0x1b0c07d810b0776) (w 0x6421ddc3f7064e 0x26b423c83070b3a 0xfde275810b155a 0x12d440083bb1499))) (q (q (w 0x2eec23f43bb8e96 0x1d7c25ac7e1097a 0xeee1dd88b48feb 0x20063af864b1635) (w 0x22ae1398bbf131d 0x111c2298c3d144e 0x153c5d18a89099e 0x159c54784eb0a9a)) (q (w 0x90458b48b382a6 0xff420089910f4a 0x9d460c813f0eaa 0xfdc18387f491e3) (w 0x42c2758bdb155a 0x1094151430781f6 0x17cc138805d071e 0x42c07d88f1060e))))) (q (q (q (q (w 0x159c54784eb1166 0xeee1dd88b502a6 0x105c1cb831914fd 0x23a444f83a31562) (w 0x2bf447543f791b2 0x1096152823d06ee 0xb3a2f9cc6911cd 0x10ec46b8419174e)) (q (w 0x22422f9c5f305ae 0x8f41bb85f30ba2 0xc641958ae9162e 0x1c1c1a48821084a) (w 0xb5c4f38ab0884b 0x234c44c88e1102a 0x8ec1fb84251102 0x1096307818b0332))) (q (q (w 0x183c46d850d14e1 0xd1434184ae8a1b 0x227c52b8ab10a62 0x245c46c88e910a6) (w 0x109402c80650a1a 0x11043708355077e 0x16c42cf85b90b6e 0x15842a3854d0a9e)) (q (w 0x5041dd860f06c6 0x11c42b3814d028e 0x182454285650c66 0x31641aa44258b36) (w 0x205446d450d8dba 0x3d42f9c8eb0ba3 0x1c5c28686e08d07 0x63c34183f70b6e)))) (q (q (q (w 0x1d745918785084a 0x30d45428a7b0ea6 0x5041dd83630c12 0x159c0a68151028e) (w 0x236c3888454884b 0x11564758a95124e 0x159c0a681410776 0x14c43004425884a)) (q (w 0x1a0e38889268a1b 0xa8415282f304fd 0x211428688d28feb 0x14344704845919e) (w 0x2152286c9f7108e 0x173442283a31432 0x1942f8850d0be2 0x2c8c0a38c330326))) (q (q (w 0xeec307854d1512 0x201413a84250b9a 0x14363048a85186a 0x10e2402caed11b5) (w 0x19415248458746 0x10ec30b83191506 0x2a5442288d90e66 0xf0c1df85f311d6)) (q (w 0x168c2a586e106aa 0x2c8c3ae8bd90b3a 0x2a1428680f501f6 0xd8c3048275186a) (w 0x1e8a1dfc4250776 0x22743fb850d89d6 0x153c2678a890b92 0x29ec32548458a9a)))))) (q (q (q (q (q (w 0x15342f885d30326 0x1d7c02e81949123 0x1423f489994f6 0x29ec44c87db0ad2) (w 0x115244ec4bd0f4e 0x13ac2ed85690282 0x133c544889d119f 0x153c22984470a9a)) (q (w 0x234e02082a0913b 0x23c60a8805d0ad2 0x15a43cb818f0fe9 0x42c47883070ea6) (w 0xeec475492581f6 0x1ed611e87b4928f 0x251c44e892501ea 0xefe1dd8425077e))) (q (q (w 0xd443e28bd90819 0xe343a98303097a 0x306409f8c55150a 0x13ac304827304ea) (w 0x42c0a98567151e 0x2aea212c8b301f6 0xa8c120844f05ea 0x23c423c838f06a2)) (q (w 0xc1c1388b5f00ba 0x2a3c27588b3084a 0xeec1df81530ace 0x87c0d980e080bb) (w 0x1c454683530452 0x12f43c087670ebe 0x133c2238453187a 0x153c3798ba31512)))) (q (q (q (w 0x159c54784eb0a9a 0x2e745ca430782a6 0x17602e88b48777 0xefe12782c306a9) (w 0x1e442cf87f50dc2 0x1ac2398a7d0f2e 0x28cc3a9875d0fd2 0x5440a3815314f6)) (q (w 0x2f9a212c4cf0aca 0x256c495489d8cf6 0xb0413f48b39242 0x1fd45e3824f0546) (w 0xb6c2078430924b 0x2f1c12782c30582 0x1d244598a60881f 0x2bfa4a3c05d11d6))) (q (q (w 0x7c4c8c2a50632 0x11dc51949e7802a 0x15940a88147084a 0x153c4f38425899e) (w 0x5340a983630a9a 0x2db415249e78ace 0x3d40c78a950f6a 0x54c0a6894713ce)) (q (w 0x12f23dac05d0ace 0x29ec519811909ce 0x23aa4f3c563028e 0x5400f82a5085e) (w 0x312c26789e7162a 0x153402e854f1512 0x5400f89910f6a 0x1740a9814d13ce))))) (q (q (q (q (w 0x133c62587b51512 0x265a4c8c54d0a9e 0x654275806b00c2 0x2a2426789910ad2) (w 0x1ed402e854d0a9e 0x27d63a288ea9323 0x1d540838bf90b92 0x42c07d874f0fee)) (q (w 0x17724ffc59d02a2 0x16744ff84b70b76 0x1d4c401814d0f6a 0x5444c8810b01f6) (w 0xc9c194851893ff 0x464475840f054a 0x279c5fc8a330976 0x1f143aa8563029a))) (q (q (w 0x1d4c3ae87910fe2 0x14661b1815302a2 0x1d4c401814d0bb9 0x12dc25c81b102a2) (w 0x1744ff854b0a32 0x63407d810b0f6a 0x29228cc991031e 0xb7c1ba86c70746)) (q (w 0xa94065823d049e 0x2bfc0f88319011e 0x12f427384f11116 0x1cca047c3630b3a) (w 0xa9412782df05b6 0x17cc1fb8aff0632 0x23c2a589e70b46 0x5440a9814106c6)))) (q (q (q (w 0x1772047c423029a 0xfda052c4b9096e 0x23c05287430ba2 0x200c3c885190846) (w 0x1743a9875d0ebe 0x42c08380f50f6a 0x5440a9814101f6 0x26440c7818d029a)) (q (w 0x1d7c5e388f0811f 0x1772052c793111a 0x32e2b484eb0b3a 0x24920c6c8110dc1) (w 0x1d4c3ae87970f22 0xfde2fa8196831f 0x11f44788bc7189d 0x1ee43de874f0f1e))) (q (q (w 0xa8228cc0a50fc2 0x1e441398c0f178e 0x24b22e8c75d17b6 0xeec48f45f39166) (w 0x23c22fac8831222 0x32a3c7cb5f15ea 0x42c07d80a51016 0x12e42ee40cb86c6)) (q (w 0x1f5c2b484eb08ae 0x152c1b180a51016 0xa9416e80c68fe3 0x1b841a887a90646) (w 0x9b405585dd0b46 0x1e5c3c8823b124a 0x1d74566876d0f0a 0x11e40cb87e90ea6)))))))) (q (q (q (q (q (q (q (w 0x1fc403584770936 0x13ac08380cb0a96 0x3ec052880b0ad2 0x32e21183630216) (w 0x8f43598325053d 0x1b7c3d4837d0c76 0xe3420484070692 0x113c3ae82731396)) (q (w 0x1c2c57688db0f1e 0x151c25e85c30bea 0x294414818b0ac2 0x1f9a3f8cbd906c6) (w 0x11e461b87550996 0x41c07a85490fe2 0x2f642b480fb0216 0x201638588048fe3))) (q (q (w 0x22361508bc70545 0xdf2478c8051241 0xb942fa823d0e16 0x1acc3a0832507e6) (w 0xd2436f87a90c76 0x1d741c68409080e 0x113c23e82731396 0x146426884d311e2)) (q (w 0x62c2b0854708ae 0x29441487d70ad2 0xfce2a5842306c6 0xfcc23ec4430979) (w 0x32c5ec87f10a96 0x13ac08380f50b9a 0x42c07d80a50ad2 0x205448f40a586c6)))) (q (q (q (w 0x1032065c80511aa 0x1b7c1a8863b0606 0x1f14139838f071a 0x1c2c3c7875317b6) (w 0x108c2b480cb1242 0xfda065c0f50e86 0x2942ea80cb00d6 0x23c2b484eb128e)) (q (w 0x1ed44c8810b01f6 0x28ca02ec8b500ba 0x265a047c015093a 0x6542758015093a) (w 0x540cc40a58ad2 0x153c2a688910be2 0x159c54480a48197 0xfce2a6854f099e))) (q (q (w 0xfd21fbc25f001d 0x9141b8834d1836 0xf9437745199172 0x27022fac24506e2) (w 0xd342fa83e514de 0x1464465824506e2 0x167c5ed86090dc2 0x1d743df85c90976)) (q (w 0x91439883708a33 0x1d1445c45f597ae 0x54422385190bea 0x1ffc2a6854f099e) (w 0x51c2b288991042 0xe723c7c1d10ace 0x1a5c31746838d06 0x293434188d511b2))))) (q (q (q (q (w 0x23ac04e89e504d6 0x167c3708349069a 0x1ffc22081410b92 0x1d743f681d11132) (w 0x28cc23b87f5047a 0x51c04787530f2e 0x54c267856502a2 0x159c2a7854d084a)) (q (w 0x1a0c2db8a7c8d07 0x51c3c78a3308e6 0x133c2b2856702a2 0xdc2341c54d0a9e) (w 0x23ac465824507ce 0x5442a684cf0a32 0x159444c88210ffe 0x153c2238567028e))) (q (q (w 0x27ac2fa88748a33 0x1466341854d0a32 0x11cc3c7c5b914f9 0x1464519888b0aca) (w 0x159c0a881470d06 0x14662a6854f099e 0x1a0e1fa82c70f79 0xdc41a687b585aa)) (q (w 0xdc23dec8b91386 0x10bc45c87bd03ba 0xdc23dec2f30a9a 0x1fc645c87c58e5e) (w 0x1fc421483711195 0x2c5415082a50f7a 0x153c28c8015003e 0x43446544298a9a)))) (q (q (q (w 0x1741de84290a33 0x1cec49643bd8316 0x10a64658bd70d16 0xc7415182fd018d) (w 0x167c370834d0f52 0x1e3c2e480970476 0x11cc3f687f5047e 0x28cc0cc84770936)) (q (w 0x54c2148425011e 0x1ffc3ae8423029a 0x1d4c3cb878514f6 0x15940a3874f0ed2) (w 0x153c267856702a2 0x17d446540c78a9a 0x28cc2398a7c8477 0x133c06385b70476))) (q (q (w 0x5440a3854d0a9e 0x31e28c85650ace 0x109645b8c2d111d 0xdc41a681dd0f69) (w 0xc6421184251386 0x17d43e288ca8beb 0x7c15082a505e6 0x18458a854d0a9e)) (q (w 0x5341de80c70216 0x31e02e856702a6 0x2a2462589e70149 0x2962a6854f099e) (w 0x1534052823b0852 0x1312052c0c700ba 0x1c7c2cb823b8a36 0x1ce430085ff0d46)))))) (q (q (q (q (q (w 0x2921dec73b0e06 0x22e2052c05d0a32 0x7dc5d18425085e 0xc640ca80c7162a) (w 0x42c2a7801f054a 0x7de052806100ba 0x13c43cb86390fe9 0xa94179895f0f42)) (q (w 0x1b7c1a682d50542 0xa940fb89c306e2 0x654267801f0ac6 0x15342a78a891746) (w 0x294000810b00c2 0x1d2c1fa4061818e 0xdc43df834d1836 0x9143ae86111386))) (q (q (w 0x5440a3845317ae 0x16f42a789a70ace 0x662052c10d0a9a 0x16ec052808f0bee) (w 0x232c086854d0a9e 0x159c2b2814702a2 0x31e02e88ca814b 0x294063810d0195)) (q (w 0x22d402ec05d00c2 0x29633a891280c3 0x1bb44b789b10741 0x31e38187390876) (w 0xe9c4a28b3b001d 0x7de06b8159119a 0x2932212c06110e1 0x146647d842992ae)))) (q (q (q (w 0x153c22388eb1232 0x236c1d38a708beb 0x19d429784aa8f1f 0x2cb23d0c5910957) (w 0x1ed646d888b074e 0x1ef60a088fb0b22 0x1092214c4291345 0x12ac49545f58bea)) (q (w 0x11044a789a3124e 0x3a3dfc4470c1e 0x68c0d3811b00f2 0x29c452b859117e2) (w 0x29c448b47c58762 0x159c0a083b10f8a 0x18443888cb0c1e 0xec40938a6a8f8b))) (q (q (w 0x232c448c88b0fe3 0x17d43e289eb10e2 0x17d62a7860f00c2 0x249231ac6350dc1) (w 0x1e8c3f387890f32 0x1d7c0ac89249133 0x23c625e87930f3e 0x28cc46e894d03ed)) (q (w 0x49c1d3898683ef 0x1b841c2888c928b 0x1d743f48791128f 0x251446681590ebe) (w 0x22e42cf85b910f2 0x11cc24e847711e2 0x133c45c88e903ee 0x1e7c49241f7807e))))) (q (q (q (q (w 0x23c630587e90f12 0x11ec4cb85b90f69 0x1ed647d8591099e 0x1c7420782c51521) (w 0x1b843de8327045e 0x24943f684bb00de 0x37c0a087b508fe 0x5640ab88cb0faa)) (q (w 0x1e543e1803f1466 0x1d9c3c987cf0fb2 0x246426784570fae 0x1b842cf889880df) (w 0x103e0c780df11e2 0x1fa43c8859f128d 0x1d7c3ae84bd0e3b 0x127423b840f02b2))) (q (q (w 0x133c0fb806f08e6 0xca42f9406f807e 0x5400f88eb054a 0x1be2b2856700de) (w 0x9cc519801f0541 0x263a0fbc08f08ee 0x26223b3c44908e6 0x27d403747bd8b22)) (q (w 0x17d4438854d0a9e 0xec421f406f80c2 0x1d7c3ae871c8f87 0x7dc04784490ece) (w 0x1c76267803f02b2 0xe7449686ed12cd 0x232c1d888db06ae 0x232c23b84549133)))) (q (q (q (w 0x1d3c3ea815708ae 0x7c5e387890f22 0xfc0a082a30542 0x11543da891891e3) (w 0x127404781571196 0x226413588f1002a 0x108c01f84cf0282 0x1ed63e188ca88ab)) (q (w 0x28cc00f82a50632 0x11540ac871d011e 0x159c2b2803f099e 0x49c4b98b3288ab) (w 0x232c1d8888b11e3 0x253c596888a928f 0x251a4b9c8cb0762 0x21c4037845513d6))) (q (q (w 0x17d42a6854f00c2 0x21e44a288cc80df 0x9bc4af445591d2 0x251446d45f588f6) (w 0xf1437048799116 0x127438e840e919b 0x133c497844908e6 0x1fc4444440f807e)) (q (w 0x21c446583b114e2 0x16fc2de80610c1e 0xd5c49b471d8362 0xa92444c88b11b6) (w 0x23c519801f1712 0x2244385888902b2 0x159401f84cf0762 0x21c446585bf0ace))))))) (q (q (q (q (q (q (w 0x1840d8871d081e 0x153c03785650ace 0x115442f406f8a9a 0x11561478648881f) (w 0x1c762088415059d 0x1a2c14d439b8736 0x263a14dc73b138e 0x222608885b90b8a)) (q (w 0xa923a8c0130ea1 0x129a448c0130036 0x22ca49bc47315ca 0x262447d48b38536) (w 0x170c2db8937129e 0x22cc438892d10aa 0x4c44883270652 0x5042a480f518a2))) (q (q (w 0x1462194c5650ace 0x146648c888908e6 0x1e94120847b0fd1 0x204414f86e11112) (w 0xff42008383070e 0x16e40f181db0862 0x1d743aa875f0b8e 0x78e01f80d90222)) (q (w 0xfc06c851910e1 0x23ac19485670aca 0x1fd2194c06f00c2 0x1c2c57643878f2e) (w 0x12744a68b1c8a33 0x20462b2854b00b2 0x24de40a8b0910b9 0xdc218ec31d0f49)))) (q (q (q (w 0xdc24a2c23f07ca 0xa924c4c23f05aa 0x111c0c742d985b2 0x2e24448418f803a) (w 0x63c2a5888918a2 0x16445d847308ee 0xeac0d1819f0b22 0x159401f8141116e)) (q (w 0x159c06c80f510b6 0x270639287c49323 0xdc44f2c2e30d25 0x25024f3c2451032) (w 0x24724ffc0c70e06 0x1fd252bc8d5167e 0x29f624e8a6b88ee 0xa9453fc0c90501))) (q (q (w 0x2632170c2d505c2 0x16e41fa4a83888e 0x16453588f89523 0xeac0d1819f0b22) (w 0x29ae48b886f11b2 0x1fd2207c40f1171 0xa843d285f50f32 0x24c449789968beb)) (q (w 0x18bc34b892a9563 0x1b1a317c4411242 0xbfe18f82a305fe 0x1ea417f862f1259) (w 0x16dc3708695069a 0x1d9c24d87ed0b3e 0x8fc0478a3308ee 0x1d74267823d048a))))) (q (q (q (q (w 0x81255dc75f1042 0xbf417d81dd03ae 0x1b1433087a907ea 0x20644f38c1b0e92) (w 0x1b7c1a6872f1466 0x2aec1b7837114fa 0x1d7441087bb0f2e 0x224c3af87550ea6)) (q (w 0xfc2a6854f099e 0x31a0eec5670aca 0x1be447588db152a 0x1c0c4ad8739149a) (w 0x14a426246619242 0x2b36300851f1577 0x91439786611259 0xd3c0ab836f06da))) (q (q (w 0x1ee454846618282 0xbcc21587590bea 0xa941a6872f1312 0x541b783710542) (w 0xfc26781dd0486 0x15342a785650cc2 0x11cc22b41dd8ace 0x1fdc3fd87a30fa6)) (q (w 0x1fb2330c4cf0b92 0x1d6623984770fc6 0x265c3e7847b0c15 0x1cac370875908ae) (w 0x632305c4cf0cc2 0x63623987590fc6 0x77603081dd00dd 0x101414082250861)))) (q (q (q (w 0x1d5404e87a50546 0xffc1e747b98eba 0x2fcc3f686370f72 0x1d742cf85a10dc2) (w 0x8fc12281150202 0x29322d0c36906ce 0x1c5449689211446 0x1d145f987d38dc2)) (q (w 0x1ee653787b89523 0x21a447989571239 0x164430249119222 0x23dc43689150a62) (w 0x288c488453190a2 0x21bc4ab88f890a3 0x14c44288915922e 0x1c5414b8431044a))) (q (q (w 0x2dfa428c6e10c76 0x21c448c84c5129e 0x14c248eca230e3e 0x24744884531864e) (w 0x7d42188531122a 0x1acc42886db079e 0x2f6c3dc82c507fe 0x172425b84c71522)) (q (w 0x8fc1b383690b42 0x4544498113048a 0x2d5c41487ff0202 0x7d63a48745007e) (w 0x1bb43908c1f11b5 0x108c4908a4d1446 0x9ac13f82f1125a 0xd241a6809d053e)))))) (q (q (w 0x167c40743cf8e8a 0xf3c1b586e107b6 0x1d745ab847717e6 0x40408a87530f2e) (w 0xe8446d43cf8e8a 0x24b44888a230dda 0x89421883fb149a 0xa9414f828104d6)) (q (w 0xd241a68365013a 0x14c63a487450eba 0x29bc5ed84b71099 0x10ac1f283db053e) (w 0x44c1e7853106d6 0x7cc5ab8101022a 0x3cf8e8a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,8523409190731656716435),(11,8412530502476195242009),(18,574473094970082798742581878982),(35,65289927187904617560326279),(37,62266801009150399167463567),(42,9076770979996205637767),(46,6198574430962116272153),(48,756661917842055193),(55,415979288739577498482359214100),(58,247725469846462489),(62,65289853509024612403519621),(66,554661822953447979522647556241),(68,7379454324941129851014),(69,900812294652559497),(70,954862087519273109),(71,30225949715258441121996806),(73,106114751266832),(76,76473450466214450725904529),(78,1819489987478298665),(81,74357830281905344559374511),(82,4888632707463556092060594559189128),(86,4990022472863264925714901640593543),(87,7969961829224622252167),(88,9335137989218249908424),(91,125908511531209),(92,113260906021007),(98,8781695141208057897161),(99,76473007568710248244330646),(101,3579096240098713477140),(103,56631627014151),(105,44531004028663239178086170507977293828),(109,468429892825489444),(114,108312298430598),(123,1098996520874180756),(129,19647221428669554555518988),(140,3837283095438648746009),(143,9335079421529151479956),(146,7969822195093232361605),(153,972894630990553221),(157,1071984270166769830),(159,495452590638030889),(180,84122774044726),(181,7969961814929628668051),(195,963857191877664901),(198,2515266406064705225736129496956978),(199,1159777599653824388220795967154763351097147398),(200,2515249074903823188992562502352900),(215,23576857594774246954082331),(216,1572961),(217,10404369016175280226331),(222,120407194837140),(223,1126021967331434643),(230,116010960257179),(231,981886983952621719),(238,415979288739577498482493431828),(241,1159765349821165627252668887797396904857493525),(244,5866771763604195762316),(250,77830809231522988125869161993287069377115338584547349),(251,141574580478012516496840492885108947304454),(255,36875705900513244815269909),(257,117110136283270),(259,626471413061090877217816518806),(260,4612154448318535409700),(263,468430992873914404),(272,391848903789715476),(285,1013429776953213129),(293,454892702778163205),(299,9334876759545986883717),(314,463926292795170823),(316,2089231806845254059076751080964100),(317,727940178971584252433408524294),(320,21761550277852453192908804),(321,9076883578782177681577),(329,609136019573626447386241253544),(333,9334867734200427782212),(340,833265998501306502),(341,1139536064345972893),(344,9002826357370692731017),(345,126457260343401),(355,220455974060076),(363,1139516820879220900),(364,4021858607171692167176),(368,9500652770470268142757704431429170540243304103940),(375,130303739011220),(380,3837386668333064380454),(383,34156139369251540314693640),(387,30528587061574419704127508),(389,76473819184913246393303190),(394,131401304367238),(398,14610082542097340375057),(404,261366934986387707620836214982211457679401),(410,132504104681649),(426,14905230450026009223186),(429,972894629849899161),(432,100067639189659),(442,101167217803412),(447,1139516820946329748),(451,970576426634427123838486642694),(459,855785096552431766),(461,74356059178275094828253334),(463,8523251547150365401238),(477,5132014198392055422242505721315476),(478,76473007712843030586884248),(479,8194816467083355486296141260275716),(487,61711644061259128869988952716087375329913517520413566930692251654),(491,9076897086833086128283),(505,3689740674640413638676),(507,1031423831544316038),(508,3837386668332527419400),(519,58033014422292546810249240),(521,106115691282591),(530,756688307261988949),(532,8412728691646058242113),(542,869299193969508521),(551,252566065287092007151639715865),(552,468430992672219143),(554,74357498236005667501957255),(559,1886474563802468100422300166447110),(563,8560320698775009263749),(567,279253417023758361),(574,15052948534847936733253),(576,132504104714385),(596,900803498021822473),(597,72846304040972138493558980),(601,1098979476296319109),(602,8275532634131037903363990971015174),(606,224306412503116),(614,2064481),(628,16913006689),(645,9335079428127228076200),(646,1751952487889862727),(647,3984965149810598518789),(649,3837359656632179695633),(651,108312969494662),(652,1031430429822328980),(665,8781695141208258961583),(683,118761551593620),(687,34088551882774),(698,8523395679932774531204),(701,1013428127551529110),(711,117111478493317),(714,105181121531399714988720156),(722,118761551470739),(723,1270082716897075218),(730,9076798001593970114583),(736,981902929958609095),(741,74357461157846294518423702),(744,1159774876231794246943745608293071878906494980),(747,609136625549358428175966994566),(751,106114684649502),(761,8322416740),(762,9500764294615695641006561732046626002703617163270),(766,1013431976446206097),(773,136128899390811753019257731592570915749892),(789,1062977070777794724),(791,1139500873195225157),(792,1071984270166614182),(794,549500184347336754),(803,68726255427661),(805,1837521980522930254),(810,3800484172986658922532),(816,20605062413339159585956242541011763204),(833,37479061866046405432672284),(834,1049465172316979241),(887,7383104138712711144528213442920489),(888,7933050317332106633369),(889,391843406298685460),(910,106115691372716),(925,2072812),(927,382838957366747161),(935,213856219611140),(936,468396903785209861),(937,216055242866692),(938,218254266122244),(939,106115221545127),(940,30226798351064124178899015),(941,65289669010057028514799751),(942,222652312633348),(943,224851335888900),(944,7748447747163028619411),(946,3252489),(947,1825632291587963895034968969199622),(952,106115355779241),(953,8338896686503584120904),(955,3252501),(956,2089249138005804045390101610545156),(960,3350811),(965,3219749),(966,3252517),(967,9335079421529151447094),(969,3350821),(970,3186983),(972,3252519),(973,3285287),(975,3350823),(976,72846304040963891955007641),(977,213861052039244),(978,217707194990636),(979,216060075294796),(980,222105241501740),(981,4132570614954423861292),(982,11732683208822041722910),(984,73752887662149029665603725),(985,486445941273698372),(986,106114684493876),(987,220458121805900),(988,9500909229040716163199960984420229339567418818564),(990,8301940140817106763921),(991,4564032431322727986331762236760133),(992,3350845),(993,106115020226713),(994,262725903566152289936953812069967452479540),(997,3350847),(998,9335079428127295185064),(1000,1040449725718405270),(1001,558501335952531506),(1002,3318085),(1004,3187015),(1006,3252551),(1007,3285319),(1009,222657145061452),(1010,218259904036963),(1011,217709342736460),(1012,224307217989731),(1013,216060880781411),(1014,222108194734179),(1016,8412584591856715931801),(1018,727940178934492589958258294790),(1022,3318109),(1024,250093207707569252405316993028),(1026,1031430429687840822),(1028,8523251547150365327510),(1030,1801508028924248122),(1031,1837536825943212090),(1032,3894601482570830120777949146251273),(1033,3187055),(1034,1139516820879220884),(1035,1067478469435760772),(1036,3984965149811403989012),(1038,134702322122836),(1041,3984965149812410720297),(1043,3837377668281373466665),(1045,125357748199465),(1046,391848905400533023),(1047,8560329705973257527462),(1048,8560329705973257527465),(1049,46733808017437),(1050,72846082639502610793832584),(1051,8486403092793753395252),(1057,756683907134595081),(1058,2515256504055548257719871319736324),(1061,1031430430090764457),(1081,711654505246302225),(1083,454914145603756037),(1084,1139510221795147804),(1092,28110661603829374198628358),(1094,722988418703555085364703068164),(1096,468400752277233669),(1097,16321605477540953080250372),(1099,9002826357370692804761),(1100,58336795804571543932420148),(1102,9335137994715271078064),(1109,2089311044680208033113542966165508),(1111,9334520931188180688937),(1113,9334867734200964677700),(1121,8412616116498780954676),(1126,53880163885106),(1127,54707656901242805562114102),(1129,3837242545447534395399),(1143,1040445326731427912),(1144,869295895300251801),(1154,123709488226505),(1161,4888635183343634662821144357437576),(1169,8892330560307252625504),(1170,400220582430492951235215441899464352120836),(1172,1013428677307343007),(1175,56631157776457),(1176,56631359103055),(1177,779213455781740692),(1178,108313439240333),(1179,9334921795540850491416),(1180,382835107532316694),(1181,391847256133115935),(1182,1035950524204638342),(1183,495453140528439366),(1184,16980541619),(1185,1085491220154351817),(1186,292763115857453076),(1187,106113140162588),(1188,8523364151435908554902),(1189,9002984002601856114889),(1190,8006751703237483102272),(1191,119307280056392),(1192,30239925592079),(1193,972894631259349140),(1194,132504104665257),(1195,132506252288153),(1196,30240126828564),(1197,16980517093),(1198,84122639433780),(1199,3320765255823988736044),(1200,7932928714643804070023),(1201,1085473625820561577),(1202,828761848849703060),(1203,16980590773),(1204,1099002018566676628),(1205,7010591510957722353799),(1206,1824010081726464031),(1207,139104596926638),(1208,1139529467276443796),(1209,58336316175685138298339356),(1210,16980517069),(1211,8892375604549595537584),(1212,7010591510958125162646),(1213,2072685),(1214,1031424932129874068),(1215,1139534415481462938),(1216,16980476083),(1217,131951596412952),(1218,9335137996364538290345),(1219,1139511873076895892),(1220,238717721305751572),(1221,8560320698775009566884),(1222,9334507404996135788585),(1223,3320765255821304053764),(1224,2509096562731697576434973603347452731064516629),(1225,623995533130310267332200071364),(1226,32989040255012),(1227,30226466255621554296102916),(1228,1139531116677685405),(1229,76473561146694288360972484),(1230,34088551882790),(1231,75566866777478066511241399),(1232,3837377660034230853670),(1233,125357748035653),(1234,76473634987712128990462130),(1235,53332018634781),(1236,132504104665271),(1237,8412616123095850721344),(1238,55531511914569),(1239,810733700538114069),(1240,12953444519),(1241,3726571104149598183449),(1242,8412616117598292582454),(1243,1098978926540431524),(1244,1040433780048076967),(1245,382836208453320729),(1246,1031425482020004013),(1247,4058752127206357917734),(1248,344397826357090371590940040904334255890484),(1249,382835108740366361),(1250,3136194219649335025689),(1251,139100368961684),(1252,9335097462319832473764),(1253,3800308532600386084889),(1254,1080989266169634856),(1255,1126004372998119578),(1256,391848905400434719),(1257,30240126844950),(1258,3726571094801937383449),(1259,7674638263315883761806),(1260,455608181404111843937535729732),(1261,8301940157860812103828),(1262,609136020532996765652469596294),(1263,16107995241),(1264,1085498367650930864),(1265,51682885427231),(1266,13429788193594314162237),(1267,7383104138712711135507270292807700),(1268,15302459497),(1269,68725181227028),(1270,74357239914028594649227462),(1271,8523409192380991725769),(1272,972895730301067411),(1273,55531042054164),(1274,1572989),(1275,8412616123095850680340),(1276,9003038031501988372648),(1277,9076694401758298259591),(1278,131957435981998),(1279,9335083931727325225110),(1280,972878685790216327),(1281,123709555318985),(1282,132504104665247),(1283,8412616116498780815380),(1284,1085491219751690447),(1285,123709756735703),(1286,7969898764533234868357),(1287,972878684850651271),(1288,4612154448320213319716),(1289,972878684850667653),(1290,106115221414033),(1291,1139511872941891652),(1292,106115221610641),(1293,9224227823600260079773),(1294,101167217582213),(1295,102815008792724),(1296,126457259827241),(1297,139105000104165),(1298,869299743926714533),(1299,30830929165428868883472390),(1300,58337533813963676439658654),(1301,604184865318294815096062640276),(1302,968391031027835033),(1303,139103322177741),(1304,8302021240249378193558),(1305,30225949719762040749342724),(1306,8892371100950437871782),(1307,3837283095438514528273),(1308,131956697014313),(1309,1098998719897436308),(1310,8449437547608159715461),(1311,8892402627797768069296),(1312,495453140528439334),(1313,56631627399206),(1314,959367887847833753),(1315,73753367372096930460377261),(1316,73753367372096930460573897),(1317,68725181423645),(1318,1966145),(1319,16913399873),(1320,131954817966121),(1321,9297978755151536250903),(1322,2064497),(1323,8412584576459794579510),(1324,125355601207437),(1325,1026930676807311390),(1326,131956697792617),(1327,1026937276695650388),(1328,2064449),(1329,1098995421160833093),(1330,604169449115414445713342537749),(1331,1080956276592681000),(1332,9003074085041173471396),(1333,1802403342476576537509207024466729589567129052350456725510),(1334,16980566260),(1335,31131979875570177766735876),(1336,1139536062399815848),(1337,106115355779217),(1338,9076770979996407218326),(1339,1787959290313760772),(1340,9335151505514488570004),(1341,1842020078028251140),(1342,48851238431118070454551571324933013510),(1343,108902321440297268943149516860191005523972),(1344,1031448024021876937),(1345,9334507411593541099561),(1346,468429893161099341),(1347,1139544859096842414),(1348,52232909922324),(1349,34088551628819),(1350,34088551653395),(1351,47833453879321),(1353,414377897445457925),(1354,106115690315806),(1355,382823562593116179),(1356,1098984424232886436),(1357,247715573772001300),(1358,16980541627),(1359,132504104640681),(1360,25389360799403214108672004),(1361,1098997070630109317),(1362,1026932878649893029),(1363,238708374383042582),(1364,46733808017433),(1365,16980590805),(1366,3726625152843020312601),(1367,16617114660564635238629881849370001412),(1368,2089335806503898648633961909624836),(1369,53199119352651849338519687),(1370,67103352950442793689596052),(1371,132506252460177),(1372,279253416822431769),(1373,1085491219885859022),(1374,2361467001749538963486),(1375,74357719601440902302261449),(1376,12953452607),(1377,8412674679794329624733),(1378,106115624247449),(1379,382841706011574301),(1380,8523368657784919343254),(1381,30224768984008543076139012),(1382,132506252460250),(1383,15101198431),(1384,15101313105),(1385,1031430429688012948),(1386,9335151505514488570013),(1387,37480832969667857997201452),(1388,70125630596977422077821064),(1389,106115221553215),(1390,9076798002144061571207),(1391,106114684649631),(1392,33852284393686771224117264),(1393,1080994217999245484),(1395,76473561187228334476247204),(1396,13429788193594314162225),(1397,454896551270432809),(1399,9335137999112780685444),(1400,328780366661992465),(1401,70124818773587398310961287),(1403,1139528917520589001),(1404,3837386676580274069545),(1405,118209782145156),(1408,30239858483222),(1409,247725470584791078),(1410,1139528917520195737),(1411,55531511914573),(1412,1139516820744773780),(1413,67076786413621),(1414,32989040254996),(1415,468430992873758767),(1416,8892393620597372362921),(1417,132504104542361),(1419,59380540940324),(1420,139104396026043),(1422,65287639575417763100549205),(1423,9003056070092773687460),(1424,74357129233564152391417988),(1426,9335151509362980856004),(1427,1139529467276435661),(1428,8781695141207319584934),(1429,1040449724912705683),(1431,1085497268139319472),(1432,8892393620597305114799),(1434,9076798003793396162710),(1435,72846340934460285912645768),(1436,7969898764532966408327),(1438,7932955736241568268438),(1439,132504104657049),(1440,1648379043718479911),(1441,752158319288533062),(1442,1139529467276443844),(1443,8523224525002509721750),(1444,7969898764534040174742),(1445,810740302977540228),(1446,8523251547150365376678),(1447,589329584920792349826102902918),(1448,1837528577726980174),(1449,604186074354943536044875022504),(1450,1040457421293019305),(1451,1842018980395655174),(1452,131956831232073),(1453,51682885427225),(1454,238707824627228694),(1455,47832447205383),(1456,12027736547755672788998),(1457,9335097462319832539309),(1458,1067469673342738564),(1459,130618134431408136),(1460,40878466961410820634091620507504132230),(1461,824251650810216583),(1462,12953567281),(1463,123709354016969),(1464,132506252386505),(1465,106115624263833),(1466,131957302001805),(1467,554661822953447988318941921428),(1468,1130537661184376980),(1469,106115624149145),(1470,7969898756286629200020),(1471,15101264079),(1472,16980541659),(1473,7969862727489610219653),(1474,8892393620598848618670),(1475,9335137996365679403184),(1477,1085491220154351761),(1478,132506252411085),(1479,132504104657077),(1480,463926291520102436),(1481,1080994217998917780),(1482,1139542662422175892),(1484,16980222149),(1485,123709555286161),(1486,8892344075504315957400),(1487,33539064520742),(1488,4058752127208975425609),(1489,391843405828882440),(1490,2064624),(1491,16980517037),(1492,1085491220154327241),(1493,139105000005744),(1494,139105000005729),(1495,118207768879236),(1496,11275149413),(1497,1966177),(1498,255044061170355068633245335556),(1499,3542202753600092471326),(1500,56630687899670),(1502,1010196854678464925075686096900),(1503,47832447107091),(1504,1648378493358686247),(1505,15717068780756244143063044),(1506,468422195304538120),(1507,10773348927599706152964),(1508,831924723608170158329017245737),(1509,8301994201055266766984),(1510,138551418560681),(1511,117658348167263),(1512,26296165952668867930267652),(1513,132506252460237),(1514,1139534415213011140),(1517,30830486416546749686530052),(1518,124808865546388),(1519,391848903789715464),(1520,30829305680793252013326340),(1521,9076870067985376010409),(1522,999917878961954963),(1524,454892702778335252),(1525,3136194219649267900441),(1526,123709488234649),(1527,130305081458861),(1529,247617931981227831982626873365),(1530,8560329705974398263431),(1531,15717068780757343856017412),(1532,1783478785128718412),(1533,16913006705),(1534,309512818436001998365243531293),(1535,7969952820925856006277),(1536,391847256133115929),(1537,1071983720276615337),(1538,963883583378350217),(1539,463904850171043881),(1540,81915763957782),(1541,139625333820366856),(1542,382835107062530056),(1543,3837386668332997222408),(1544,959350843269759108),(1545,1783476585434300445),(1546,1139529467410686085),(1547,68009493773203470409785497),(1550,9076901570639759335590),(1552,3837161484502867968005),(1553,56630687752199),(1554,3837251556495415607321),(1555,2109625631959061982451268512268292),(1556,1035941177416278159),(1557,454910296507981849),(1558,106115154444447),(1560,5963285946135328989007057514602519),(1563,3837283095438514528281),(1564,143617668984422448746939432964),(1565,963883583378350231),(1566,391843405828792327),(1567,1842011282874712068),(1568,106115154444441),(1569,8892402629996791070865),(1570,554003234286264358),(1571,468430992672546863),(1572,18740564061042717273497641),(1575,807168341448865030987638505513),(1576,28412966728615186464415748),(1577,247615816287215997136773627908),(1578,15089900570886466060292),(1579,1010189298707624892906248667140),(1582,8275530161273384643181894043050025),(1584,1013432526336262303),(1586,53882311630898),(1587,9335137992517254594719),(1589,37480242601799905253621788),(1591,99153301179130184334887164600274270792788985230223635844367024132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968621,get4 s1968621 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968621 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c30f89e5104d 0x224c0a081f5079e 0x2d5c4108101022a 0x1d243a28549007e) (w 0x1ad414e86c683eb 0x135426582c5094e 0x167c3a685c9101e 0x11dc5f986e10e4e)) (q (w 0x20a43ff811308e6 0xf3e1b385491076 0x2ef4370847b0fd9 0x68a298c5c30e4e) (w 0x236c4a785a18756 0x68a393c87111d6 0x2fec47c83ab0b22 0x213648b88d910de))) (q (q (w 0x2d5c07a83cf0e4d 0xc9418f87a490a3 0x1b1c26a86949223 0xa7c13f8bc10582) (w 0x1f9a26ac74d1222 0xdaa48ac5c30b6e 0x245426a834d119a 0x11dc5f987f5093e)) (q (w 0x20a4410875508e6 0x1d4c3cb8b571076 0xc7224fc101022a 0x127c393431d8646) (w 0x2fea191c0f510a2 0x1cc439d874d14d6 0x91430f88270d16 0x3d42a481f50646)))) (q (q (q (w 0x1e5c5ab883b0282 0x40408a803f0ea6 0x24b43a4862e83eb 0x18aa191c23d0e8a) (w 0x152a24fc6970cf6 0x1ee2191c1f50646 0xd341b2809d05ca 0xf6c61342e58eba)) (q (w 0xb941b5842b07ca 0x12dc26884d317b6 0x224c1918a7d1466 0x45401f87530f2e) (w 0xb960fa854b0202 0x10c425e81fb0b51 0xa0413f822508f6 0x1a4c152829f0582))) (q (q (w 0xd341b2861b013a 0x1d7444986dd0dbe 0xfc3a987971042 0xbf40644323848a) (w 0x25c3d2828116c2 0xf6c152829f0dde 0xdac215842d07ca 0x914223844d0646)) (q (w 0x44c3a2874905ca 0x1dac5ab88210fc2 0x454080803f0eaa 0x159c2b281f50a96) (w 0x1a5417f87a485cb 0x1b8438b871b0e9a 0x126c5f984430fce 0xd9c11f8473093a))))) (q (q (q (q (w 0x1e9435786c685ff 0xbfc39343239222 0x4043aa814101ea 0x2d5c41d8821022a) (w 0x15940fa854b007e 0x1c9a1b2c2e50ace 0x50407a836514fa 0x45401f87530f2e)) (q (w 0x15940fa854b0202 0x217a1b2c2e50ace 0x111c39344d59022 0x7d42a583650c5f) (w 0x159417280f50282 0x7d60ee80610ace 0xc7417982810541 0x152a172c7550f4a))) (q (q (w 0xa043fa43658c5e 0xca619488ca8c5f 0x7ee21881fb03cd 0x93c5e383e905ba) (w 0xf7453746ef8436 0x3240fe843107d2 0x86c152829f0502 0x2740d681e683fb)) (q (w 0x134c5ed81fd0856 0x29f451984b70992 0x86c3cb87910dde 0x2fdc44987530eba) (w 0x184194854b003a 0x77406c842303ea 0x7f62b38565007e 0xffe1ff84050f49)))) (q (q (q (w 0x29c17e82810545 0xf740e987a5040a 0x1d541ff821b0862 0xc9c0d680d2814f) (w 0x1134053842b013a 0x1dac194854b135a 0x224c3aa875d0436 0x18400d824117ee)) (q (w 0x77406c842303ea 0x7f42b38565007e 0x108c0fa832881a7 0xfa404881fa835b) (w 0x36415280a70502 0x317431740918436 0x1d4c3cb8091064e 0x11345fb88930ebe))) (q (q (w 0x6b42a589ad003a 0x159401f81fd01a6 0x1d143a4856701b2 0x2460fa81dd00c2) (w 0x75444484ef0409 0x2ff439340a783b6 0x20ec3a687330e2e 0x12740c740d38ebe)) (q (w 0x18d4363418f88ee 0x12e42648bdb101e 0x1d040c78a33096e 0x102c053854b01a6) (w 0xb0416d82df06aa 0x1e441278bc70586 0x1d7c3aa875d0f8e 0x3d400d8bf71126)))))) (q (q (q (q (q (w 0x159401f80d90282 0x226443840a78ace 0x251c43840d3881e 0x23020eac8eb035b) (w 0x29ac0fdc9371322 0x4442e387530f2e 0x50407a88eb03aa 0x159c2b2803f01b2)) (q (w 0x50439340a7814e 0x29c2a5818f01ea 0x159c06c8565007e 0x1c641f18732814f) (w 0x11cc0fd884c83ab 0x171c444883b0e9a 0x50407a8bf70ebe 0x159c2b2803f01b2))) (q (q (w 0x9ac06941fb91d6 0x6c28782a10e5a 0x5040fd81110026 0x12aa069c0a70ace) (w 0x239c46e88e5129a 0x23120fdc8e110be 0x230446388c30f42 0x34c1b241fd8882)) (q (w 0x1842b38141014e 0x2440fa81dd01ea 0x29e25b85948123 0x34e17d82fd0409) (w 0xa7c17b82f50409 0x29fc15140d381a6 0x29bc172829e83bb 0xbde38d86e083eb)))) (q (q (q (w 0x11dc25e879f04fd 0x1fb463242fd88e6 0x153c12284cf0ece 0x11dc1a589590a9a) (w 0x267414c84a686cb 0x17241fe84cb07bb 0x2fcc370859f101e 0x15243ff834b048a)) (q (w 0xa7c13687a487c7 0x10ac1f283db07d3 0xc12202c34b06d6 0x274200826d12a2) (w 0x110c3b3871b155e 0xf8c5f9854b0dc2 0x11cc23b86b106ca 0x2b1c3af88290eba))) (q (q (w 0xf8e11f82450696 0x15342a784cf1465 0x103e13987788817 0x143e25b80a718a5) (w 0x102c207859597b6 0x1014122823f07c6 0xd2c3a28749158e 0xf8e3af87ff0eaa)) (q (w 0x203a1e7c245079d 0x18d62cf8405878a 0x1b845f9898d1259 0x24541e7836b0c6a) (w 0xf3e239834b0a92 0x9b416a83c50f49 0xa84152836b0dc2 0x26b424e82ff0fda))))) (q (q (q (q (w 0x11dc1b283cf0a96 0x20843ae87550696 0xbfe1f1875f1076 0xf3e4ac82450815) (w 0x164438894f0341 0xfec4758b6d181e 0x14c40538bdb180e 0x1d7c3ff875d0696)) (q (w 0xf3c08980f507c6 0x14c6122806105fe 0x77418c843b11d5 0x1d3419182c50156) (w 0x8e43b7875f1076 0xc8e1fd87550f0e 0x1c6431d8303155d 0x301c19187330db6))) (q (q (w 0x13442698bdb04e6 0x152c51984b70992 0x91411f83690a62 0xf8c1a5815f0282) (w 0x58417f83cf0226 0xa7a191c06102b2 0x1652298cb9f1222 0x1d543a6853104e6)) (q (w 0x14c63af883b0ffe 0xfb437081f50fd9 0xd2c298872907c2 0x2e5444545318eba) (w 0x183c3a686c3125a 0xb9617283e88b2b 0x13bc170859507c2 0x14c432a8bdb16c2)))) (q (q (q (w 0x44c11c832306d6 0xf8c17f83cf01ea 0x1d543f0883b0f0e 0x57c0ac80610ebe) (w 0x2562170c34b02c2 0xfa217fc1150486 0xdac1f283db013a 0xa644ce43238696)) (q (w 0x132c1e483dc879f 0x15242cf85c9101e 0xa8a1edc1130ffe 0x2abc136899d05ea) (w 0x127422184bd0e36 0xd2c11f83db0a96 0x127415243db88e6 0x18d41fa854b05aa))) (q (q (w 0xd2c1ed836b078a 0x11f42a542d58226 0x1b8416a89150e2e 0x11cc3dd834b17e6) (w 0x1d7c3ff850e85ab 0x2ae18080aa87b7 0xb821eec2f50f49 0x1f4c3a642e185fe)) (q (w 0x126c15186c7070a 0x1ad4444854b093a 0x93c5e382c105be 0x1e443af883b1052) (w 0x5643ae87ed08e6 0x152a1f1c47702c2 0xfa6152849d1112 0xe140f385a70dc1))))))) (q (q (q (q (q (q (w 0x127422182a1012a 0xc9c21783290a96 0x1dac0af84230856 0x1d743f687550efa) (w 0x11cc1f183e908ee 0x1594170806f18a2 0x2442b3815902c2 0x1c6c25e442b80c2)) (q (w 0x152c1a884430dc2 0x1d3418f88890f4a 0x1d7c41d87550856 0xfa423b875d0fda) (w 0x1bc628847307c6 0x5640b0856505c2 0xc7e03080910ace 0xc7c19083250e99))) (q (q (w 0x1bc62883e307d2 0x5843af883b05c2 0x11cc2b3815900c2 0x2ff218fc0910aca) (w 0x22341c286e10e2e 0xc7c2e3854b093a 0xb840378c510fda 0x1840ac875d0f22)) (q (w 0x159423b856702c2 0x22244d6431f8122 0x5840ac8473063e 0xb84037806118a2) (w 0xc7e04885670aca 0x152c36381e30e99 0x12dc2768a330d2a 0xa7c1398bdb16c2)))) (q (q (q (w 0x20ec41087e1049e 0x5643ae87910ebe 0x8bc0f3432582c2 0x12e42e881b70502) (w 0x78c2a58a33096e 0x5643aa877d02be 0x164441b43e382c2 0x67c58e83b11182)) (q (w 0x18cc02c84d510e2 0x5045ed85d11112 0x56462880f50aca 0x1b1a1f4c56702c2) (w 0x1d341f484e509da 0xb6c16f82dd07c6 0x5640b0875f1076 0x159462883250586))) (q (q (w 0x203c37043e38ace 0xe145ed87ed0976 0xb0c1f1829f04e6 0x1d7c6288565064a) (w 0x159c0b081590eba 0xc9c195874c864b 0xca62118328864f 0x2442b3856505c2)) (q (w 0x23ac3da88708657 0x28cc2a5832b07c7 0xc9c14085d1096e 0xb8403783250632) (w 0x5643af883b0aca 0x2442b3816100c2 0x1acc6224325863e 0x93c16d82c10e66))))) (q (q (q (q (w 0x9cc140831d053e 0x13445ed85d103aa 0x171c2a58a33096e 0x1bc62883250e82) (w 0x20a43aa856505c2 0x5643ae87910ebe 0x2442b3816100c2 0x74c21842c1863e)) (q (w 0x8bc36e83830b52 0xd4417b422f881e 0x8bc3a686af0f4a 0xa041208889097a) (w 0x1824607829f150a 0x1d545ed8273027e 0x1e92117c75f1076 0xd441c18385060a))) (q (q (w 0x21bc3de885285ef 0x21c2192c14111f2 0x159423d84710f7e 0xb04117832b9232) (w 0x1d240ac8161063e 0x1bc62881e30a96 0x1842b3856505c2 0x259c46541e38122)) (q (w 0x1c5448c83250707 0xa0415286130dc2 0x3221f4c0f50ace 0x2322064c1e103b6) (w 0x21c40cf83b11382 0x3d40a0806109aa 0x159c2b282e100de 0x76e02c80910a96)))) (q (q (q (w 0x159417087c511d5 0xa920f0c0910ace 0x3242a5861703b6 0x1b1c34682f707d2) (w 0x13b427781e30e9a 0x1bc628822f09ca 0x20ec3aa856505c2 0x56403081610ebe)) (q (w 0xb0418f80910ace 0x2f6c359813e8193 0x187a0edc75f1052 0xd441c482970656) (w 0x76c25b8ae9013a 0x15943a484270636 0xb0418f88210eba 0x1840b0875f0192))) (q (q (w 0x78e048856702b2 0xe24117c3c90dc1 0x23843e188c085ef 0x271c465431b90ce) (w 0x78430f823d0657 0x1d34362831b064a 0x32418c832703c6 0x1594170806f01ea)) (q (w 0x1840b0875f1076 0xc7c048856702b2 0x7fc39940c98582 0x22ac14f87170c2e) (w 0x7862b28bdb04e6 0x185c13681d50f49 0x78e15282a30482 0x7f40ffc3b1033d)))))) (q (q (q (q (q (w 0x21ac052886c8637 0x78c02c831b10c2 0x151c0f0847b03f6 0x159423881410ac2) (w 0x5840ac875501ea 0x1104323860f0ace 0x29662885c70a96 0x76e5ed8b0f03b5)) (q (w 0x7ec43887c303f9 0x29418c81db08f6 0x1d042e3854b0882 0xb0430780c90e8a) (w 0x1bc6288471063e 0x5840ac856505c2 0x29603080910ace 0x2e7c1c483c703cd))) (q (q (w 0xa04061831d06a2 0x134c5ed85d104e6 0x1d542a48a33096e 0x74194854a8193) (w 0x1594170806f014a 0x23aa0edc0910ace 0x18443881db0f6a 0x1bc05288910632)) (q (w 0x2442b3856505c2 0x23ac4b988708123 0xd3c162818c814b 0x76e221876705fa) (w 0xfc0ed81590ecd 0x288c47341db8886 0x235a0f0c8e911c6 0x7f646a88d91446)))) (q (q (q (w 0x21bc4348a2310d9 0x7860f081fd0b42 0x1c5438d87a504da 0xd9c3a387550dc2) (w 0x153407a80d917e6 0xa9411f81db0b62 0x504224849d0546 0x164c2b38565007e)) (q (w 0x151c2b085ed0932 0x2d5c32541db8e96 0xfc0ed854b0a9e 0x76e2b284730ace) (w 0xd3c0c688cd06d9 0x153c0fec7590ece 0x16c42dd864b16ae 0x1c540f042c188e6))) (q (q (w 0x5043fa83670dc2 0x3643a9879701ea 0x8dc38d831c83c3 0x7841a5815f0dc2) (w 0x1d542fc87850e8e 0x126c22187670ea6 0x36408a8bf3093a 0x1d2c160854d0a96)) (q (w 0x159401f89a703b6 0x12642c9892f0ace 0x1d0c2a385610bda 0x28cc0478c2083b7) (w 0x1b8455887ec83c3 0x8fc3e083f5078a 0xdb41b787d70faa 0xb86001834f08ae))))) (q (q (q (q (w 0xa841a682f30be9 0x90c17f898906de 0xb84519808f03c2 0xfc4d385490e96) (w 0x16c40ed85670aca 0x34c13f41e18b76 0xd341b381b5053e 0xf341e4820481a7)) (q (w 0x17dc06986e1101e 0x1e5c3aa877d1126 0x2482069c0d90ea6 0x1b8438a892d175a) (w 0x13bc3f680d30696 0xfc06c875d1262 0xc7431740d38aca 0x1e5c3aa834d06ce))) (q (q (w 0x17dc10241b58ea6 0x1b8440783cd0792 0x1d743f68893036a 0xf2462441b581b2) (w 0xd2c370880f0c6a 0x13bc06987ed036a 0x2d5c3ae864b1262 0x7842a780d9022a)) (q (w 0x159401f89a70b62 0x21a2069c1db0ace 0x2120dac8e314ae 0x294c43788530756) (w 0x5042f6856109d2 0x2145d581b4810b 0x18dc1b386e10e2a 0x89c14082a3054a)))) (q (q (q (w 0xfc2a3889303e6 0x1d2c08a80d901ea 0x127c49540858e8e 0x8f4496892111f6) (w 0x214139829f036b 0x1d1c25b8bdb0882 0x45451984c90bf2 0x3640ed8565007e)) (q (w 0x34c2a585670a9a 0x236a042c0610122 0x1d2c43888eb1882 0x6d415041e18632) (w 0x57c13982370186 0x1d2c3a3808503c2 0x12dc2648bdb0bf2 0x11043aa8a330f0e))) (q (q (w 0x15342a580d9022a 0x159401f89a701a6 0x18404881db0ace 0x242042c0910e86) (w 0xc641f140c38e96 0x3144009801b054a 0x30c042806f00c2 0x17e2061c0910b7e)) (q (w 0x224c519821d0992 0xfc00e80d9031e 0x21c458488ea81a7 0x6d607a818f9196) (w 0x232443783b10345 0x12642c981b509d2 0x3d42f685610a8e 0x1bc2b381410e96)))))))) (q (q (q (q (q (q (q (w 0x6d60308091010a 0x17442fc82310501 0x76e51984b70992 0x34c0ed87430369) (w 0x159400e803f18a2 0x1842b380d90a96 0x30c042806f0122 0x279c3a483f4810b)) (q (w 0x1d7c3aa88210f76 0x114c171834f069a 0xdbc1b885bb0b7a 0x269c2a6854f1032) (w 0x1d1c34940c3848a 0x1524411882705c6 0x30c5ab88210b76 0x34e2b28567007e))) (q (q (w 0x21c446d8b3f1255 0x221a0dac8eb01b3 0x6f426241db972a 0x76c44588a112ea) (w 0x19545ed84e3125a 0x269c30781b502be 0x454080874b01ea 0x15942b3803f0186)) (q (w 0x24406989ad048a 0x2443a3808500c2 0xdd2042c0910e86 0x2c2449640c38762) (w 0x3d447588711196 0x244042806f0e96 0x1be048874300c2 0x1d9a042c47903f9)))) (q (q (q (w 0x2d5a048c44308f2 0x24425e856902ba 0x250a069c1010886 0x176406941bd8b22) (w 0x1c7c26240d38bb6 0x180439a851f03b7 0x1d2c48c41e197a6 0x174c3fe80a683fb)) (q (w 0x1a4c56b83e7103e 0x2a244a2837101b6 0x816122854d1032 0x15a410ec03b11a5) (w 0x176425e8b5702ba 0xdc15042278bb6 0x22bc4ab89a2846f 0xf411b427f8c1e))) (q (q (w 0x200410ec21d0ad2 0x9fc48c85d30b9e 0x404438892d1256 0x17cc1228205022a) (w 0x852102c06f00c2 0x8140da404b8096 0xa45a5420580c2 0x8de3a482048053)) (q (w 0x1d7c042815d0ad1 0xdb4121834f132e 0x2a1a13fc4bd06e2 0x236c49083ab0e06) (w 0xbc4496887111d6 0x9fc1ef83eb12be 0x9fe26785db18d6 0x5bc2718a190095))))) (q (q (q (q (w 0x236c4508bb70756 0x17344758a9510e2 0x153c54484cf04fe 0x2dcc46d404b8a9a) (w 0x9fe4758a9510e2 0x2464170c94f0bfd 0x173413f80d310e2 0x286451b885485c7)) (q (w 0x24642ff83ab129e 0x132c43888eb11b6 0x176c2ec854b18d6 0x12c089827f05c6) (w 0x1bc03087470b9a 0x1292025c237040a 0xd3c3af423780be 0xdbc2298b5104ff))) (q (q (w 0x9142a6854f1032 0x176c449856885c7 0xb8c229834f09d6 0xb8e122854f06de) (w 0x1b84346834d03e9 0x12f43048b170b46 0x224c2b484eb17b6 0x454223844d044e)) (q (w 0x8741718b570202 0x2fe42e441f5848a 0x7d42a580db0b3a 0x4045ab87550ffe) (w 0x8741718113022a 0x184102804b048a 0x5643a7404b80de 0x172433087f70ad2)))) (q (q (q (w 0x56407041f5899e 0x13c431f87ec840b 0xd9425e826d0dc2 0x102c3af8aaf101a) (w 0x75c10280070eba 0x2a245af82ff07be 0x153c267834b06da 0x75e4ac823f0a9a)) (q (w 0x1d5404281590ad1 0x7d42e98bf9132e 0x153c54484cf03ae 0xd2c5af82ff0a9a) (w 0xff41e784a4810b 0x203c27584e707b6 0x1b842d1880b0bba 0xc8c11f840f0fd2))) (q (q (w 0x1d745ab8113105a 0x2d7c04281010eaa 0x2f6a0ebc2ff0696 0x89e1c681f584e6) (w 0x57c2ed80d30ad2 0x1aca069c1010696 0x9cc603863f0606 0x315c3708bf30fda)) (q (w 0xd2c25d84b90b46 0xedc0cf42e39052 0xf2440742f390be 0x267431f87e90dc2) (w 0x101437042fd8696 0x9cc14c87e906d6 0x13c41ed84a505fa 0xd2c2ee84eb09ce)))))) (q (q (q (q (q (w 0x1c0c31642fd9016 0x8f449689210637 0x1abc2068b9f06d6 0x9cc60386870c7e) (w 0x2fcc30387ed0c66 0x315c37086c30932 0x12ec25c85a305c6 0x1d745ab811305fa)) (q (w 0x110408080070f92 0x7d218fc34b01a6 0x57c2b4838d05aa 0x2d5c089834b05fa) (w 0x167405381010eaa 0x44c0eb831f0a96 0x1bc0428b570ffe 0x12c1a58b5f05fe))) (q (q (w 0x7d62b1822683af 0x1b1c4968bab1241 0x1ad41b5899d052e 0x203c16283c50792) (w 0xd2c3f486e10e2a 0x1d1c35942279052 0x9cc603863f0606 0x132426881f5044e)) (q (w 0x2fe4325854b0886 0x20a40eb85d30b9e 0x2140808b570eaa 0xd2c5af82ff00de) (w 0x20ec2ca40858096 0x75e5ab811301ea 0x174c5fc864b160d 0x1d743aa832303ae)))) (q (q (q (w 0x9144ac810116ae 0xd2c17f8b5f010a 0x1772025c06f0096 0x1e9c3af880302ae) (w 0xa642524085897a 0x1f5c3f484570c7e 0x23840de88dc83af 0x1d040da41f590be)) (q (w 0x1840258745044f 0x176c0b18568852f 0x1c25e877b09d6 0xb16080811516ae) (w 0x139c278875f03ad 0x1b842b4808502b2 0x16f42e1872b0c16 0x153c4ac8a8906da))) (q (q (w 0x2d7c17f8a4b0a9a 0x9cc31f40858696 0x267417a81dc83af 0x8fc04b8aaf04da) (w 0x25e3a787690696 0x1c6404b872b06d5 0x8e40eb87e90dc2 0x13c42ed84a10e8a)) (q (w 0x245427584e709e6 0x292c2de85490b86 0x1d3c3c1875516ae 0xd2c5af80850202) (w 0x1d04171409785fe 0x2d5c17f81010eba 0x8e61a58b5f010a 0xb5640587430bb9))))) (q (q (q (q (w 0xfec3a080930875 0xa7414c8aaf060a 0x13cc1a5836b047e 0xbd414f429989e2) (w 0xfb43d4826d133a 0x1b8438c829906d2 0x16403487e905e6 0x15a425281d70282)) (q (w 0x13ac27384f108ae 0x34c11c82d5096e 0x1f5c04b854b0e8a 0x3d40808b570eba) (w 0xd8c0378061010a 0x2d7c17f83810096 0x2672042c2970696 0x1ea413689a105ea))) (q (q (w 0x4041f083ed0eba 0x214122895906d6 0xa5c1a582ff16be 0x1274492404b8096) (w 0x1d7c06f85691772 0x5a444c408588ae 0x21b204bc8eb10e2 0x25a069c867173a)) (q (w 0x1fec2e481e5085e 0xa8413582a50f6e 0xd541e583c30bde 0xc00f80150032) (w 0x1e743e780850022 0x1f8c3d184bd0f22 0x15342a784cf1512 0x543cd87f4810b)))) (q (q (q (w 0x58c449877b003e 0x176c2b4863901be 0x1b7c04284eb09e2 0x1e441df40858a9e) (w 0x13ac273823681bf 0x37c3ea87e308ae 0x2140028001043a 0x15342a78a89099e)) (q (w 0x216025806f00c2 0x37e0d5815701c1 0xc8404e81af0205 0x1fd415082a504de) (w 0x1d7c00f80150032 0x200c2ee821b01be 0x1e9c25e8c6b0f3a 0xc2a00cc4cf0fc6))) (q (q (w 0x288c43888db074e 0x5044908a4d174e 0x13ac2b488cb125a 0x21402580610032) (w 0x15342a7806f1512 0x115c3ea87908033 0xdc01e84a5111a 0x427584e70ad2)) (q (w 0x223401e8568813b 0x265c3c8847900be 0x6000809d0fc6 0x54150826b012d) (w 0x37c3af8011003e 0x12f463588030bba 0x133c00080190f4e 0x2142a78a890a9a))))))) (q (q (q (q (q (q (w 0x17e030806f0096 0x18fc438826b1131 0x232c0a088cf11d6 0x17c27584f10ad2) (w 0x2a2426780010032 0x1bc030854d0a9e 0x17bc2a640198096 0x66037801900bf)) (q (w 0x263a042c7490be5 0x25e2ec85db0002 0x214465893711d5 0x21ea070c0f5125a) (w 0x189a081c887037a 0x3fc44441638dea 0x12c03080e08357 0x1d9c51340198032))) (q (q (w 0x20b42b4827306a6 0x3860af85db13a2 0x37e04b835301bd 0xc22481f708fd) (w 0x31ac3d380df0fb6 0x57c2ed85690002 0x15342a784cf1512 0x37e33786268007)) (q (w 0x249c495860d0d2e 0x1d240d7c7071242 0x2edc27584f103ae 0x86e0ac8a8a83ef) (w 0x14da0fbc44103ed 0x1cec50a85910d46 0x23ac2ff83b10c02 0x246443889211142)))) (q (q (q (w 0x13c40eb81af0d86 0x17345db84e309d6 0x7c00a82a0835f 0x6ba11bcbbf0ebe) (w 0x110454488cb03ee 0xc2a6854f099e 0x2445ed4003925a 0x2140c741af803a)) (q (w 0x216496800301ea 0x9c40fbc03b1119 0x9c40fb85688473 0x7de3c5875302c2) (w 0x8dc3ec827308fd 0x115c3c987cf0472 0x682137c4b918ae 0x6214bc8670b26))) (q (q (w 0x184037804b010a 0x37e30680de80c3 0x2c0418e82d315c1 0x8e462783510f1a) (w 0x6bc0488b5f043a 0xa6600e81f70fb6 0x313c1a8878d1221 0x2443ed8b5f0472)) (q (w 0x8e600e81f7035e 0xa7614a872500c1 0xdf216ac3510dc1 0xd241c2829f047a) (w 0x6f446342e38e0e 0xbde1a882f685e7 0x203c18e82e30dc1 0x1c94446828105ee))))) (q (q (q (q (w 0x1d3c3c487550ebe 0xa0419682a485c7 0xf1412781e70462 0x1b8440785a70586) (w 0x1c94171826d070a 0x1e24003877f0ebe 0x110c26987470e9e 0x6bc3f484bd0ad2)) (q (w 0x174c2ea8bc30ebe 0x3d4037829d0b9e 0x740fb87af0a92 0x17402587250032) (w 0x8e414c41af852a 0x12c0d781610ad2 0x173c2e987250032 0x6be14a806f053a))) (q (q (w 0x1f2c0f3c7ad0dc1 0x8e63ed87e10fd6 0x110c3ac822f0319 0x15a4136823908fe) (w 0x56406e8bbf0436 0x12c46581af000a 0x174c2ea87250032 0xa54037829d0b9e)) (q (w 0x1b7c1818388831b 0x9cc0eb863d0d66 0xe3c05581dc835f 0x1d1c0d785630192) (w 0x110c26982810462 0x174c2ea84bd0992 0x2f0c037829d0b9e 0x7dc3b682371052)))) (q (q (q (w 0x308c3a78789111a 0x9cc025805d177e 0xa543928019003a 0x1d4408b40ab831a) (w 0x17bc2a540c9977e 0xa54037829d0156 0xa54037829d00be 0x86a055c29d0e96)) (q (w 0x1d7c13680dd03ce 0x6363e5801d046e 0x22320d7c0ab0999 0x313c2b4803d006e) (w 0x80201bc21d178e 0x6201ec1d303b2 0x74e14a805d044e 0x42b4847904dd))) (q (q (w 0xa54025806f02c2 0x20f42cb8b8a8003 0x23ac0ff81d790da 0x232c2a38561052e) (w 0x223402c80690e82 0x12c02e8141070a 0xa5403784990b9a 0x1ccc16f82d883cf)) (q (w 0x223413687a907e2 0xd440f38569011e 0x12f43c485a30dc2 0x1d3c3ae8a330fd2) (w 0x12c03780010ebe 0x7fc465408f852a 0x1d0414b88eb03ae 0x12645e2805900d2)))))) (q (q (q (q (q (w 0x2742b48a330282 0x151c07f808f09d6 0x173402e804b0ac2 0x6bc07a829500de) (w 0x1a600e854903a6 0xf0439987410d21 0x1f2c40d840d0586 0x168c37087e90fca)) (q (w 0x2efc10d826d176e 0x13ac0008bc301ba 0x1bc0348bd10ad2 0x6bc14a805d0096) (w 0x24b400e854903a6 0xdc0c640018156 0x202c3c587eb0fbe 0x742ee8803100e))) (q (q (w 0x425b84b90886 0x6bc14a804b00de 0x2b14438400183a6 0xfec47588cb006f) (w 0x7404b80698436 0xa5402e806f0096 0x264a047c1d30002 0x1c2c361860d0ce2)) (q (w 0x238c0fd88e511ba 0xfec01b40979172 0x17642ed82990436 0x23c2638443012e) (w 0x57c2b4847100de 0x6bc22081d30002 0xa5402e804b0156 0x6bc3a080848003)))) (q (q (q (w 0x17402581d300de 0x44654037852a 0x614a804b006e 0x16745db85c31259) (w 0x6bc055829500de 0x29201bc0010a96 0x6bc02e804b0b8e 0x139c00084a10a96)) (q (w 0xdc27585690282 0x2ac496829500de 0x23e38c82d4806f 0x4c4488bc9094d) (w 0x25c0348116812f 0x9b4513808f0f52 0x1f943f780c904e2 0x24544b687a30eee))) (q (q (w 0x2142b485c70b86 0x12c01b815f0bb6 0x152c2ce81af00ba 0xa5403781d30002) (w 0x248440288ea8003 0x3d414a804b1196 0x5045dc894e806f 0x232c1d881ff0352)) (q (w 0x223402c887111d6 0x308c3a8874f0f12 0x12c01b8273177e 0x407a829500ba) (w 0x27ac0d64001835e 0x23ac14a804b00ba 0x17c00140378002 0x12c03780370032))))) (q (q (q (q (w 0x6000829500ba 0x13a403040038e8a 0x2ac00084230006 0xbd46274001852a) (w 0x9d40ae803d0ad2 0x257c3ee87550152 0x230a001c7e7176e 0x220200cc85b05e6)) (q (w 0x219c46088e10fe2 0xa5402e8226806f 0xf04399403d8e8a 0x1f2c0c6840d0c22) (w 0x289c25a85d90b46 0x2efc10d826d04e6 0x26b42a68647000a 0x13ac000803d0a96))) (q (q (w 0xa8a030c29500de 0xd441c7824107ba 0x2d7c138821d0076 0x18408b8bc30eee) (w 0x152c2298bd10ad2 0xa5402e804b0a9a 0x2eda030c001007a 0x822034c95f080e)) (q (w 0x289c22380690482 0x15a4136827309d6 0x140ac8bbf0436 0x16f4000803d0c8e) (w 0x1614a806f0b3a 0x40a034c1f511cd 0x6403480d30fe2 0x17342b085470e82)))) (q (q (q (w 0x183c2de803700de 0x18414a805d0096 0x18201bc001088e 0x1a600080371422) (w 0x45c2b4850d0ee9 0x153c034801b17a2 0x1842ce8005006e 0xa5402e804b00de)) (q (w 0x16000803d0c8e 0x1844347808f05c9 0x1d54172401b8eaa 0x1b6c1f88732806f) (w 0x6c0ea861b006e 0xc040ee401b843a 0xde1368b01071e 0x18646081ff11c1))) (q (q (w 0x18400c81ff11d5 0x2e2c423406190e2 0xdd41d8819d11ce 0xc7448c801900d3) (w 0x21c403080590546 0x77c28a80370282 0x168c399874103b2 0x183c2e6804b0fce)) (q (w 0x1fcc30b823d01ea 0x9b4037864717f2 0x185404787550f4a 0x3fc088801b0482) (w 0x171c4d6854b13d6 0x414a805d000a 0x1640304037807a 0x1b741c482f503c6))))))))) (q (q (q (q (q (q (q (q (w 0x171c30787330e82 0x1a4030408584da 0xc7448c88710032 0x7640ef81dd1222) (w 0x13cc2b48141010a 0x9b401b84eb09ce 0x12c3aa8bf90f4a 0x191c307806f0b9a)) (q (w 0x23c120823d01ea 0x44400d86170c2a 0x1744d689eb01fe 0x142e3854b052a) (w 0x2af200cc001007a 0x1d0c58080030bb2 0x13ac01d87330546 0x9c42b4838f0dba))) (q (q (w 0x23c00c816116be 0x6c12086150c2e 0x26b42a580ff0222 0x1bc00285c713d6) (w 0xf4323829500ba 0x24b2001c7450002 0x232c43883b10f9a 0x4307829511d6)) (q (w 0xa5402e804b0006 0x24b200cc74b000b 0xa543c7401b8006 0x21c4000801b0c1e) (w 0x12c465829500ba 0xb1c4034037852a 0xe2c2ee840107fa 0x153c36f8bd1105a)))) (q (q (q (w 0x113454282470482 0x40258c6b01b6 0xdc00c80050006 0xe14a806f0b3a) (w 0xf614a805d10e1 0x8ea030c0191231 0x6f449540698a4a 0x23e3a4808591f6)) (q (w 0x144d6806f0b9a 0x18401e8001052a 0x2224070854e807b 0xc10d82710b8a) (w 0x142ed840313a2 0x1bc01e859d006e 0x10a44594003852a 0x21c444581270e92))) (q (q (w 0x6c02e80191232 0xa54000860f000a 0x10a425080848037 0x2edc27584e70e92) (w 0x2464438801b0b8a 0x1674001860f0032 0x17340008005007a 0x232c14a805d00de)) (q (w 0x12f2000c2950096 0x152c07d844d18aa 0x2e92001c8770a9a 0x28144954005971e) (w 0x22844758741075e 0x1b5a00cc425125a 0xc227401b8d5a 0x2e3c4954003935a))))) (q (q (q (q (w 0x23ac0018a5511b6 0x642ed85d910e2 0x66086854c8007 0xc01bc8cb10e2) (w 0xf61a58b5e8007 0x12e27584e70941 0x23ea02ec03d16ad 0xed407a89db135a)) (q (w 0x1534030c001116a 0x24b447587431232 0x2a7c49540038006 0x22d4496874100df) (w 0x1c2c51540978002 0x248204ec2590cfa 0xc052c0f515a6 0xe01b854d084a))) (q (q (w 0x24aa054c0011169 0x2954055c3b512aa 0xe47580030152 0x151c46083bb135d) (w 0x1dc421a40c981ea 0x9441ac80d38826 0xebc07a837506f2 0x3762b08bcf0196)) (q (w 0x3d408383bb1115 0x1534070c8710a8e 0xdc38380dd1232 0x17342b0860f10e2) (w 0x153206ec4250006 0x109406e8037014a 0x7ac1e88770814b 0x44c445843f0872)))) (q (q (q (w 0xed40c580f5031e 0x10fc197896e81bb 0x1dc2081c70701ff 0x44621f84390822) (w 0x29445a80dd0a99 0xe47580030002 0x29645b810d10b9 0x45e3af803b0ad1)) (q (w 0x8d407d8a7b032e 0xe9c1d28424824f 0x63e3a58002831b 0x3ec0a6811717bd) (w 0x86c61f8568822f 0x12f4201815f13a2 0x19cc58f419d976e 0x6be5308002835b))) (q (q (w 0x20d20dec59116f9 0xac20e9c591010e 0x259c23884af0df2 0x23ec54786810a5e) (w 0x1d2c52688db1232 0x152c4d680f50882 0x1c1c00188710a9a 0x18aa0eac425035e)) (q (w 0x260c0ebc67d0d2e 0x21a412c854b0882 0x75421281af0006 0x9f45dc88fa83b3) (w 0x1d74200867f0f3a 0x2d7c1c5838d0c5a 0x9641be83490dfa 0x1c1c46d892102a6)))))) (q (q (q (q (q (w 0x3d400e80fb0882 0x7540ec854d0a96 0x10940d780030002 0x153407a8986803b) (w 0x760d7801d031a 0x268a07dc4790ad1 0x3d40eac91913b6 0x183c05483b3031e)) (q (w 0x2a62a5854d003a 0xecc490809d1499 0x152c07a8441116a 0xc00080a90a9a) (w 0x44c42d401d803a 0xda04ec9af10ae 0x58407d401d803a 0x17344d6808e806f))) (q (q (w 0x1a5c0f0408f9232 0x248438187491256 0x740c78919011e 0xe0d780030b9a) (w 0x42c0cb8c3d0321 0x23e0858126803b 0x1d7a054c5ef0005 0x65c54b810b187a)) (q (w 0xfca093c15f0de6 0x1043aa810b060e 0x49c0fc821b071e 0x49e0af8001151e) (w 0x63e12c867f0579 0x1c2c0c8c2590359 0x21c2c881a4835f 0x12f40938bb6834b)))) (q (q (q (w 0x16742de85c3122a 0x49e54784eb0006 0x17c42dd801d0195 0x2a3c27581530b3a) (w 0x6ac224854e803b 0x171401b859d033a 0x23e04780ca806f 0x2edc110810b022d)) (q (w 0x32e001859d097a 0x111c229803b00e1 0xfcc2b48195043e 0x2edc3b2814d0326) (w 0x170c2de859d122a 0x5c44b540718a9e 0xcc419d82ce8217 0x86c0d98204822f))) (q (q (w 0xdbc2a7801f0eaa 0x1e0401e834b00ba 0xc1c0a983f2833b 0x66421683708367) (w 0x7760dd82ce83b3 0x133c4058b570a9d 0x77e2ce8bb70bba 0x29c3ff819d0ff1)) (q (w 0x29e01e859d03be 0x64a0cec7890499 0x77a0f0c14d0432 0x12c25384a10076) (w 0x79e2c885fc83c7 0x9fa07dc15d01f5 0xb142a7836d0892 0x5762ed84bd01f6))))) (q (q (q (q (w 0x25643a783ed0339 0x1524223844908be 0x16745db84e703c6 0x1741b6419d8b86) (w 0x16742ed84bd0e5e 0x26da02ec5c30696 0x120fac70b04b2 0x7de46d88cb0e4a)) (q (w 0x7ee20e841b059d 0x9ac4908397137a 0x2d1c493863f127e 0x176c2b488a10282) (w 0x7fe1ab84eb09e2 0x249a0fbc1f713e9 0xe5c13582870c7e 0x176c2b48a950282))) (q (q (w 0x43403884eb09e2 0x236c1d481f70006 0x69a038c001116a 0x23ec092808702d2) (w 0x2d544934125929e 0x15a45dc847103ef 0x11244d1875502ae 0x3620abc0fb0932)) (q (w 0x1c64fa80710e82 0x23ea100c3b511e1 0x674102c94f1692 0x13ac2b4814102b2) (w 0x232c01e805d176e 0x167447583b50402 0x16f42e18001116a 0x21c400185c71116)))) (q (q (q (w 0x1763a28071024e 0x23ac038c3a90221 0x236c00088b5024f 0x174c047864a833b) (w 0x31ac267854e811f 0x7444c381ff01ea 0x445a80030b3a 0x7fe0c6805d125a)) (q (w 0x30c4100c1f51241 0x2d1c3a989270f2e 0x5040a88147002a 0x8ac2a781930332) (w 0x6340ff888b020e 0x236c00088b506ae 0xc438819d011e 0x5400f81d883ff))) (q (q (w 0xc047805d108a 0x2520ecc10d0a9e 0x79421882dd0182 0x1df41d081b707f6) (w 0x1d5438882870ed6 0xdc431c8015124e 0xd2436f834d0332 0x764563822b07ce)) (q (w 0x15a40a08151028e 0x133c06584eb09e2 0x232c08682210a9e 0x21c40ce808f03fe) (w 0x445a80030b3a 0x444475408f91b6 0x23ea04ac8db075a 0x3d40d581a501f6))))))) (q (q (q (q (q (q (w 0x146c18880ba8183 0x248202bc4ad00ae 0x11c413d8609031e 0xd4142810b00ae) (w 0x21c0d2811b001e 0x11040ab894f11f6 0x2d1c49389190a9e 0x22d41ab83ad02d2)) (q (w 0xd645088db0002 0x79c2a7815711f5 0x236c00088b5006a 0x3040f987991232) (w 0x16742e687e7176e 0x21e42e280a91232 0x24b412b81690006 0x22d404783ad00ba))) (q (q (w 0x80201ac8db0002 0x249c27584f1127e 0xeb412b8169168e 0x236c00088b506ae) (w 0x174496808f006a 0xadc18c8430806b 0x8f41b483ff044a 0x1d8c06d824900da)) (q (w 0x2d543aa874f1242 0x129c4938101050e 0x133c5dc80fb0a9e 0x222c63581250996) (w 0x2a41d6818b0b3a 0x22840b4807f0022 0x15a423888db02de 0x25401a88cb0282)))) (q (q (q (w 0x445a805d011e 0x57417040118006 0x4402bc5c507ce 0x16742e6816f1142) (w 0x2a448c818b11b6 0x23c04a80351196 0x460018001116a 0x133c44581e30249)) (q (w 0x16745db85c50996 0x2762036c8db075a 0x31ac09284cb099e 0x15c46d83ad1116) (w 0x16742e6801100da 0x232c05489190316 0x1740478095006a 0x460018001116a))) (q (q (w 0x268c02bc95b1499 0x222c092849903c6 0x139c05488db075a 0xd446580110bb6) (w 0x174496808f012a 0x1b60018001116a 0x1b7c2288b47124d 0x20cc563845f0692)) (q (w 0x15a40a0806d07ce 0x232c00884eb0bb6 0x62c1d68095006a 0x22d400188db011e) (w 0xef407040118002 0x7448c81b30a8e 0x1734000856110e2 0x4402e892d0006))))) (q (q (q (q (w 0x1c1c4a08896803b 0x1b608188ea806b 0x222c2e6803705c1 0x1b40018919006a) (w 0x24b4054801d0766 0x4400088b500ba 0x9640eb8a4c806f 0x126402584411346)) (q (w 0x13ac2b48141040a 0x22d41d9806d006e 0x7402e892d0002 0x2dec47540378152) (w 0xd2c49d882d07f6 0x164426c85368097 0x180450a873b140a 0x138c47583b50bfe))) (q (q (w 0x228405381df158e 0x232c01e834b0096 0x740548919006e 0x22d402e892d0022) (w 0xe00085cd0006 0x286a008c01f1769 0x18d4370401d8dd6 0xdb4125875f0c2a)) (q (w 0x1b5a01bc54f06de 0x102a025c52f0d02 0x15341b78037003e 0x9241b5405d8a9e) (w 0x1c5c370408787ca 0xd7c5a3408f97e6 0x24448a854a812b 0xff44ce40a788e6)))) (q (q (q (w 0x236a054c27d0f52 0x3065ad80bb80e2 0xc00088b510e2 0x1b404b40cb91d6) (w 0x22d406583b51196 0x2eca036c8eb0002 0x22d41da89191352 0x25e06588eb0002)) (q (w 0x1742b280370581 0xd2c01e81590a9a 0x2ddc07a809711b6 0x24643a185670282) (w 0xed400185610a8e 0x23ac00088b50196 0x184047403780da 0x4543aa8915014e))) (q (q (w 0x11cc0ac803d0696 0x50410282270aca 0xc0c5806d0ace 0x23ac1da80370bda) (w 0x18600088b50196 0x153c2a685b70121 0x89c0ac856500c2 0x62c2b38141040a)) (q (w 0xed401b85ed0006 0x445a80cb11d6 0xb6c2238aca80c3 0x25641b6854f003e) (w 0x236c1a5803d02b2 0x18449680dd0222 0x17b42b38141040a 0x32c1da806d006e)))))) (q (q (q (q (q (w 0x445a800311d6 0x81a01bc745003f 0x8f41288b170d16 0x249c0fa83771242) (w 0x24b43838357168e 0x22d4465818d006e 0x5045ad88db0002 0x268a01ec0030ace)) (q (w 0x11c424c847703ee 0x1b64ba84c480c3 0x1a45268c670c01 0x24b42678c6b0b36) (w 0x153c03088fb0bda 0x445a8b5b11b6 0x7f42b2847b021a 0x228401e80190e8a))) (q (q (w 0x21c400f8567029a 0x441b840698006 0x54403483e70b72 0x6426780030ace) (w 0x21c401e810d0a9e 0x138c35f4011803e 0x10742298bdb18de 0x19e41d089210276)) (q (w 0x249c3888b55050e 0x23ec02e83490022 0x11040fe85ed00c2 0x643a2854f099e) (w 0x1594238803d021a 0x5340a881471142 0x2d6c46d85670282 0x22d4001854710e2)))) (q (q (q (w 0x2d1a008c01f0002 0x1d2c102401986ae 0x5040088001116a 0xf6001801f0ace) (w 0x152c220819103a9 0xdc49687070e96 0x3d401e8477124e 0x445a80110766)) (q (w 0x176001801f0aca 0x1740d580351115 0x5842b2803d08e6 0x441d980030ace) (w 0xdc4968001116a 0x1742a4861c806b 0x8f400c89270c12 0x95c1bd892102d2))) (q (q (w 0xd446d835712fa 0x3d401b892d0e0e 0x445a80110766 0x441d9803c8033) (w 0x249a01ac001116a 0x126423b89a3035e 0x153c2b28441006a 0x6400088b50006)) (q (w 0xd60e98a4c8033 0x445a81bd03f9 0x7c2b380f50282 0x7a01bc0110006) (w 0x287c167403d8e96 0x248404380a905e2 0xd2c39d869f0d2e 0x11dc3a2892d149a))))) (q (q (q (q (w 0x57c450803711f6 0x44c44580f50002 0x4543a987970eba 0x7c2b38565007e) (w 0x6446581010006 0x249c04a800e806f 0x2dac0cf847700fe 0xeb448c81a511f6)) (q (w 0x3d401b88db0e96 0x5040088001116a 0xc00f85650ace 0x2d1c37e8830806f) (w 0xf401a8918807f 0x11c40088001116a 0x23ec001801f0aca 0x8f418d892c8023))) (q (q (w 0x19cc30689590e8a 0x1844d1892711b6 0x1104008849908ee 0x232c2b280370a9e) (w 0xc45a801f0032 0xbec13e40018002 0x461438b4c8007 0x660f581bb01a5)) (q (w 0x23042a383bd0191 0x5342b3401f90b6 0xde19b8412806b 0xadc15f867d04d1) (w 0x153c22383f2807b 0x2d544fe8be280bb 0x147c30040618e22 0xfe33b803e80d3)))) (q (q (q (w 0x19f434b870302c5 0xb6c126407f9446 0x23e1fd8438810f 0x40a048c3350875) (w 0x41c4384095875e 0x133c63540979116 0x2a660282be814f 0x62064c2551391)) (q (w 0x1ae4322401992ca 0x34e26c86008197 0x18a2039c0731565 0xb3a06dc6970cfa) (w 0x1dc00740dd8d4a 0x3ee5b2862881c3 0x18b4314802f16c9 0x1ce19c80728203))) (q (q (w 0x18aa081c25b08d5 0x1862085c69908b6 0x19c25241118e5a 0xb3c4dc80ca8227) (w 0x13fc08b80a8822b 0x2d1c01f835d0c62 0x59c00740a9850e 0x27ec007411b82da)) (q (w 0x51e30a854e824b 0x1b620a8c41d0741 0x11c42b241578d36 0x2c6408b8b2e82b3) (w 0xb3a0aec67d0d2e 0xe8437e835d0196 0x1a0a0b0c71103f6 0x11042a7416385b6)))))))) (q (q (q (q (w 0x10fc01b843882cf 0x5b6184896e806f 0xa4a0b7c4130421 0x24ca0c6c3990eae) (w 0x25ec40c418f8372 0x67635b813a8323 0x11aa0cfc6b70dad 0x18a401881a59732)) (q (w 0x1c0c34b866f0c4e 0x97c31641ab8c1a 0x14432441b388c6 0x6de12f81a480a3) (w 0x116c262851d0db1 0x6e6313871f066a 0x6f645281ab1055 0x27320eac70315cd))) (q (q (w 0x2e0426241d79472 0x77e52888a483b3 0x288c58c86f50371 0x24820dcc6970e06) (w 0x7960dc81e39762 0x24aa0dec64f037a 0x6f40f3c8b50cd6 0x1c0c1da80fe837b)) (q (w 0x151c0de8b1313be 0x3fe0008871124e 0x3243b889b90571 0x7d6306884b04b2) (w 0x79632781e511f5 0x189a0dec1bd124d 0x6ac45641b7836e 0x189a0d5c2b31162)))) (q (q (w 0x36c34b825b034a 0x193c4f487030c1a 0x7de2a3892b034b 0x7dc5ac8b1310d5) (w 0x19b433486630356 0x407f85470932 0x21b40dc886881ff 0x6e445641f790c2)) (w 0x7dc05588a51162 0x195c32880010c9e 0x2ae07f80010cb6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,10847144917140509089798),(2,138551418609845),(3,220453289377796),(5,8523409190731656716435),(8,8523251547150365376681),(11,8412530502476195242009),(12,58337460013469434752770196),(13,1085495067505197167),(14,9224475523229636878493),(15,5131999339785488187949831695007765),(18,574473094970082798742581878982),(20,98967322140813),(26,51682885230617),(27,106115221495967),(30,4888516330822665503396764843049092),(31,72846303919357355160314006),(35,65289927187904617560326279),(37,8892402623947866505385),(40,74357498236005667501695111),(42,9076770979996205637767),(43,16980418625),(46,3210116314927640789012),(47,53332689985556),(48,8855477612800871088297),(52,132506252460239),(54,139104395935950),(55,106115020169328),(56,12953510057),(57,6383334645262242160775),(58,247725469846462489),(62,65289853509024612403519621),(63,1139543212245418153),(66,1013431972217618504),(67,10773348932546904498180),(68,7379454324941129851014),(69,900812294652559497),(70,954862087519273109),(71,12953518143),(72,132504104714426),(73,106114751266832),(74,139101174407337),(75,85772108210197),(76,76473450466214450725904529),(78,810733705034899477),(81,74357830281905344559374511),(82,6715425574331791884309),(83,37480242601799905253564444),(84,4888635188481643178648316107104406),(85,9334921743859576274968),(86,4990022472863264925714901640593543),(87,7969961829224622252167),(88,9335137989218249908424),(91,125908511531209),(92,113260906021007),(93,12953395254),(96,869287643123998745),(97,869294244891926676),(98,8781695141208057897161),(99,76473007568710248244330646),(100,9335097462319832473769),(101,74357830281905344559308966),(103,56631627014151),(105,130307229204685),(108,106110388715544),(109,76473561187226685007012004),(110,1139541013222080686),(111,9003096605238333579460),(112,761192459464155268),(114,108312298430598),(123,1098996520874180756),(125,4949482416688578056022604863799428),(127,9334921752106047807512),(128,604184865318429938479321612437),(129,69218825511269061470003365),(133,8892375604549394178212),(136,4612154448320549068868),(137,3837283095438648614929),(138,609139345669368582630597296297),(139,132503634845865),(140,3837283095438648746009),(141,87421443301508),(143,9335079421529151479956),(146,74356280539203979342659716),(147,12282306624),(153,972894630990553221),(157,1071984270166769830),(159,495452590638030889),(163,454917993894551572),(168,74355690216367624021074070),(171,8892375604549595300013),(172,13355434071),(174,1139543212245508265),(176,596757225156310956348273844374),(177,37479061866046405432614940),(179,13221142548),(180,84122774044726),(181,7969961814929628668051),(182,139104597041329),(183,8191223658023794983062),(195,963857191877664901),(198,609136019684333933976354177192),(199,6383316630863732703379),(200,9334520931187173957652),(206,8892375605649039999142),(207,8892375605649107181744),(210,76473450461716898882330729),(213,626461740326296290246133579816),(214,9003051565391419875492),(215,1040457421158785193),(216,1572961),(217,73753035317191153861173381),(218,61576946565144),(219,42041784859019080178030195491615449253),(220,9335137996365947805889),(222,76472380379399642256556104),(223,1126021967331434643),(230,116010960257179),(231,981886983952621719),(233,8892344063958369771673),(234,9335137996365948010660),(235,131956697530473),(236,139104597164236),(237,139105066926284),(238,783720903834050715),(239,1080973873006846024),(240,391830211957825556),(241,15302197353),(242,9335137974921376637000),(243,16107503721),(244,5866771763604195762316),(250,626467786099367260074792100009),(253,105015642783903),(254,1835073),(257,117110136283270),(263,468430992873914404),(269,47832917008403),(272,391848903789715476),(293,454892702778163205),(316,2089231806845254059076751080964100),(321,9076883578782177681577),(333,9334867734200427782212),(340,833265998501306502),(341,1139536064345972893),(363,1139516820879220900),(375,130303739011220),(380,3837386668333064380454),(394,131401304367238),(405,139099227979828),(410,132504104681649),(429,972894629849899161),(432,100067639189659),(447,1139516820946329748),(449,16980590644),(451,970576426634427123838486642694),(459,855785096552431766),(461,74356059178275094828253334),(463,8523251547150365401238),(491,9076897086833086128283),(507,1031423831544316038),(508,3837386668332527419400),(521,106115691282591),(542,869299193969508521),(554,74357498236005667501957255),(563,8560320698775009263749),(567,279253417023758361),(576,132504104714385),(596,900803498021822473),(597,72846304040972138493558980),(601,1098979476296319109),(614,2064481),(645,9335079428127228076200),(649,3837359656632179695633),(651,108312969494662),(652,1031430429822328980),(665,8781695141208258961583),(683,118761551593620),(687,34088551882774),(698,8523395679932774531204),(701,1013428127551529110),(711,117111478493317),(720,7969862735186191630484),(722,118761551470739),(730,9076798001593970114583),(736,981902929958609095),(741,74357461157846294518423702),(747,609136625549358428175966994566),(751,106114684649502),(792,1071984270166614182),(810,3800484172986658922532),(834,1049465172316979241),(888,7933050317332106633369),(889,391843406298685460),(910,106115691372716),(915,45340178904179563020337176),(925,2072812),(927,382838957366747161),(935,213856219611140),(936,468396903785209861),(937,216055242866692),(938,218254266122244),(939,106115221545127),(941,65289669010057028514799751),(942,222652312633348),(944,7748447747163028619411),(952,106115355779241),(953,8338896686503584120904),(970,3186983),(980,222105241501740),(981,4132570614954423861292),(984,73752887662149029665603725),(985,486445941273698372),(998,9335079428127295185064),(1000,1040449725718405270),(1011,217709342736460),(1028,8523251547150365327510),(1033,3187055),(1034,1139516820879220884),(1035,1067478469435760772),(1036,3984965149811403989012),(1038,134702322122836),(1041,3984965149812410720297),(1045,125357748199465),(1047,8560329705973257527462),(1057,756683907134595081),(1061,1031430430090764457),(1081,711654505246302225),(1102,9335137994715271078064),(1143,1040445326731427912),(1154,123709488226505),(1161,4888635183343634662821144357437576),(1169,8892330560307252625504),(1172,1013428677307343007),(1175,56631157776457),(1178,108313439240333),(1180,382835107532316694),(1182,1035950524204638342),(1183,495453140528439366),(1184,16980541619),(1188,8523364151435908554902),(1189,9002984002601856114889),(1193,972894631259349140),(1195,132506252288153),(1196,30240126828564),(1197,16980517093),(1198,84122639433780),(1200,7932928714643804070023),(1201,1085473625820561577),(1203,16980590773),(1204,1099002018566676628),(1207,139104596926638),(1208,1139529467276443796),(1210,16980517069),(1211,8892375604549595537584),(1212,7010591510958125162646),(1213,2072685),(1215,1139534415481462938),(1216,16980476083),(1218,9335137996364538290345),(1221,8560320698775009566884),(1226,32989040255012),(1228,1139531116677685405),(1229,76473561146694288360972484),(1230,34088551882790),(1231,75566866777478066511241399),(1232,3837377660034230853670),(1233,125357748035653),(1234,76473634987712128990462130),(1235,53332018634781),(1236,132504104665271),(1237,8412616123095850721344),(1238,55531511914569),(1240,12953444519),(1241,3726571104149598183449),(1242,8412616117598292582454),(1244,1040433780048076967),(1245,382836208453320729),(1247,4058752127206357917734),(1249,382835108740366361),(1250,3136194219649335025689),(1253,3800308532600386084889),(1255,1126004372998119578),(1257,30240126844950),(1258,3726571094801937383449),(1259,7674638263315883761806),(1262,609136020532996765652469596294),(1263,16107995241),(1264,1085498367650930864),(1265,51682885427231),(1268,15302459497),(1270,74357239914028594649227462),(1271,8523409192380991725769),(1272,972895730301067411),(1273,55531042054164),(1274,1572989),(1275,8412616123095850680340),(1276,9003038031501988372648),(1278,131957435981998),(1279,9335083931727325225110),(1280,972878685790216327),(1281,123709555318985),(1282,132504104665247),(1283,8412616116498780815380),(1284,1085491219751690447),(1285,123709756735703),(1286,7969898764533234868357),(1287,972878684850651271),(1289,972878684850667653),(1291,1139511872941891652),(1292,106115221610641),(1294,101167217582213),(1295,102815008792724),(1296,126457259827241),(1297,139105000104165),(1298,869299743926714533),(1300,58337533813963676439658654),(1302,968391031027835033),(1303,139103322177741),(1304,8302021240249378193558),(1306,8892371100950437871782),(1309,1098998719897436308),(1310,8449437547608159715461),(1311,8892402627797768069296),(1312,495453140528439334),(1313,56631627399206),(1314,959367887847833753),(1315,73753367372096930460377261),(1316,73753367372096930460573897),(1317,68725181423645),(1318,1966145),(1319,16913399873),(1320,131954817966121),(1324,125355601207437),(1325,1026930676807311390),(1326,131956697792617),(1327,1026937276695650388),(1328,2064449),(1329,1098995421160833093),(1330,604169449115414445713342537749),(1331,1080956276592681000),(1332,9003074085041173471396),(1334,16980566260),(1336,1139536062399815848),(1337,106115355779217),(1338,9076770979996407218326),(1339,1787959290313760772),(1340,9335151505514488570004),(1344,1031448024021876937),(1345,9334507411593541099561),(1350,34088551653395),(1351,47833453879321),(1353,414377897445457925),(1354,106115690315806),(1356,1098984424232886436),(1357,247715573772001300),(1358,16980541627),(1359,132504104640681),(1360,25389360799403214108672004),(1361,1098997070630109317),(1362,1026932878649893029),(1363,238708374383042582),(1364,46733808017433),(1365,16980590805),(1366,3726625152843020312601),(1370,67103352950442793689596052),(1371,132506252460177),(1372,279253416822431769),(1373,1085491219885859022),(1374,2361467001749538963486),(1375,74357719601440902302261449),(1376,12953452607),(1377,8412674679794329624733),(1380,8523368657784919343254),(1382,132506252460250),(1383,15101198431),(1384,15101313105),(1386,9335151505514488570013),(1388,70125630596977422077821064),(1389,106115221553215),(1390,9076798002144061571207),(1391,106114684649631),(1392,33852284393686771224117264),(1393,1080994217999245484),(1397,454896551270432809),(1399,9335137999112780685444),(1400,328780366661992465),(1401,70124818773587398310961287),(1403,1139528917520589001),(1404,3837386676580274069545),(1405,118209782145156),(1409,247725470584791078),(1410,1139528917520195737),(1413,67076786413621),(1414,32989040254996),(1416,8892393620597372362921),(1417,132504104542361),(1419,59380540940324),(1420,139104396026043),(1424,74357129233564152391417988),(1426,9335151509362980856004),(1427,1139529467276435661),(1428,8781695141207319584934),(1429,1040449724912705683),(1432,8892393620597305114799),(1434,9076798003793396162710),(1435,72846340934460285912645768),(1436,7969898764532966408327),(1438,7932955736241568268438),(1439,132504104657049),(1440,1648379043718479911),(1441,752158319288533062),(1442,1139529467276443844),(1443,8523224525002509721750),(1446,8523251547150365376678),(1447,589329584920792349826102902918),(1449,604186074354943536044875022504),(1450,1040457421293019305),(1452,131956831232073),(1453,51682885427225),(1454,238707824627228694),(1457,9335097462319832539309),(1459,130618134431408136),(1460,40878466961410820634091620507504132230),(1462,12953567281),(1463,123709354016969),(1464,132506252386505),(1466,131957302001805),(1468,1130537661184376980),(1471,15101264079),(1472,16980541659),(1473,7969862727489610219653),(1474,8892393620598848618670),(1475,9335137996365679403184),(1478,132506252411085),(1479,132504104657077),(1480,463926291520102436),(1481,1080994217998917780),(1482,1139542662422175892),(1484,16980222149),(1485,123709555286161),(1488,4058752127208975425609),(1489,391843405828882440),(1490,2064624),(1491,16980517037),(1492,1085491220154327241),(1495,118207768879236),(1497,1966177),(1509,8301994201055266766984),(1510,138551418560681),(1511,117658348167263),(1514,1139534415213011140),(1518,124808865546388),(1519,391848903789715464),(1520,30829305680793252013326340),(1522,999917878961954963),(1524,454892702778335252),(1525,3136194219649267900441),(1526,123709488234649),(1527,130305081458861),(1530,8560329705974398263431),(1533,16913006705),(1535,7969952820925856006277),(1536,391847256133115929),(1537,1071983720276615337),(1539,463904850171043881),(1540,81915763957782),(1541,139625333820366856),(1542,382835107062530056),(1543,3837386668332997222408),(1544,959350843269759108),(1545,1783476585434300445),(1546,1139529467410686085),(1547,68009493773203470409785497),(1550,9076901570639759335590),(1554,3837251556495415607321),(1556,1035941177416278159),(1557,454910296507981849),(1558,106115154444447),(1563,3837283095438514528281),(1564,143617668984422448746939432964),(1565,963883583378350231),(1566,391843405828792327),(1569,8892402629996791070865),(1571,468430992672546863),(1584,1013432526336262303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968621 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc05586590001 0x3fe33d81b88157 0x24aa0dcc52f1139 0x104c04841f783ca) (w 0x19ac14a81f68123 0x194449341f78002 0x248407f88fa83ff 0x406081e48403)) (q (w 0x21c39f42059256 0x3040de40879376 0x410286570a8e 0x277c0fa89268183) (w 0x7a0dec3af0c9e 0x22d200fc18b021a 0x43402f41f583ee 0x151c491405f9196))) (q (q (w 0x24ac2e6818b0ac2 0x197c05580c100be 0x10f446d42058002 0x80449542078682) (w 0x2ac02f80c08413 0x846102820080bf 0x1c0c11e81670359 0x232c4ef89271376)) (q (w 0x24aa0b3c0ab0002 0x7c10881670cae 0x1734000856100be 0x7e0fa80ab0182) (w 0x249c21b832f00c1 0x81c46d83a913be 0x249c030892080bf 0x195c46d805f082a)))) (q (q (q (w 0x81400f82090d86 0x75a00fc1f50002 0x197c037860f03ca 0x195c0de405f8002) (w 0x17c45a82011256 0x7e0fb801f0002 0xcd202fc6b90095 0x69449340619632)) (q (w 0x198c0d586591256 0x7c24c86690cda 0x67200fc5470002 0x116c4cd406f890a) (w 0x7e00f88ea8157 0x288a060c51d033d 0x1adc26241678dea 0x67e34f82ce833b))) (q (q (w 0x1ba437281c10b5d 0x6ae35b8abe834b 0x18a20d6c69d0989 0xb3a0decb5305ce) (w 0x79637a87210146 0x91446d8655124d 0x7de3378a6883eb 0x1ce439d872101b9)) (q (w 0x546145815081bb 0x542100c23f06d5 0x16b42a241518e22 0xd744cf83d901e2) (w 0x8162c289ee81e3 0x42a103c57f1829 0x19d4037410b8cf6 0x8263858ad480df))))) (q (q (q (q (w 0x36a108c3ad182d 0x1c2c0d940db8e06 0x28e38880a28367 0x303a0d5c6750355) (w 0x1c0c06e421d8cb6 0x661d7801881bb 0x2a2112c27705f1 0x91432a40a98cee)) (q (w 0x82610482aa844f 0x2e8a117c6531741 0x1c840cf423180d6 0x1b5a11bc7390e76) (w 0x212211cc51d0d76 0x5640e9423b8a42 0x2a427f8c3a82b3 0x7da054cc0316aa))) (q (q (w 0x1c1c337860d036e 0xec43e641b78d2e 0x21ac083888483a7 0x9060fe801e847f) (w 0x22b2123c82b1149 0x91e41582470cc6 0x249a126c1e30001 0x77a127c8b50cb6)) (q (w 0x7f20efca5114ce 0x22d433688fb0372 0x432781bd003e 0x6e638186970c1a) (w 0x1c7c0dec1ab0989 0x293400f41fd8dda 0x6e60dc824c84af 0x6dc22d81fd0e69)))) (q (q (q (w 0x93c30681b90c4e 0x1c0c000864f0a8e 0x6de12b824d0d2e 0x4340dcc95710e1) (w 0x7142d7424d9196 0xb3c37d845d098a 0x11c414186491226 0x20c2b385690b9a)) (q (w 0x5040bb817d001e 0x58410881e500de 0x151c2b08711050e 0x193c0db852f130a) (w 0x2d6c438406f8002 0x10b449c408382b2 0x21443881530e7e 0x1bc46d80830b9a))) (q (q (w 0x198c36181b7003e 0x884438406f8002 0x16442fd408382b2 0x20c2e6822110e2) (w 0x14bc126806f1142 0x449089e91196 0x7e120801f036e 0x7c037c1ff1241)) (q (w 0xb3a00fc95b0002 0x23d2041c707153a 0x246a042c6630ca2 0x21604288f30cb2) (w 0x2614041833100bd 0x432789e90a5e 0x1bc120801f036e 0x59c06d405f8002)))))) (q (q (q (q (q (w 0x6dc00f805f04b2 0x1bd43738738803f 0x7e00f825680bf 0x36e47b865711e9) (w 0x155a0acc6b90dad 0xccc4b74161805a 0x162c5cd41678876 0x5de48c88fb10aa)) (q (w 0x8520bec6651031 0x262a059c5e90166 0x10fa0dbc60d0ce2 0x2da20b6c43902da) (w 0x5620f2c2870e22 0x56611b83430a6a 0x7fe1ef83eb0f51 0x84a108c34d06d9))) (q (q (w 0x13e427b831703ba 0x191427f84c483bb 0x15744dc84650c92 0x1bb437b87210e3e) (w 0x84e339860d0e0a 0x8864c086cd0c61 0x84a120c4650989 0x1cec39c8b950d4a)) (q (w 0x9363a983868427 0xbbc49a871d02cd 0x1cec39c8b7903e2 0x95e1af800e82cf) (w 0x1c14445816711b5 0x84c1dc816c84b7 0x96c1c087051116 0x215433b81588427)))) (q (q (q (w 0x5660358067116a 0x18145bf80b11575 0x2022058c58d12ae 0x1a7c048425b8e3a) (w 0x24639c873b0e42 0x9be07e810f0eb9 0x7fa138c46d1689 0x1c0c0fb41ff84de)) (q (w 0x9be1a58aea83ef 0x92a13ac53b0ab1 0x9cc1c6410f821e 0x1c14048424b8696) (w 0x278c01a81b484f7 0x15845e784230d86 0x120442a40359142 0x2ecc13d8034836b))) (q (q (w 0xebc21b40358362 0x1a8c262427d8682 0x63638e818c84ff 0x288c03f871f0481) (w 0xa0638f8a2280ff 0x3d408281671115 0xa1605888708507 0x1a2c2ae84411045)) (q (w 0x3d439c873b0dee 0x1b52149c7050322 0xa4c49042978a06 0x256c46581e3116a) (w 0xa6601a89188527 0xb5c1d184b304c9 0x244450426586ae 0x23ec03581970432))))) (q (q (q (q (w 0x1acc09f892703fa 0x54c27182f11026 0x21c426280831072 0x2484445874d11b6) (w 0x1b0c01a8725116a 0x2e9c13284230412 0x259c38f805f0e0a 0x1c14531829a8123)) (q (w 0x24209fc9670dee 0xa4c39d869d03a6 0x74e14282988123 0x65c0358b7111f5) (w 0x22d4475888b0456 0x249a132c20902a6 0x11dc450814102a2 0x1ac4d98bdf032e))) (q (q (w 0x15742c5844111f6 0x23ea0a8c70512e2 0x159c03585cd1752 0x17a410b4285832e) (w 0x22840fd81ad016a 0x1cd41428141029a 0x1c1437b853b039a 0x1940bb40b5859a)) (q (w 0x3d40cc806b00cb 0x20c1ab80b502a2 0x22d444588db0456 0x824132892111d6) (w 0xa6401a81d3174e 0x2464ad80910526 0xb3a05acac11801 0x1c8406481171662)))) (q (q (q (w 0x54633e86970dea 0x1b203fc15d00fd 0x5de555815d8e3e 0x576465815d12cd) (w 0x23ec0d6c22f124d 0x12c36b86771242 0x138c28f86bb0d66 0x1d3441c881302ee)) (q (w 0x108c36180350e4a 0x1c1411b82f10682 0x7363828b8082ef 0x2c320e9c22915e1) (w 0x5dc14c41fb820a 0x11dc49341778122 0x5665ef856b02b2 0x1b5433b86ad0359))) (q (q (w 0x1cd43908117170e 0x734262869d0a52 0x2dc4382892111f6 0x22840a68158822f) (w 0x23ec03485cd0bd2 0x2c4438870511d6 0x2a8c13840b196e2 0x2c408b41598e0a)) (q (w 0x1fc14c809102ee 0x11dc54740918122 0x2e0459384c48163 0x45e382858d0c0a) (w 0x222c109816703e9 0xd8c0c880f5020a 0x23ea0bbc8710e0a 0x155446d82310b16))))))) (q (q (q (q (q (q (w 0x2e6437b83a301ea 0x232c4b38a71027e 0x248443881d902ee 0x45c0eb8705116a) (w 0x23aa0d6c0910532 0x1a8c39d41f5949a 0x6b40e68209898a 0x2dfa0d6c09103ea)) (q (w 0x1945d141cd8b1a 0xe8c07a88db0462 0x5dc4658a71027e 0x73445a892110e2) (w 0x24401a81d703ea 0x31a01ac1ad0532 0x29e2032c1950282 0x123c32640c78e0a))) (q (q (w 0x63209fc6bd051a 0xee404741778746 0x192047c3811802 0x23c46d871d0506) (w 0x1a9437c87051196 0x2a0447d806b0e76 0x22d44388aab0dee 0x2a3c0bb88da80cb)) (q (w 0x3c09f892708ee 0x19406381370246 0x23ec39d86a5059e 0x1bdc37c87211502) (w 0x21c455586ed0dea 0x6b401a81f5039a 0x36a01ac2990122 0x1dc405a406596b2)))) (q (q (q (w 0x45c4388aab0e42 0x232a047c299006a 0xd40478095812a 0x252047c0350176) (w 0x73443880bb016a 0x1c1439c87210ee2 0x7d401a8299011e 0x38c09c40358122)) (q (w 0x5645938604811f 0x24638287390dee 0x1c14120827f1649 0x7c01a89088177) (w 0x31e07a8194806b 0x2c5a041cba70105 0x290206dc24512f6 0x19d4060401b8036))) (q (q (w 0x45e5f786a68183 0x7c209bc28f1699 0xd6a09ccac30f62 0x67436b413f8762) (w 0x232c09a801882b3 0x6645088eb1116 0x5de26c84d70c4d 0x636493865911f5)) (q (w 0x3820d6c95d10e1 0x284c0d380e1823a 0x53410c8196839b 0x84e20889ce83af) (w 0x192210bc2cd0105 0x2ca115c4870cf2 0x9b461c40b38302 0x76372801c845f))))) (q (q (q (q (w 0x111c4d686670221 0x99600f890e8223 0x23f2138c7030d4d 0x2f4066427f806a) (w 0x1cec3818116817b 0x1c445142838e72 0x21d410c819900d6 0x2b2142c8bb111e)) (q (w 0x98c019800f0306 0x28439c870308d2 0x72416583d107aa 0x14fc389871f0982) (w 0x1c742e582ce8067 0x3bc2be8495174e 0xcc00680eb038e 0x130426185370116))) (q (q (w 0x259c046853f0e26 0x2d3c24a40338e3e 0x1c0c00683910d12 0x1afc0e4805f0876) (w 0xb24165833d0e72 0x1cec4ff81168117 0x130c2b7808b0e3a 0x2adc50c871f0982)) (q (w 0x161430080710066 0x25fc2ff85870afe 0xe4c141408b8bc2 0x286455b808b0afa) (w 0x25fc38f84c10066 0x15fc2c3853f0e26 0x178430085ff0b0a 0x29cc21d403380e2)))) (q (q (q (w 0xc541108b3c8117 0x125404585370172 0x60410a857d009e 0x130426181c5082e) (w 0x10ea027c53f0e26 0x22e19a869f0e3a 0x8420a80090179 0x1a9c04d8a73027a)) (q (w 0x22c29b8b93022e 0x1cec0e087390e06 0x130c0278033037e 0x25fc38f89670982) (w 0x17fc2c2857f0b0e 0x22fa019c5e10c02 0x3072027c8bd003e 0xba438e408b8dc6))) (q (q (w 0x2361d5843f0872 0x1c4086817d1151 0x1a2c00f890b10ca 0x1c0c0468967009e) (w 0x1cec38f8aab0e72 0xcc555827f0066 0x1c428540338e3e 0x1d5c5368398809f)) (q (w 0x1c7421b8061068e 0x286416b835704ba 0x2074027808d8746 0x120c2b9404f8e4a) (w 0x17044f8800e8137 0x81c0488af7015e 0x24601985390afe 0x3d4082816710fd)))))) (q (q (q (q (q (w 0x242c33281910e0a 0x24445f88651152 0x2862f280688123 0x2be26f80ad898a) (w 0x21f439d81f11726 0x19940c880f5020a 0x218c45388bd1202 0xd4027809111fa)) (q (w 0x2f94590404f8066 0x15fc10380bb0bca 0xcc48787130a72 0x1c401a804f1212) (w 0x24622387b2809f 0x13a05cc4ff0da9 0x161404d40bb84ca 0x105c059409b8bca))) (q (q (w 0x8a410c884f1136 0x1ac44181070332 0x64442d40b391e6 0x2b4205ec85910d2) (w 0xa1445d8aad0bce 0x142c04e80bd0322 0x1c405d804f048e 0x14ac2f3860081df)) (q (w 0x8a410c884f1136 0x220c262806b0332 0x2f401980ef11e6 0x13c123850b013a) (w 0x22b209ec0710176 0x4f20b3c8a513e6 0x2f40b380ef0166 0x91c02780bb013a)))) (q (q (q (w 0x281a059c0710a16 0x13c0b389210322 0x2f6038850b048e 0x3d40f880af1729) (w 0xcc059873b017a 0xcc26240af8176 0x27a059c73b0d46 0x73c0f681eb004e)) (q (w 0x148427a857d0302 0x1c8405985e50c02 0x1ce435186a50dee 0x2ec38980330e76) (w 0x2d7442040278e06 0x21c40c98873107e 0x1bdc2be81410302 0x148427a87130e72))) (q (q (w 0x234013809d0c02 0x13c03880af0e06 0x2292059c0bb0bca 0x82205ec8430952) (w 0x2ce05780330166 0xa1420b818113fd 0x9c04e80b310b6 0x2bc381808d0176)) (q (w 0x2252013c04f00e2 0x654035887b0432 0x2414262404f8326 0x16140198a03011b) (w 0x280a013c0bb004e 0x99448440af8b0a 0x280c5bf84c48167 0xce01380330b22))))) (q (q (q (q (w 0x2dfc3028a2f0a6d 0xeac50c8b3f0066 0x161c0594033804e 0xca059c0270066) (w 0x9e01380b30b1a 0x17845bf8a2f0989 0x17fa019c5870bfe 0x282c04640b38bce)) (q (w 0x7ea05dc0af0b0a 0x4c0c940ef87de 0x9042aa4013832e 0x8020b3c709027b) (w 0xec31e417d87da 0xee06781970072 0x33e386813512d1 0x11b20c8c69703ed))) (q (q (w 0xc3c35f41bf8482 0x30320e3c6490c86 0x289421c41f780d6 0x806386855483f7) (w 0x2b72104c5e515b9 0x1c3451d42218bc2 0x86c6008aa08507 0x88c11680188437)) (q (w 0x188c1334019846a 0xc40b042358062 0xa1634c862682c3 0x46c0d380e10345) (w 0x4b401181a881c3 0xb2c51440e181c2 0x4840c7412d8592 0x3a039c073001e)))) (q (q (q (w 0x25620bcc17902fe 0x178409e417f820a 0x4f638485390bca 0x1d0c5d9895b1259) (w 0x15fc09e85fe831f 0x4f6484818f1232 0x15620c7c95911b5 0x1d0c48c428d8b06)) (q (w 0xa6603583f88527 0xc641a18c251169 0xa7660389268537 0x23ea028c0510bad) (w 0x5c46589d515b2 0x2bec28b88710046 0x9ac147817502f6 0x24842b0864900a2))) (q (q (w 0x2f72028c70f116a 0x5c1338031005a 0x156a155c8b50ac2 0x160c5d78031005a) (w 0x14e437382ab10e2 0xac638284cc8557 0xc401682b38ab6 0xaf629c82b7975e)) (q (w 0x21c400b816104cd 0xaac028856f057a 0xaca028c8b50ac2 0x2282155c02d0a72) (w 0x88c066888b03d2 0x50442a8197045a 0x8cc0cb41e980d6 0x7a647d81e900d6)))))))) (q (q (q (q (q (q (q (w 0xb417382ab0b02 0x99c13182350046 0x296445a8561002e 0xada028c0510282) (w 0x14e402888710b06 0x1c3c24689ec80a3 0x33c07a804e846b 0x50429c894b0ab2)) (q (w 0x802027c70d0afe 0x13c262820508da 0x2ebc0bc826710e2 0x24642bf823502c2) (w 0x13e45a853900a2 0x14e410084411721 0x8f4133857f1242 0x5840278927116a))) (q (q (w 0x5c438404f8afe 0x33e2b08a2d00a3 0x160c2c081e910e1 0x33c13182e702c2) (w 0x29640118031005a 0x13c48c88b50282 0x2ebc0288266819f 0x15840278919019e)) (q (w 0x2e44493404f916a 0x6b4146887080a3 0x99c1b1870d002e 0x4f445a85390ac2) (w 0xac407b40cf9212 0x24240678031005a 0x7a62bf8160819f 0x14e40f4820104cd)))) (q (q (q (w 0x15d402841e98afe 0x816035819880a3 0x131410c894b11f6 0x17942f385e11142) (w 0x6b409a888b00a2 0x248429c823d01ea 0xd8c220857f116a 0x7a401882670e1a)) (q (w 0x4f402780cf1232 0x99c38685591212 0x24642bf81e90062 0x4f44848539019e) (w 0x14e42f08ab4809f 0x3cc0f881ca80a3 0x83c49340cf801e 0x11644f480cf0922))) (q (q (w 0x179c16582eb098a 0x15e42bb826909fa 0x8f437186eb0e1a 0x14e401884411242) (w 0x14629c855900a2 0x33e493806f041d 0x14448c82b10ab1 0x5fc44540518a72)) (q (w 0x8f40e780f383de 0x2ebc4388afb11b6 0x2c820e5c03102f2 0x72c07980eb0b56) (w 0x232c13482cb05d6 0x21c411e86e30e1a 0xc457d88db175e 0x133448c40f38a72))))) (q (q (q (q (w 0x14407985588397 0xa6c06a40518a72 0x128402c85111256 0x144c42a84710946) (w 0xd0c0e340f390e2 0xa9c32441cf855e 0x3cc0e780d5056a 0x182442a89270e1e)) (q (w 0x8f430e85130c0e 0x3ce48c88710882 0x2d1c59e83a9083d 0x137426b80f2839f) (w 0x23ec4f4846d097e 0x1442c185810afe 0x73a028c0311242 0xb2c0bf88db050e))) (q (q (w 0x9a4438888b0592 0x47409080e71196 0x15e4248800f0406 0xc429c823d0e1e) (w 0x8f406780510aa6 0x4f402784411242 0x33c49040e79212 0x2ecc33b8b10819f)) (q (w 0x2c236891909ae 0x6c422080cf0fa2 0x179c2488919001e 0x1f442ba8579102e) (w 0x8f407380cf0e1e 0x154c01884410a72 0x242409e804f00a2 0x39e11e89588017)))) (q (q (q (w 0x222c10c8c0900a1 0x228407388cb026a 0x2ebc0bc88db10e2 0x3d4005814115f6) (w 0x4f4484803100a2 0x38c5ee400b809e 0x114153800f0456 0x1f4424384b10046)) (q (w 0x27a403785810e1e 0x2ecc48c40238c9e 0x1312018cba517aa 0x1465c680459416) (w 0x1d0c48c80e79412 0x3ce484800b0062 0x25640bfca9f1195 0x3d411e807111b6))) (q (q (w 0x156c48c81b1009e 0x3cc496870517aa 0x242400580310a72 0x3ce53088ea8063) (w 0xfc5a3849104ad 0x22c07b403f9766 0x2bec01682530e3a 0xfa045c2870752)) (q (w 0x2464045825b04a6 0x3da01fc3a90afe 0xd5c465836f01ea 0x1a4a045c3490dd6) (w 0x17342fc87470b66 0x1d542be87e7103e 0x11c424d84750eba 0x3c168863d01ae)))))) (q (q (q (q (q (w 0xe744b0839b04d6 0x1c4c29c803b0116 0x111458b86090752 0x1cc134403b8896) (w 0x222c1b188551142 0x8b400c82330446 0x8c490823d0076 0xd744bc82ce8077)) (q (w 0xec129839b0e3a 0x2d0a01dc3a90e26 0x22c0cb8399093a 0x94c450871d0446) (w 0xec0a08afb0302 0xfc49380cf0c12 0x160c438823d0752 0x15fc48c858111f6))) (q (q (w 0x6c438980231242 0x2c018857f1232 0x8e484813d009e 0x6421d83fb0abd) (w 0x64c07a855c8033 0x6638283410032 0x52c01dc27b1141 0x2ecc0d8892d0032)) (q (w 0x246401188db0e86 0xc42c1857f10e2 0x2424027800b0a72 0x660e685a08017) (w 0x1648780350009 0xdc2011c60d105d 0x24b411e810507de 0x53454a4031806a)))) (q (q (q (w 0x984173843b032a 0x23ec07a802d00d6 0xc44458b7103e2 0x232c1c088b50052) (w 0x1d0c5d2891900e2 0x144878035125a 0x2e92002c00b1212 0x2c487803504fa)) (q (w 0x4d40f0888a8063 0xe2c1a4837901ea 0x104c450870d02a6 0x2c487803107f6) (w 0x944484800511b6 0x7e42b54031875e 0x2f8461e8041032e 0xfb41f08abd04f2))) (q (q (w 0x265417d80f90212 0xd2c600838d12b2 0x8f414a80311196 0x54c2118035125a) (w 0x1446d800b121e 0x4241f0822e8063 0x25644ca817d01f2 0x8f4465834b071a)) (q (w 0x22d40a98035125a 0x1d0c5b88918807f 0x23ec027c035125a 0x1ce45a866d03ce) (w 0x222a027c04f121d 0x23ec38681d30272 0x131429d855a8117 0x13ec29a852d0b32))))) (q (q (q (q (w 0x1312067c0cd01aa 0x14d4296859904ea 0x22402180d10a46 0x14b4552404394b2) (w 0x215402180d5019e 0x1c340c58a590116 0x30dc28486d88087 0x22633784410c4a)) (q (w 0x22e48780350395 0x22c141853502b1 0x37c34c866f10aa 0x7c444540cf8e1a) (w 0x2fc0e9809f01a3 0x22406f8699019e 0x3d4021825d04be 0x309411889270632))) (q (q (w 0x8f402788fb0162 0xfc38688b502a6 0xc45d2890f00e6 0x242401a800511b6) (w 0x3092002c00b121e 0x1407940318cda 0x16005890f006a 0x8f407a83710359)) (q (w 0xd4530403f800a 0x2e0a021c00b121e 0x5a400c402d805a 0x156200cc3b511b6) (w 0x169409682690e12 0x283c15681890a7a 0xe041da80e11796 0x13e2c6802d0032)))) (q (q (q (w 0x2f341da803d1749 0xf62c6802d04aa 0x68a039c2e70259 0x13e2c683b5009e) (w 0x2804097803d04d1 0x13c08e800f00ee 0xb400c838100e6 0x242401a858d01c2)) (q (w 0x23ac1da800b121e 0xa4c00288710086 0x2c4878035125a 0xb6005808a8033) (w 0x24242c6813f1195 0x21c402188eb005a 0xe04210403d800a 0x68c21a811b02d2))) (q (q (w 0x26541f780d0809f 0xb9c02783ab11b6 0x8f413082c90596 0xa42c68035125a) (w 0x1634487816106c6 0x222c1f7803e809f 0xb401e804f0252 0x21c402188eb0032)) (q (w 0x243c01a892d000a 0x11a002c9090016 0x40c06f400b8756 0x2cd200cc7030322) (w 0xd0415c402d8bc2 0x17ac450403d875e 0x1a6433e86d8807f 0x11e2e085788087))))))) (q (q (q (q (q (q (w 0x25da027cb8d0989 0x1a6406f40738a4e 0x604389857c8113 0x18343398bf48117) (w 0x2fe2488ac88163 0x16ba067c3451885 0x1afa068c55501ca 0x19cc06440d58626)) (q (w 0x2f40ca40c98c1a 0x50c0a48754817b 0x1c44245845481af 0xe4406a864481bf) (w 0xd5c38880f106f2 0xde41ca876081c3 0xc4c1d040e586ae 0x3de388828b0a66))) (q (q (w 0x13142498a4901c1 0x1c2c306882f09fe 0x150429e86f7001a 0xde2070c54301d2) (w 0x1aa2081c3570722 0x1834078411b837a 0x150429e86f70e16 0x40c070864481e3)) (q (w 0x183438880e901e2 0x292424940e18e16 0x13fc4fe817b098a 0x3441786450742) (w 0x38438083d30e46 0x1c2c388860d06ae 0x136c08d40e9859a 0xdcc080862d0c52)))) (q (q (q (w 0x39409180e3073e 0x1c8439183d301d2 0xb2c070870107ae 0x1c2c1ab860d0e22) (w 0x18a434d8ba481c3 0xa2c167825d16c6 0x396070870b0c1a 0xdcc314869b01a9)) (q (w 0x3dc1d0839d059e 0x384385835701c6 0x394322882f09fe 0xdf206ac7110c1a) (w 0x76a074c70b04ba 0x124c3808ba50156 0x32c07b817b01da 0x13fc06a80e9059e))) (q (q (w 0x384072882f0c8a 0xd5c3068711001a 0x40451e40ab8e16 0x356385825f0366) (w 0x494324828f001d 0xd5c306871101aa 0x19b447d40d58156 0x6cc00740e1916a)) (q (w 0x433688fb01be 0xe9448788b51212 0x35606a80ab0c1a 0x131206fc70b148d) (w 0x1c0429d8241050a 0x124c02983a107a6 0xb3c38583570c82 0x35430680a301be))))) (q (q (q (q (w 0x3a072c6b70e22 0x151c00240e988ce 0x394324828f01d2 0x1c4406a860d0156) (w 0x3c12f80e881cb 0x1834322828f01d3 0x3b638880d50156 0x20bc02980f713f9)) (q (w 0xd5c30680e9051e 0x14e07680d50156 0x14c0728005036d 0x14e06a854701da) (w 0x356388849108a9 0x3c017851706f9 0xfdc316402f8e16 0x2ac3858357005e))) (q (q (w 0xbe306805301aa 0x2a62029c53f1349 0x2ae385871d04ba 0x3565fd8a4f11cd) (w 0xd5c1d180ab026d 0x3c071825a81cb 0xb5c072825f04ba 0x19bc0fa83a3102a)) (q (w 0x2ac1cf40e9805e 0x12cc00740ab8746 0x146407280ab01c6 0x2ae38583570746) (w 0xbc33780e901a9 0xa4270402f8156 0x2ae0828b668053 0x3565218b41127d)))) (q (q (q (w 0xe3c00980410435 0x4e0a98a8f0de6 0xe1c580030719 0x1c44026830d0521) (w 0x106321813b0a0e 0x882026c58b1295 0x19ec03940e58a7e 0x2e0b8800a80e7)) (q (w 0x62074c6f503f9 0x197414c40198d2e 0x2f60c580bc81db 0x2e92078c4fb03b9) (w 0x1cbc2a640f7803e 0xf2080c10d0e7e 0x37c12c884b1372 0x7c079403d8c1a))) (q (q (w 0x432780f7007a 0x46e4ab80f68207 0x236a091c1b901ed 0x7c465892d0202) (w 0x1c741d48010824b 0x28c47582cf06ba 0x95449681250e8a 0x3dc000864f003e)) (q (w 0x4609181030c1a 0x23ac1a083a90571 0x7c143892d0e8a 0x40c000864f024a) (w 0x4607b80110246 0xa634c80290215 0x40e39181c10425 0x1adc2f484850081)))))) (q (q (q (q (q (w 0x116c044410b8a5e 0x48e2f186008113 0x236c2e689e31141 0x131424280410216) (w 0x14bc000864f033a 0x106008860d01ee 0xa2085ca4b1115 0x10422d80890e16)) (q (w 0x10600880f70a5e 0x6ac262845b0051 0x14bc020802f0e22 0x46008860d01ee) (w 0x40c167833502ad 0x24b4297874511d6 0x193c30680a3003e 0x42c07b80110002))) (q (q (w 0x7c496802f1196 0xa62e685668023 0x180408d887102a6 0x3dc297801111b6) (w 0x14bc01486008023 0xa646d815f01ee 0x228407b852f0245 0x298409340298052)) (q (w 0x4400f8001049e 0x7c49640298052 0x212c08088ca805f 0x13144758239059e) (w 0x1a6c438874511b6 0x432786d900e6 0xbc01480f70a5e 0xbc1a089f48053)))) (q (q (q (w 0x4127802901ee 0x4449340298022 0x49c00f8a608023 0x4432d8029116a) (w 0x1bc008c11b0002 0x10845f740298002 0x1aac165812300e2 0x1ae41a086d9033a)) (q (w 0x24b4525817e805f 0xf4421d4041803e 0xb3c020888b03da 0x1ae401786a109be) (w 0x7c1a086d90096 0x3dc29780010c9e 0x78c07980290022 0x460088001003e))) (q (q (w 0x1c2c0d7825901f5 0xea44fa40298c1a 0x158449688db0152 0x21c2017c0f7003e) (w 0x3cc1a08af3016a 0x3dc000864f003e 0x232c1448011005e 0x432785470052)) (q (w 0x407080090022 0x4400089e90022 0x444f480008053 0x54c086805c805f) (w 0x79401e88db1196 0x23ac47d866d116a 0x193c00f856114c2 0xa400880f70002))))) (q (q (q (q (w 0x22d2014c02f0c1a 0x21c4336802f9626 0xa453088eb11f6 0x4407b801f0002) (w 0x60008011031a 0x4652e8341048d 0xe2a014cb03053d 0x17fa01ec3c30782)) (q (w 0x7fc4ac40418bc6 0x162459c404b932a 0x19b408c405d82e6 0x1ce2c380e680e3) (w 0x302a021c5290085 0x1404614408980ce 0x1844fc83348147 0xa2054c3410e0e))) (q (q (w 0x2de4555402984da 0x1d0c48340e18e0a 0x82426240e7806a 0x19bc06f40f781ca) (w 0x15fc50540df8c1a 0x2a6054843e81f7 0x104c20c869b1709 0xbec0b141018866)) (q (w 0xf61c6838b007a 0x14bc081c5850c09 0x46e00089088217 0x19d459b4123921e) (w 0x2ffc2ab84970042 0x11842c580090a5e 0x49e24284aa824b 0x24297893d0c05)))) (q (q (q (w 0x162c2308125024e 0x65c439883e8013 0x164450814d03ae 0xe0421181870e4e) (w 0x24a448780210bda 0x2403e84ad0102 0x162c0998461024a 0x24ac08581230a5e)) (q (w 0x865c788ca8013 0x24ac03ecb710245 0x27c401685c08103 0x42e389858502f6) (w 0x60c072857b0989 0x3a072c7130b0a 0x2404080e50216 0x2062c589528013))) (q (q (w 0x24ac00480af00f9 0xea44b1400991f6 0x2be50f833480fb 0xe8c05480090395) (w 0x243a072c92b1196 0x2e9c38e410b806a 0x36c49341259256 0x1f407288b51242)) (q (w 0x24ac47d80ff024a 0x1b24062810a80fb 0x1cec02f843b0cea 0x24ac47d812500fa) (w 0x31601a890a80fb 0x29605289b50a9d 0x242a06dcc2b123d 0x1ce2072c89b0bce))))))))) (q (q (q (q (q (q (q (q (w 0x65207fc73b04e2 0x222084c0630212 0x19d459441258296 0x1b7c0a389c2824f) (w 0x4d44654129821a 0x4d61d888ca825b 0x232a09bc3771195 0xdf4465412f825e)) (q (w 0x4c609888ca8273 0x232a095c12b1195 0xebc465413b8e1a 0x4fe1ac88ca827b) (w 0xee20a1c25f1195 0xd8c1b0414786c6 0x55e50e88ca8293 0x232a0acca171195))) (q (q (w 0x2994465415f86fe 0x5e00b88ca82c3 0x2720b1c16b1195 0x47c465409d86c6) (w 0x5a610b88ca823f 0x23a041c0831195 0x30c465408f86c6 0x5ae52288ca8187)) (q (w 0x232a0b8c5a51195 0x2a4465417b8402 0x37e06f88ca8153 0x153a052c3630149) (w 0x10243d44015802a 0x1d743bd8165080e 0x19c0554007800e 0x59609f81388157)))) (q (q (q (w 0x24b424c87410011 0x2bdc0794009804e 0x161402240098012 0x2429c87130136) (w 0x12243ad8a748013 0x21c4077888a808b 0x3042077c8db125a 0x484007417f8b1e)) (q (w 0x1b8c02280810266 0x149422c8539009a 0x2407741818b0a 0x1140bf817b15ee) (w 0x116429c804d0dc6 0x60404085850a4a 0x15ec06884c4808b 0x1b8c3768aa3011e))) (q (q (w 0x13602285390b0a 0x3dc0c2802d008d 0x28c4262402d8b0a 0x11e24485850af6) (w 0xb2c571873d1749 0x16bc04640818392 0x11c2b88ba90102 0x1bb45518555001e)) (q (w 0x14e42c2802d0dc6 0x260228009016e 0x13142f0804d1669 0x340b880e30af6) (w 0x22006c0450b0a 0x262c2800d0166 0x11a006c0f7001d 0x163c08e800f02e6))))) (q (q (q (q (w 0x15c42ff402d808a 0x3c2c28045008e 0x2409085850266 0x4cc090800d005a) (w 0x14e42c2802d0012 0x11840074009808a 0x156437180f70aae 0x161402285390012)) (q (w 0x2cd407585ae805b 0x26c01684c50bc2 0x242ac86e30dca 0x2629c8585008a) (w 0x1cec1038aef17a9 0x2e640df402d8012 0x241038a0b16fe 0x10a004c57f17aa))) (q (q (w 0x5cc0d040438682 0xf2022c0790b12 0x256454d836d0432 0x42a01ec34b0296) (w 0x15fc08540478176 0xcc085404d96fe 0x27ca040c87100f3 0x3d44f9408d813a)) (q (w 0x1484300408f9726 0x2760a887368137 0x26a059c04d1211 0x1dc4078409b8bd2) (w 0xb3420c89b1028e 0x3740b686010d4a 0x10ea05bc7030e76 0x1a9439084130ee2)))) (q (q (q (w 0x5b439d8739028e 0x1c0c040818b0702 0x1a5c04e814681a3 0x228204ec703140a) (w 0x30ac49040d181a2 0x346059808101a2 0x297400886b7147d 0x34206ec64f010a)) (q (w 0x1c94059810d007a 0x2c2a059c0810846 0x153430c80a70b3e 0x2dc34588f30252) (w 0x17b41c0887b0e76 0x9942f2818b09c6 0x23b4086803d112a 0x1c942118081009a))) (q (q (w 0x2122053c0470166 0xf444a82290136 0x1c942118081021a 0x2cc023804d11da) (w 0x304c2a6409b814e 0x664553801514ee 0x43427180a70136 0x13402380b311da)) (q (w 0xaa421d40158102 0x32401b86490826 0x1c3c477860d0162 0x193c04e806503be) (w 0x8ec300403781ba 0xdc44a89c5043e 0x7c13285e5002a 0x2040c580b311da)))))) (q (q (q (q (q (w 0x560238381009a 0x2e1a01bc04711f5 0x59c2628a5d0022 0x4629c857f1416) (w 0x71c302856d0c01 0x1c3c306870302ee 0x25fc0a48052809b 0x14c02684c480a7)) (q (w 0x194381860d0e1e 0x54023838114ba 0x2e1c0ec404d8c9e 0xdc33688b50682) (w 0x296a029c0150c9e 0x6940e2888317d6 0x2e9c02986e7022a 0x6426285e112fe))) (q (q (w 0x198c00a80470e1e 0x19b445a8341170e 0x14e01b804d0c9e 0x214032c2810989) (w 0x1341a08b8700a6 0x22d43278015008e 0x62029c0370cda 0x21ac434886d0086)) (q (w 0x240c5c380188087 0x134029834114be 0x193c02380330086 0x22d433486630cb2) (w 0x6608580370cda 0xd4062807f1219 0x19a445a80190022 0x54023866d0cc6)))) (q (q (q (w 0x1862008c0370c9e 0x225444d84470252 0x256c3458019807a 0x11c21187250e76) (w 0x2b7a01bc011021a 0x2e9c39d86010d9e 0x21aa01bc0370bce 0x24437189b10196)) (q (w 0x17c39c86cd059e 0x1cec30081c10d16 0x2e9c5118869011a 0x13142f0897f0e3e) (w 0x54023803710c2 0x25d448482650022 0xb4487403780f2 0x1312016c037006a))) (q (q (w 0x2f542bf8a0b1732 0x3a01bc10b002a 0x15f4066804900f6 0x2dd408b820b041a) (w 0x70c0e28a730a7e 0x21a4047808c8087 0xb439d86a3009b 0x11c01b886310c2)) (q (w 0x3fc352804c80a7 0x14c262871f0e76 0xb400a886110c6 0x2aa4026c047006e) (w 0x14dc021814680a7 0xf444d8601087e 0x1ce435282e90dc6 0x25fc38f873b01fe))))) (q (q (q (q (w 0x1c941c084c50bc2 0x43401680150846 0x248201ec047009a 0xf601e873b0d46) (w 0x14da03dc0d30e75 0x1cec30086e30086 0x1ec262897f1702 0x43400c40438bce)) (q (w 0x185c02940198c1e 0x2fa445a80430032 0x4344dd803d0c1e 0x541a584230e4a) (w 0x1340088047005a 0x1e408580371212 0x57c097827e8023 0x440198265026a))) (q (q (w 0x2e640b8800c802b 0x42c5ea82070afe 0x24241c186ed0dee 0x41c5b3400d8022) (w 0xb600880948033 0x654300814b01c9 0x153c223886900d6 0x131435184d9003e)) (q (w 0x1cec1c1871f002a 0x3401688b50022 0x3d408f8096806f 0x5426286a3006e) (w 0x441c1871f0e76 0x1a9a01bc02d001a 0xbb42f284bf00d2 0x3b40f8823e807b)))) (q (q (q (w 0x13d4438809f0c86 0x1884300852109f2 0x8f4176803d0286 0x1cec00a80f50656) (w 0x441c186ed00be 0x12fc01688b5001a 0x2f201ec0370bca 0x148427a88710b6a)) (q (w 0x1bb402380150c02 0xb400883830dee 0x23ec01e80370bca 0x360068265008e) (w 0x1d3a008c44702b1 0xa00ac145029e 0x544e98c0d0072 0xe04387890f2a))) (q (q (w 0x6a200ac9a30a95 0x4ac48c858702ae 0x3a016c90f026a 0x246409a858702c6) (w 0x2be2016c90f005a 0x8f409b40378cb2 0x2fc15286e90dfe 0x16403b819b116a)) (q (w 0x16410e892702e6 0x288201cc077116a 0x236a01ec82b146a 0x10fc18c803d0072) (w 0x1dc45a80491402 0x283c0b981a70016 0x2e9409a858700ba 0x243c01689190066))))))) (q (q (q (q (q (q (w 0x2a016c7430017 0x24b409a80a91766 0x24b401a800b805a 0x46c005402d8526) (w 0x7ec09f813502d6 0xb609a80c3005a 0x2c016812f0235 0x2c07388fe8073)) (q (w 0xb60168039025e 0x2c000801f0395 0x14a45f6400b805a 0xb623788da803f) (w 0x2a6a01cc6811169 0x194406a403d8446 0x11e19d88b48087 0x22d2024c3411169))) (q (q (w 0x19dc45a404d8cfa 0x1761d488b480a7 0x22d202fc13d1169 0xaec45a40698662) (w 0x1e614a814680ef 0x4e203dcad11559 0x17c21b407f8276 0x11c03482ce8103)) (q (w 0x1a6186864c808f 0x2772042c5e702dd 0x1c4c1cb86f100aa 0xf84108405582ea) (w 0x23602f80a8810f 0x13d405c408f9396 0x26e024843a812b 0x2b8204ec2970af9)))) (q (q (q (w 0x8bc4d082a100b6 0xfac1ef804b01fa 0x9bc1228be90052 0x2562014c34b021e) (w 0x5f400382430ea2 0x56c1a58273180e 0x12421f400782aa 0xa633280288097)) (q (w 0x249c1398ac11339 0xa449080610322 0x144848b051116 0xa6475800b11b6) (w 0x5043b986fb1291 0x249c4ce855f04d6 0x1b2c093405b91f6 0xfec506843b0552))) (q (q (w 0x11402d800f004a 0x16245958675090e 0x3d44ba8a8311f6 0x89c5f4888b124e) (w 0xd2c4ad8921134e 0xa42a3800b11b6 0x72c475810b005e 0x2cfc48c874b0e8e)) (q (w 0x3e48c874b11d6 0x1a5c40b802b03e1 0x414445873b01c2 0x88c01d402581ea) (w 0x249c07480248053 0x19941228b171032 0x1cec34586971242 0x21c40e58aab12ea))))) (q (q (q (q (w 0x5a015c909001e 0x72c01a802b12b6 0xae48c800f10e2 0x1c1402f8941026d) (w 0x72c55589088077 0x1bc57b80e8808b 0x1bd432781d513d2 0x674246864280b7)) (q (w 0x1ae411b4061898a 0x186382806113c2 0x215413585230035 0x66402c806700ee) (w 0x6e02488fb004a 0x147411c819f0db1 0x249c4ba84c50036 0xa40ea892100c2))) (q (q (w 0x21c4015803b0092 0x1c7c37a86ed001e 0x2424022805b0e42 0x1d2c475810b000a) (w 0x27200dc9190396 0x20940214061812a 0x1ecc2ef849d01ae 0x148c030868b0d3e)) (q (w 0x50403186ed09c6 0x64c036806710aa 0x249c47d80250332 0x13402980391242) (w 0x11438f805b0036 0xa401580490076 0x1d1c00289090a72 0x72c3a588eb0216)))) (q (q (q (w 0x6e48c800f10e2 0x63a012c9750395 0x30ac122810d00fa 0x23ac3a38921002e) (w 0x21c40e580350e96 0x256c00d8919001e 0x13e403240178396 0x1a5c02686d30db2)) (q (w 0x311c55e40298092 0x16403b826b133a 0x26442a82330332 0xe447580491142) (w 0xf44ac823d161a 0x1f446d89590492 0x43430488eb11f6 0x2282015c10d13e6))) (q (q (w 0x1f446d808f140a 0x17c04083fb0022 0xa4490806f0056 0x21c40e58747124e) (w 0x124012801b001e 0x24643a588eb002e 0x52c01f857c8023 0x2282014c53f0282)) (q (w 0x8b4111888b1332 0x236c26280291272 0x23ec03e80c1090e 0x256c490808d1856) (w 0x5c02480110e1e 0x3c438801b004a 0x1d2c47581cb0216 0x1d1c49589190e8e)))))) (q (q (q (q (q (w 0x9cc4df400f9232 0x3c2c380508023 0x57200bc035121e 0x23ec00b88711856) (w 0xd4487800f0142 0x242402b80bb1242 0xd4487800f149a 0x3401388d0802f)) (q (w 0x9c46d401b91be 0x9600781f5001a 0x3c01a8073121d 0x256c4fb4029804a) (w 0x256c012402b821a 0x18042f0806c8073 0x9401a890f001e 0x211c03384a68077))) (q (q (w 0x5c01d85090a6a 0xee32c8025001e 0x1b4436a8685008d 0xf43458090807b) (w 0x26ac01d851f0d76 0x20c0b4803911c6 0x239442f86590056 0x3c00b801b11ba)) (q (w 0x292015c029004a 0x25d4056403992b6 0x9c01c83830e3e 0x243c014802b001a) (w 0x3c00b801b006a 0x5c4754029804a 0x123403485068057 0x25d426285e50a3e)))) (q (q (q (w 0x20c37a871f0d72 0xcc01380390706 0x5c00d802b001a 0xa43878025001e) (w 0x243a006c035121e 0x3429780350206 0x243c0048025001e 0x3cc004c00f006a)) (q (w 0x21ba00bc43b001b 0x227a00dc90701b6 0x9643788d908de 0x48a013c0091749) (w 0x3a014c00f0b0e 0xa42ff402b8246 0x1e421c4033801e 0x3400b80490066))) (q (q (w 0x26c0064017804e 0x1d40034033804e 0x22841a582730496 0xcc49688db124e) (w 0x2400780170bce 0x1e0158561031a 0x5e006802f004d 0x9402681011409)) (q (w 0x2a4c13c401b8036 0x9dc04383ed0e5e 0x2a3408689bb0e7e 0x249c438834b133a) (w 0x2400b801b11b6 0x23ec4848027001a 0x236a00bc00707f6 0x1c1fd8017053a))))) (q (q (q (q (w 0x215423b8112800f 0x1424487892710e2 0x17fc3008ab70afe 0x63447d8027001e) (w 0x17840274017800e 0x17fa00dc57f0bca 0x3c00b80258b1a 0x24bc4934017800e)) (q (w 0x6c487402f91f6 0x1c013800f005e 0x202003c0170b9a 0x5e00680270092) (w 0x1ac4938b6d0439 0x2c43888fb002e 0x5e46d800d000e 0x6e02f804b004d))) (q (q (w 0x1eaa017c007001a 0x11d411282d306a2 0xdc008821d0712 0x1ac493827301da) (w 0x1b0c00b83fb005e 0x21c40c688fb004e 0x236c00680070016 0x46004892c800f)) (q (w 0x1c00689a9004d 0x1c006805d002f 0xeac0148054805f 0xce0158007001a) (w 0x2b3201ac21f0369 0x854051808b0a7e 0x50401a88a10bce 0x1ac08681f70332)))) (q (q (q (w 0x9c006803310e2 0xbc00780070056 0x5a019c8fb1212 0x5e003800d0756) (w 0x33c4eb85050d81 0x86442a888b0a6a 0x248454a869b043e 0x1ac0868c2b0332)) (q (w 0x1c7419a801710e2 0xbc01984150822 0x9c006800f1212 0x5e003838111f6) (w 0x15fc50480fb009d 0x1b0c06c800c8067 0xd60038381004e 0x1c42848acf125d))) (q (q (w 0x3c019890f08ee 0xd44938017004e 0x9a00bc02f11f6 0x3400b80070042) (w 0x5e00f84c4800f 0x5a00fc04118c1 0xac0148a091416 0x5e0078871004e)) (q (w 0x7c45089e301b1 0xcc5c685cd121e 0x21c400b858d004a 0x9c361800d001e) (w 0x7e02e843e802f 0x19bc01183910875 0x111c22480028047 0x18cc1b6872f0aa2)))))))) (q (q (q (q (q (w 0xd2c00888fb000e 0x242400b810d11b6 0x243c02480b48007 0x5c00780030066) (w 0x7c46d800d004e 0xe013800d0092 0x494016809315b5 0x236c03c8a051142)) (q (w 0x62c01386c3001a 0x7e47d8003002e 0x1b6423885090231 0x1c741c8869b146a) (w 0x248433789a90876 0x3401589091856 0x19b400b8007004e 0x9600f88fb0006))) (q (q (w 0x93412280231241 0x17342b5847108f2 0x22407c8855156e 0x22840a68109032a) (w 0x18cc00689a9185a 0xe04035866d000e 0x94019890f003e 0x23ec00b800f004e)) (q (w 0x2bc45040238006 0x222c0ca808901ea 0x9ac1d080ab0282 0x24c38e835d0546) (w 0x8c18c833f066a 0x19b401386c3001a 0x5c47d800300d6 0xe003801f0e22)))) (q (q (q (w 0x7aa00bc00d0036 0x1834065842107a2 0x9ac08889210cde 0x2ae4063838f0dbe) (w 0xfec03581f30296 0x1ec490401b8e1e 0x22842f3841301be 0x1c01989090036)) (q (w 0x44013802111b6 0x2c438800f002e 0x6e47d800d0006 0x4ec00281610025) (w 0x243c09180010462 0x222c21d83fb0036 0x5c013802111b6 0xc0058871001e))) (q (q (w 0x177a000c8fb001a 0x66400a821901be 0x1c01380970b8e 0x21c400b801100d6) (w 0x23ec00680030016 0xfec0b0400783a2 0x54c11881970876 0x1409d8033121e)) (q (w 0x1ac00080071212 0x5c013802111b6 0xc0058871001e 0x212000c8fb001a) (w 0x4b4098802b02f2 0xcd40dd801d02ca 0x104c18c8031047a 0x1b0c04981251142))))) (q (q (w 0x3c00b800b10e2 0xc01088db11f6 0x340138001067e 0x81407a807e800b) (w 0x222c00c82291212 0xc409f823d000a 0x418c83350126 0x5c03580270d86)) (q (w 0xc005887111f6 0x2dbc0154001801a 0x245d2852f0206 0x1001e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h63 h64 h80 h81 h94 h110 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1968621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z745 u143 143),Z1558,(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨⟨Z182,Z3952,Z182,Z182⟩,Z967,(R Z1791 u33 33),Z2692⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R u21 Z1143 21),(R u101 Z1997 101),(R u121 Z2945 121)⟩,⟨Z557,Z1341,Z2251,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,Z783,(R Z1605 u127 127),Z2580⟩,⟨⟨(R Z297 u69 69),(R (R Z3980 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1013 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2795⟩,⟨⟨Z492,(R (R Z4147 u63 63) u127 127),Z492,Z492⟩,Z1193,Z2046,(R u121 Z3138 121)⟩,⟨(R Z613 u80 80),Z1393,(R u37 Z2285 37),Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3897,(R u1 Z104 1),(R u1 Z104 1)⟩,Z896,Z1712,Z2639⟩,⟨⟨Z365,Z4041,Z365,Z365⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R (R Z2858 u117 117) u127 127)⟩,⟨Z512,Z1226,(R u121 Z2106 121),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z654,(R u21 Z1449 21),Z2344,Z3604⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,(R Z930 u81 81),Z1753,Z2660⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4070,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,(R u21 Z1084 21),(R Z1957 u110 110),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z532,(R Z1282 u81 81),Z2170,Z3328⟩,⟨Z689,Z1507,Z2409,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,Z761,Z1570,(R u57 Z2490 57)⟩,⟨⟨Z191,Z3959,Z191,Z191⟩,Z972,Z1800,(R Z2699 u124 124)⟩,⟨⟨Z473,(R (R Z4123 u63 63) u127 127),Z473,Z473⟩,(R u85 Z1157 85),Z2011,(R u121 Z2980 121)⟩,⟨Z564,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2258,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,Z788,Z1620,Z2589⟩,⟨⟨Z317,Z4024,Z317,Z317⟩,Z1020,Z1855,(R Z2803 u117 117)⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,Z1200,Z2051,(R u64 Z3162 64)⟩,⟨(R Z617 u80 80),Z1425,(R (R Z2299 u41 41) u173 173),Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3906,(R u65 Z118 65),(R u65 Z118 65)⟩,Z901,Z1727,Z2644⟩,⟨⟨(R Z377 u136 136),Z4048,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2889⟩,⟨Z517,Z1235,Z2135,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R Z665 u69 69),(R u21 Z1462 21),Z2353,Z3610⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,(R Z934 u81 81),(R Z1759 u97 97),(R u60 Z2664 60)⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1106 85),(R u37 Z1962 37),(R u121 Z2933 121)⟩,⟨Z541,Z1305,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3372⟩,⟨(R (R Z718 u80 80) u94 94),Z1514,Z2417,Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,(R Z773 u80 80),Z1580,Z2547⟩,⟨⟨Z261,Z3965,Z261,Z261⟩,(R Z983 u81 81),Z1811,(R Z2776 u53 53)⟩,⟨⟨Z477,Z4133,Z477,Z477⟩,(R u85 Z1169 85),Z2028,(R u121 Z3040 121)⟩,⟨Z576,Z1372,Z2267,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,Z792,(R (R Z1627 u28 28) u160 160),Z2593⟩,⟨⟨Z333,Z4030,Z333,Z333⟩,Z1029,Z1868,(R (R Z2827 u53 53) u63 63)⟩,⟨Z502,Z1215,Z2055,Z3178⟩,⟨(R Z640 u5 5),Z1432,Z2330,Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3914,(R u65 Z128 65),(R u65 Z128 65)⟩,Z920,Z1731,(R u60 Z2649 60)⟩,⟨⟨(R Z403 u80 80),Z4054,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1076,(R u37 Z1911 37),(R Z2906 u128 128)⟩,⟨Z521,(R u57 Z1248 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318⟩,⟨Z671,(R u85 Z1487 85),Z2386,Z3635⟩⟩,⟨⟨⟨Z164,(R (R Z3939 u63 63) u127 127),Z164,Z164⟩,Z944,Z1765,Z2676⟩,⟨⟨(R u65 Z450 65),Z4105,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1129,(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨Z546,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2215,Z3386⟩,⟨(R (R (R Z723 u80 80) u94 94) u110 110),Z1520,Z2439,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3811,(R u1 Z42 1),(R u1 Z42 1)⟩,Z778,Z1587,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z284,Z3972,Z284,Z284⟩,Z992,Z1818,Z2791⟩,⟨⟨Z484,(R (R Z4140 u63 63) u127 127),Z484,Z484⟩,Z1182,Z2035,(R u57 Z3112 57)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1389,(R Z2274 u124 124),Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3887,(R u1 Z91 1),(R u1 Z91 1)⟩,Z800,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z349 u69 69),Z4035,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1037,(R u37 Z1875 37),Z2839⟩,⟨Z506,Z1220,(R u121 Z2093 121),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨Z645,(R Z1444 u124 124),Z2336,Z3598⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,Z924,Z1749,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z408 1),Z4063,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R Z2911 u128 128)⟩,⟨Z528,(R u121 Z1268 121),(R Z2166 u110 110),Z3323⟩,⟨Z683,(R Z1496 u94 94),Z2395,Z3642⟩⟩,⟨⟨⟨Z176,Z3946,Z176,Z176⟩,Z956,Z1774,Z2683⟩,⟨⟨Z462,Z4112,Z462,Z462⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨Z551,(R Z1337 u94 94),Z2220,Z3417⟩,⟨Z734,Z1526,(R (R Z2457 u44 44) u176 176),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z746 u143 143),Z1559,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z183,Z3953,Z183,Z183⟩,Z969,Z1796,(R Z2695 u124 124)⟩,⟨⟨Z470,Z4117,Z470,Z470⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u121 Z2977 121)⟩,⟨Z558,Z1353,Z2253,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,Z784,Z1606,Z2583⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1014 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2796⟩,⟨⟨Z495,Z4150,Z495,Z495⟩,Z1194,Z2047,(R u121 Z3150 121)⟩,⟨(R Z614 u80 80),Z1421,(R u37 Z2290 37),Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3900,(R u65 Z115 65),(R u65 Z115 65)⟩,Z897,Z1723,Z2641⟩,⟨⟨Z370,Z4042,Z370,Z370⟩,(R u21 Z1046 21),(R u101 Z1895 101),Z2859⟩,⟨Z513,Z1227,(R u121 Z2109 121),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z657,(R u21 Z1452 21),Z2346,Z3606⟩⟩,⟨⟨⟨Z156,Z3929,Z156,Z156⟩,(R Z931 u81 81),Z1754,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z434 65),Z4071,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1085 21),Z1958,(R u121 Z2930 121)⟩,⟨Z533,Z1288,Z2188,Z3351⟩,⟨Z690,Z1510,Z2412,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,Z762,(R Z1575 u63 63),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z192,(R (R Z3960 u63 63) u127 127),Z192,Z192⟩,Z980,Z1801,Z2753⟩,⟨⟨Z474,Z4125,Z474,Z474⟩,(R u85 Z1166 85),Z2016,(R u121 Z2981 121)⟩,⟨Z565,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2260,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z789,(R u64 Z1621 64),Z2590⟩,⟨⟨(R Z326 u5 5),Z4025,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1026,Z1865,(R Z2804 u117 117)⟩,⟨⟨Z499,(R (R Z4164 u63 63) u127 127),Z499,Z499⟩,Z1201,Z2052,Z3168⟩,⟨Z619,Z1426,(R u101 Z2317 101),Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3907,(R u65 Z125 65),(R u65 Z125 65)⟩,Z903,Z1728,Z2645⟩,⟨⟨(R Z379 u136 136),(R (R Z4049 u63 63) u127 127),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2895⟩,⟨Z518,(R u57 Z1239 57),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u64 (R u60 Z3283 60) 64)⟩,⟨(R Z668 u69 69),(R u21 Z1464 21),Z2354,Z3612⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,Z936,(R Z1760 u97 97),(R u60 Z2665 60)⟩,⟨⟨(R u65 Z443 65),(R (R Z4078 u63 63) u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨Z542,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3375⟩,⟨(R (R (R Z720 u80 80) u94 94) u110 110),Z1517,Z2421,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z774 u80 80),Z1582,Z2548⟩,⟨⟨Z262,Z3966,Z262,Z262⟩,(R Z985 u81 81),(R Z1813 u97 97),(R Z2777 u53 53)⟩,⟨⟨Z478,Z4134,Z478,Z478⟩,(R u85 Z1170 85),Z2029,(R u121 Z3041 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1373,(R Z2270 u124 124),Z3496⟩⟩,⟨⟨⟨Z87,Z3870,Z87,Z87⟩,Z795,Z1637,Z2594⟩,⟨⟨Z335,Z4032,Z335,Z335⟩,Z1030,Z1869,(R (R Z2830 u53 53) u63 63)⟩,⟨Z503,Z1216,Z2056,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z642 u5 5),Z1434,Z2332,Z3548⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,Z921,Z1732,Z2650⟩,⟨⟨(R Z404 u80 80),Z4056,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R Z2907 u128 128)⟩,⟨Z522,(R u57 Z1251 57),Z2158,Z3319⟩,⟨Z677,(R u85 Z1488 85),Z2387,Z3637⟩⟩,⟨⟨⟨Z173,Z3940,Z173,Z173⟩,Z945,Z1770,Z2677⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,(R u21 Z1130 21),(R u37 Z1973 37),(R u121 Z2938 121)⟩,⟨Z547,Z1328,Z2217,Z3390⟩,⟨Z724,Z1523,(R u64 Z2443 64),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,Z780,Z1591,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z287,Z3973,Z287,Z287⟩,Z995,Z1819,Z2792⟩,⟨⟨Z488,Z4141,Z488,Z488⟩,Z1187,Z2042,(R u57 Z3124 57)⟩,⟨Z606,Z1390,Z2276,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3892,(R u1 Z92 1),(R u1 Z92 1)⟩,Z801,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z350 u69 69),Z4038,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1038,(R u37 Z1879 37),Z2842⟩,⟨Z508,Z1221,(R u121 Z2096 121),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨Z647,(R Z1445 u124 124),Z2340,Z3601⟩⟩,⟨⟨⟨Z147,Z3923,Z147,Z147⟩,Z925,Z1750,(R u60 Z2656 60)⟩,⟨⟨(R u1 Z411 1),(R (R Z4064 u63 63) u127 127),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1081 21),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨Z529,(R u121 Z1271 121),Z2167,Z3324⟩,⟨Z684,Z1501,Z2400,Z3644⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,(R Z957 u17 17),Z1782,Z2685⟩,⟨⟨Z463,(R (R Z4113 u63 63) u127 127),Z463,Z463⟩,(R u21 Z1140 21),(R u101 Z1988 101),(R u121 Z2942 121)⟩,⟨Z554,Z1338,Z2221,Z3427⟩,⟨Z736,Z1553,(R (R Z2482 u110 110) u128 128),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z748 u143 143),Z1561,(R (R (R Z2487 u80 80) u110 110) u128 128)⟩,⟨⟨Z185,Z3954,Z185,Z185⟩,Z970,Z1797,(R Z2697 u124 124)⟩,⟨⟨Z471,Z4120,Z471,Z471⟩,(R Z1154 u151 151),(R u101 Z2000 101),(R u121 Z2978 121)⟩,⟨Z559,Z1355,Z2254,Z3470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,Z785,Z1614,Z2586⟩,⟨⟨Z300,Z4022,Z300,Z300⟩,(R (R Z1015 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2797⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,Z1195,Z2048,Z3158⟩,⟨Z615,Z1422,(R u37 Z2291 37),Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3902,(R u65 Z116 65),(R u65 Z116 65)⟩,Z898,Z1724,Z2642⟩,⟨⟨(R Z375 u136 136),Z4043,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1050 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u64 Z2874 64)⟩,⟨Z515,Z1228,(R Z2112 u97 97),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z660,(R u21 Z1456 21),Z2347,Z3608⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,(R Z932 u81 81),Z1755,(R u60 Z2662 60)⟩,⟨⟨(R u65 Z437 65),Z4072,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1102 u150 150),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨Z534,Z1294,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3353⟩,⟨(R Z692 u142 142),Z1511,Z2413,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,Z764,(R Z1577 u63 63),(R u121 Z2516 121)⟩,⟨⟨Z193,Z3963,Z193,Z193⟩,Z981,Z1808,Z2766⟩,⟨⟨Z475,Z4129,Z475,Z475⟩,(R u85 Z1167 85),Z2020,(R u121 Z2982 121)⟩,⟨Z566,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2262,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3865,(R u65 Z69 65),(R u65 Z69 65)⟩,Z790,(R u64 Z1622 64),Z2591⟩,⟨⟨Z331,Z4026,Z331,Z331⟩,Z1027,Z1866,Z2806⟩,⟨⟨Z500,(R (R Z4167 u63 63) u127 127),Z500,Z500⟩,Z1206,Z2053,(R u64 Z3172 64)⟩,⟨Z621,Z1428,(R u101 Z2320 101),Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z906 u17 17),Z1729,Z2646⟩,⟨⟨(R Z400 u80 80),Z4050,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1066 85),(R u37 Z1908 37),Z2897⟩,⟨Z519,(R u57 Z1242 57),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u64 (R Z3288 u63 63) 64)⟩,⟨(R Z669 u69 69),(R u21 Z1467 21),Z2382,Z3613⟩⟩,⟨⟨⟨Z162,Z3936,Z162,Z162⟩,Z941,(R Z1761 u97 97),(R u60 Z2667 60)⟩,⟨⟨(R u65 Z447 65),Z4103,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨Z543,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2201,Z3384⟩,⟨(R (R (R Z721 u80 80) u94 94) u110 110),Z1518,Z2435,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z775 u80 80),Z1584,Z2551⟩,⟨⟨(R Z270 u5 5),Z3969,(R Z270 u5 5),(R Z270 u5 5)⟩,Z989,(R Z1814 u97 97),(R Z2778 u53 53)⟩,⟨⟨Z479,Z4137,Z479,Z479⟩,(R u85 Z1171 85),Z2032,Z3105⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1375,(R Z2272 u124 124),Z3498⟩⟩,⟨⟨⟨Z88,Z3871,Z88,Z88⟩,Z796,(R (R Z1653 u80 80) u94 94),Z2606⟩,⟨⟨Z346,(R (R Z4033 u63 63) u127 127),Z346,Z346⟩,Z1031,Z1870,(R (R Z2832 u53 53) u63 63)⟩,⟨Z504,Z1217,Z2057,(R (R Z3205 u110 110) u128 128)⟩,⟨(R Z643 u5 5),Z1437,Z2333,Z3551⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3917 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,Z922,(R Z1734 u33 33),Z2651⟩,⟨⟨(R Z405 u80 80),Z4057,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R Z2909 u128 128)⟩,⟨Z524,(R Z1256 u17 17),(R Z2164 u110 110),Z3321⟩,⟨Z678,(R u85 Z1490 85),Z2389,Z3639⟩⟩,⟨⟨⟨Z174,Z3944,Z174,Z174⟩,Z946,Z1771,Z2679⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨Z548,(R Z1335 u94 94),Z2218,Z3412⟩,⟨Z725,Z1524,(R u64 Z2445 64),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3814,(R u1 Z44 1),(R u1 Z44 1)⟩,Z781,Z1596,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z288,Z3974,Z288,Z288⟩,Z1001,Z1822,Z2793⟩,⟨⟨Z489,Z4144,Z489,Z489⟩,Z1188,Z2043,(R (R Z3129 u53 53) u63 63)⟩,⟨Z611,Z1391,(R u37 Z2278 37),Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,Z883,(R (R Z1657 u80 80) u128 128),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z352 u69 69),Z4039,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1039,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2851⟩,⟨Z509,Z1222,(R u121 Z2100 121),(R (R Z3209 u94 94) u110 110)⟩,⟨Z648,(R Z1446 u124 124),Z2341,Z3602⟩⟩,⟨⟨⟨Z149,Z3924,Z149,Z149⟩,Z927,Z1751,Z2657⟩,⟨⟨(R u1 Z414 1),Z4067,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1082 21),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨Z530,(R u121 Z1274 121),(R Z2168 u110 110),Z3325⟩,⟨Z687,Z1503,(R Z2406 u63 63),Z3645⟩⟩,⟨⟨⟨Z180,Z3950,Z180,Z180⟩,(R Z959 u17 17),Z1785,Z2686⟩,⟨⟨Z465,Z4114,Z465,Z465⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨Z555,(R Z1339 u94 94),Z2222,Z3445⟩,⟨Z741,Z1554,(R (R Z2483 u80 80) u110 110),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3754,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z749 u143 143),Z1565,Z2488⟩,⟨⟨Z187,Z3957,Z187,Z187⟩,Z971,Z1799,(R Z2698 u124 124)⟩,⟨⟨Z472,Z4122,Z472,Z472⟩,(R u85 Z1156 85),Z2009,(R u121 Z2979 121)⟩,⟨Z560,Z1358,Z2256,Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,Z786,(R u64 Z1615 64),Z2588⟩,⟨⟨Z308,Z4023,Z308,Z308⟩,Z1018,(R (R Z1844 u44 44) u164 164),(R Z2802 u117 117)⟩,⟨⟨Z497,(R (R Z4153 u63 63) u127 127),Z497,Z497⟩,Z1199,Z2049,(R u64 Z3161 64)⟩,⟨(R Z616 u80 80),Z1423,(R u37 Z2296 37),Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R u65 Z117 65),(R u65 Z117 65)⟩,Z899,Z1726,Z2643⟩,⟨⟨(R Z376 u136 136),Z4046,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1905,(R Z2882 u184 184)⟩,⟨Z516,Z1231,Z2117,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z663,(R u21 Z1461 21),Z2348,Z3609⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,(R Z933 u81 81),Z1758,Z2663⟩,⟨⟨(R u65 Z440 65),Z4075,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨Z539,Z1296,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3359⟩,⟨(R Z695 u142 142),Z1512,Z2415,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3767,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z770,(R Z1579 u63 63),Z2541⟩,⟨⟨Z247,Z3964,Z247,Z247⟩,Z982,Z1810,Z2771⟩,⟨⟨Z476,(R (R Z4132 u63 63) u127 127),Z476,Z476⟩,(R u85 Z1168 85),Z2026,(R u121 Z3039 121)⟩,⟨Z567,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2264,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z791,(R u64 Z1626 64),Z2592⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,Z1028,Z1867,Z2813⟩,⟨Z501,Z1213,Z2054,(R u64 Z3174 64)⟩,⟨Z622,Z1431,(R Z2325 u110 110),Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3910,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z908 u17 17),Z1730,Z2647⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1910 37),Z2901⟩,⟨Z520,(R u57 Z1245 57),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3317⟩,⟨(R Z670 u69 69),(R Z1470 u157 157),Z2383,Z3632⟩⟩,⟨⟨⟨Z163,Z3938,Z163,Z163⟩,Z943,(R Z1763 u97 97),Z2674⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1112 85),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨Z544,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2205,Z3385⟩,⟨(R (R Z722 u94 94) u110 110),Z1519,(R u64 Z2438 64),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,Z776,Z1585,Z2560⟩,⟨⟨(R Z272 u5 5),Z3970,(R Z272 u5 5),(R Z272 u5 5)⟩,Z990,(R Z1817 u97 97),Z2790⟩,⟨⟨Z480,Z4139,Z480,Z480⟩,Z1180,Z2034,(R u57 Z3111 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1388,(R Z2273 u124 124),Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3872,(R u1 Z90 1),(R u1 Z90 1)⟩,Z798,(R (R Z1654 u94 94) u128 128),Z2610⟩,⟨⟨(R Z348 u69 69),Z4034,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1036,(R u37 Z1873 37),Z2838⟩,⟨Z505,Z1219,Z2060,(R (R Z3206 u94 94) u128 128)⟩,⟨(R Z644 u5 5),(R Z1442 u124 124),Z2335,Z3560⟩⟩,⟨⟨⟨Z139,Z3918,Z139,Z139⟩,Z923,(R Z1735 u33 33),(R u60 Z2652 60)⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,(R u21 Z1079 21),(R u101 Z1932 101),(R Z2910 u128 128)⟩,⟨Z525,(R u121 Z1265 121),(R Z2165 u110 110),Z3322⟩,⟨Z681,(R u85 Z1493 85),Z2391,Z3641⟩⟩,⟨⟨⟨Z175,Z3945,Z175,Z175⟩,Z954,Z1773,Z2680⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,(R u21 Z1132 21),(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨Z550,(R Z1336 u94 94),Z2219,Z3415⟩,⟨Z731,Z1525,(R u64 Z2451 64),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,Z782,(R Z1603 u127 127),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z296 u69 69),Z3979,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1011 u28 28) u148 148),Z1825,Z2794⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,Z1189,Z2045,(R u121 Z3137 121)⟩,⟨(R Z612 u80 80),Z1392,(R u37 Z2284 37),Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,Z894,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z353,Z4040,Z353,Z353⟩,Z1040,(R u101 Z1889 101),(R (R Z2856 u117 117) u127 127)⟩,⟨Z511,Z1223,(R u121 Z2102 121),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨Z651,Z1447,Z2342,Z3603⟩⟩,⟨⟨⟨Z151,Z3925,Z151,Z151⟩,Z929,Z1752,(R u60 Z2658 60)⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨Z531,(R u121 Z1277 121),(R Z2169 u110 110),Z3327⟩,⟨Z688,Z1506,(R Z2408 u63 63),Z3647⟩⟩,⟨⟨⟨Z181,Z3951,Z181,Z181⟩,(R Z962 u17 17),(R Z1788 u33 33),Z2689⟩,⟨⟨Z466,Z4115,Z466,Z466⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨Z556,(R Z1340 u94 94),Z2250,Z3446⟩,⟨Z742,Z1556,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
