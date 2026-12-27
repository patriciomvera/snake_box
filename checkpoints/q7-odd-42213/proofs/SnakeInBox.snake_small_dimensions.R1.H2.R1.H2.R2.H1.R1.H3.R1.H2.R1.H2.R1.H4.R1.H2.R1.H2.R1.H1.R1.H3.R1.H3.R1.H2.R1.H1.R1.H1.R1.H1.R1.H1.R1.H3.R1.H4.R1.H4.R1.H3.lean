import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2577582 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 14362173526) (lf 548869) (lf 548869)) (lf 12148121765) (lf 7449731143) (lf 15906513073)) (node (lf 110510650499207) (lf 3288719399) (lf 122610110881943) (lf 17114587327)) (node (lf 86321931657363) (lf 4094124085) (lf 123709890863261) (lf 3342701)) (node (lf 1286173) (lf 118210990497927) (lf 495453140528185382) (lf 15033720928))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 1035920284480454790) (lf 53331750363153) (lf 2023651)) (node (lf 112709673787525) (lf 3288702993) (lf 136903762043081) (lf 3178761)) (node (lf 6641530511650192507012) (lf 12819316910) (lf 69825364451415) (lf 109960827043856)) (node (lf 6375612439) (lf 360328107062231048) (lf 1621353597059530792) (lf 136350717116456))) (node (node (lf 1105927) (lf 8560118009301034123428) (lf 1728595) (lf 17114800375)) (node (lf 7674638256168252850316) (lf 12550824083) (lf 9150593986187708924056) (lf 3309867)) (node (lf 5838659591) (lf 1859779) (lf 53332690051153) (lf 109961363914776)) (node (lf 53328528777241) (lf 647235) (lf 15638012073) (lf 14228676692))) (node (node (lf 13356032135) (lf 1925295) (lf 414377900465750036) (lf 8523833403)) (node (lf 46730922074131) (lf 409638) (lf 53332555816989) (lf 3178833)) (node (lf 119307280507017) (lf 7822338331541218279556) (lf 15906414757) (lf 117658213859356)) (node (lf 811043) (lf 6241755205) (lf 1941677) (lf 117661166649416)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 3154452519) (lf 16040730831) (lf 1007699)) (node (lf 84122371432581) (lf 11879702695) (lf 8191327264458147414166) (lf 2089185)) (node (lf 117108525670547) (lf 4094074925) (lf 1008927827197264028) (lf 3309935)) (node (lf 88521223397525) (lf 127008023044231) (lf 9076870068535266394310) (lf 16644333688))) (node (node (lf 4630814725) (lf 22542605918217) (lf 14027448521) (lf 2056403)) (node (lf 918828892453707908) (lf 11879702673) (lf 136904298930389) (lf 3277077)) (node (lf 1677910035) (lf 491568) (lf 6376054863) (lf 126453501706256)) (node (lf 1318945) (lf 114912455614661) (lf 15638257833) (lf 109963242962996))) (node (node (lf 2617434119) (lf 8560118009301034107016) (lf 6107619411) (lf 17114783959)) (node (lf 1543675923) (lf 29140413874196) (lf 6376087579) (lf 3350935)) (node (lf 117657878806662) (lf 46734412128261) (lf 53332622934048) (lf 126454038577176)) (node (lf 2214797329) (lf 1679555) (lf 1925227) (lf 15033983072))) (node (node (lf 40133852209159) (lf 1417261) (lf 8117540287063797563540) (lf 1144052309766652090)) (node (lf 29139004497941) (lf 101716973658265) (lf 6510321749) (lf 3318163)) (node (lf 7969714099905612644488) (lf 47833655336967) (lf 1099005867595432100) (lf 15771861020)) (node (lf 1859747) (lf 14027432133) (lf 13503516619794991923246) (lf 15772221512)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 16040845519) (lf 679987)) (node (lf 110511187370117) (lf 11745419407) (lf 9076798001593970114710) (lf 3187075)) (node (lf 117108525703317) (lf 499757) (lf 69825498701915) (lf 3219847)) (node (lf 121508719763613) (lf 1646665) (lf 9076870068535266164902) (lf 13087604776))) (node (node (lf 11074084997) (lf 468396903785332744) (lf 14027432137) (lf 1728691)) (node (lf 113809185431687) (lf 797232803100295312) (lf 136903762026649) (lf 3195173)) (node (lf 1677910023) (lf 1597507) (lf 140202833862875) (lf 139647641436176)) (node (lf 2214797329) (lf 8560262142083443769540) (lf 136904835915977) (lf 126455917625396))) (node (node (lf 10134560903) (lf 483375) (lf 14698602707) (lf 16712114361)) (node (lf 10403094675) (lf 101716973625493) (lf 16846151899) (lf 3211591)) (node (lf 18143619768329) (lf 13758963909) (lf 123710025179297) (lf 139648178307096)) (node (lf 88521223381137) (lf 1794255) (lf 1007723) (lf 1925187))) (node (node (lf 40134925950981) (lf 7315234853) (lf 9003002018649834291348) (lf 8188035132)) (node (lf 46732801155093) (lf 136351858458792) (lf 6241820749) (lf 3309923)) (node (lf 7969822190145161560200) (lf 56630687883271) (lf 61029942616135) (lf 12080021539)) (node (lf 29140078338053) (lf 15906480325) (lf 16040911023) (lf 123159530176596)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 53331750412361) (lf 2007267)) (node (lf 110512261177481) (lf 1450033) (lf 119311441764505) (lf 3260675)) (node (lf 99516339626117) (lf 103916399665309) (lf 6510338135) (lf 92368640737296)) (node (lf 8117414155484147122316) (lf 44535120453641) (lf 66527500754985) (lf 123156577386536))) (node (node (lf 11074183301) (lf 101716705222823) (lf 15101206729) (lf 16712114357)) (node (lf 26939175854089) (lf 483379) (lf 9150593986187843240136) (lf 3211559)) (node (lf 5838659603) (lf 811075) (lf 140202699612375) (lf 92369177608216)) (node (lf 6509830161) (lf 8560262142083443769480) (lf 1908937) (lf 139650057355316))) (node (node (lf 11208351879) (lf 1433773) (lf 51132995510293) (lf 1040507)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 9224371956933029675162) (lf 3195211)) (node (lf 17593863929864) (lf 13490495621) (lf 13060772241828601151522) (lf 10469531676)) (node (lf 123156108116112) (lf 1679437) (lf 2056427) (lf 16644595832))) (node (node (lf 40134926082057) (lf 11611185293) (lf 51682885648406) (lf 8523825262)) (node (lf 83417800140907063963435012) (lf 12685107355) (lf 123709890977949) (lf 3342697)) (node (lf 120407060603027) (lf 118211393167559) (lf 61029808136231) (lf 1597603)) (node (lf 11611218085) (lf 5436465223) (lf 1958097) (lf 136353669906516))))) (node (node (node (node (node (lf 548871) (lf 15772336214) (lf 548871) (lf 548871)) (lf 12148056197) (lf 7449862223) (lf 1908913)) (node (lf 92919001325703) (lf 3288719375) (lf 122609976533143) (lf 9408965512754617893054)) (node (lf 99516071190675) (lf 4094124061) (lf 121510330736797) (lf 3211631)) (node (lf 51129505521685) (lf 127007083520135) (lf 128108608413863) (lf 15436374118))) (node (node (node (lf 4630585349) (lf 139654620758136) (lf 4630585349) (lf 4630585349)) (lf 1035923583015338118) (lf 12396576851988690042896) (lf 2023635)) (node (lf 112710479126669) (lf 3288670225) (lf 119311441666201) (lf 3211535)) (node (lf 7822230220957683957892) (lf 17047216314) (lf 6376087639) (lf 116557896908816)) (node (lf 17593931055118) (lf 468414498119122952) (lf 1908967) (lf 139649252048936))) (node (node (lf 1543577607) (lf 8560081976655523119240) (lf 5839167571) (lf 16712130791)) (node (lf 7674638256168252850312) (lf 1482805) (lf 1794139) (lf 3326251)) (node (lf 118207768879251) (lf 1613893) (lf 53332690051105) (lf 116558433779736)) (node (lf 2214830097) (lf 745539) (lf 16712016041) (lf 14362001475))) (node (node (lf 1122313) (lf 1532067) (lf 50583239688212) (lf 17114816731)) (node (lf 46731190509587) (lf 409622) (lf 6241869909) (lf 3211601)) (node (lf 101715094446217) (lf 1630279) (lf 1099008067021586628) (lf 123155772080156)) (node (lf 1351843) (lf 7315497029) (lf 1957999) (lf 123158724870216)))) (node (node (node (node (lf 1204357) (lf 15033262176) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 14966972615) (lf 1007667)) (node (lf 92918464454789) (lf 11879702671) (lf 9076798002144061571222) (lf 2040033)) (node (lf 117110136283283) (lf 4094074909) (lf 1008927826794610844) (lf 3342703)) (node (lf 88521223397517) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 17046986878))) (node (node (lf 2508919334607006007301) (lf 26940786663433) (lf 15101206735) (lf 2056371)) (node (lf 1171471) (lf 11879686313) (lf 123709622493337) (lf 3293461)) (node (lf 47830433718291) (lf 491552) (lf 8523604055) (lf 9664552976)) (node (lf 2214830105) (lf 110514274869385) (lf 16712016103) (lf 116560312827956))) (node (node (lf 4764917767) (lf 385069) (lf 14430150867) (lf 16577781975)) (node (lf 3422724115) (lf 32988905898004) (lf 14967087323) (lf 3178821)) (node (lf 1253401) (lf 11953832472922519257092) (lf 53332622835744) (lf 10201423896)) (node (lf 53328528744465) (lf 1794253) (lf 893035) (lf 15435874371))) (node (node (lf 40134925950983) (lf 3288703013) (lf 9003002018649834406036) (lf 8255152189)) (node (lf 46731190542357) (lf 136901614280873) (lf 6510321741) (lf 3162467)) (node (lf 7969822190145161576596) (lf 56629748359175) (lf 1099008066618687652) (lf 136349911810076)) (node (lf 1351717) (lf 14832771277) (lf 13503584176538449985582) (lf 136352864600136)))) (node (node (node (node (lf 1335431) (lf 15435915366) (lf 1335431) (lf 1335431)) (lf 6912598055) (lf 16040714383) (lf 67076786634802)) (node (lf 110512261111941) (lf 16040452263) (lf 123709622509781) (lf 3195139)) (node (lf 99516071190661) (lf 499741) (lf 6510338139) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 44535120453701) (lf 9076870067985174806694) (lf 109962437656616))) (node (node (lf 13221568645) (lf 468400752277372936) (lf 114912724066449) (lf 9224480056518695862450)) (node (lf 113811198713999) (lf 1466419) (lf 123709622395033) (lf 3227941)) (node (lf 47830433718279) (lf 565315) (lf 123710025162959) (lf 85772107743256)) (node (lf 270361) (lf 7969930299079227113608) (lf 136904835915945) (lf 12080472116))) (node (node (lf 11208302727) (lf 876591) (lf 14430134419) (lf 16711884985)) (node (lf 12013707411) (lf 103915996881045) (lf 14967070875) (lf 3227975)) (node (lf 17593863946260) (lf 112713432342661) (lf 15101321377) (lf 10940022812)) (node (lf 123705863938201) (lf 1925327) (lf 1941739) (lf 1597547))) (node (node (lf 22541666230281) (lf 7315365933) (lf 1761367) (lf 7248511036)) (node (lf 46731190509573) (lf 136351858360472) (lf 6241820701) (lf 3342691)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 57731273252903) (lf 12080930868)) (node (lf 10773096719422698307588) (lf 13758931085) (lf 140203773452463) (lf 126458065109076)))) (node (node (node (node (lf 873787397950718084) (lf 16643981419) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 53331750412305) (lf 2007251)) (node (lf 110512261243017) (lf 3288719401) (lf 123709622509769) (lf 3293443)) (node (lf 117108525670533) (lf 103915996946589) (lf 69825498701903) (lf 98965710602256)) (node (lf 8117414157133615890572) (lf 57729796874309) (lf 57731273269289) (lf 126455112319016))) (node (node (lf 13221666949) (lf 101716168335497) (lf 123709085524113) (lf 2007253)) (node (lf 44533509398543) (lf 417811) (lf 8265118743802991411352) (lf 3162411)) (node (lf 188423) (lf 1614019) (lf 140202699579599) (lf 98966247473176)) (node (lf 794657) (lf 8560262142083443753096) (lf 1908905) (lf 13422362691))) (node (node (lf 13355835527) (lf 1417379) (lf 50583239802948) (lf 1007707)) (node (lf 7748434236364146507923) (lf 9002839869819446395028) (lf 1810525) (lf 3244363)) (node (lf 84122774184073) (lf 14295867589) (lf 1892579) (lf 13087506460)) (node (lf 303139) (lf 5436448837) (lf 1941613) (lf 17046683715))) (node (node (lf 79791760605864921497911300) (lf 15906218149) (lf 47834259308566) (lf 8523825246)) (node (lf 83418980732527781374738436) (lf 12550824091) (lf 121510733455517) (lf 3178861)) (node (lf 120409073885339) (lf 127007486189767) (lf 495453140528414790) (lf 13423108168)) (node (lf 99517145063557) (lf 6376005711) (lf 1958065) (lf 139652204838996))))) (node (node (node (node (node (lf 548883) (lf 136353804124246) (lf 548883) (lf 548883)) (lf 6641602578041397330052) (lf 14027448519) (lf 1071986469257216176)) (node (lf 110511187370119) (lf 7449485359) (lf 135804653068439) (lf 2089209)) (node (lf 117108257235091) (lf 499771) (lf 1008927827197329612) (lf 3244399)) (node (lf 51131384569877) (lf 127008023109831) (lf 127008828350631) (lf 1335403))) (node (node (lf 2483200005) (lf 1384489) (lf 12396644407632502292496) (lf 2023603)) (node (lf 112710479093893) (lf 11215841098488869093392) (lf 136903762043033) (lf 3178773)) (node (lf 1237015) (lf 17047216302) (lf 8523604059) (lf 117657408552976)) (node (lf 51679194202126) (lf 468418346611163144) (lf 16712016103) (lf 12080144436))) (node (node (lf 2617319431) (lf 8560118005452542083208) (lf 6107603027) (lf 16712130775)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 6376104027) (lf 3178801)) (node (lf 118207768879239) (lf 46734412161093) (lf 53332689952801) (lf 117657945423896)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 15638012073) (lf 14362894422))) (node (node (lf 13745036271623) (lf 1925307) (lf 119311307415701) (lf 17114816699)) (node (lf 46732801122323) (lf 3355754518) (lf 6241869853) (lf 3293521)) (node (lf 119309428007049) (lf 47834058006599) (lf 1099008067021586596) (lf 126454307012636)) (node (lf 1368227) (lf 7315628109) (lf 69826438291535) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 15772418144) (lf 1335429) (lf 1335429)) (lf 2751782919) (lf 16040714439) (lf 811091)) (node (lf 110510650499205) (lf 16040468655) (lf 9076770979996205891734) (lf 17047683296)) (node (lf 86321931657349) (lf 499765) (lf 1826911) (lf 3252619)) (node (lf 103914654638235) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 98967321215016))) (node (node (lf 9463472261) (lf 57727649128487) (lf 14027448465) (lf 1859795)) (node (lf 1140973575) (lf 11879686289) (lf 136903762026697) (lf 3293467)) (node (lf 204823) (lf 393248) (lf 8523604047) (lf 15771762704)) (node (lf 270365) (lf 119311039013061) (lf 15638257865) (lf 117659824472116))) (node (node (lf 4765048839) (lf 483373) (lf 14698586323) (lf 2039929)) (node (lf 3422740499) (lf 101716973740197) (lf 16846135515) (lf 3293509)) (node (lf 18143619768341) (lf 11953868503918561476612) (lf 53332488618016) (lf 15771828248)) (node (lf 6509830169) (lf 1925325) (lf 909419) (lf 15436636262))) (node (node (lf 22541666164741) (lf 4094042157) (lf 9002984002601856041108) (lf 8188166236)) (node (lf 29138736029701) (lf 136901614280857) (lf 53332555702301) (lf 3195235)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 1099008067021340836) (lf 139648446742556)) (node (lf 29140078370853) (lf 15906513101) (lf 17114718439) (lf 139651399532616)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 6912532487) (lf 8781650092566125265038) (lf 2023669)) (node (lf 92919001391241) (lf 16040452239) (lf 119311441764553) (lf 3227907)) (node (lf 117108257235077) (lf 4094074925) (lf 53332690001999) (lf 85771570872336)) (node (lf 8117288054694580748428) (lf 57729259987013) (lf 1908841) (lf 116559507521576))) (node (node (lf 11074117765) (lf 468400752277356552) (lf 15101206733) (lf 2040053)) (node (lf 113261375774854) (lf 434227) (lf 136904298930329) (lf 3309861)) (node (lf 5838675991) (lf 581699) (lf 140202833862871) (lf 10200834072)) (node (lf 6509830169) (lf 8560226109437932765320) (lf 128108608430249) (lf 15772057652))) (node (node (lf 13355786375) (lf 876603) (lf 14698569875) (lf 9187586568371679461560)) (node (lf 10403111059) (lf 6936804533563976614036) (lf 14698569883) (lf 3342663)) (node (lf 13745371906056) (lf 14295834821) (lf 15101305041) (lf 92369446043676)) (node (lf 123705863938193) (lf 1794243) (lf 1958123) (lf 1925315))) (node (node (lf 40133852274697) (lf 12685025453) (lf 52232641372183) (lf 2089087)) (node (lf 46732801187861) (lf 8254890043) (lf 105180088500219139439820828) (lf 3211625)) (node (lf 10404369013426366930962) (lf 98531217785703672605851654) (lf 61029808365639) (lf 548899)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 1958125) (lf 14227955796)))) (node (node (node (node (lf 1089541) (lf 16644923512) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 53331750395977) (lf 2007219)) (node (lf 1155085) (lf 3288719377) (lf 136904298930391) (lf 3326211)) (node (lf 117110136348821) (lf 103916332548268) (lf 6510338127) (lf 9664225296)) (node (lf 2214813719) (lf 57729796874249) (lf 66527500509225) (lf 11275165736))) (node (node (lf 13221798021) (lf 101716168319113) (lf 14027399313) (lf 2007221)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 9150562459341049888920) (lf 3195179)) (node (lf 5838659591) (lf 1630403) (lf 1144037465621479630) (lf 10201096216)) (node (lf 18143888220177) (lf 745549) (lf 16712016073) (lf 13423370312))) (node (node (lf 11208417415) (lf 1925293) (lf 50583239802900) (lf 1007675)) (node (lf 1220629) (lf 9002857884217955877012) (lf 53332555817045) (lf 3293515)) (node (lf 101715094462613) (lf 117111747289221) (lf 15235326117) (lf 109961632350236)) (node (lf 319523) (lf 6241787981) (lf 1639370194860736556) (lf 17047249022))) (node (node (lf 84122371432583) (lf 12684992653) (lf 51682885550102) (lf 8523726942)) (node (lf 83418980840616371656237074) (lf 16845856923) (lf 123709890928845) (lf 3244397)) (node (lf 119857237680274) (lf 113812943986823) (lf 495453140528414758) (lf 14228414548)) (node (lf 12148088997) (lf 7449747535) (lf 1941713) (lf 123159664394326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 14966989007) (lf 1007715)) (node (lf 110512261111943) (lf 7449468967) (lf 9076798002144061571270) (lf 17114800353)) (node (lf 99516339626131) (lf 4094124085) (lf 1008927827197329564) (lf 3285391)) (node (lf 3394471143134332092428) (lf 118211393151111) (lf 131407143297191) (lf 1925283))) (node (node (lf 4630683653) (lf 26940786663461) (lf 123709085573321) (lf 2056419)) (node (lf 918828891648401540) (lf 11879702697) (lf 123709622493385) (lf 3227925)) (node (lf 1677910035) (lf 4094042145) (lf 69825364418639) (lf 123154966773776)) (node (lf 51679194169358) (lf 468418346611146760) (lf 15638257865) (lf 13087703092))) (node (node (lf 4764803079) (lf 8560118009301034123400) (lf 5704933395) (lf 17114783975)) (node (lf 1204243) (lf 32988906012692) (lf 6376087635) (lf 3244337)) (node (lf 83573018345606) (lf 46734143692805) (lf 436900847076114464) (lf 123155503644696)) (node (lf 6509830173) (lf 1695949) (lf 136904835670185) (lf 15033172035))) (node (node (lf 22541666164743) (lf 1053944579064430754) (lf 9003002018649834406084) (lf 16846119099)) (node (lf 15944596496389) (lf 311318) (lf 53332555767885) (lf 3178845)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 1062977070576468132) (lf 10469859356)) (node (lf 1466531) (lf 7315496973) (lf 69826438291503) (lf 13422649416)))) (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (lf 6912548903) (lf 13893165199) (lf 811059)) (node (lf 92919001325701) (lf 12819226791) (lf 9076798002144061472918) (lf 3162371)) (node (lf 99516339658901) (lf 4094009373) (lf 53332690034775) (lf 3187075)) (node (lf 103914386186381) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 11274838056))) (node (node (lf 10000343173) (lf 468400752277372964) (lf 123709085556937) (lf 1859763)) (node (lf 9961593105863934074886) (lf 11879653521) (lf 119311307448473) (lf 3178789)) (node (lf 5838675991) (lf 4026925088) (lf 123710025195735) (lf 136349106503696)) (node (lf 6509830173) (lf 119310502109321) (lf 15638257833) (lf 123157382692916))) (node (node (lf 9597689991) (lf 876589) (lf 14295916691) (lf 16712130745)) (node (lf 10134659219) (lf 103916265447589) (lf 14832853147) (lf 3342661)) (node (lf 13745439023113) (lf 117111747322053) (lf 15101321437) (lf 136349643374616)) (node (lf 6509830161) (lf 1695939) (lf 876643) (lf 876611))) (node (node (lf 40133852209157) (lf 7315267629) (lf 9003002017000365523092) (lf 8188166204)) (node (lf 46730922074117) (lf 136901614182553) (lf 6510321693) (lf 3228003)) (node (lf 7969822190145161576584) (lf 47834057990151) (lf 1892455) (lf 11275624488)) (node (lf 29139809902597) (lf 14832738501) (lf 16040911055) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 1712209) (lf 2056437)) (node (lf 110511187435657) (lf 8781505959783715618958) (lf 136903762043093) (lf 3252619)) (node (lf 117110136316053) (lf 4094074909) (lf 69825498701911) (lf 10939924496)) (node (lf 8117414157133615939732) (lf 40136939708425) (lf 66527500755017) (lf 117659019165736))) (node (node (lf 13221601413) (lf 97318121824421) (lf 14027432081) (lf 16712114389)) (node (lf 1187857) (lf 3959857203) (lf 136903761928345) (lf 3326245)) (node (lf 188435) (lf 680003) (lf 140202833862863) (lf 10939990040)) (node (lf 270353) (lf 8560262138234951729288) (lf 2040041) (lf 136351522422836))) (node (node (lf 10134610055) (lf 10994736881380318609442) (lf 1744981) (lf 2056315)) (node (lf 12013723795) (lf 9002857885867424759972) (lf 16846119067) (lf 3162443)) (node (lf 17593863946248) (lf 117111478853765) (lf 8302034753247350751392) (lf 98966515908636)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 1925347) (lf 16643981379))) (node (node (lf 40134926016521) (lf 12684992677) (lf 51682885648454) (lf 69827176546398)) (node (lf 46732801122309) (lf 549472143847866394) (lf 123709890978005) (lf 3228009)) (node (lf 102814874558611) (lf 98531217821735768159698950) (lf 56631493189671) (lf 1335363)) (node (lf 99517413531813) (lf 1695823) (lf 16040960177) (lf 15772319828)))) (node (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 783718705347707014) (lf 53331750395921) (lf 2056439)) (node (lf 86321394720901) (lf 3288703017) (lf 123709622509721) (lf 3350935)) (node (lf 117110136283269) (lf 103916332482716) (lf 8523620447) (lf 13087408144)) (node (lf 6375612443) (lf 468418346611163204) (lf 1621361843598311464) (lf 15771959336))) (node (node (lf 7231862348606289805445) (lf 6789194545579406164104) (lf 15101206673) (lf 16443416757)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 9150593986187843141784) (lf 3244331)) (node (lf 712727) (lf 1728707) (lf 1843297) (lf 13087473688)) (node (lf 2214830105) (lf 876621) (lf 16712016041) (lf 14227767363))) (node (node (lf 13355901063) (lf 1532079) (lf 46734747664404) (lf 8523833435)) (node (lf 29138736029715) (lf 9002857885867424645268) (lf 6510321755) (lf 3342667)) (node (lf 101715094462601) (lf 14295801989) (lf 15637979301) (lf 116558702215196)) (node (lf 417827) (lf 7315529805) (lf 1941709) (lf 116561655005256))) (node (node (lf 92918464454791) (lf 1433647) (lf 423386199232135190) (lf 17114816735)) (node (lf 83418980840616371454885892) (lf 1548349) (lf 123709890928797) (lf 3309933)) (node (lf 119859250946194) (lf 127008023060679) (lf 468430992672604198) (lf 14362632278)) (node (lf 11342749829) (lf 6375989319) (lf 1941681) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11da412c1ad0655 0x3c40a9482786ce 0xb5430e82de9053 0xb7e08c81fb05ab) (w 0x11e2415c6590cf5 0x182422d482d8886 0x182433d482f8cda 0x20ce1f980a69063)) (q (w 0x20d6324853b090d 0x20de2bf860f05c9 0x20aa41cc36708f9 0x18642b6483b8a3e) (w 0x18bc2c545678ace 0x4d40a9456d8c4a 0x20fe0fe82dc907b 0x6540cd82f902fd))) (q (q (w 0x210630582e282ff 0x184423c48438cf6 0xec084801a908b 0x11a2423c46708d6) (w 0xb8a234c4710c36 0x212609f8471856a 0x122a425c44308b9 0x44c00d484d8c92)) (q (w 0x4fc23d484f8206 0x11e2429c44310a3 0x2156221813f0a56 0x12262448623091d) (w 0x11b2247c53306f2 0xb1a42bc11f06ae 0x45c235485981d2 0x217638886d890b7)))) (q (q (q (w 0x217e17482ed0f41 0x21863f184af0fe1 0x218425984ab0fbd 0x1f8c25187fc90c3) (w 0x127c25987e090c7 0x17042b1486390c6 0x219e1bf858e90cb 0x19da434c37f0919)) (q (w 0x7f42b4486b8c12 0x21be1a7846690db 0x217c3c682ef0f6d 0x216e31f885a90bf) (w 0x99a438c3810911 0x45c3af48738432 0x189416c48758eae 0x21e61a7846890ef))) (q (q (w 0x201a43dc2b50591 0x1e3243ec6410c8a 0x1fea43fc795022e 0x1b72440c7b9022e) (w 0x95c1e286c10dd2 0x221615f82d89107 0x171c32a48878216 0x222e1c0801a9113)) (q (w 0x1b0e12b869f0d85 0x1eaa446c44b08d5 0x21d643a810f0222 0x223e27d850307ad) (w 0x22461db83e90771 0x1f663c487d90035 0x224e25184b71009 0x224c3f584a50fc1))))) (q (q (q (q (w 0x22561c0848c9127 0xd3c281810908d1 0x2266318846e912f 0x912445c33d1115) (w 0x117a44dc1e303ca 0x14bc438489d8886 0x22860e98168913f 0x117a32fc65f0cf5)) (q (w 0x1b0412b48a38c22 0x132c1f783d68d83 0x11540bc84d8914b 0x20c64188478914f) (w 0x22a60a281430035 0x21e2423c88f108d 0xd54236488f8a06 0x454082801a9157))) (q (q (w 0x22be04b8168915b 0xeea458c685100d 0x11b2459c41700c6 0x133428448b586be) (w 0x11b4235884706ba 0x11b4452846a916f 0x19fc33448a5915a 0x19fe130825f09a2)) (q (w 0x1ccc456c3131049 0x1d0c22588471173 0x2294245484784c2 0x196433848bb8896) (w 0xfa41f68562917b 0x57445b88a8917f 0x18d432a415d8896 0x22de18688bc9153)))) (q (q (q (w 0x15a2460c10d02e1 0x199c31948c386aa 0x231621883ba8ccf 0x1c0a463c1bb0a91) (w 0x17a442ec3c510ba 0x232e0f5822e9193 0xb82466c6850ea1 0x81c39d88cf856a)) (q (w 0xb84305867a91a3 0x211a46ac51711a7 0x1d4446a8745070a 0x2344175821f0d0a) (w 0x794321833d0caa 0x115c2c18061040e 0x6ec19648478c6e 0x235e03b871291a3))) (q (q (w 0x1afc46cc70d0d29 0x89410f48db800e 0x81c46a48dd83ca 0x1c46c86da91bf) (w 0x237c3a248d9878a 0xb12423c847092e 0x211c46648df856a 0x238628b8476908f)) (q (w 0x2d2471c1fd0ac9 0x1a7c34e48e58522 0x1a7e15f80da8d3b 0x922436c34310d9) (w 0xbac0fe85650bfe 0x1a1445b875091cf 0x239c475c73b11d3 0xe82476c74309d2)))))) (q (q (q (q (q (w 0x23b61b188ed00c6 0x18d4476886d11d5 0x19b2436c74309d2 0x181432c88eb8bb6) (w 0x1c4c34282af0ea2 0x160c43684170842 0x1d0c27485850b0e 0x6ec2a6486d908e)) (q (w 0x23be0f2821e91db 0x21b643688f180c2 0x116c22e834701f1 0x1a9417086110576) (w 0xc4c12b86bb0d22 0x19b43388273060a 0x23a4479c65909d2 0x1a143a8886d04fe))) (q (q (w 0x13a43a58735040e 0xd2a39ac8470e86 0x1b5c436c6910d96 0x41c44248e9878a) (w 0x1a144708750910b 0x1d041bf87450886 0x211c3a183630e6a 0x211e22184768e6b)) (q (w 0x19b247ac50d1055 0xd0c2b448f78cb2 0x23ee308845a91f3 0x11f247ec66504cd) (w 0x55a47fc517026a 0x55a480c1b5025e 0x3ac3ab4903824a 0x1a5c34a8006920b)))) (q (q (q (w 0x1a5e31a85628d2b 0x176c483c1eb0acd 0x242e28f85489213 0xb9a486c07302ad) (w 0x1144333490f824a 0x244e18686709223 0x177248ac3e30cd9 0xf1436b86910df6)) (q (w 0x246606e8462922f 0x99a48dc2bf0035 0x236c12b491d8436 0xb64101891a91b7) (w 0xfc41b0491b85aa 0x239c2b285690066 0x153248fc63903fa 0x7ac47c49218842))) (q (q (w 0x3c430582c691f3 0x18ca489c913061a 0x1ee2491c6650582 0x1afc12b49258d0a) (w 0x249e30782e08d7f 0x24a622e86090cd9 0x99a36dc6db0789 0x1cc2495c31b0632)) (q (w 0x1824338492d8842 0xb22498c45b125f 0x9dc16c49339146 0x24160788904926b) (w 0x24de03c80750e31 0x116a49cc12d05cd 0x247c10f493b89ce 0x24f61038938923f))))) (q (q (q (q (w 0x1a46348868f000d 0x1a3a49fc13508f5 0x211a347c00710da 0x176447e48478a2e) (w 0x23f6274854890db 0xcaa4a0c50d0a91 0x251617f8943839a 0x15a24a3c13102ad)) (q (w 0x146440348cb9196 0x252e25686549293 0x253623d861105c9 0x11ea4a7c35f0ad1) (w 0x18e448d49518c22 0x254e2b086049237 0x55a4aac6850ff5 0x24f439a4957825a))) (q (q (w 0x256631a85648e6b 0x152a4adc207119d 0x182c338495d8a32 0x25324b0c2c712bf) (w 0xd7c234494d826a 0x25961aa83ba92c7 0x1e8a4b3c35508cd 0x24924b4c7970a2e)) (q (w 0x2f24b5c7ad11aa 0x18dc32a496d8112 0x129432a496f8962 0x25ce04a80c292e3) (w 0x25ba4bac1af0a91 0x112c245497785de 0xcf41c288ba92f3 0xbf417d86329177)))) (q (q (q (w 0xbf633f863285f7 0x19fe221836310a1 0xc724b6c09f12d9 0x26c0b8497b85f2) (w 0x22940ae868292fb 0x87c130828f1176 0x18dc4b7844b05de 0x18419e864303ca)) (q (w 0x129429f85870b06 0x19520aec3850e6a 0x23ca452c2ed0c72 0x81c177821f04fe) (w 0x1dc40a5806103ca 0x1ea445487b90f66 0x1dc634284a5114a 0x1eac0ae883b0f71))) (q (q (w 0xdfc25288a50ee2 0x256c39a85830c86 0x1dc628c88fc82bb 0x1cd410382ed12d5) (w 0x1dc245dc15d12b6 0x25bc3d587718376 0x190c2c187351176 0x23ce4ad815d0f5a)) (q (w 0x25524b5c20305b5 0x5743f7820711aa 0x160c39a88bb12de 0x79448d49558c86) (w 0x25fe2ed86729237 0x13a414482ff0c0a 0xe2c202891b12aa 0x213c0ae88a5096e))))))) (q (q (q (q (q (q (w 0x22ec479873503ca 0xcf403085830b0e 0xabc4b9415d8c86 0x12dc0ae891e8b0f) (w 0x22ec4b788f3114a 0x18419e864303ca 0x57639a85850b06 0x160e2b483f10ac9)) (q (w 0x1db225ac4b51149 0x10142ab458589fe 0x213e34588108e6b 0x6cc0ab48bb82ba) (w 0x246e225846c91e7 0x19ea45dc6851175 0x13cc338491f8a56 0x18dc4a54955862e))) (q (q (w 0x18dc24b86549297 0x2606279884a92e7 0x163a4c1c4f308b9 0x261632185a50ab6) (w 0x121a4c3c533090d 0x12324c4c4510a5e 0x1c822a8c4910aa2 0x220a390c07900e6)) (q (w 0x15fa4c5c5e50bce 0x14c0b7498d8c1a 0x5c401882da931f 0x14ac41549918226) (w 0x230604888c09327 0x5aa4cac55f08d9 0x22a24cbc16f005e 0x11ea4ccc6430b4a)))) (q (q (q (w 0x124c4bc498d931a 0x16742cc87e492f3 0x26762ed856a9337 0x87e147805d043d) (w 0x37408789830ed5 0x268602a858e933f 0xb5a4d1c11708d9 0xb6a4d2c6190c5e)) (q (w 0x164a4d3c6190c5e 0x112c4d145938c96 0x1a7400349a98c7e 0x26ae323858a8d3b) (w 0x163a4d6c52f0911 0x26be2ad85a30c96 0xc7a4b5c63d12d5 0x24d416d49b184be))) (q (q (w 0x26ce29a884c926b 0x26d621c85ad0771 0x16224dbc0f51305 0xcc23649b98ab6) (w 0x26f632c86789377 0x1d924dac3831369 0xdc41949bf8626 0x239602c88e49067)) (q (w 0x88210fc1e5043d 0x1764334422183ca 0xe3e19e838e8cd3 0xe2a1c6c33d0719) (w 0xcec1b0438b867a 0x123e24d848e86c3 0x812111c1e50445 0x19144b9420583c6))))) (q (q (q (q (w 0x26a624c89a892e7 0x85a2eec5cb0bb9 0xccc1a6421783ba 0xd2e199834a869b) (w 0xdda1b9c33506e5 0xcd41ba4377866a 0x17ae2e685ea86eb 0x15622f4c5cd0bd1)) (q (w 0x76c0f945598b9e 0x76e0ed81f483e7 0x25b20fac63b1185 0x18ec4a748c383a2) (w 0x25b631f89a2929f 0x262a4d1c13f05cd 0x18e4473498b8b9a 0x1a6e34d800691cf))) (q (q (w 0x1a349c693000d 0x1aec12b40078d32 0x95e35e82568d33 0xf1235dc6d70789) (w 0x1b741e246bd8db2 0xf1636f83c48daf 0x156236cc6ef0ab1 0x1bb42ac46dd8de6)) (q (w 0x1bb637885588dbf 0x1a622acc6eb0ab1 0x1c3c35d46998e1e 0x156638785588d77) (w 0x1a4a358c7110d61 0x1c4412b46938e22 0x1af638886bc84af 0x1a9a36fc7110dbd)))) (q (q (q (w 0x1c3435946a78e1a 0x1b4e38686d28d67 0x1b62375c70d0ded 0x1c1c00346d98e1a) (w 0x1aae37486aa800f 0x1b32356c6e90d59 0x1ba437246cd8dd2 0x1a6e374869a8dcb)) (q (w 0x1ada36bc6e90dad 0x1f5400d46b78d92 0xf3e1e7801a8d93 0x6a19fc33f0035) (w 0x1f4c00d433b8676 0xcc6198801a8dd3 0x6a19ec33d0035 0xf2400d43418682))) (q (q (w 0xf561ea801a8793 0x6a377c7910035 0x1f0400d46f18f7a 0x1bde3ee801a8de7) (w 0x6a383c7c50035 0x1cfc00d470d8f9a 0x1c463e4801a8e1f 0x6a39fc7a70035)) (q (w 0x1d6c00d471f8e3e 0x6600c83d68037 0xf5a3adc77907ad 0x541eb400f801e) (w 0xf5e3c3875a802b 0x1ba2364c7870d91 0x1ddc19846e98f0a 0xd060f483408663)))))) (q (q (q (q (q (w 0x1bb236ec1e10db9 0x7842ac46ed83c2 0x1b7e0f086de8ab3 0x1bba0f0c1e10db1) (w 0x1dec37846d98ede 0x1bc63be86f28ddf 0x1c1a379c78b0ded 0x1e0c38646f78efe)) (q (w 0x1c3639b870e8e0f 0x1cfa387c7810e21 0x1c5c38f47118ee6 0x6e3a9801a8e2f) (w 0x19ca38fc5bf11cd 0x11b426d862d133a 0x26d239fc63b08d2 0x16e44b24753810a))) (q (q (w 0x1f623bcc4390eb7 0x207400780150032 0x10e41ac83ba8f23 0x4fc17147a78b72) (w 0xaf42f0831e8f7b 0xb543e0c2db0aca 0x16ec0fe863d134e 0x24d418f82d88f8b)) (q (w 0xb1a332c62b0cca 0xafc16d47c9856a 0x45436c47cd83fa 0x17141dc47d3820a) (w 0xc2c19547d58872 0x14a429186d68fbb 0x199630b866491cf 0x24d618683130ead)))) (q (q (q (w 0x216c4b2c44f0675 0xc2c412499d88d2 0x111c22288d8936b 0x2706075815891b3) (w 0x236a4e1c8a3058d 0x1a52105c20b0422 0x144432f42118252 0x39e07381588cbf)) (q (w 0xb8a46dc5130a91 0xaec17149c5829a 0x117a4e4c129138f 0x137422d49cb81ba) (w 0x137626e88da939b 0x384093c12702a5 0x274629c8790939f 0x54a4e9c61105c5))) (q (q (w 0x1c35449d5825a 0x1aa61f980a8800f 0x19f24ebc20f0afd 0x47c19849d98a3e) (w 0x49442149db8216 0x2776243848d0a1a 0x20d24efc11d08d5 0x27c06249e186f2)) (q (w 0x279630582e093c7 0x208400780150de5 0x27c04680c493cf 0x19e0338946811b) (w 0x55a108c1310421 0x4b417149e980f2 0x27b6274854c93d7 0x27be2e585d10cdd))))) (q (q (q (q (w 0x11aa4f8c5d10cd9 0x184a4f9c11d092a 0x197433849f58572 0x27e6324868293ef) (w 0x19e242bc63f10ad 0xccc22d49fb850a 0xa1433e49fd866e 0x117430882e093ff)) (q (w 0x280e17982d49403 0x281614089e513f5 0x1b82503c6990d89 0x282621186e18d76) (w 0x282e325837f090d 0x283622584950915 0xb9a507c60f0afd 0x172c4f84a118502))) (q (q (w 0x284e136867293e3 0x3fa50ac30513ed 0x12c2bf4007800e 0x1b40778158942f) (w 0x285e0248a169433 0x19da50dc6950d8d 0x19ea50ec5d10b9a 0xdfc2c44a1f8cc2)) (q (w 0x288e2f685ad1443 0xe92512c44b08dd 0x112c4f94a2780f2 0x32400349f38c7e) (w 0x28ae01e833a9453 0xcaa516c07902b1 0x10841d34a2f860a 0x28ce01282309463)))) (q (q (q (w 0x17743364a35841e 0x284e1378a12946f 0x164251cc5ed0d05 0x11ba51dc6490bda) (w 0x28aa51ec44b023a 0x14342444a2b83c6 0x195c3414a3f824a 0x290e28d867a9483)) (q (w 0x1422330c6610cf1 0xcf2522c46d07de 0xf7c4174a478032 0x1c2c2f44a4987b6) (w 0xa6c14f86c09497 0x3c00a86f6949b 0x1622527c8030032 0xdfc2f684910c5a))) (q (q (w 0x189c3414a518b5a 0x28ec5288589043e 0x87e1bf864b0bda 0x124251dc43d0e5d) (w 0x287c4414a518896 0x2956222845a94a7 0x8c252bc6a3015d 0x16b410f4a59841e)) (q (w 0x12542258a0a843f 0x2ce05980c29417 0x19c4e78a190d29 0x297600a8a2a94b7) (w 0x297e27783130ce1 0x279a4e6c4451399 0x11aa4f3c8210032 0x1a0a530c44b092e)))))))) (q (q (q (q (q (q (q (w 0x107c2a64a63881a 0x29962778548883f 0x299e09283630921 0x6a534c3890919) (w 0x291a535c11d023e 0xcf2523c3790702 0x112c42b4a6d8216 0xd4e1a983ba94df)) (q (w 0x29c6092837f0911 0x23ba535c10b14d5 0xa4e2c785890526 0x29ce040843d0771) (w 0x19ca53ac10b08d9 0x83c1174a7785fe 0x29ee02883b294f3 0xcfa53ec90f0911))) (q (q (w 0x196433b4a7f88a6 0x2a0e051819a9503 0x152a542c0751461 0x2a1e20c839f07fe) (w 0x1efa544c29d0659 0x1b3437f4a8b93fa 0x9c546c5dd0696 0xa92547c45d04e6)) (q (w 0x84c1704a07940e 0xff41fc857a9523 0x2a561b1839e9527 0x1eea54bc7030bd5) (w 0x2a6619a8333073e 0xb6061802d0181 0x152a54dc2a1065d 0x14e42434a9d8a3a)))) (q (q (q (w 0x288e3248a22953f 0x22ee2c488bb0b15 0x19ba550c6410cea 0xf2c2834aa3861a) (w 0x2a406245078a16 0xc8c12f83248153 0xc8e31b846c84bf 0x159a192c0550719)) (q (w 0x14c4d0450b8bb6 0x2a9631d846c9343 0x1952553c35f0645 0x21419f4aa98b6e) (w 0x2ab62de88a89557 0xe32557c5190a91 0x20b2558c48b0816 0xbfc4bf4ab3827e))) (q (q (w 0x1e4c2cb879a92ff 0x2ade2dc83ba956b 0x2ae60b5805102e1 0x15a255dc3630b11) (w 0x18842b44abd934e 0x11342374abf8c2a 0x178410085649583 0x16240ae858a9587)) (q (w 0x25760dd895c82bb 0x1232562c55b0ac9 0xd542344ac78896 0x16942ad815c9593) (w 0x112c2334acb8c86 0x16f42508654959b 0x2b462538966959f 0x2232569c4a71591))))) (q (q (q (q (w 0x143c2a44ad58926 0x284c1974ad789be 0x131c22e4ad98622 0x77c17044c7898a) (w 0x1d438e41dd83ba 0x105c21f83a103bf 0x55a1d0c333066a 0x77e0d481d503be)) (q (w 0x68c36086ad02e9 0x1c7419680b90542 0x1dd40d481d502ae 0xcd449f4adb8eb2) (w 0x3c422f4add866e 0x18ca56fc333066e 0x1a143ed4ae18ab6 0x2b9609282e295c7))) (q (q (w 0x11aa573c6590c25 0x18dc574c4670076 0x27060e089c095d7 0x1d62576c2a30659) (w 0x1a2c3e34aef915a 0x2bce571883b15e3 0x1f0a57ac4e913f9 0xafc5154af795ba)) (q (w 0x54a57cc2d505b2 0x117c3df4afb839a 0x2bfe068833095fb 0x27f2580caf50f8d) (w 0x45457f4b0389e6 0x2c1631e87a495ff 0x2bfc583c63b08d5 0x1efc19a88529613)))) (q (q (q (w 0x2c2e24f84ab0f86 0x2bda586c4ab10b5 0xd5c2344b0f8926 0x24fc39e4b118236) (w 0xcd424a84af0f86 0xcd44284b13866e 0x2bfc2354851866e 0x122a58ac4cf09aa)) (q (w 0xb8c3e18125093e 0x10e43dd4b178f7a 0x2c5e58b873c9633 0xad431d87bf15be) (w 0x2c6e30a84d309aa 0x1f0a58bc9eb162d 0x2c7619a849f10a6 0x1c72582cb1b1609))) (q (q (w 0x293419681b7087e 0x264435582e90f1e 0x117c58e80f90aae 0xad43d28b0d0f7e) (w 0x2c5c19882b30572 0x22b43ac817903a6 0x1f3c3ba83370296 0x135419980050002)) (q (w 0x295a000c4cf09a6 0x68c18882570172 0xcac5178a1102ae 0x1f3c3ba83c1065a) (w 0x2e609681b30006 0x2c140b980010e7a 0x26462558b148003 0x10e43dd85971531)))))) (q (q (q (q (q (w 0x21443e1864b0f96 0x74c58e8557082e 0x133c2698b030eb2 0x13cc45e4a578fae) (w 0x1d6458bc3131607 0x295c3df4b1b83a6 0x5cc05c49919322 0x264452bc73d0173)) (q (w 0x65798b050002 0x122c4c8c12508e1 0x216c30a87a5160b 0x134c26a8499162a) (w 0x21443e14b15899e 0x2e439e8b15163b 0x43e38af50f7e 0x2c561bd85888003))) (q (q (w 0x2c7e17481fd05a9 0x95c0c583030eb1 0x25435180bf0186 0x105c05d871d015e) (w 0x1f3c3ba83c10a96 0xcac13682990006 0x5cc0d282830156 0x27d2055c1bb065a)) (q (w 0x1a8c12b80bb85ea 0x2ac3c782a3015e 0xcb40d2826d0506 0x1dd419b83c10656) (w 0x5cc19c80030f9e 0xd7c4d440038376 0x35418683310f4a 0xcac2258499109a)))) (q (q (q (w 0x1efa055c7c70376 0x1f6c05580af95ea 0x1f1c001850d0a3e 0xce419b80ba8157) (w 0x2ae05587c28177 0xcdc0b9c2b50c25 0x2144055418b8672 0x127c2258b088157)) (q (w 0xa0e41587da834b 0x155a17ac50d0a6a 0x20ac2868a99082e 0x1f6c3e58b1b0b2e) (w 0x1eec24f86490c96 0x1a8e29987348783 0x3c39ac0a502fd 0x27d63e8833102fa))) (q (q (w 0x26cc24380d50d46 0xbd42454b098a6a 0x277435189f501aa 0xf0424f8b090fb6) (w 0x122a17ac1a50f7e 0x74c0be80d50aa6 0x1efc1e0849f05ea 0x74c0be42f5834a)) (q (w 0x277621585568aa7 0x114c2a989f50a66 0xcdc4e5849f05ea 0xbd60d287bf0666) (w 0x2c2629984270aad 0xcc40be810d13e9 0x28824fac49f1612 0x6dc1964a218c96))))) (q (q (q (q (w 0x1e3c38e8b098546 0x3540b4809b012e 0xbd424f89f501a2 0x26cc58d87da85eb) (w 0xbd42a980d901aa 0x69624f81a50f7e 0xbd619b833508fd 0x27d619b833508f5)) (q (w 0x23c1d1859d0f1d 0x2c86199833500c6 0x1f6c573c2b515cd 0x1e3c17486890f4a) (w 0x2c8e19c83370b3a 0x405581a51639 0x640078330834b 0x22f2593c42b164b))) (q (q (w 0x13fc3ac8b298626 0x2cae34487db09b6 0x27f2055c0ab034a 0x69405587bf09b6) (w 0x6961ac83b28157 0x2c724fec63d0f99 0x16741d14b2d8932 0x2cc61998335165f)) (q (w 0x812599c64b0919 0xd5439f4b3584f6 0x2cde2258b068e7f 0x275a434c64b10d1) (w 0x2c9a4ebc339066a 0x1e45984b27886a 0x2cee2d382929673 0x346068811b0661)))) (q (q (q (w 0x2c62055c0ab14ad 0x3ac22f43a18742 0xccc19b84930f7e 0x2cf615a89ea9633) (w 0x24fc3e14b3f8f4a 0xb740fd82f29683 0x22225a1c9db05b2 0x102c2464b4585de)) (q (w 0x125c2454b478916 0x7342a44b498c8a 0x2d3617682d89697 0xad442cc31710b1) (w 0x2d461f7846c969f 0x112c53084971489 0x2d442354b538c6e 0x2916522846a96a3))) (q (q (w 0x1e944ed8b5315ed 0x5f25a9c759169e 0x2bfc2588a4501b2 0x5f631b8b530e7a) (w 0x12c445a844b1639 0x34405587d70c6e 0x3445534aff8662 0x2ac3eb817d0662)) (q (w 0x112c5a04aa78002 0x1cf419b8335154e 0x2ac3eb817d15fe 0xe1441a4aa78002) (w 0x2a9c24b8b4096a7 0xcdc19a8aff0e7a 0x405587d702fa 0x4d428c82f4954f))))))) (q (q (q (q (q (q (w 0x125c25887c30e7a 0x14ec5a442f58f8e 0x20ec42887db0f86 0x35417a8b510032) (w 0x5f40688aa701b2 0x1f5c00087d10c6e 0x275a000c7c70156 0x2c043df40d18b36)) (q (w 0x1e92000c00101b3 0xcaa0bec613056a 0x83c46742f5861a 0xbb43c787a513af) (w 0x18e45a64aa785de 0x2c9e3e88b2695ff 0x11fe3e1813f08fd 0x143419b83350a6a))) (q (q (w 0x2141c50d0506 0x605587d70d16 0x11a2055c68b0fad 0x17c2454b4189fa) (w 0x112c24b8b4d890e 0x2a9c32a4b558c8a 0x1cf431a8645094a 0x362553c20f1272)) (q (w 0xbac32a8973093a 0x191459e87a50c72 0x5bc0c4812281b3 0xbbc041897302da) (w 0x1cf40a284a5114a 0x44553878f01b2 0x16dc00086450012 0x101c228801481b3)))) (q (q (q (w 0xee4448848d0912 0x14c02e86450942 0x2b2c2f186788247 0x1a2c3ed87c70cb2) (w 0x36606c87cb0d0a 0x2b8c19b833511c1 0x36657880d90f86 0x55a0c4c1fd05b5)) (q (w 0x83c46a449d80ea 0x2a9e28b882a91c3 0x1e3a565c4b71689 0x18ec4554ae383fa) (w 0x278428f87da9157 0x136c2678549002a 0x112c3e88b5108d6 0x18fc59f4af1892a))) (q (q (w 0x405781cd15e2 0x2bec06e88510f86 0xae45034af18e7a 0xcac1718a1104da) (w 0x1eec59c8075065a 0x1f3c3ba815715e2 0x1cf40e680d90fae 0xa578c73d025a)) (q (w 0x5a25a2c7db0a3e 0x2d5e19983371396 0xa5acc317058d 0x112c24c884d0a1a) (w 0x2bc45a280af028a 0xe00088510f86 0x1522057c4290775 0x125423348518352))))) (q (q (q (q (w 0x136c56e87c30896 0x18a45a64add8a92 0x216c0be461f8c3e 0xe0432c83c10f7e) (w 0x2d3442689ad0fb6 0xce419b849f028a 0x134c26a87d7163a 0x26ba0beca57099e)) (q (w 0x165c3e58389043a 0xe0414184888783 0x2b4a26ac4b3028a 0x135458e4a5789fe) (w 0xc3e380b90e7a 0x27d43e144d58002 0x1f22569c125028a 0x45c08887a5126a))) (q (q (w 0x5a45ab80dd0f7e 0x20c598878e95e3 0x2b4e5698af100c6 0x2e439e80110aa6) (w 0x1cf426a87bb1616 0x3643eb817d0172 0x600187c70002 0x155a001c3170eb1)) (q (w 0xd441d940b9885e 0x13fc54540d9885e 0x126c57b417d89b6 0x12f658c84bc89ab) (w 0xcaa0efc12d03bd 0x2bc617f85538366 0x1eec00081df032e 0x47457e4b1989aa)))) (q (q (q (w 0xccc19b8b1901ba 0x2c3c3df8adf0f4a 0x2c3c25e417d82fa 0x52c326817d0eb2) (w 0x37444e417d89aa 0x5f4585873c897b 0x13560e98aee82fb 0xec42278055067d)) (q (w 0xd5456881f50062 0x2ce43dd84390ef2 0x2bb438e4afd8eee 0x54c075875903aa) (w 0x6a457e87bf025a 0x2c2e17f832a95fb 0x1d640ea88330332 0x4b40a980dd01d6))) (q (q (w 0x1d620ccc1a90002 0x7d43dd88ad03be 0x17842b481990f7e 0x2bf43c781fd0aca) (w 0x18f40be84d50e7a 0x77e14185568333 0x77a141c015164d 0x42c4ce43a18742)) (q (w 0x2b4c1018a2b06c2 0x17f43dd85650ac6 0x1ddc0ef8439086a 0x2bf631e83a10e7a) (w 0x2bf2587c1171591 0x77a0ccc17d0332 0x1efc34487db1636 0x664316817d10b6)))))) (q (q (q (q (q (w 0x105c54c4afd8872 0x1eec2cb84d503be 0x156c3e5817d15fa 0x2ec56d44d58332) (w 0x1c7409685531512 0x117c075875903aa 0xccc00287cf066e 0x1cf41d081a90786)) (q (w 0x2752002c17d09aa 0x143df846b01ba 0x135439e83a10352 0x18f40be81990c5a) (w 0x1eec068878e800b 0x168c2dc85bb0f96 0x36a002c0050177 0x50c08182bf08a6))) (q (q (w 0x123c44f801481a3 0xe86227846a8333 0x2c921e1cb2b1515 0x1f4414144d5802a) (w 0x136c1e142838856 0x1f4426a4005800a 0x135604887a68787 0x5141c080d90331)) (q (w 0x113c45540d9810a 0x1e9e2ad85688333 0x227e092806302d1 0x2b6e19983350745) (w 0x1efc19983371395 0x10d428081de9397 0x2c84591817095fb 0x10fc3dd8a99014e)))) (q (q (q (w 0x65c13e84170872 0x74c0ca8afd03be 0x117c26d80f50eb2 0xcdc56f873d1516) (w 0x1efc3d280010666 0x9f60be80051396 0x272e0e989eb0e79 0x1364286852f08fd)) (q (w 0xcdc19a818b0cae 0x77c141844d0002 0xad44e58afd09fe 0x9f40be80050f4a) (w 0x5f44da875882fb 0xec2002c0050f4a 0x2440d2417d86aa 0x77e09a8470834b))) (q (q (w 0x2d32002c0050155 0x16cc32a40ab88a2 0xa0e18682c484fb 0x48e4c281230525) (w 0x48a23fc45310d1 0x156c2d8837f0c8a 0x1d6610789388247 0x21a631b811114c1)) (q (w 0x261621b80a30189 0x281a4e5c0051601 0x2d0a3bac7cf0eea 0x52c4f582b31616) (w 0x143e381cd15e6 0x27ae4e587bf0c7e 0xbfc1158ae305b9 0x24e4196855302ae))))) (q (q (q (q (w 0xcc415f80db024a 0x73400089db13d6 0x112c31f80050f8e 0x22aa4edc9cb0f7e) (w 0x1e3c59c87bb1626 0x112c57987d703fa 0xeda4f5c9cb0f7e 0x1eec1aa8b130702)) (q (w 0x1efc3c78b390176 0x276c57987d71396 0x3740ac806303fa 0x143e381cd13d6) (w 0x143430f84d893d7 0x15342a583c309b6 0x22441dc84170852 0x2c4c1c085c5010e))) (q (q (w 0x112c00287c70002 0x8742bf87ca8787 0x1c741578243040e 0xf0456d8a8500c6) (w 0xcd41e187bb0176 0x272c3df83390666 0x1f1c0e68af30fae 0xf064f589db000a)) (q (w 0x2b74310850d1699 0x1eec589835503ea 0xf043c78b390176 0x73457987d713d6) (w 0x112c31f80050f8e 0x2bdc4ed89cb0f7e 0x16e40be40bb967e 0xcaa0bec3790852)))) (q (q (q (w 0x50c19843c1838e 0xe0419843c3828a 0x41e1848d01b6 0x1f1a30fc0bb0e7a) (w 0x224626d8005118e 0x122c1e181151169 0x18ec24c844b0c92 0x1cf4448850d163a)) (q (w 0x62c32c87db0176 0x1eec56983309123 0x2bcc3eb88ab06be 0x3442258499022e) (w 0x2ec39e89a90002 0x15243e181a9116b 0x1f1c19b833508ee 0x74457749db800a))) (q (q (w 0xcc24f5c0bb0e7a 0x1eec42b83c310e2 0x15344f5871d0842 0x112c06888b50352) (w 0x1cf400287c70002 0x2c744ed850d0176 0x1cf444887a5165a 0xcc2000c4db0176)) (q (w 0x121a448c083011e 0x116c3df49db871a 0xccc19b84db0002 0x9243e688908003) (w 0x281e17481fd0c7a 0xaf412288730661 0xb6c13a8891129e 0x2c7c50387cd134e))))))))) (q (q (q (q (q (q (q (q (w 0x1efc08b863f03fa 0x1f443bb82e915ea 0x2ec39e80050f8e 0x12bc58742758b2a) (w 0x2bd43dd87bf0f9b 0x1f1c13a878f0b3a 0x1cf457987d7000a 0x2c7213ac0010176)) (q (w 0x108438e89eb116a 0x1eec19a8333073e 0x405d873d0f9a 0x272c3df80050f8e) (w 0x187430f427584ea 0x4234846b06ae 0xc3e4461f8896 0x2ec39e80dd0222))) (q (q (w 0x9d43d28af50f7e 0x2b22001c0050f8e 0x2bd43df80030002 0x5a2439c0050f8e) (w 0x108438e89eb15ca 0x1eec56d839f00c6 0x1cf4199833510e6 0x143e382b50176)) (q (w 0x2cb400182750f4a 0x2bd43df80bb0e7a 0x1cf2001c0050f8e 0x2bd43df80bb165a) (w 0x162a38ec0050f8e 0x1f6c32385ed12b6 0x62c3e586590ab6 0x1f5c13a87a50b2e)))) (q (q (q (w 0xe001859515e6 0x4141e188950661 0x2ec39e861f022a 0x112c00187bb0e3a) (w 0x143e38af50f7e 0x2ec30a89668177 0x2bd43df80010896 0x1eec38e80050f8e)) (q (w 0xcaa000cb1d0006 0x6a419540038376 0x45c24c888c800b 0x62e1aa8acc8177) (w 0x158a13ac4510915 0x186c3168569166a 0x187e21c83ba8787 0x5ba38ec1050331))) (q (q (w 0x18fc16d473d810a 0x40c16d47bb822e 0x8123e5c63d03fa 0x11942b447d784f2) (w 0x21ce2ad8a2288cb 0x1bc2446c84505c9 0x1fdc00a800f0032 0x40c08986f09123)) (q (w 0x122c1c48a7e912b 0xb5a45ac64b0912 0x11ea4b3c1fd057a 0x191c2c449cb8886) (w 0xf9426283c493d7 0x29fe01e8204940f 0x9120c4c0dd0311 0x1a72545c2490512))))) (q (q (q (q (w 0x24c254cc0e501ee 0x643864ac989d2 0x2b363a6800f002a 0x4d4422c84505c5) (w 0x62e31d818a95a7 0x2a7e3248451153d 0x2b6e21081b90a95 0x2b76221812f08f1)) (q (w 0x21ba56fc49f0911 0x9c4339486f89fa 0x11ea571c315058a 0x2bbe0a082e5009a) (w 0x17a2579c1bb11f9 0x14ac41847038e06 0x240603c89009063 0x25b257bc3430acd))) (q (q (w 0x12545374afd8962 0x20c6097883094df 0x30a580c4390c09 0x11e2587c43f03ae) (w 0x18c416d486b90d6 0x112c24a88aa9627 0x2c6e1f1839e9633 0xbb458ec4a51331)) (q (w 0x2c8e1f883609643 0x18a634186290921 0x2c964b786250f75 0x212a593c5170cf5) (w 0x17743374b2b89d2 0x15945918568965b 0x6f60de81589663 0x22aa59ac1a91281)))) (q (q (q (w 0x10341c54b39895e 0x18ec237440d8b16 0x6d45574b3f86aa 0x2a862f68aa0955f) (w 0x5a24bec4b312f9 0x105c2a54b438136 0x2a862d58aa0968b 0x11fa5abc08f02e1)) (q (w 0x18c118447f8286 0x2d7601e836096b7 0x1bb25afc1a91215 0xce40f046ed8672) (w 0x1b7619c86dc83c3 0x1b7a2acc3390ab1 0x18dc53043398672 0x29862258b488dbf))) (q (q (w 0x62a44ac1171129 0x12bc38e418b892a 0x2ee31f80ba8e3b 0x1de223fc4a308fd) (w 0x12cc3a94779894e 0x28f631f8a3c8ea7 0x2b420aec64302b9 0x12cc26a4ad18c76)) (q (w 0x5f624a817c89ab 0x259a503c5cb140d 0xba43e549678c7a 0x2c961768b248f97) (w 0x362544c1b71511 0x45c4ce40d98946 0x28e63238a38933b 0x16362c686210b21)))))) (q (q (q (q (q (w 0x29222c8c2bf0f95 0x26439747cb89e2 0x6452e4a498f42 0x2ad64cd8ab494bb) (w 0x1c8639088d70e81 0x1bfa347c1dd0d1d 0x42c4fe48d78dca 0xa943ba8a1a9693)) (q (w 0x249c2be477583ba 0x15ea50dc285124f 0x50c379457b86ce 0x47c5364b61828a) (w 0x1924228849094db 0x4e415d82e496c7 0x13c448a845a96cb 0x1a4435280f896cf))) (q (q (w 0x9ac0ed40f983ba 0x50c081816a96d3 0x252628f894896d7 0x2db60d781b90e29) (w 0x2dbe09c814101f1 0x14d42484b71826a 0xc443384b738c92 0x2a6e0e48a9a96eb)) (q (w 0x2dde02880550911 0x2626325837f1311 0x2de6097852308f1 0xdd25bdc8410cf1) (w 0xd2422f4b7d8daa 0x1b4435e869301de 0xb9c4e4804d06ea 0x110c4168523127e)))) (q (q (q (w 0x220a1a4c1dd025e 0x1a4e0ee85210a4e 0x1522368c12f11e5 0x262a5bfc54b07ba) (w 0x774105498b83ba 0x1a460ee86908417 0x1a7246cc1dd11b1 0x77434a469d83ba)) (q (w 0x1a6e0ee869a8d2b 0x1b0a360c1dd0d81 0x77435f46c383ba 0x1a660ee86988d7f) (w 0x294a12bc1dd04ad 0x7744414a5383ba 0x29360ee8a4c9107 0x1a52dc1dd14b5))) (q (q (w 0x774514400783ba 0x8460ee82109453 0x220a0eec1dd1531 0x12644024a998832) (w 0x12c43a24b818e9e 0x1d0a5c0cb81092e 0x1f625c1c7ef094a 0x1b025c2c101021a)) (q (w 0x1a543824b878d36 0x220a5c4c5e90e0b 0x2e0a5c5ca090542 0x1a825c1c64d1702) (w 0x1ad203dc07b0d22 0x2062350c1f30d36 0x1c3a5c6c6410c86 0x203400c800f002a))))) (q (q (q (q (w 0x2e4634e83c4971f 0x15f25c9c1c714c9 0x233a5cac2e50c1e 0x79448e4b978426) (w 0x5145bb8168923b 0x1aec37384f49733 0x22d41c6848889eb 0xb1c01286a08dcf)) (q (w 0xd9423b46a1858a 0xe242c74b9b8a4e 0x22ba5cec64b043a 0x32407c48af8946) (w 0x17a614285e8973f 0x2e8627980f512c1 0x11a25d1c3451721 0xd5c08a8ba5895e))) (q (q (w 0x158c5ae8564974f 0x2d762eb85d3079a 0x162a5d4c0dd10f5 0x1842c44bab8b46) (w 0x175c2ea8bad8b16 0x1b6c3698374975f 0x7860f086da86eb 0x5c25d8c4b716b9)) (q (w 0x12425d9c16f019e 0x18ec2b14bb58c36 0x2ede2eb85d306aa 0x19e441585251315) (w 0x2eee10782329773 0x2b3e3228635159d 0x2ef631a897316b9 0x19145aa844b13b5)))) (q (q (q (w 0x2efe10782e693b7 0x17045db4bc1824a 0x2f0e1b1858c976f 0x8d41d181eb15ed) (w 0x2df25e3c079178b 0x168c40a4b7d8d3a 0x2f2e5d788ee9793 0x29fe2b28a7f0ac5)) (q (w 0x2f362eb85d304ba 0x1b225e5cbcb0b15 0x263a5e7c1030226 0x1a2c406498f80ba) (w 0x192c4c9880297a3 0x17543448bcb1042 0x2bda5e5c2610bae 0x4d44214af78ba6))) (q (q (w 0xa644684bd38a2e 0x2f2c5ebc80d17ab 0x434080833c9797 0x2f2a5ecc1d102d2) (w 0x174c4714bcb8b46 0x41c36448e38bae 0xc4c16a87690232 0x87414c832905fe)) (q (w 0x8de5e582370472 0x8e609a89d3127d 0x8dc2c5861511c5 0x8de5e585d70baa) (w 0xa644e9c30d0651 0x16a411b87b517b7 0x7ac46f42379796 0x66c15788329797))))))) (q (q (q (q (q (q (w 0x2e8426d80dd0ed2 0x1fdc18e89311386 0x15942b3863b0686 0x97419781a91796) (w 0xa642eb85d304ca 0x1a0a419c30d0586 0x2e862ea85d90a6a 0xb9a5e5c63d11c5)) (q (w 0x2f2c3da4bdd88ea 0x1b22419c83317bf 0x211a5f0c08316d6 0x211e40187e906ce) (w 0xb5c16d810f063d 0x203446a880297c7 0x235632a868b0c8a 0xcfc5ae838114e5))) (q (q (w 0x2f4c40184530896 0x193c319868b101a 0xf416682ed0e9a 0x1a5c2b28bcd11aa) (w 0x1e1c2ec820f0c6a 0x8dc40a85d70ba6 0x98412e82b10f3e 0x734196464f9066)) (q (w 0x12dc42387f68f0f 0x8dc40a84b1094a 0x2f4c5de8802908f 0x193c423874d0ca6) (w 0x12845e988028ca7 0x193c423874d0ca6 0x174c5e3464f97a2 0x8dc40a83670532)))) (q (q (q (w 0xb2431e87b48ca7 0x7ac06480cd0ac6 0x1c41a18af70d2a 0x10941d2839f00d6) (w 0x148436d86bd0dc6 0x272c5cd847716ce 0x1d3425587f70886 0x174c2e483670ca6)) (q (w 0x196440687d10bae 0x1ae11b88150b32 0xe8c066c5791379 0x8d40f58af70593) (w 0x127c3a680790466 0x203414c806b1006 0x1ae11b88150b32 0x33611b80cd1029))) (q (q (w 0x7ac0668af70745 0xa6403c8233046a 0x1fa411b88150b32 0x194e2e98bc4819b) (w 0x29e2371c5d3120d 0x211e11b88150532 0xd8446ac63b0ac9 0x211c0f586e30076)) (q (w 0xf34329806302d2 0x166414c85d70ba6 0xf363f48237102a 0xd8c329c8f50911) (w 0x1d345e081d7079a 0x207411b8815019a 0x33448f8802819b 0x20343f4806b0cb2))))) (q (q (q (q (w 0xac405b864f103a 0x20cc3cf826104ba 0x83c50782e080d7 0xdcc34e86d4816f) (w 0x8415d84750802 0x8bc17386790086 0x20ac5dd82e1016e 0xe442cc8659041e)) (q (w 0x1e7c327881d00d6 0xa6411b88151066 0xc4444140218fa2 0x865ea802080d7) (w 0x84410868917ad 0xdc40a0898c8043 0x863018020819b 0x19b211bc3130ed1))) (q (q (w 0x1b4212ec65b09c6 0x189416b42b180f2 0x143446943738c2a 0x11d603c8234879b) (w 0xc96246832502d1 0x83c05b8bdd11a5 0x193e1aa83b28c07 0x1f5236ac6c30e15)) (q (w 0x174c4ac46e3894e 0x1964337470b8bae 0x211e32289709067 0x234e17782ed1799) (w 0x18d44b78bb10ca9 0x2a9c40149078c82 0x241c4108639108e 0x241e1868002908f)))) (q (q (q (w 0x234a423c8470f6a 0x19465e888470ca2 0x73430285171689 0x12a44b9880d1006) (w 0x1d3401085d30baa 0x1812423c8210ca2 0x1a5c4238b5d075a 0x842eb85d30baa)) (q (w 0x2f421d6c6550d0a 0xeb43228803164e 0x18d434288210cb2 0x211e18688de875b) (w 0x1d3417587590f3d 0x57440a83ad0ca2 0x1ed20aec5d70baa 0x1c2c0f5815d108e))) (q (q (w 0x270a0aec5b717a2 0x44428443ad81e2 0xe32328c4670646 0x1bc108470b80b6) (w 0x247e0f5856a91a7 0xb124accbcb0f3d 0xae41704971856e 0x146c2f28676931b)) (q (w 0x1ed431f88e28cef 0x153427487f705ea 0x28a2471c74d039a 0xe9c507c36b004e) (w 0x1e4513815702b2 0x13bc17a88e30f3e 0x181420b854d09d2 0x843e885d30baa)))))) (q (q (q (q (q (w 0x20743a68597039a 0x1b3c1a648e382ba 0x73417a4a798d3a 0x283a593c74d15ef) (w 0x289c1d384e909de 0x20742cb87d10a9a 0x3fa507c07902ba 0x13bc36d86a7146a)) (q (w 0x1f442e484df09d2 0x196c3808a3681ff 0xcb414d88830d86 0x172407f8ad9142a) (w 0x283c20e84190fa2 0x1e40ab81590192 0x238c59385bb0f3e 0x1d340e6881d0b2e))) (q (q (w 0x233c5ef40ff82ba 0x17542d7858b040e 0x289a353c6470bae 0x18144f5841706c6) (w 0x842eb85d30baa 0x168c0ae881d0b3a 0x3fc40a86a70f3e 0x1d340ae853f0d1a)) (q (w 0x1d40e4895681ff 0x181421f872d0d4f 0x238e01085d30baa 0x238a507c4e314a9) (w 0xcb2471c80d0b76 0x10fc39682a30392 0x289e34c86fa8e5b 0xf9413785dd13f6)))) (q (q (q (w 0x172445e866f065e 0xb2251aca2f0cb2 0x7ac118820b004e 0xc3418887b51406) (w 0x32406e8a3505fe 0x1724517815702b2 0x57440e859d0fa2 0x6cc3a6879f00f2)) (q (w 0x1092105c74d1042 0x82c5e442c98dc2 0x238c3cf872d0c0a 0x175407f880d0d12) (w 0x3fe3a680210ba6 0x82e4f982f50f69 0x200a370c5b90c09 0x1fdc3b4820b12ba))) (q (q (w 0x153426d84e909de 0x1b82105c1cd0fd2 0x174c2ea820b082e 0x1b82105c7e90042) (w 0x1fa4105880d0872 0x842e985d501fe 0xf842a640ff8e9a 0xe9a105c41d074e)) (q (w 0x10ec2ab46e180f2 0x1afc10686948e5b 0x1da63248ba08e9b 0x4ae09581330d39) (w 0x4ce32e83070cdd 0x1da2471c01f0d29 0x1da613082650642 0x1a72273c4e70a99))))) (q (q (q (q (w 0x95c35c49f3809a 0x110c5b34217842e 0xe244778baa8d73 0x89405b88150c96) (w 0xd8c2eb82610baa 0x127c415850d0912 0x280e4c9880301fe 0xba40b7899717c1)) (q (w 0x200c24f8a030f3e 0x2e224cbc0ff1326 0xaec3e88bc1041a 0x494173828705c6) (w 0x5140a186c9003a 0xba45ab4a0381fe 0x2f3c3648a030f3e 0x100c4cb81450286))) (q (q (w 0x127c32c86791056 0x1b2607f89931006 0x6a40e982370655 0x11a211bc0ff0d92) (w 0x77427a46c98066 0x131450380490306 0xb8c33c832b0806 0xad4467882b0f92)) (q (w 0xc3433788bd07ca 0x1ed43e885c90cb2 0x8de40682370b93 0xb9a3e8c11b12c5) (w 0x1a244104963840e 0x200a11bc80d046e 0x16744ac47698ed2 0x25662ca815d103a)))) (q (q (q (w 0x842e985d51601 0x1fa411b8595101a 0x1fa24acc23712b2 0x17542ce87e99602) (w 0x57440e80210ba6 0x265e11b8595101a 0x174c2ea85970fd1 0x20340ae881d0042)) (q (w 0x1722010c2370b2a 0x214c3fb415d92b2 0xf4c239838b176e 0xd8c5d789970f3e) (w 0x574410864713d6 0x175401088150bae 0x20843b482370b2a 0x15f2010c80d02ba))) (q (q (w 0xff4441415d8c0e 0xf4e10680f8846f 0xff628c813f1089 0x8220fc4eb083d) (w 0x85406645c987fa 0x174e0018020819b 0xca446782270589 0x175e2748670844f)) (q (w 0x840dd88fd0041 0x2ec26d88c68ed3 0x200c07f87690fee 0x3fe3da80210b92) (w 0x3fe07f830d0ba5 0xeca20dc41b1105 0x16e40fa45d3882e 0x1e7e0e78aec8ed3)))))))) (q (q (q (q (q (q (q (w 0x200c2ea85d913f1 0xc8407f850d0b92 0x994130851f1042 0x2d0a010c02101fe) (w 0x3dc34a40ff8946 0x9960d9883c84c3 0x4ac34e837108f5 0x17562008a808b93)) (q (w 0x19c22ecc52708ee 0x1fa627187b58cb6 0x2cb23fbc04d0461 0x220c401c6fb0cba) (w 0x19ba406c4e30d76 0x16e41da465d8cba 0x1f9c405872b0876 0x1b4039854311d2))) (q (q (w 0xd8c1ff806300f2 0x4bc23d815502a6 0x131c1a1833307c2 0x2b74221845d08be) (w 0x1e43ac8b7c8e57 0xffc0d986d100ce 0x4bc4fa8add08f6 0x110c39580ef01c2)) (q (w 0x8c45b482328da3 0x8c1cb88e88e57 0x131c23d815507fe 0x117422f83e1105a) (w 0x205609783978886 0x2076368879d0f1e 0x1e8c2ad86471675 0x1041b885210f36)))) (q (q (q (w 0x1e3c3c9868f11d2 0xdc61ff83630f3a 0xf122bcc57905cd 0xdc41b4869d16f2) (w 0x384077879d0f1e 0x20b4221847b07fe 0xdc6368881d025e 0x1a742e483690691)) (q (w 0xdc422d84c5078a 0x384077879d0f1e 0x20b4221847b07fe 0xd26368881d025e) (w 0x110c171860b16cd 0x2a8a1a4c349025e 0xec21b8c5cb0ba2 0x1b462d685c98872))) (q (q (w 0x20761e281390d39 0x138c44183051019 0x1976182865c9043 0x214e1a383651721) (w 0x8d24acc01f1465 0xe9a4cbc01f004a 0x184a4fac3650592 0x21ea4fcc5d10b9e)) (q (w 0x16e41d841ef83de 0x27aa501c4b30872 0x27ae2d185ed0ab6 0x7861b2836703c1) (w 0x23a4365836d0ab1 0x19ac30981e10696 0x138c36d41e187c2 0xc1c4b8455989e2))))) (q (q (q (q (w 0x6760ce82f692e3 0x19b20f7c0f703dd 0xda44294a338c16 0x4f40ee4a35868a) (w 0xd1451a83c508f6 0x14a429180e50886 0x11ec02387f6946b 0xd43eb47f7827a)) (q (w 0x4f609e847a8faf 0x11ec172820f16f9 0x110c09f8529146a 0xe9251ac0e5056a) (w 0x1b741a585810452 0x17b45d542298d9e 0x2032367c6470ab6 0x1b7619484f10536))) (q (q (w 0xfec201869d0451 0x184c23d881d0272 0xb1c278866b03c2 0x117422f887b098e) (w 0xad457789f903de 0x14a42ac41e18886 0x784072869513f2 0x422182b515de)) (q (w 0x28d422d422983de 0x2acc00081e10452 0xad457789f903de 0xda409e41e18886) (w 0x7be36686b4827b 0x83c15d885306e9 0x14a44d187bd08f6 0x207a114c443027e)))) (q (q (q (w 0x83c11488130d9e 0x131c4d18207041a 0x110c22e845f07c2 0x168c2b142298a56) (w 0x1ad609c89c686d3 0x1b363dc86cf0f61 0x60e0c281830655 0x99a0c2c55b06d1)) (q (w 0x8449542678042 0x3e010800e86d3 0x6200ac0210029 0x8452340198042) (w 0x36601080d8901b 0x2972091c0210245 0x8448e481d8042 0x1e2c36787828043))) (q (q (w 0x1b3c404485383ca 0x24ae0078710923b 0xca24e3c00116dd 0x1bb236ec6dd053e) (w 0x76c309822f0aee 0xc14188866b149a 0x156436b86b30dba 0x2e7c065847b07fe)) (q (w 0x40f0844301f2 0x89455984c50692 0x14a441040cb89e2 0x15de4cb829b053e) (w 0x9c4d186b507a5 0x40f0844308b6 0x78645682250692 0x22b4065820d1345)))))) (q (q (q (q (q (w 0x784278857703c2 0x207a065c0011566 0x1dc4065880b0d12 0x2acc000822910aa) (w 0x78634487508197 0x836217842713cd 0x3c00c80150e0d 0x77415a8aee8453)) (q (w 0x26c2e2861e83bb 0x16ec31e8abc8693 0x5449543d383fa 0x17842b2442f8032) (w 0x29dc16e457783f2 0xd8404782488cd7 0x3c00c86d88d67 0x1bb630a88768dbb))) (q (q (w 0x19ca0eec44303b9 0x38c34e4877861a 0x24ae30582c481c7 0x268c35a89f308f5) (w 0x148c4f9c3c5027e 0x116c01380010a52 0x1ef2291c84b0886 0x2af2425c6b90c16)) (q (w 0x212c29149f98b82 0x1e9e2d487a68a47 0xca2425c4b31685 0x1a8616286a104d6) (w 0x28d618083090d81 0x25f251bc3130ea9 0x24ac3384a4783a6 0x12cc04d87d49257)))) (q (q (q (w 0x79c0f182da8fab 0xd26259834894bb 0x241439980f50e75 0x29de42487b8920b) (w 0xe5a55ec443127d 0xb9c026869501de 0xe5e09f8abd0d6a 0x1b6c1cb81e10e8d)) (q (w 0x131427880010a52 0x1b02294c5190a46 0x239c1958a890622 0x1ef415c88e789e2) (w 0x2bb60d481d10e4e 0x91a473c1b711cd 0x5c425c82af0b8a 0xae44738727012a))) (q (q (w 0x2bb44d187bd040e 0x11cc22b8763021e 0x1e6417480010c9a 0x146429184f30196) (w 0x7f43d345298a52 0x2bb61a187a78c7a 0xd1c44e801f13e9 0x272c29184f1098a)) (q (w 0x14a6344852893eb 0x2bbe04d84b302d9 0xffc29183970ab1 0xae44734397957a) (w 0xffc4f987bd13ea 0x13a4262844308f6 0x1ef609f852309e2 0x148c27486890f5d))))) (q (q (q (q (w 0xaac13345298a52 0x212429448e7854e 0x25f43de87ec8a53 0x32c3d182e9021e) (w 0x1f6c1cb875103a6 0x13a440884f30eda 0x14a453b85290a46 0x152c03185d2872f)) (q (w 0x17041db452382b2 0xe5e1cb8ab28a53 0x3c00c80150035 0x1ef604a81688ba7) (w 0x14a24bec1fd13f1 0x116a294c09b0966 0x75c38a49f38ab2 0x5436e49f583a6))) (q (q (w 0x27e606787108dbb 0x1a72580c3471745 0x23a2593c0e101de 0x264c1cb4b2d8666) (w 0x2cee13882c4872f 0x2d0e33c85e90651 0xe7a425c1d31095 0x1e9c40943dd87ba)) (q (w 0x1e742e785cd0af6 0x2d161a180cb072e 0x117a523c10f148d 0x9c34741898312) (w 0x62631e818896af 0x99440585290e95 0x11ec1b18b570a32 0xd0c15d87cf077e)))) (q (q (q (w 0xacc0c48b450fce 0x1e742e785d10c26 0xe5c3d984430196 0x202c087884a877f) (w 0x19b427984e90ece 0xefa294c5d10b96 0x1344d143bf827e 0x110c1df814108f6)) (q (w 0x37431e883e8283 0x172c33782ff04ca 0x1e743d982e90e96 0x50430982b30196) (w 0xe5c2e784430ba2 0x2d1429487e68283 0x49430982b30312 0x173c2e88443105a))) (q (q (w 0x50456e874b05d2 0x32c1cb879d0f66 0x174422181728197 0x32e06583970b9e) (w 0x1d1a0a0c40d0b1d 0x117a0c4c76301d6 0x13a422e42659602 0xefe2f8858a872f)) (q (w 0x2482206c4f90f21 0x14644634529839e 0xfc415386b28be3 0x269c1e983690aca) (w 0x18f4523810f05aa 0x9021e9c5bb03fa 0x1e241b482a712c6 0x90402987d88d67))))))) (q (q (q (q (q (q (w 0xb7c47381070492 0x16ec359896705aa 0x13cc3b581fd0f12 0x267c3e246b38196) (w 0x1e24221845707a6 0x1d9e578874e87a7 0x1d9c16a80dd08b9 0x7f422186b307a6)) (q (w 0x1dc409f80cb101e 0x1ace15982d687a7 0x2a2a3b3c1bf02a5 0x20c37947cf8b86) (w 0x170c34288e70492 0x20fc04787ce907f 0xb6c1b48319057e 0x18e40878a5d05aa))) (q (q (w 0x1f3e1e9899303fa 0x18e458f89a70f81 0x15923e0c1fd0b7e 0x1884598483f9646) (w 0x18e422b85bf096a 0x110c4c18762896b 0x44c25a839711cf 0x1f3c22187c101ba)) (q (w 0xb5225ac1fd07a6 0x1c7a3e0c10f06d2 0x12d4565809b0c42 0xe8a25ac3d30c72) (w 0x9f23e7c5e31576 0xec591427d8c86 0xb6c01dc5690aca 0x12ea490c6210c4a)))) (q (q (q (w 0x7f449086550d16 0x18e423984570b7e 0x1c7a25dc4b507a6 0x7f44be89a7075e) (w 0xebe2e386390caa 0x1a2c3a38aa71199 0xb6c31283ae92cf 0x1aca1d7c1fd0c72)) (q (w 0x81c10c82e506d2 0x4643878087048a 0x4d44c18763020e 0xe5c06e84430f02) (w 0x171c31c844312ce 0xebc06e868b03fa 0x41e1e984bb096a 0xebe27c85010031))) (q (q (w 0x1edc1e9c9931249 0x1c42083c0cb020e 0x19e225ac8c11766 0x1a2441144bb850e) (w 0xbac460c9930d67 0x32c175880f0196 0x116c09e8b0092cf 0x110c0e685490a2a)) (q (w 0xf8c317866a92fb 0x116c1a188e90ad2 0x14544be87eb0b82 0x152406e80e101de) (w 0x7342748ad7072e 0x1d3c000844312ce 0x7f431e80cb05d6 0x894065810710be))))) (q (q (q (q (w 0x1a1c4c987b88cd7 0x19ac06587b70f5e 0x23a455784e911d3 0x894083885f0e76) (w 0x2a52083c66b0196 0x1404206466b882e 0x177c1a88566881b 0x259e293882a91d3)) (q (w 0x41a4bec5e30b19 0xa44e141079092 0x267e14482229307 0x220a523c9931021) (w 0x22a252ec4f109c6 0x289c2ee48a98b7e 0x2a2e0d98828944f 0x208a4bec36312f9))) (q (q (w 0x41324a9590aa 0x24360e5890c84cb 0x10ba55dc3331601 0x17bc2c64ad78996) (w 0x2c0604287d895e3 0x2c8e1ac82030ad1 0x226a598c05d0b1d 0x162a44dc77b0136)) (q (w 0x252455945f38be6 0xdec5784b4588e6 0x99c01085f295e3 0x110c22d45f38c8e) (w 0x17b42f789e696af 0x2c060488b0096bb 0x186c30b817b09b1 0x2c562f78b1482f7)))) (q (q (q (w 0x25f25b4c1bf0ec5 0x168c562497d840e 0x5460a88746958b 0x1f620f6c1ed0589) (w 0xdc3544b6f80fa 0x262624d89888d53 0x23a25b1c53916c5 0x16b457848e98b72)) (q (w 0x2c8e31e8b2295e3 0x236258ac5ad1629 0x407c4337866e 0xcce199868e81f3) (w 0x276a347c5991775 0x45cf48d9892e 0x4be09789c693b7 0x248219ac33506e9))) (q (q (w 0x4b454543758c2a 0x84e1098a1a9243 0x5624e3c4050b11 0x1d3a50dc1c900ea) (w 0x2e140b54a8b8366 0x71c0e6873296f3 0x2e16044816896fb 0x3d63d880f50ec9)) (q (w 0x2e263d185991031 0xea61d483e906c1 0x11da1f4c2071345 0x17b44d545718ae2) (w 0x26ae0f281e90f16 0x253c5c8c03908d1 0x169c0fa4b9b86be 0x7fc4a74b9f8ab6)))))) (q (q (q (q (q (w 0x10fc38d4ba18ab6 0x178c5e182389747 0x4d44b1813516f6 0x21ae4be886a92c7) (w 0xcea4bec1090e21 0xd6c1eb80150032 0x72424e4b7b86be 0x1a4435280fa893b)) (q (w 0x45438740fb8002 0x1b0c52546a5820a 0x2eae30684769497 0x1faa190c28f0641) (w 0x1fb25d7c72f00ea 0x2532480c7511202 0xd9c4a64bb1841e 0x33c090494d841e))) (q (q (w 0x2ede1b388089767 0x91a5ddc3d7067d 0x13b42a64bbd855e 0xa6c19644ed883a) (w 0x1cec08e87329783 0xaa615482669787 0x2f1639981c50e25 0x119a5e3c0970765)) (q (w 0x11ba5e4c355095e 0x1f40b34bcb822e 0x39e03680e6979b 0xcd250eca1d103d) (w 0xcd623b84790096 0x152223cc6910d95 0x2e92270c50f09c2 0x9407d4ba586aa)))) (q (q (q (w 0x26c2e083ba979f 0x2f561aa84af17a3 0x2a5e35e8287152d 0x7ca5ebc1111749) (w 0xd541da4bdd804a 0x165c3f64bdf8b82 0x165c3d44be19032 0x165c3a04be58f62)) (q (w 0x2fa60e68be78e92 0xec25f5c1150785 0x1d425f6c3bb00aa 0x47c3864bef9102) (w 0x10a4218800e97e3 0x2fd601383a297e7 0x55a396c1d50e59 0x1841c54bf78356))) (q (q (w 0x5a25fcc5890b16 0x32407d4bfb9342 0x2ffe0d58a2c97fb 0x22661af889912d5) (w 0x26842b6828d0485 0xaf419d802104ce 0x1b12010c625057e 0x1412146c2a50d32)) (q (w 0x126c243456d899e 0xbfc4f746c58a6a 0x17342cc857c92d7 0x17bc4dc457d8b9e) (w 0x26e630d84868b9f 0x1d5a600cb7b08cd 0x30161768c03915a 0x2a8a3a6c2090e99))))) (q (q (q (q (w 0x139407d4c078bb6 0x434a86db0ab2 0x1396345876281f7 0x204416381831179) (w 0xc34272868b0d0a 0x119a0c1cc05056a 0x3012272c46917d6 0x17720c1c183120e)) (q (w 0xfec5d54beb87c6 0x23c42c44bab9526 0x2d341c648f18b16 0x55c53383a4980b) (w 0x1ce03981bc9813 0x302e0f381e90c65 0x1c8649b87210f25 0x8a419d880d0da1))) (q (q (w 0x126c00a8019001e 0x30363168486926f 0x26e2607c435085d 0x192436249b98c2a) (w 0x304e0a384889823 0x30560ab801f02a5 0x1a4e18883050d25 0x305e38d80970f51)) (q (w 0x30664f580610d9d 0x2dec60dc4fd08cd 0x7b618a81ec983b 0x307e10189a7129d) (w 0xb542b584db12fd 0x80c1af8899134e 0x137c1e248998c7e 0x10c011833692ff)))) (q (q (q (w 0x54c0ac846308ba 0x308614e8a088087 0x1ae4988a1500d5 0x2b5631f811d15a9) (w 0x2e1a611ca110659 0x30540ab82b9008a 0x272461182e305ce 0xcf419f8486808b)) (q (w 0x1bc451e801a984b 0x309e26d84e909de 0xa614c2ff0005 0x16942b44c2b8616) (w 0x182c6038566985b 0xc3416582c703d6 0x18b448f82ca980f 0x176c5d28bc901ba))) (q (q (w 0x18ec338866f09b6 0x7a42c7491f86aa 0x1dfc325837f03ca 0x14ec29c842e974b) (w 0x7a40f28592985f 0x96c31c8be28b27 0x2f8e13181e303ce 0xc34001868b0f01)) (q (w 0x129432288a50e22 0x16dc009800d002e 0x2f8e1768be29863 0x79432185f50b15) (w 0x18d40f185b70aca 0x275c36c4c3383d2 0x4c00680171596 0x23843c04c358c6a)))))))))) (q (q (q (q (q (w 0xbbc345878b0db2 0x30d41b0896f0d0a 0xfc4009800d002e 0x78c2db85690aca) (w 0x1e2a1f8c1e90c6a 0x1c1c1f886411066 0x15942ed830d1866 0x7a40f186350b6e)) (q (w 0x2f8c3888c310efe 0x5c00680130f12 0x26f44d543f18e6e 0x7a4325858b0bc6) (w 0x26f4429464183ca 0x1906320878292df 0x7a40f280130281 0x191c4c9878a8283))) (q (q (w 0x1e0c320877f0282 0x21d431f82dc8283 0xbfc18683130ee6 0x3437881e303ce) (w 0x11da320c013002e 0xf72224c449098a 0xf9427a43dd87c2 0x5042d1878289eb)) (q (w 0x2f8e189832a8283 0x25ba5d2c5a71749 0xdfc2c9496f8bc6 0x164c4c9877e8b27) (w 0x136c33945938f06 0x191c2d3858a9863 0x5044b785930de6 0x5c0f481e50f06)))) (q (q (q (w 0x247a0a0c013001a 0x45c38882c70c16 0x4c006801701ba 0x1bc432084af0e7e) (w 0x5c0f185950196 0x7d22c9c013001a 0x1cfe2c981e903c6 0xba414c89d30e21)) (q (w 0x1dbc04d889b0486 0x1cfc3be80cb0b32 0x5c0a081e503c6 0x164c1c88013001a) (w 0x7a40f188d483cb 0x196433785db0b27 0x32c37886410e7f 0x3400b80130b2e))) (q (q (w 0x15ec54b857e8f07 0x181c32d83dd1526 0xd0c3378673073e 0x18ec2c985690bb6) (w 0x1ddc0f481e30f06 0x190437883670f0a 0x5c00985970196 0x1c242f54783801a)) (q (w 0x11dc14384030dae 0x196c1ee857b0afe 0x19cc30386090cb2 0xd9c3c287770cde) (w 0x8ac19447098b2e 0xe8c3c185bb0db2 0x1c242ed856b0686 0x18ec0f481e30c82))))) (q (q (q (w 0x165c1b380cb0de2 0xfc40f286ef0282 0x5c009800d0e6e 0x11242a082c88457) (w 0x1b64338847700ee 0x15fc2dd86070c1a 0xe8c1ef8bab0456 0x176c2b58343073e)) (q (w 0x7a40f1863b0e12 0x19041b387850eee 0x1e0c2cb80cb0de2 0xfc40a081e50dde) (w 0x1cdc009800d002e 0x195c3248c0a83cb 0x136c45e86710de6 0x19043e480dd08d6))) (w 0x3437884990896 0x1bc431d8013002e 0x4c00680170dee 0x457))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,794684),(2,1318972),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,315820422545321557051095735418349363150980),(22,7674638256168252850309),(29,73753035303672658330419349),(33,262471096758649569834780794900),(34,3911007005393234894870),(51,22542136057863),(53,2150163226158272814053234070536238),(57,184663529318678545),(61,178283314408939000453610389508),(70,62871559003799854209179781),(84,4219246330294658346999938901147780),(85,9076798003793396162695),(87,8560262141533687939208),(89,62871780364736985262334088),(91,57181517430825),(92,68010268698602297154412704),(93,990910129817165977),(101,66527433515093),(102,57181517570055),(104,968373436022988947),(108,1013428127148482695),(113,123615801299341883471872004),(115,184665178854596613),(122,8486313007608073199637),(124,15717068780756244143063044),(125,2150165698411241641351949769031684),(127,64987179156600257604927636),(131,761166618121920597),(145,1121523315238314152),(147,17593863929875),(149,15089828501747556081668),(151,3209967671400791711748),(153,7248240693),(158,47834259333127),(160,1335398),(168,8264825944944012353545),(174,554003234286264358),(185,67076786634805),(189,9039904516195933970589),(190,118211795869897),(191,66498963579883003948712076),(193,136901614076057),(194,134156258173124),(196,8264843990133075779605),(197,120960709206217),(204,972894630990479507),(206,4501275802401721557015),(210,7969930299079226761349),(222,130618134431408136),(237,1315079681447600132),(238,15089828512195668254741),(239,5838905369),(240,123705259704344),(242,10939457560),(246,29140413947945),(247,2662693),(249,1315075283132653572),(250,1044959372659728548),(258,810742502202318980),(261,3837359658831538552840),(262,9371959419221405409406),(264,1787965337627713540),(265,57181517258799),(267,262474118076930293647676858374),(271,9408879931166014644392),(272,126455112851590),(273,126455515504774),(275,32988906012713),(276,1035947774888738918),(277,734170857672966197),(283,2251609936497483573855380341899308),(284,5839044633),(299,1769972931565568044),(302,7248502869),(303,2080959),(304,119989023840511190087385094),(306,2150158272886847717547753259286534),(307,102266259734690),(314,9076798003793396162710),(318,9187577554024525136041),(321,3557179428),(326,32038674262801896899411984),(329,74357498236005667501834374),(340,837766849014022289),(344,47833655091225),(356,262472305868950137102397882384),(362,846777897163456660),(367,6936804533563372576901),(378,434208),(381,9076897086833086128283),(382,74357940935343789932167343),(400,12819316903),(401,9187451443338951557268),(402,334876068736615116461166612390952561721492),(408,80273342496835),(409,2804229396311381688324),(410,2150187986168168849249794175631432),(411,32039670540121858879045636),(412,26374619235),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(420,1013420430231675033),(421,1459208065542299652),(422,1459212463857246212),(425,70125667467949770584162437),(432,954875284611965060),(436,851279847053607069),(440,876597),(441,1112492474403037348),(442,74659729605326637284892836),(443,12027736550504854511622),(453,963883583378350214),(454,1035941177416278150),(455,1035945575865442438),(459,53332018872340),(464,9003002018649833898131),(468,954878033323925636),(470,382843355748802585),(471,1013431426018943123),(479,9076843046387410395302),(480,6510051357),(481,8560239617486827618436),(482,15053020595190753755202),(484,923326993851793540),(486,14966317094),(487,932334193106534532),(489,136901277966388),(490,986377388634980484),(491,119860593524899),(494,468425493705203782),(500,1368151),(504,10939727896),(510,794711),(518,9150598491985956544632),(525,17614238560735380151424580822902341649),(527,53331481591825),(535,981897982156111924),(562,73753035303675407981904021),(564,990910679573102740),(568,434198),(570,3837251556495415607321),(572,1463706163987136516),(575,1040449724912705683),(580,999917878962077846),(583,1013428127551529110),(590,40133852315665),(602,35893233106139404576725856351138398260),(605,69827176030247),(606,81919455436868),(611,52232909922324),(618,123708548259973),(622,53332421550112),(624,436899197472735261),(626,4949482413968126031509614492975257),(627,436895898468458528),(630,436891499951816733),(634,2211045119104011747347490360803356),(643,123160135106716),(645,127556503502957),(657,4381498186133613165944997067038740),(660,53332488560657),(680,74357239909522245437104278),(681,491545),(684,14610298739071461736514),(691,129757942939812),(694,1008927826794610843),(696,4095650118955552137298),(699,1099005867595243689),(700,61029808136214),(701,4058752127208774099017),(702,544994385696464934),(705,1099005867595505828),(706,9371959420870940672028),(707,7674606730971398152334),(710,1071984270166769830),(712,99517144965267),(713,129757943079075),(740,8560302678878136615108),(743,1108013067185807558),(745,981897982155915292),(746,69825297244231),(747,67076719550524),(748,69824827506767),(750,200118431744044),(756,1648378493358686257),(757,1648386740299874350),(760,6510313559),(761,631419546256495266526410383522),(769,572014334193623081),(783,8560302678878136598664),(788,631423777755100336306609701014),(807,7969952820925856006280),(808,41377170831411829578686620350937596057),(809,972895730300797055),(814,884795),(815,8523620443),(816,8523726907),(818,9408969982265559056532),(819,74357940935341590908985522),(820,139654822838458),(821,941361730507317316),(827,572024229798355023),(831,13355376725),(839,544992182982221832),(840,1751936540138848260),(841,314468810017979606455774847022),(842,1787965337157812228),(843,1121526065158439108),(844,1751958533056086060),(845,1823994134176776196),(846,1842008532686258180),(847,7748447747163028619411),(848,19949489871648497254678534),(849,68010194893611054185111712),(850,8265100695865148883040),(851,4899151889),(852,108313439338637),(853,3318037),(854,3318043),(856,3219749),(857,136354542370936),(858,712723),(859,3350821),(860,67076048461901),(861,14352044320389790793794),(862,14499618272979467206722),(863,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(866,77078097811945002739769542),(868,8117540287059636330629),(870,810739200848347188),(871,17114652838),(872,8523409190730717511876),(873,3252551),(874,1652879341253935148),(875,14942340130748496445506),(876,756685010740740136),(877,14610298737421724516418),(878,981897982156013608),(879,1121517267924459668),(880,3837283095438514528281),(881,8301994210404135673992),(882,3318097),(883,4503229787095005882048728666259588),(884,80273342496875),(885,3252585),(886,1112492474403037332),(887,900800198816596040),(888,954843394345042004),(889,1143994578694602878),(891,963850593599782998),(897,1765472083670319150),(898,1652857348336697348),(899,1035908187637710950),(901,1035941177416278159),(902,684627416702812184),(903,1008886589873487968),(904,810728206269186100),(907,657604719426961424),(910,117111478493331),(911,1121520564177281160),(912,7379454317793766481929),(917,88255421988844984502124548),(918,68010268698602296885616785),(922,544759511306622050728527675525),(926,65289410679057909309161607),(927,1044952222478098492),(934,262463237744544753136515039236),(937,1040455222470844551),(940,6912548889),(941,972894631460675720),(947,15944596504596),(948,124259109773476),(952,6510272597),(954,1176501089039917271056484411686916),(956,123709353959560),(963,6509953049),(968,1117012568181407864),(975,6509895697),(979,127006747828393),(986,6174761020),(989,7859141737249454194841),(990,65288229979346952348926097),(992,55617266207344130883035289),(994,828761848581161108),(996,4026966036),(997,5704917069),(998,990909029500231833),(999,4990047236500343851761466708885512),(1000,990910679572783237),(1001,7859069664260307075112),(1002,1013420430365892761),(1003,98967322140813),(1004,1116972980930379896),(1006,3557031965),(1012,6107603004),(1019,3837314625581896466439),(1025,1747438440888623148),(1030,65894390187793823386845316),(1034,3911101603527679746068),(1038,981897982156251301),(1040,262471398990104473494356344876),(1042,491549),(1043,463922444504809545),(1044,382835107532316694),(1045,1040478),(1046,51682885672982),(1047,59379802611780),(1048,8523538457),(1049,8523710524),(1050,9408812373322977894598),(1051,468430990793293846),(1052,463922444504735766),(1053,1040481),(1054,47830903496724),(1055,604184865207686417045010022532),(1056,1007638),(1057,8523595798),(1058,6308945942),(1059,434212),(1060,712757),(1061,68009493705635181274251412),(1062,9408839395470833500310),(1063,139654687866976),(1064,88517196365916),(1065,10939777126),(1066,8523538517),(1067,7969952822025367494789),(1068,29140413816857),(1069,8117540287063797440665),(1070,13540387581146570522690),(1071,833250051756556328),(1072,977365238222061640),(1073,977365238222078024),(1074,9003074081740625051817),(1075,74357498236005668642955430),(1076,9187469458837173674137),(1077,574473998380395573308752715798),(1078,1148555905367113890),(1079,73752777004220180550230217),(1080,8191327264457543041159),(1081,140203236450505),(1082,689132662241525788),(1083,7248511029),(1084,8117540287063462060180),(1085,3557064724),(1086,136905774579798),(1087,6198795141428650868776),(1088,9371635122109512581172),(1089,262470492037476332793191841836),(1090,9002857885867424587923),(1091,9002970478057333629075),(1092,75264709168092001049444521),(1093,7933005284632488460420),(1094,51682885287958),(1095,7969952819276588228756),(1096,981901280825409620),(1097,977365239832690760),(1098,815235655193903188),(1099,7969952819276588228755),(1100,959367887847587973),(1102,47834460618772),(1103,7969714099905477402633),(1104,68010047053911997807755400),(1105,46733808001044),(1106,9187586561773535666329),(1107,9224371956933029240979),(1108,1121531561642492073),(1109,972894631594893460),(1110,29),(1111,64987179116064012466552977),(1112,136903559987286),(1113,8560262138234816569353),(1114,69823657410009289765077124),(1115,8523579445),(1116,10470227992),(1117,75264709141079201391853694),(1118,8523579452),(1119,1099005867595538637),(1120,136354542321751),(1121,7674552683927042113669),(1122,8560262140434176311432),(1123,6510329948),(1124,274854729019115366590001463342),(1125,604184865207614306664413732902),(1126,136899399237656),(1127,434214),(1128,794672),(1129,14647043593583743655945),(1131,2990417),(1132,75264118773201901591314632),(1133,53332488708128),(1134,95668719894569),(1135,4026966052),(1136,572013784035156009),(1137,14647012043646870560774),(1138,13825794191),(1139,8264843959346146222100),(1140,13758963876),(1141,15905800284),(1142,6510313552),(1143,95668787273862),(1144,74357719601440902301991080),(1145,1677901832),(1146,1826943),(1147,8523710556),(1148,1099005867594391589),(1149,50583239688243),(1150,53332622876704),(1151,572010484829044761),(1152,76774168927774855517626409),(1153,83015275585544),(1154,810733705034899477),(1155,794677),(1156,127556503052325),(1157,69825498677280),(1158,436871705521209361),(1159,1237030),(1160,74357940935341591244529842),(1161,50583239565337),(1162,67076383940677),(1163,32947139699609123953328172),(1164,81919790981188),(1165,9002984003701568995476),(1166,1148541061422694496),(1168,5704687641),(1169,77078097897519442973646995),(1170,136901278285876),(1171,60480119693350),(1172,59379802611732),(1173,50581561843748),(1174,9371594577066536345673),(1175,6174695484),(1176,50583239688252),(1177,382843355278901268),(1178,12080873533),(1179,557138912068617926376649146470),(1180,311321),(1181,436895898602676292),(1182,1368089),(1183,47834259308569),(1184,122602056810528),(1185,6510051353),(1186,12684369945),(1187,17593863831559),(1188,139652338819167),(1189,9187586561773334503608),(1190,463918595274252313),(1191,1044959372659425413),(1192,47833453846550),(1193,8781695128561727701157),(1194,67075913981981),(1195,2147688456),(1196,468396903785209861),(1197,1368117),(1198,6510272592),(1199,6174507059),(1200,50581561843732),(1201,1044962115666501657),(1202,7859263343234412232836),(1203,8523538511),(1204,9371909852130196578344),(1205,1548395),(1206,7969952822025031950489),(1208,3959857188),(1209,1121523864994226360),(1210,53332622934045),(1211,9187586561773334241433),(1212,9076811516241478590614),(1213,103915929829531),(1214,64381941429492603098791988),(1215,123314344747336098625716290),(1216,47834460299284),(1217,3136216737647807332357),(1218,7563957791726800871560),(1219,74357239914028594649227462),(1220,1040455223679312073),(1221,314470321470415540720478142508),(1222,483366),(1223,7969822193993922060423),(1224,1237045),(1225,1040471),(1226,73753072152125359902728340),(1227,468400752277233669),(1228,136904701575352),(1229,1035937873579024425),(1230,544758907138954726934582444164),(1231,126455716831366),(1232,9076843046387410083975),(1233,712742),(1234,1022420481855627428),(1235,1022418282630906004),(1236,968391031027835033),(1237,127558852305022),(1238,8302021240249378193558),(1239,127008023036070),(1240,103915594285212),(1241,9408852906269715611798),(1242,434205),(1243,46734747541533),(1244,1103503968993730758),(1245,73752444949314401467441285),(1246,1040494),(1247,126454307012669),(1248,436895895045480456),(1249,382843355748802580),(1250,27490005491733),(1251,74357719601440902302277839),(1252,204819),(1253,47834460635158),(1254,53332421550148),(1255,46731391868947),(1256,77078171589914098054824056),(1258,2147688468),(1259,6912647209),(1260,8523726945),(1261,15717068780757343856017412),(1262,8302034753247350743200),(1263,73752592536779443454517405),(1264,9408812373322977894601),(1265,62870636594536924620849285),(1266,1007654),(1267,1144034165945630846),(1268,328785314934104086),(1269,17114652870),(1270,53332018855968),(1271,876604),(1272,876636),(1273,119687567234442968259133506),(1274,1013398437112283152),(1275,6174507067),(1276,6641507992001781465140),(1277,69827176046639),(1278,828761848581095571),(1279,69825296998447),(1280,50583239442452),(1281,1013420430366113945),(1282,8523227183),(1283,15053034108739421585474),(1284,262470492148165809933201719312),(1285,1040453574143418569),(1286,9076798001594171465878),(1287,6107603012),(1288,3288719382),(1289,6174416941),(1290,753723),(1291,468430992672219143),(1292,382828510462550021),(1293,40133852299281),(1294,17046528094),(1295,8523595835),(1296,8781695141208057897161),(1297,1148544913740849353),(1298,9003002018100078477460),(1299,4021867631414518071340),(1300,207993875794555024665588318212),(1301,108312969494662),(1302,328785314934104084),(1303,483360),(1304,3837359656632179630088),(1305,7248511027),(1306,1819512527668027438),(1307,92369446215720),(1308,1148555359436914878),(1309,1117007620042850320),(1310,8117535783463230546077),(1311,972895730300346391),(1312,9408947493956987895931),(1313,69827176439887),(1314,604182447060917304153515196564),(1315,139653009899607),(1316,9150490359409638965264),(1317,33551602663459632861003820),(1318,1819512527466668073),(1319,981902380337037398),(1320,9076798001594171441302),(1321,2576128491365168170659189658861612),(1322,50583642480708),(1323,1013427027636887700),(1324,468430988847120392),(1325,14647097636780345917465),(1326,262471398990104467996261335084),(1327,8188076061),(1328,1121518367436087446),(1329,77078245480477032680317118),(1330,53332622442525),(1331,9076798001593969074199),(1332,74357461274957479163379847),(1333,959366236432547868),(1334,7859209291242790887558),(1335,968391031363379333),(1336,8523395679932774948887),(1337,8560262138234951311495),(1338,73752444949314404689027219),(1339,139650057355351),(1340,25390246427791075900964868),(1341,65289669010057028514799751),(1342,999917878962077734),(1343,73753182904654541010337960),(1344,8523726942),(1345,66498484090639526938181777),(1346,3837359656632179695633),(1347,3837359659931050475552),(1348,385041),(1349,136349643374625),(1350,4021732521227411881988),(1351,269898736994379865885369737277),(1352,6912622639),(1354,1144050652847726677),(1356,17614238560735380151456110419145769004),(1357,32988368936977),(1358,53331683303456),(1359,1148538315999994054),(1360,140204444541154),(1361,8188166197),(1362,972894631594852500),(1363,8523620439),(1364,1121531563521802424),(1365,63778253305456582278062212),(1366,1121531561642631352),(1367,53332488675353),(1368,4990042280206309504225034221305990),(1369,6308946005),(1370,1035937876733272169),(1371,972891882211803272),(1372,7969822190145161560199),(1373,262470492295739760873408970758),(1374,47834460635161),(1375,135805256892580),(1376,9003002020299101733012),(1377,1099005867595309229),(1378,134156258173092),(1379,9076770979996407218326),(1380,53332018757692),(1381,9187586568369598701721),(1382,981897982155882520),(1383,136903627710648),(1384,1013430876733325513),(1385,6308945945),(1386,8302025743299115393181),(1387,8228243265655498244148),(1388,6174384160),(1389,53332622778385),(1390,51682885672985),(1391,8302034750497363271830),(1392,9224480056519031406770),(1393,50581092057133),(1394,1237042),(1395,69825565704245),(1396,9003002018649834406021),(1397,9187469459386929922181),(1398,127005741097029),(1399,68009493773195772754575508),(1400,127007486189734),(1401,6510329941),(1402,6510256195),(1403,6509994009),(1404,73751743860435318383739014),(1405,53327991848980),(1406,9187437930889862357145),(1407,9187325324955051303060),(1408,9150490368207477612664),(1409,69824693108765),(1410,9076798002144061571125),(1411,990910679573217428),(1412,335889),(1413,1548320),(1414,8302025742199402438809),(1415,8301827550826086908040),(1416,8117540287063193264261),(1417,9002961468658854166676),(1418,1108012517094449353),(1419,8523522077),(1420,118211795820692),(1421,4021858626415561875526),(1422,1121523315238174873),(1423,846776247090618516),(1424,1121523315238150297),(1425,1044959371854258309),(1426,9187523500931043066009),(1427,15089819494548301324294),(1428,8523579421),(1429,53332153114644),(1430,32039854985043498058162180),(1431,4464440867097980248072),(1432,74357498236005667501695111),(1433,8523368657784919343254),(1434,122606351818844),(1435,990910679707459732),(1436,959382182840967316),(1437,490925348289396781),(1438,434201),(1439,990909030104375444),(1440,8302007727800557535380),(1441,13503588686185122873404),(1442,139644487000149),(1443,9076770979996205965462),(1444,959367887847760019),(1445,53332622934041),(1446,9076798002144061571207),(1447,3557007385),(1448,9002984002601856114836),(1449,9408879927867479834831),(1450,1121518367436087431),(1451,50583374045252),(1452,29140413816852),(1453,617050326306177060),(1454,1076487319165960318),(1455,88519209656412),(1456,9371914347487110922366),(1457,1148538315932745878),(1458,5838782483),(1459,67075914219597),(1460,1008892084880678937),(1461,65289927187903518518485139),(1462,85771571437601),(1463,74959046177398833338679416),(1464,26296571781038489540403204),(1465,9408852905719624155286),(1466,8188035117),(1467,999917878961578119),(1468,5030572427419076916943468037718136),(1469,119861063303365),(1470,85772108308513),(1471,53332622811168),(1472,977398225181523992),(1473,1121515609998917656),(1474,65287897906426778783719557),(1475,262463237744553761983627837444),(1476,9371981909726180876393),(1477,17614096561584327188257083268694155310),(1478,136905774579814),(1479,1008926177124515936),(1480,8117540287062857785477),(1481,6510329885),(1482,495453140527923222),(1483,6912647215),(1484,67103352950413652806238343),(1485,8560307184677793996933),(1486,8560329705974398263431),(1487,127007888842916),(1488,1044962121438535813),(1489,1013424827203485712),(1490,127007083225174),(1491,990909029500002437),(1492,9999654948),(1494,9076870068535266394247),(1495,9150485859658302169097),(1496,463918595072925721),(1497,6641530511650326749316),(1498,9076901588234025877654),(1499,8486511133005321936967),(1500,38387896242231008918192172),(1501,65894242622850078675615876),(1502,8560118005452541927560),(1503,6912548886),(1504,3154452512),(1505,7858997604460735463448),(1506,5756068777312087449624),(1507,65289669010057028514816145),(1508,9003002017000365564057),(1509,73752592523266994365440153),(1510,55616491349509745386070151),(1511,25388807397082652290990086),(1512,7969930299079092674713),(1513,69825498636313),(1514,959381083329470617),(1515,990909029500035225),(1516,4381493223491685054086858595696774),(1517,1450037),(1518,1315075283132653589),(1519,7859249834636969582728),(1520,9371981927318366920809),(1521,262173),(1522,8486403092796035375156),(1523,8486403077402872586264),(1524,69520614010084332227272737),(1525,200118431686700),(1526,8560262142083443753095),(1527,9371617095063800545304),(1528,64381978300462753186365464),(1529,119860794826885),(1530,3837251568588701106181),(1531,15944596504584),(1532,609138438975003871660595593416),(1533,40878466961410820707698436323297886343),(1534,25388475337674377253666820),(1535,328785314732777492),(1536,73752592545788292178264270),(1537,12080873524),(1538,4990042282019735149658621567631559),(1539,127556502593556),(1540,40878264097695863098152565067800059912),(1542,9076820523440800456902),(1543,8302016732800855998516),(1544,9408852905719624179910),(1545,67103352950434543460040838),(1546,17593863946245),(1547,6641516992599805034512),(1548,17114652807),(1549,73752777004220180550230212),(1550,604182749292372207810809282765),(1551,8560248618089079537797),(1552,2150158271677774314972788484874287),(1553,3154378774),(1554,609133602681357510002217107588),(1555,532373460936253588940776022109),(1556,1548385),(1557,6509994013),(1558,9187577554025196322980),(1559,9408843898519966613556),(1560,14831943740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577582,get4 s2577582 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577582 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30a43c084ff063d 0x225431f80bb05ba 0x96c378822b0ee6 0x1bdc13181e303ce) (w 0x8ae009800d002e 0x6a12dc599016d 0x5c009800d104a 0x285c4ed426385fe)) (q (w 0x182c303802705ca 0x24bc3388ac908ba 0xae4441444989d2 0x1314278829b053e) (w 0xca417089bd0806 0x1a243c5882b117a 0x98c0c084490f02 0xba436c8599041e))) (q (q (w 0x79c16e82db05fe 0x5043c2877703c6 0xfc439b81e50456 0x5c009800d0ee6) (w 0x5c456801a8457 0x1dcc0878013001a 0x98c31e822a84c7 0x2e2115c7370ee6)) (q (w 0x1b1c15240b98a02 0x5ac07f82f084c7 0x1dbc09287bc81ff 0x1f2406e89d705c6) (w 0x6dc3c08717093e 0x50419581a90376 0x1cdc0f282b50dee 0x8ac00b8013001a)))) (q (q (q (w 0x5ae07282608283 0x506115830d0281 0x7960f481e30ed1 0x7a60f481e30b05) (w 0x8ae3b98a6b05b9 0x25e2130c4ff08d1 0xc4c11542a58a6a 0x4c0f382ff061a)) (q (w 0x13fc56a41e383c6 0x13f427b83d68457 0x384077869a87e3 0x15ae2498aa48893) (w 0x22222c1c4970645 0x18fc23346418942 0x1c2624f81468d8f 0x194631b84b10ca1))) (q (q (w 0x2f2a130c4ab04c1 0x14bc5a647378c7e 0x1dde304847a8ed3 0x11b23c1c63f1581) (w 0x44c37b4785822a 0x1f437b47bd8206 0x23c37b48898112 0x77c00348958106)) (q (w 0x2e3244dc0010d6a 0xc8a46ac87d129a 0xcba191c2d50abe 0x195248fc2a3036e) (w 0x2aa2191c6310646 0x25be25886370c46 0x20e609289491071 0x204441c8b5b02d9))))) (q (q (q (q (w 0x166c43e820f0d16 0x157c3f6865512e6 0x20644b78afd1156 0xbb431b81eb1332) (w 0x1952258c7a30962 0x7f425848398abe 0x12c63dc87fb1102 0x201a4b7c1fd0f71)) (q (w 0x11a422584db155e 0x20443a8863708da 0x195446a87ec92f3 0x18dc4bc855f06aa) (w 0xb4c3a8868b0f46 0x240440342d3859e 0x1e8c16984ad092e 0xb4e411868b1022))) (q (q (w 0x235620e84eb0a99 0x1fb440382b10f45 0xac63a884ad092e 0x173a256c51915a5) (w 0x2dec40c85cf870a 0x18cc17384cd041e 0x112c236855f0aba 0x12b4403887d0dbe)) (q (w 0x1d443fd8637025a 0xb4416687a30962 0x1fec25882b10f72 0x1bb419182d8859b) (w 0x3740a943238c6e 0x1ee409a8323095b 0x25ca191c7fb1046 0x1d4419188070b6e)))) (q (q (q (w 0x25bc16982cd0562 0x1fec41187b90962 0x208c2588751039a 0x2e42158c823109e) (w 0xd541e142cd807a 0x7ac42342d39156 0x12c622585828647 0x1bca158c3230561)) (q (w 0x3a443d432383fe 0x33c02881468b07 0x279c106848f0766 0x1e2c43784f7101a) (w 0x1e8a106c4950896 0x2f842ce855b173a 0x279a376c7ed0b2a 0x14cc2978b7b1836))) (q (q (w 0x1e8a43ec63b0896 0x1fb42ce86ed0646 0x148c51f81528647 0x21ec5f745238382) (w 0x1fec58c80dd03d6 0x1bcc1c085228ddb 0x1ee408e810b0eda 0x52c10688111752)) (q (w 0x125431d81eb0dda 0xe406e818b06aa 0x1fb2106c7fb1632 0x1e8c3b6820d17fe) (w 0x3743fd81fd023a 0x148c43d87b88a47 0x148e06e81eb0ea2 0x374291887b1101)))))) (q (q (q (q (q (w 0x22b43b6452383d6 0x126423584ff0ddb 0x1fec225863b0a46 0xcb410988829103) (w 0x1db4181830f0a26 0x744195881917c2 0x10742868731116a 0x15342a483fb0842)) (q (w 0x207c3c581690352 0x2d8423584db0fb6 0x112c24c846d007a 0x83429187ed0c76) (w 0x220440882b10ff6 0x1044265881c8607 0x105c1b186050912 0x8d41d383a30532))) (q (q (w 0x2d4423581eb0f46 0x2d842b08343132a 0x112c24c846d007a 0x83429187ed0c76) (w 0xc3e18180630ff6 0xc3c04a8a310e61 0x112c24c846d0686 0x83429187ed0c76)) (q (w 0x18c44088110ff6 0x102c5bd43038606 0xc3e45a848d0996 0x2d841818be10c96) (w 0x1264236846b007a 0x18ec22582b10f16 0xc0e291820d0ff6 0xc3e325844b061d)))) (q (q (q (w 0x18cc26685cf16f5 0xc8c325830f01ae 0x18ec225878b17c2 0x1ee2191c55d007a) (w 0x1b6c0fe869501be 0x1a420e85130f46 0x30542a6854900f2 0x1f6c40f815302ae)) (q (w 0x83423584db0fda 0x148c22581b5024a 0xc0c3a887fb0c76 0x7f403c87a28823) (w 0x6ac3dc81570abb 0x7ac27f876d0b06 0x15322b0c63b08d6 0x6d426d84110832))) (q (q (w 0x11ac09285611022 0x148c225820d0fda 0xc0c3a887fb0c76 0x158629f868c8823) (w 0x1ee240ec2b10c9a 0xd8c5a783a30aba 0x21f427f84890eda 0xc8c208881d1022)) (q (w 0x11b423589950686 0x148c3fd863b0896 0xc0c3a8820d0fda 0x1e452c420d8562) (w 0xac4326868c8607 0x83610687fb0926 0x3022191c069128d 0x2cc4149441180f2))))) (q (q (q (q (w 0x140c27d800e8527 0x192c1c289868a47 0x113c31f8a748abb 0x3b4183874c90fb) (w 0x21ec46f81ed01be 0x207c3dc82b505ca 0x1e8c09a81eb0fb6 0xe0c04083b481bf)) (q (w 0x1b438285ea8103 0x8bc1188b951422 0x2ec4107836d16ca 0x10f4040406d826a) (w 0x204425386d08103 0x16b40408731121a 0x110445540818706 0x7b61fe880681db))) (q (q (w 0x1b440c83550da1 0xd8c25381eb0fb6 0x129c076847b0fee 0x4d406e881d1022) (w 0x1fec106880703d6 0x204408e8a5680db 0x1b43b38afb0eda 0x201c11280df026a)) (q (w 0x30c2036c7fb041a 0x42c4438b3f05fe 0x2042ed86f3089e 0x2e241018355030a) (w 0x52c179813500da 0x89406f863f0c9a 0x1fec158820d100e 0x19bc3618a0680db)))) (q (q (q (w 0x21041b282b90ce2 0xa7c422823905c6 0x11d40ab829b064e 0x1b43f6859d00f2) (w 0xac40f587db103e 0x1b61068807026a 0x1e8c040c84712dd 0x108a036c1eb00da)) (q (w 0x37e2a6854907f6 0x2fba040c1eb0101 0x1b40f580dd0596 0xdb604286f281db) (w 0xe0e38e84d50ef2 0x153428a83df1411 0xa8c32d86731726 0x2044277832f0ce2))) (q (q (w 0x1f6c40f83910706 0x220a1c1c3130f46 0x13845c98a1507f6 0xed6277854d09da) (w 0x10941fc83fb08ed 0x1c042ee442587be 0x80403180a888eb 0xf641f183a70406)) (q (w 0x29343728425144e 0x24bc50a86730f72 0x16740f5881f1256 0x1cc414f829b0532) (w 0x1aa2054c7a30546 0x211c3dc427984f2 0x31403e899d084b 0x136c166846904f2))))))) (q (q (q (q (q (q (w 0x12ac0eb843f0152 0x1cc407683b51022 0xa64151829b053e 0x1e8c1c187ed065e) (w 0x1e2c0c083130102 0x1d440f587db103e 0x1fec106880700da 0x25242a440818562)) (q (w 0x2a626d84ff1022 0x2a4076cb0b0335 0x36a13cc1d10222 0x5940b08885031e) (w 0x13fc3464161857e 0x1f5c31d8161160e 0x1f4379844f04f2 0xc4088864d012a))) (q (q (w 0x1fb438e836c82c3 0x1e8c15182350b3a 0x2d24212427980c6 0x9e411e80830de6) (w 0x7ac01881610e62 0x5c4174842482c3 0xdb608884ab03a6 0xdb4408894915b5)) (q (w 0x7ac0548bd70fda 0x834036875102c2 0x2043b682b10ff6 0x12ac1fe88108153) (w 0x211c3dc82e902e2 0x2a439881d106db 0x584088880703d6 0x1b43a880810eda)))) (q (q (q (w 0x2a63fd82b1041a 0x83c40c855f0525 0x268c02f86230c5a 0x11a4178899d10b6) (w 0x12ac27f817102d2 0x17e3d181110f16 0x201c02f81ed1021 0xc4426f841a8527)) (q (w 0x17c44ae8b7f1512 0x2524398891f145e 0x207c0e981d11022 0xc721c1c8070fb6) (w 0x5fc17c82770f06 0x17c426d81950336 0x5fe01a803d0016 0x204425584ff0599))) (q (q (w 0x1e8c1c1829302fe 0x1db408881610152 0x1b43a8864d0102 0xac43fd820d100e) (w 0xc7416788988103 0x6540cd82f904ee 0xd601a81110352 0x13fc054c1bb1021)) (q (w 0x17c0544035806a 0x201c01a81a90c9a 0xf8c1f3802a80bf 0x1aac36b869b01fa) (w 0x293432d87f707ee 0x19cc338892f13ce 0x140c27d8a151256 0x1b43ed881f09b6))))) (q (q (q (q (w 0x201c11a83270302 0x2040f587fb041a 0x2c1c25580a88057 0x1674063844f0056) (w 0x25c03e87ed0de6 0x17c03182790e62 0x1d440f58111006a 0xac43fd820d00da)) (q (w 0x1db2015c7a30102 0x2040158035835a 0x6544bd819a8057 0x6a40f5836c80bf) (w 0x1cc201ac0350222 0xac01a8095036e 0x83440387fb0102 0xd32015c06d0ea2))) (q (q (w 0x14bc13a403587b6 0x18d42ad8c2c80db 0x2a625288a48103 0x1e1207ec37f0da1) (w 0x13ec235416186ae 0x656088826082ff 0x8362ad8b8d1175 0x5c4235803312c9)) (q (w 0x74c27f81951572 0x986526832c832b 0x2dd42ee42778dae 0x106436d865b0cda) (w 0x153437e84e9083a 0x9e60e68a5b09d2 0xa4e27487cb0a99 0x1422158c1430919)))) (q (q (q (w 0x1b9a166c3c707a2 0xde400742f98a1a 0xfac217431d901a 0x2c621a6c4cb080e) (w 0x21d4235436d819e 0xde622b84db09de 0x10ba1c1c35b1681 0x140439a43b589ee)) (q (w 0x4340b443db8796 0xa5614a80b487cf 0x101e0a281430e21 0x48220dc0791381) (w 0x10ac60744258012 0x138615c874c88f7 0x19a2276c1af0ead 0xbee17d863309ae))) (q (q (w 0x2d345a385df15ad 0x8143888abf0ace 0x139408a8105080e 0x112c31d849908da) (w 0x157e16080da89af 0x62c0be886f0769 0xed6249844b0c76 0x17ae31d8c1d085d)) (q (w 0x13dc03680cf08d5 0x2e745d087110bd6 0x156c2ae863b0f1a 0x1ea45f2859d0c96) (w 0x16542258493076a 0x122c2688632876b 0x18ca069c0cf01a6 0x11b4266830f01ae)))))) (q (q (q (q (q (w 0x18ec22580d308d6 0x173a069c55b0c96 0x177c0c240d78c96 0x35c2178b7b061f) (w 0x2e745d0871101a6 0x2f942ce855b0f1a 0x18ec2ca87730f52 0xdfc1a683b0899b)) (q (w 0x136c2a6434d9416 0x13ec3ab81c50316 0x10f4218871b085e 0x7160c5817d082e) (w 0x1cec38d81cb02b1 0xeec5ea80630132 0xd5458c80dd038a 0xd343d885990f1a))) (q (q (w 0x165426683550316 0xd365d38406838b 0x133624c89570e75 0x1ea4266839d0a95) (w 0x1d5a1cec1c5092a 0x136c277846f0212 0x158c2ed86590cda 0x6d41ce44cd8c76)) (q (w 0x71424c873b0a3e 0x134649185f2873b 0x15dc268839d0f71 0x1e345ce8ba10e22) (w 0x1674325855b0c76 0x71424a87a917ca 0x7162ca844b0ee6 0x1eba1cec52f0bd5)))) (q (q (q (w 0x27e20e2c1c5076a 0x1b43b4846b15d2 0x112c2ae85eb09ee 0x34a1dac64b0c76) (w 0x147c42145cf8016 0x124c3d785f3825a 0x112c32584d10f72 0x15dc5ce8ba10e22)) (q (w 0x1dcc2ad863b0b46 0x1ebc5bd84cc8c67 0x35c31983b501a6 0x112c32584d10f72) (w 0x15dc5ce8ba10e22 0x1dcc2ad863b0b46 0x34c5bd846c876b 0x18ec2258499020a))) (q (q (w 0x34c1da873a81a7 0x1dcc5ce8ba10e22 0xed62d180d70ab6 0x1ebc28f87cf1501) (w 0xd0c2e780790926 0x2e7c2b4842f0f52 0x1dcc53f82050bbe 0x156c325863b038a)) (q (w 0xed43c685a301ae 0x27fc44144cd8016 0x2a1c1058235143e 0x124c3d781b50a3e) (w 0x1ea426185cf00f2 0xd0c1aa8b7b03d6 0x9a42f08563158a 0x1dcc3d987a5099a))))) (q (q (q (q (w 0x35c2ad863b038a 0x9a61da878d0b46 0x1e411888f90745 0x27ac10387a906c6) (w 0x15bc3dc86cd1446 0x11ba266c5a30ab6 0x23dc10284db0072 0x6142b485db0bc2)) (q (w 0x13462d1855b0c76 0x1b4c1358a050d7d 0xddc11982310cc2 0x16241fc82070bc6) (w 0x1e41d186e1135e 0x1c443d480410712 0x13441a1835f06aa 0x15bc22584730f66))) (q (q (w 0x9a42d1855b0c96 0x18ec1da878d099a 0x29a41ea4269838a 0xd7c5bd840701a6) (w 0x34e325844b0ee6 0x18ec0c285e109ad 0x126406943778b46 0xed4134873b06ee)) (q (w 0x2132069c5a301ae 0x2ac1c64269985e 0xaec0034377953e 0x70410782e512b2) (w 0x1e94092815502ae 0xe8c1b1836b0912 0x1e41a181c508ae 0xa562098294800f)))) (q (q (q (w 0xed603780690d29 0x104e2258499090d 0x276a266c4170a99 0x11dc41680270096) (w 0x135e41d87ae89a3 0x105c26d88ed0f5d 0x24d441245558aaa 0x125c22584868aef)) (q (w 0x18445b346338c8a 0x196433c82e31316 0x142e28586728cd3 0x2cb2346c5550315) (w 0x116c22e86a9804e 0x1b4618e84888d57 0x1522369c0911555 0x9422f44ed89da))) (q (q (w 0x24ea0edc1db068e 0x168c06b46e7868a 0x1bf604589e281af 0xcde077833708b5) (w 0x2f7a382c3891665 0x1aaa39ac08706fa 0xc72287c4430a1e 0xac450680db09a6)) (q (w 0x11a41a78773069a 0x1254235861d0c2a 0x17cc39d40db8896 0xe042448407069b) (w 0x20ac3dc44d3892a 0x1924355c50d0c3b 0x12541c0848d0912 0x1d643c647678896)))))))) (q (q (q (q (q (q (q (w 0x1ec426987af0dc6 0x192432584850f72 0x14439d83810012 0x23d45a644858ece) (w 0x112c3d48495090a 0x1554256846889a7 0xd3c3d783b3036a 0x134c3dc8c2f0d8a)) (q (w 0x4940288485169a 0x12541c0873b0ece 0x193a242c44b0f52 0xe0424280850d1a) (w 0x300a242c7a9092a 0x1c44082846b09fe 0x134e08a89ba895b 0x112c2458615095a))) (q (q (w 0xcc2b544ad8932 0x112c256840702b6 0x101c0ad86c8895b 0x14cc1ce415b8932) (w 0xe7624c844b095a 0x2ddc4d685330bd5 0x112c1ce814500aa 0x14a43d4439d8932)) (q (w 0x22404884db0e36 0x13b20adc40702b6 0x2134134850d0a06 0x136c225883b0f72) (w 0x36c134c15b0932 0x12140488711020a 0xd8c1d140db8f52 0x11a430a8343091a)))) (q (q (q (w 0x1c44082826908d6 0x71403184990896 0x143456d426981b6 0x126403e8b770e36) (w 0x14342a544ad81b6 0x185421081b90916 0x9a404484d30e36 0x126422580db095a)) (q (w 0x9a61ce87ae81b7 0x132c5bd40db81b6 0x1c4408286df0962 0x134c2468b4700aa) (w 0x1edc31b864514c2 0x36e24c844b01b6 0x36e06d815b04d1 0x74406285550335))) (q (q (w 0xbfc49a8299013e 0x56e0dd8003065a 0x56c3d784ff0fa1 0x5d20adcc03022a) (w 0x2b40d381a30992 0xc4436086ad0d36 0x1c6c0db8a890656 0xaec601818102b6)) (q (w 0x1ecc3d282e30572 0x144c44140ad803a 0x494056840682b7 0x25d2056c49901b6) (w 0x11b4233887509b6 0x2d1c22b863b16f6 0x14344d987af0c92 0x112c24c884d0a72))))) (q (q (q (q (w 0x68e30e8175815a 0x1ebc60181111141 0x36c24c81a30a3e 0x2b60ba87b9015a) (w 0x25f206dc64b0915 0x33c19e41758236 0x68e3198b5514c2 0x136c0d3c51f118d)) (q (w 0xe7634587af04d3 0x68c256c50d0cf5 0x1dcc1ce8aeb0dbe 0x15220d1c6590896) (w 0x136c28187570382 0x2b45a5873a873b 0x10ba258c4db0a1a 0x12c43d7853309fa))) (q (q (w 0x12c62258b070996 0x16ec30285e313b1 0x23dc2ed87af055e 0x1c542878d0e36) (w 0x34c1aa87b10f52 0x1edc056873b038a 0x155426d83430346 0x112c58384b10f5e)) (q (w 0x22f2003c44b154a 0x1c26d84ff126a 0x136406a83d481a7 0x356225831d06ae) (w 0x6a41abc9350655 0x105c38d855703aa 0x1ea41d1839f00ea 0x122c5a6836301aa)))) (q (q (q (w 0x185430b89b90686 0x1c069846b08d2 0x2b439d844b0ee6 0x12c40d187b7038a) (w 0x1ebc28f839c800f 0x1cec0038b3709fa 0x2b41a64007815a 0x17ac06ac7af01a7)) (q (w 0xd361e583c70896 0x10ba1cec0110849 0x1cea1e5c52f0a66 0x10960a980ad025a) (w 0x2b406e873b0356 0x6a421241ab800e 0x13fc056873b0aae 0xe9c03a8ba2884b))) (q (q (w 0x119c1a18425082e 0x5d42428b4d0c2a 0xf2c0d5875709fe 0x3741a680d30f5e) (w 0x68c3db81c5000e 0x1e056873b0896 0x35203ac26d0659 0xe8a003c0070926)) (q (w 0x289201ac3a5006a 0x9b402240d38c76 0x1e944a1878701ab 0x2b439d81cd0f66) (w 0x68e34487b882eb 0x7542ab41ab800e 0xd3620c8a9c838b 0x1cec3d7812d02e9)))))) (q (q (q (q (q (w 0xf6a0bac1ab015a 0x2e0e9800b021a 0xde01b83f306c1 0x8f42c783ab0101) (w 0x190c2ad85bd0476 0x55639081548103 0x6ae3a280e90ec1 0x8ee04a82ef1779)) (q (w 0x8f61c5840b14c5 0x1d7a1c5c4550ccd 0x73447e43a58626 0xf6e31e8ac28757) (w 0xfa205c079165d 0x6dc393403f8232 0x10963808bea8233 0x1eac3db80cb0f59))) (q (q (w 0xfd63eb83f4890b 0x11b423384fb0739 0x131446444b1889a 0x19ec33c82850806) (w 0x2a8c1f289ef0652 0x132618688bd0cb2 0x134e27b84fd0db9 0xeda276c10b17e1)) (q (w 0x15ae19e833b0b5a 0xda2074c0e90379 0x2c7c3e2858b0436 0x18f40fe803b06ea) (w 0x6f62d782e90ab6 0x19bc5a183e510b9 0x19c42628659117a 0x26f441584030cb2)))) (q (q (q (w 0x8362d2820c8bd7 0x1dca30ec5ad1355 0x2bdc0f186338c7e 0xc34319464f9286) (w 0x165c42941e383c6 0x3054026889a8c67 0x4d411c883d05ce 0x8e42b982e6809b)) (q (w 0x18ec5704573826a 0xa9632482a48ccf 0x15242a584df1531 0xcdc231468d96fe) (w 0x1ab62298710866f 0x17a62f48a050da9 0xc44194826f0cdd 0x23dc1ef8b1a84df))) (q (q (w 0xc4c19446c587ba 0x1b5609a82e68d93 0x105402c829111dd 0x191405440598b1a) (w 0x8362b7820c8153 0x13b2371c63f110d 0x18ec5e444ed822e 0x47e08f8c1e8e43)) (q (w 0x3f2158c4530561 0x170c11d40fd8936 0x1d9e2e68a4a8477 0xc0a3b4c3d7126d) (w 0x18ec27243038b36 0x1e0e1298c2089cb 0xc920aac14b02a9 0x79c0104325968e))))) (q (q (q (q (w 0x3ae07589808043 0x2e2a07fc4a301fd 0x42443c47838f06 0x2f414580b48f0b) (w 0x242449540bd818a 0xc341a1845910ee 0x3744b582dc8517 0xdbc4f94459913a)) (q (w 0x4ac00084431396 0x1bac37c80ef164e 0x15bc1c882250b42 0xf6c01084590002) (w 0x32c2ca855b1646 0x18f40fe87a70686 0x4ae3d38343113a 0xb6a1b7c2e903c1))) (q (q (w 0x20ca22cc343097a 0x227406e82dd05fe 0x176c095845906de 0x2c8c56283430042) (w 0x18f40fe87a707b6 0x862ad80cb0b2a 0x1f52095c1dd1139 0x2b9c39d41dd8cfe)) (q (w 0x1af20eec44303ba 0xce40ee436f8a4e 0x15bc11285a10dea 0x77606583910042) (w 0xd0c344812b0f71 0x1be40ee81e10692 0x842b782250b42 0x4ae06583910002)))) (q (q (q (w 0xdba0eec1df0f71 0x196456e86b90a42 0x7721b7c0010f66 0x77609580210d12) (w 0x840ee81df06dd 0x32c11285a10dea 0x86095856f0722 0x4ae2ef83f511d1)) (q (w 0x116c22e89f10d51 0xdbe1a8830e83bb 0x14ac1faca1d0669 0x9745478a5488b3) (w 0x110c1de84e30fd2 0x3c19e89ea877b 0x12f64f38019002a 0x164290c50d1565))) (q (q (w 0x16545ae84bd06f6 0x187401084390196 0xa24478405990aa 0x1db225ec6050b16) (w 0x12f42f687b9136e 0x185431e812b0a02 0x1641a885df06de 0x10e406585950886)) (q (w 0x8642a80210ab6 0x16642a86890dd9 0x12cc0e985210aad 0x112095c4f90872) (w 0x154c290c1b30622 0x1d4409a881f0fb6 0x1a2402c812b0b43 0x32a010c8550042))))))) (q (q (q (q (q (q (w 0x4ac37640598ae6 0x264c40c80590ea2 0x27ca02cc6890042 0x264c3a8412b8d2a) (w 0x1a4c401457383a6 0x179c2e686bb1316 0x15c4540461d937a 0x168634485a08ae3)) (q (w 0x187233fc3111535 0x20c43a4882b04de 0x19641de86b90bb2 0x841c884430b42) (w 0x1a245c445a18002 0x11dc2b883630faa 0x32c2d080210886 0x15cc295876c8c3b))) (q (q (w 0x136c27985570d12 0x1684259814b0872 0xc4c09745738a1a 0xfdc0ee83e30ce6) (w 0x21414589cb071e 0x9c501861f06c6 0x15cc22e845b0686 0x110c23983bd0c3a)) (q (w 0x12cc01083910b2a 0x3d2097c0cb0b42 0x3744258aef05d2 0xd0c4e5889d024a) (w 0x843ea834906c6 0x77207ac12f0b42 0x2e2432c85d90d72 0x110c06585730d12)))) (q (q (q (w 0xe441de802101ea 0x13c41fb833481eb 0xd0c1a8845b0452 0x3d423b83631406) (w 0x1641c88443077a 0x8409788130b42 0x21b4144858a8043 0x1dea02cc6470c4e)) (q (w 0x10ac20a40f58c66 0x1e9c0fe883e825f 0x4f2144c55b0c7a 0x1ae422c413d8886) (w 0x1fb41de86590bb2 0x1a24221813d066b 0xcd209ec56f0042 0x842b786890886))) (q (q (w 0x32c2ca89628693 0x3bc070812a882b 0x24fc40a8365072a 0xd2420a881f0fb6) (w 0x4f434480cb0886 0xcc2fb824881c3 0x7f414481bd0aca 0x4ae2ad863d0f4e)) (q (w 0x3d42ca845714ee 0x3d6065859d0f46 0x1e8c07a82e914ed 0x8434480e10ea2) (w 0xcd44c980cb0b3a 0x15bc01086890886 0x3d6174812a81c3 0x32c070899317c1))))) (q (q (q (q (w 0x237a070c0210d12 0x4ae18a883304e2 0x35c4c483510ed1 0x26c207ec56f01fa) (w 0x18e4320413d84b2 0x19c20dec64505d6 0x2c9a19ac65b098a 0xd260ac81570262)) (q (w 0x10742734365876a 0x1a745938126872b 0x49e1a4806f00d2 0xd260a181450e1d) (w 0x192c2ad85a710cd 0x192429a8b4c876b 0xe8608483a0882b 0x7f41d4c3a90979))) (q (q (w 0x156c32585890406 0x18f42d18185158a 0x182c137874c88b3 0x175223bc2bb0572) (w 0x11dc17343ff87fe 0xcaa23bc00105c6 0x15ce18684e7836e 0xf9a2d0cc051371)) (q (w 0x11e401a43e78122 0x16641078836806b 0x2e605c831c88f3 0x169e22684f715a1) (w 0x2c322eac5fd0761 0x29f22fbc44d09ee 0x2c4a30ec0b706c6 0x111c55d461f8c36)))) (q (q (q (w 0x1116231845d088a 0x189e0a284a30e79 0x127c0a184531365 0x138c27882c88c67) (w 0x19060ba87aa8593 0x152428a82930a1d 0x143e3d687ab0f66 0x305c25186270969)) (q (w 0x7344f644b58f52 0x196e0d88a5a8a2b 0x11a2349c95105c5 0xab4154435d86ba) (w 0xab630d85a08553 0x69a224c4490d81 0x1c3d585a189d2 0x2f62354c68b0f5e))) (q (q (w 0x1ae62448381012e 0xc74388843106a5 0x9d422986d30702 0xd4e3b9848b0912) (w 0x1af61e383d10a09 0x7d2354c6a91249 0x7d631683c30062 0xf4e35483d30f59)) (q (w 0x1aa60e384ef0a99 0x1092375c4e916ad 0x177412e44258d86 0x2b1237cc701078a) (w 0x10fc2ab473d8c76 0x1c4608087108ee7 0x1eba3bdc0650d29 0x143429a87c595e6)))))) (q (q (q (q (q (w 0x1f5e584871a8f9f 0x1b6a355c5350d55 0xd964e783c506ca 0xa04142815d0cd9) (w 0x2b64441832d0bba 0x57636b86ff145e 0xd9235cc4a30d71 0xd9626e8395069a)) (q (w 0x1eb237fc10d1709 0x16023fbc0071326 0x16061968281050a 0x118a1b2c1b506c9) (w 0xe9c023807101f2 0x10741a286c5088e 0x1e942ce89170dce 0x9cc3d98a430cbe))) (q (q (w 0x1eac27486710cda 0x11e1e987b70cb2 0x146c28887a5122d 0x1eac27487b31696) (w 0x18444e2846280e3 0x13a41498b6707c6 0x19b413980710cb2 0x1eac27486590ce2)) (q (w 0x272c0e38b7080e3 0x9c4f583630a1e 0x117422d87b10f72 0x16642ce84e9154e) (w 0x1e943d684850886 0xf4c3c687b70f56 0x1ec443987a884e7 0xf4c3db85990b3a)))) (q (q (q (w 0x3fc39d44858f1a 0x143e1e981a9039a 0x12c36585810d31 0xa4c56c83330696) (w 0x1ecc09280c90a1e 0x1ea43d584e9142a 0x116c4ac82e701ba 0x83c3d584e908ba)) (q (w 0xb94533857e8193 0xb9630884410c1a 0x87c3d8820f0192 0x1e343e786490f52) (w 0x9cc3dc84850f56 0x71c4ed8bbe8193 0xdac1c985150a9a 0x2dd4212421f89d2))) (q (q (w 0x183c3038a910cda 0x116c4ac821f0afe 0x1ecc10782e508ba 0x87e3d584e9142a) (w 0x185c32b88eb0309 0x156c478828f0d06 0x116c36683430b46 0x1ee43d885ed0f56)) (q (w 0xd1c3a682e085cb 0x27ac33584bc8667 0xccc2f685a30ab6 0x111c3368b750bb6) (w 0x1ec417286110c12 0x1f3c24280c9043e 0x1e943d987b90c92 0x1eac2748a1504e6))))) (q (q (q (q (w 0x2d7c25a40c98f1a 0x24d4189873b008e 0x32445e879f00e2 0x1e3417887ab09d2) (w 0x11e3d7827307a6 0x8e01180290469 0x1c6336860903b9 0x11c0ba83fd0f59)) (q (w 0xff43d740478f5e 0x7760e38be28193 0x1eb405687c50f55 0xeac320421f8192) (w 0x1eb43d7821f0e76 0x28443c3421f8192 0x1eb211ac883025a 0x5d63d580c902ea))) (q (q (w 0x14541fd84dd0469 0x13a450a829315b2 0x73410f87a50f66 0x5d63d781750e76) (w 0x4944e68c2300d5 0x17145e883530686 0x11c3d287b30946 0x143426b87b90c92)) (q (w 0x15341fd84170526 0x5d405687ab09d2 0x87c3d780c90f5a 0x2c4356849080d7) (w 0x135c3dc8649081e 0x1eb4203821f0a1a 0x2d2058c1750192 0x2d8c441805b04fe)))) (q (q (q (w 0x28c058842f0986 0x161c37e80c5080e 0x1c6c04a81d1055e 0xfec03587a90842) (w 0x2b64149854d082e 0x1ecc3ab84e9142a 0x1ee402387af0f4a 0x2b43d5821f09ae)) (q (w 0x2f8c06487ad02ea 0x1a24023c7af0376 0x6a40e9835680d7 0x14940ae40ad808e) (w 0x1c6c41586c5036e 0x1ea42c387b117ca 0x123c1b1840f070a 0x1edc3d287b30912))) (q (q (w 0x136c03587b907a6 0x10bc1fb83cb0aaa 0x300c023850109f2 0x210c29286688163) (w 0x28bc4de8c230ece 0xa1c33487668193 0xc4442182e70a4a 0x4944de8671060a)) (q (w 0x13e421783f70162 0x11c3d284db0a02 0x1c3d58c030cb2 0x26b2058c06b0f72) (w 0x4942cb86c506c6 0x32451787671106 0x196413781b71512 0x130c4de882b0806))))))))) (q (q (q (q (q (q (q (q (w 0x155c21f847b0e36 0x11c3d287b311ea 0x1c3d583d30f6e 0x1c42064c06b0f72) (w 0x120c1c0816907ce 0x10e43ea809b0aae 0x11c05880c90f52 0x113458340b19806)) (q (w 0x20ac286855708f6 0x3843d5887509fe 0x1ee402380b10f5a 0x6041e987b700d6) (w 0x1eb2056c0ad1806 0x12ac24f87ab01c2 0x2c602383d30f6e 0x326023843f0fad))) (q (q (w 0xd8c1c280b70f61 0x101c00e847682eb 0x5d4244801d824a 0x300c28084f9085e) (w 0x1aac38d81d70aae 0x1ecc2ce80c91612 0x1eac07087ad0162 0x32602383d30f6e)) (q (w 0x1ec200ec7b30039 0x12241b1837f04b6 0xf4c3db88f5003a 0x1eb406487a90162) (w 0x1ee402387ab01c2 0x1e341e987b700d6 0x1ee405880ad0fee 0x9fc478401d80d6)))) (q (q (q (w 0x168c2ad80ad8ece 0x17ac2f18403060a 0x19644de826f1056 0x1ec432587a50f66) (w 0x1fdc3d580e10f5a 0x2c602383d30f6e 0xae434c86af03b5 0xb84135829b0c22)) (q (w 0x2c410783030d1e 0x1fdc3d587b300f2 0x1edc00e873b0f1a 0x166430e40b187a6) (w 0x303451040c9841e 0x1ec4325837f0b5a 0x26f447a85e30192 0x1eb405887a90936))) (q (q (w 0x11c3fb87ab01c2 0x2c63c683d30f6e 0x2c6058806b0f71 0x5d62a9812d0a41) (w 0x29720edc0530445 0x179c2f288f70cba 0x19644de85db04de 0xcb40e4871a843f)) (q (w 0x7439d8299055e 0xc8c22442238162 0x9bc0e48a1b145e 0x28bc14641c98cb2) (w 0x179c0e481b3065a 0x1ea432c89bd04de 0x2c411287a50f66 0x7439d87ab0f62))))) (q (q (q (q (w 0x72603587b9000e 0x10e42e2821f0c09 0x1c3d582230392 0x2c402387a50f66) (w 0x72603587b90f62 0x4d44de85790471 0x178c4de421f8f5a 0x1ee410f81c90447)) (q (w 0x7439d87b100d6 0x4c4263826480d7 0xb84173814d0c22 0x1d9c2f48287065a) (w 0x23220a6c4031392 0x94450a84f109c6 0xb9c24d8a708393 0x1d9c0a682870f52))) (q (q (w 0x23d441584030392 0x1c3d589bd04de 0x1ecc32c89630f5a 0x7439d80470f4a) (w 0x2c403585af0ade 0x712003c0470346 0x126c05c401d89fe 0x1ae207870a808f)) (q (w 0x17a400f8597074d 0x1b0423187cb0d36 0xcb44fd8a5d1106 0x4ec0d08abb145e) (w 0x196413789bd026e 0x2c641585250a5a 0xae41438b671105 0x2c417182e70c22)))) (q (q (q (w 0x14b432c826f137a 0x8da058c82b0a4a 0x287c5bf854b04da 0xcac4ec89ff0cbe) (w 0x245205cc1bb065a 0x14dc527414d87c2 0x279433c41a38a62 0x168c1ed41c5841e)) (q (w 0x119416a41c98ab6 0x274210fc63f134a 0x50c03642358a76 0x8de0a2870480db) (w 0x138211cc665000d 0x229c44542518576 0x27da12dc6630a72 0xf8c5464265860e))) (q (q (w 0x192429c827484db 0x9d61be83b084e7 0xa3631f8af91235 0x216418b84ef12bd) (w 0x1d0c010874485cb 0x201c07087fa8043 0x1d84070875e85e3 0x293c07088908607)) (q (w 0xcce13882ca8647 0xf7c21188d70bb9 0x13a4277875e86a7 0xdf61c5801886af) (w 0x2a8a145c28b1261 0xc44361438b8c16 0xf2e1c582c68727 0xee21e9c2ef1331)))))) (q (q (q (q (q (w 0xe5413b43df8bf2 0x64a13bca150002 0x7b442741938ada 0xf862fa856483db) (w 0xad418682c503d6 0x8342d2855b0c6a 0xf9e18687c887c7 0x7b21fbc2ef1639)) (q (w 0x101e1f180071642 0x1fb440f800104f1 0x1a2c40884070ea2 0x91c0318158884b) (w 0x163416c85fb01ba 0x8745ce83890c5e 0xb7e16f88850de6 0xb7c217c2ff1591))) (q (q (w 0x1d440e6863903da 0xf8c00382eb080e 0x204421287a30b66 0x10943d18aed0d16) (w 0x1c7a16fc3e3000e 0x156c14487a70066 0x106c3d142898b4a 0xf8c00384570512)) (q (w 0x204416f876d0fda 0xb7e20387510d16 0x2ab4091808107bd 0x16c4250837f041a) (w 0x20632181ed05be 0x156c2d283e10419 0x2043fd86370056 0x1bfc03e833e8103)))) (q (q (q (w 0x1a14040412382d2 0x3c291835c83db 0x1a145538080841b 0x1d14254874705bf) (w 0x18dc2d9897304fa 0x241c003427d8e86 0x1a2c3a3435d85d6 0xd76177835d07bf)) (q (w 0x1fc21f0cb831332 0x25dc1f0868b154e 0x16cc321835d04fa 0xce40b9427d83da) (w 0x1934083859f0dea 0x110c40582250ade 0x41e34280810cb2 0x1c31c8acb01e9))) (q (q (w 0x1a2c3a387fd020e 0x9f422b85b30c86 0xa2c4b041078282 0x7b20b9c4e9061a) (w 0x264c0f6428b917a 0x1c186828a83db 0x115c2d980f509d2 0x12dc083814104fa)) (q (w 0xb7c08340f587a6 0xa2207ac0f50e8a 0x3d413e8457037a 0xf7c274827c820f) (w 0x1a1c45e8080837b 0x6f40838007061a 0x9f64838746837b 0xfdc0838007037a))))) (q (q (q (q (w 0x94417340f581ea 0x1ff2083c00105c6 0x6f61ef84a503da 0x1c0f6c2b5044d) (w 0xf7c32181bd114a 0x6f62d580f50f32 0x19e42b785e30159 0x1ff457f89670c5e)) (q (w 0x1c3b180a9021e 0xc341898311060a 0x19642d581bd05fe 0x20407a83df0c86) (w 0xc340f640ad8d0a 0x2b634580ac81eb 0x2020dec28d000d 0x2b42ad8aa11076))) (q (q (w 0x5fe226817e815b 0x2eea0f6c68b0ff9 0x23fc4d54227801e 0xd8c19e870f0dee) (w 0xa26189876084a3 0x1e52145c12d11e5 0x24f42c5428d8756 0x2b42d2855b0c86)) (q (w 0x2a844de8080815b 0x2062ad80ad0bc6 0x27240338a19170d 0x2b60008a2f1782) (w 0x1fba113c015044d 0xc0410b42df954e 0xb06160837c8673 0x19ba1aec3170cdd)))) (q (q (q (w 0x1a1bec3151676 0xd0c60342eb85d6 0xf4e2698c008757 0x1b6a1efc5190f31) (w 0x273c28e8a090ef6 0x23f44f6836509ba 0x55c1498c15036a 0x223a1f0c1b5025a)) (q (w 0x12543c243e38222 0x140c58343f78a06 0x44459c44078222 0x56446981528837) (w 0x2e628f80b8884b 0x1106257835509c9 0xb8c09288f50915 0x134c42d8007056a))) (q (q (w 0x1264225864b0aba 0x74c2bb87548893 0x216c23589b90d46 0x119629984990896) (w 0x11de3aa8a371049 0x1e8a232c46509fe 0x26e428685351056 0x11941c684d308d6)) (q (w 0xe3624c844b0fa6 0x11ac30a88f50559 0x119420a84d30f46 0xab6225849f071a) (w 0xe360a1835f0db1 0x44415a8b590ea9 0x115c15680dd10fe 0x8ae1158006855b))))))) (q (q (q (q (q (q (w 0x1e62232c68b0f41 0xf9c003447b8d12 0x11dc242c0dd021e 0x1e743c78174896b) (w 0x12d625a84b78e72 0x11a208ec11d000d 0x44425ec50306b6 0x43e087800689af)) (q (w 0x1e8a270c30d12c1 0x1e542748685034e 0xf4429c837689c7 0x138c13486de86ef) (w 0x12d634287a3096a 0x187a15fc2bf000d 0x11ac31184691072 0xff43cb44e38c6e))) (q (q (w 0xc4c2e944e5896a 0x90c16882468a1f 0x61e27981868a23 0x1a18dc31b000d) (w 0xbb400341f783ee 0xb5e16b800685db 0x1a16dc2db000d 0x45c00342d985b2)) (q (w 0xb7616e8006822f 0x48216ac2d5000d 0x18f400341218586 0x40e08180068a33) (w 0x1a085c10b000d 0xb4400341138226 0x146e31f800685a3 0x1a174c2e9000d)))) (q (q (q (w 0xaf400341fb83f6 0xc6618c8006857b 0x1a0fec1fd000d 0x80c00342018402) (w 0x81616182048407 0x1a167c2cf000d 0xda400345218e3e 0x14c64b6800686d3)) (q (w 0x1a29bc9a9000d 0x269c0034555934a 0x15b64fe80068abb 0x1a2bbca3d000d) (w 0x1f34003457990ae 0x160658f80068aff 0x1a068c0d1000d 0x1a7c00345878f76))) (q (q (w 0xf0e16183c28b1b 0x1a2cfca6f000d 0x164400340bb8176 0x169659280068b23) (w 0x1a2d5cb6b000d 0xdcc00345ad94da 0x16be161890486e7 0x1a2d8c7c1000d)) (q (w 0x2214003437586ea 0x17a659180068b67 0x1a08fc11f000d 0xb0c5d945f5984e) (w 0x3fe16180fe8bf3 0x17a054c0a9000d 0x1b1c003405f8586 0x181639b80068bf7))))) (q (q (q (q (w 0x1a306c87d000d 0xfc003460f8dc6 0xf6e1ed8006807f 0x1a258c2c30961) (w 0xb0c1ce44ed89da 0x17de2fb8006873b 0x7d222cc459000d 0x1ef400341f58586)) (q (w 0x87e10f80068c3b 0x1a169c2c305a5 0x277c00341c98392 0xb0e16184408c3f) (w 0x1a220c4e3000d 0x10dc06240078a22 0x1fe404087f2886f 0x144654a880489c7))) (q (q (w 0x18de07b89830595 0xb7231cc1a11055 0x15a231ec2bd0632 0x12ac0ca463f8aba) (w 0x19063248a50832b 0x27821c9c3050725 0x2b1a321c44b092a 0xc5c4b0465794f6)) (q (w 0x199632c8bb88cbf 0x13dc00c836d091d 0x2b321b6c18b09fa 0x19c418b85370eb2) (w 0x279c2e2865909a6 0xcf419d8c110762 0x541f8800f0ba6 0xdb421c817d0ed2)))) (q (q (q (w 0x136c27b84fd09fe 0x5f624d844b0316 0xc5e446886b08f9 0x5d21b6c20f0da9) (w 0xb6a1f8c7bf0fea 0x1daa23ec6150c4a 0x16e42b144f78606 0x177227ec3510bbe)) (q (w 0x275c3ff45d387ca 0x159a334c7970102 0xeea335c5c103fa 0x2012337c5b917e6) (w 0x225429046838d16 0x8ec39245218b22 0x233c17a8207039e 0x148440286830ffa))) (q (q (w 0x16845c1423b900a 0x18d411d86210caa 0x1a0c3fe82ef0296 0x201445888050b86) (w 0x148634288048477 0x8ee402823b0cd1 0x21d43f78b830881 0x52c26d84ef09d2)) (q (w 0x201417686830ffa 0x1a0c3fe823b034e 0xb6a11dc521100e 0x6ec3fe444183d6) (w 0x1dfc28c8117032a 0x12ac00187fc832b 0x164417f889502e2 0x1d82290c1170b02)))))) (q (q (q (q (q (w 0x65619581ad032a 0xb8c39281251799 0x80c15986f71612 0xbfc16a82d90c1e) (w 0x14642908797032a 0x2c2c2c04521822e 0x168629081a9022e 0xa240e88b090e49)) (q (w 0x14842d08797032a 0x5b40eb84b8832b 0x1c94092807d02ce 0xafc37b8b0905c6) (w 0xb643cb82030566 0xe4428c858105aa 0x12e611d864d032a 0x12e4290c10f0511))) (q (q (w 0x15c37b44b985fe 0x16cc04681670186 0x25c144810f03a2 0xa641518725087a) (w 0x12e43f082ff0a32 0x25c087817080af 0x6b443187250ec2 0x1f840d481bb036e)) (q (w 0x30e25c832d011b 0x12e617f85210b01 0x12e43cb80570185 0x59c087876080af) (w 0x15c19581a9035a 0xca2061c591112a 0x52402e823f0532 0x7f42c888950186)))) (q (q (q (w 0x2c440340c380ae 0x2004195808d0d9e 0x65402b87ef0f86 0x83c3ff82070476) (w 0x49417380c30f2e 0x8c415f8440811b 0x5260b380631112 0x201a0cac0570655)) (q (w 0x83c3ff86cf0bd6 0x1f842ce8149040e 0x1f0c4008167012e 0x15c06187970a32) (w 0x15e11d808d0352 0x15c08781ad0ec1 0x6dc3924057832a 0x4ca02bc19500ae))) (q (q (w 0x1d52046c24d0ba6 0x12bc3ad40c397c6 0x52638e81e50da6 0x89a0cac3eb0a11) (w 0x52411fc3eb0852 0xb0a126c71d089a 0x89a126c24d0b72 0x21941db83ed080a)) (q (w 0x12bc1aa863b0b82 0x794369844d0c5a 0x93612681490e3a 0x524126823f0afd) (w 0xcf20a4c71d089a 0x8fe1dd83b1010a 0x1d8a126cb6d0a99 0x37420d824d0cbe))))) (q (q (q (q (w 0x1c8420b84db1156 0x16e411f843d0872 0x79438e863b02c2 0xd5425781490a62) (w 0x1c540e5854c8293 0x3a43a341618e66 0x1532074c7630e4e 0x52417281cb978a)) (q (w 0x10e421e80e902c2 0xedc1d88063082e 0x136c2dc814906aa 0x11345d488aa81d3) (w 0x2e7c1b781eb0a12 0x18ec23982cd071e 0x5620b0c53f01d2 0x301a161c54d1166))) (q (q (w 0x2c6406e85b906aa 0x1d140e082c285cb 0x58417281ab0ec2 0x136c2dc814906aa) (w 0x6ae0f5858282c3 0x1d1c166838f173e 0x58407481490ec6 0xbc0fa88aa8383)) (q (w 0x301a0fac3550126 0x7d419e819901ba 0xd540f281c10ef2 0xd72074c0e90b72) (w 0x20442b186590bb6 0x18ec506884d0c42 0x6660be844b06aa 0x132c28481ab11d1)))) (q (q (q (w 0x16e40fa85f90332 0x5243a387631632 0x6ae0b080e902fa 0x33e58c80cf0331) (w 0xf5401c85fd0acd 0xeec0ca84cb019e 0x2c640be87630356 0xd540f2816101d2)) (q (w 0x1de428440398b72 0xb4c316808709fa 0x241ce84b11156 0x5241aa863b0072) (w 0x2e6c09040398b72 0x119c234862d089e 0x5241aa863b0072 0x2bc00a40398b72))) (q (q (w 0xf0c19f84fd010e 0x1f441d0862d089a 0xd5431d81e508ce 0x1cd2043c0390b72) (w 0x89c1e1833f0852 0x16e41aa81e5089e 0x542148274815f 0xec42fe8562819f)) (q (w 0x22ac084833d0682 0x33c31d81e5015e 0xe4043850309f6 0x19ba057c3550b72) (w 0x21c27d80af03ea 0xe62dc83550072 0x89c06785e9079d 0x223c455817f0c5a)))))))) (q (q (q (q (q (q (w 0x16e431d81e5023a 0x21e1aa80390c1a 0xec42fd84390a11 0x79419e83c9067e) (w 0xd5401c860d0b72 0x10c45f640af810e 0x18b42bc40cf819e 0x33c05740e98bd2)) (q (w 0x16e401c80e906aa 0x33e0e58746815f 0x1d8c39380730f31 0x52420b80cf049a) (w 0x22ac06e85a7010e 0xf545f6843d09b6 0x18340f285b901d2 0x11341aa80390bf6))) (q (q (w 0x18040034073815e 0x15403080730cd6 0x79407483d517da 0x2bc22688ab0c1a) (w 0x1e1aa85b90072 0x5640d88b6d0e4d 0xedc0318417019e 0x169c0438149000e)) (q (w 0x17ec26d88ab01ba 0xf545f6843d089a 0x18340f280e9015e 0x1e1aa85b90072) (w 0xe640587c702e9 0x129c0a480738e8e 0x1d644044087800e 0x20040ba8744815f)))) (q (q (q (w 0x400384950292 0x1c1fe8086800f 0x83c3678816800f 0xc341e54087840e) (w 0x1d540e380c2819f 0x30e29f81810f32 0xab2074c6890f45 0x4260be80e90892)) (q (w 0x54c0aa81a90ee5 0x11ac238851a8243 0x112c0be812101ba 0x1e8a0aac1250926) (w 0x49428685351086 0x1ce40df8be282c3 0x127438c41818212 0x10ac0c08755003a))) (q (q (w 0x1ce40be8793024a 0x5520c0c4930212 0x1ce40b0818109a6 0x4b409041558212) (w 0x22f2090c46b01ba 0x48426d84ff146e 0x124c225848b0c2a 0x1e8c0be81090e72)) (q (w 0x146a090c155054a 0xf4c0848739167a 0x112c09085330a5e 0x264c07441098926) (w 0x42608487970243 0x1e620aac20105b9 0x2d420b0c10907fa 0xc3cc41818c76))))) (q (q (q (q (w 0x6ae18681090333 0x6c6324883b0f45 0x1e5c29b81450719 0x6c45a341c182c2) (w 0x1e640bf86dd0382 0x45c24c8b510212 0x146c0b087970896 0x2b9442641b18356)) (q (w 0x22f4265860b0f46 0x6c451b8a450ce2 0x12641bc81170176 0x4243cc81ab0a36) (w 0x4260b087970896 0x4240b0c1750e71 0x1e62084c79d0f1e 0x1e520d5c68b096a))) (q (q (w 0x1ed20d8c10915e6 0x3a20e0c88314ba 0x72e0d887991056 0xc3407883ab0759) (w 0x89e084828c83eb 0xe5a126c26b11bd 0x89c0b986eb09a2 0x110c07087990186)) (q (w 0x1e5404087a10f2e 0x26f43d140c38212 0x1e8a113c5e30bda 0x9d647b866d1482) (w 0x5cc13a85db08b1 0x89c2c588f1051e 0x192c2ad81cb0a1a 0x9d6084879509d2)))) (q (q (q (w 0x26f2146c5ed0f45 0x23bc13f852d1192 0x1b7447b84c309e2 0x176c34485df0f46) (w 0x15bc0e5878f0f3a 0x9d43cc81090f2a 0x162c2c48385175a 0xea213ac64b0ab6)) (q (w 0x9d42b18565007a 0x192c2ad85890212 0xf44678518807b 0x192c2ad858b040e) (w 0xf41468223007b 0x179c4de403d8b46 0xa3601e879b04eb 0xa961a2841d073d))) (q (q (w 0x238a03ac0750655 0x1b1422383a706d6 0x1774231845b0f96 0xab62cb88f717d6) (w 0x13c4262898b0cf1 0xe4c35f8701055a 0xab632c83050622 0x245c51384030cc1)) (q (w 0x22f4278826f0587 0x19641568833066a 0x1e740d587a1051a 0x72c08487950f1e) (w 0xf120d5c03d0f36 0x582146c5250a5a 0x1e3c3ce8a3703a6 0x10e42ab81a90656)))))) (q (q (q (q (q (w 0x143428f87990936 0x6ae0d587930396 0xedc1dd88bf0639 0x18b430d85690062) (w 0x1dbc2dc835908a2 0x3054150807a8063 0x273c196804502ae 0x4940a287390366)) (q (w 0xcfc02083810912 0x1dbc3ce84530062 0x143408487950f1e 0x582018c3910396) (w 0x1163c7879d0286 0x63c16e82b305c5 0x29436e866309b2 0x143428c8203007e))) (q (q (w 0x43423883590396 0x1b64048812513c2 0x19245a6884d008a 0x1e8c25b81cb0a1a) (w 0xb7201fc0310356 0xcac17182ff0566 0x1f7428c82030226 0x12dc01f8755035a)) (q (w 0x19245a680450db2 0x1e8c018884d024a 0xc60e5850d0356 0x1ce408485150f29) (w 0xc4251849b0f32 0x55c0328a08807f 0x10c0778b270422 0x15043e583c50db6)))) (q (q (q (w 0x1e3c3ce8513007e 0x1e640e683910396 0x1e5425187390936 0x1e6201fc0310212) (w 0x72c018849b0a3a 0x1b9c48b4031807e 0x24bc495833504e2 0x1e3c3ce830d10ee)) (q (w 0x1e4c084879509d2 0x1160dd815c807f 0x13a43c7879d0a26 0x3e2032c1090f2a) (w 0x111c28a836b003e 0xa940ee83a708c6 0x13a41a286e7083a 0x165c01f8065003f))) (q (q (w 0x1e6c0e584e50f42 0x1e540188793007a 0x11ec0e5851d0212 0xf7a018c1ab0f46) (w 0xc43cb81cb01c2 0x1e6201ec1090f2a 0xf43d084e50d0e 0xf429587a2807b)) (q (w 0xc60e580310f2e 0x1e543c7879d0161 0x3a43c984650212 0x233c0248470807b) (w 0x7cc35b8474807f 0x182449586e710ee 0x138407b830d0bae 0x1243058ae28093))))) (q (q (q (w 0x4243ca830d0bae 0x1e643c9803109b6 0xf40cc4049807a 0x133c06886d880cb) (w 0x14141018bf9175a 0x168c1878569044e 0xf408480310d7a 0x156c02485190e72)) (q (w 0xdc1f7819280f7 0x25a406140918a0e 0x1ec2d1864b0c8e 0x43c03282ff0122) (w 0x124294871903a2 0x141c3cc84db0f26 0x1ce4084803d0062 0x144c28e804480cb))) (q (w 0x1e3c3ce801f00f7 0x4240d884db0f2a 0xc4032879b156a 0x13943d087930092) (w 0x1e741b2803d0f32 0x1e4c01e87990f1e 0xfc1090f2a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,794684),(2,1318972),(3,1745097),(5,1013422626637553797),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,68010268680586249578455185),(15,13423149096),(16,68009973514660070887989272),(17,468412297619251205),(21,139649050722388),(22,7674638256168252850309),(24,14765326376),(26,2109578594771852717361470510252036),(27,116561655931021),(28,15033171993),(29,73753035303672658330419349),(31,434183),(33,262471096758649569834780794900),(34,2150192940648667361843237532303426),(35,4564091872093458728512109260570781),(38,391859349217312793),(43,963871485595402292),(44,631425288912419899384035377314),(47,66497266479428222669914165),(51,22542136057863),(53,126457260597391),(54,74357239927539943622254739),(56,32644391735875251217203272),(57,15033630816),(58,368672),(61,262474724200276779218156224578),(64,2040039),(67,1148554252474720295),(70,200117357862965),(84,1121523864993734708),(85,9076798003793396162695),(86,3911092573786758971417),(87,1035951066040311833),(88,4686017988556959064130),(89,62871780364736985262334088),(91,57181517430825),(92,69826102698050),(93,990910129816936500),(94,62871743399174749788635270),(100,8191327264452173946921),(101,66527433515093),(102,57181517570055),(103,7248191508),(104,968358592548855860),(105,990910129817288852),(106,32038969464751920242696214),(107,15503909071),(108,1013428127148482695),(109,8523395679932775022742),(111,101553347930352102320373776),(112,123703179010133),(113,123615801299341883471872004),(115,184665178854596613),(117,47834460299289),(118,8117288054694178029600),(122,434217),(125,2150165698411241641351949769031684),(126,127008694264009),(127,614083246664664680362432167989),(129,84122639949876),(131,477405752508727300),(132,14295564328),(133,117107988783156),(135,86321931657268),(139,117108257234996),(140,123154966773793),(142,117108525670452),(143,1044952223887433780),(144,123706333126696),(145,35893435875760034625076810092987433105),(147,15089819498399343575065),(149,8523259949),(151,8781663611061588770958),(153,7248240693),(158,12685009052),(160,1335320),(164,14295834777),(166,8187912261),(168,8264825944944012353545),(170,9002857882568352759860),(173,2150175607069564678944540112306220),(181,14647097636781151133702),(185,127549859078197),(186,7114080281),(189,9039904516195933970589),(190,123709488275657),(191,9002997515050206601364),(192,972894631594926228),(193,136901614076057),(194,134156258173124),(195,3136216726102398369804),(196,8264843990133075779605),(197,120960709206217),(202,1008927827197304988),(206,4501275802401721557015),(209,9408852910117939150934),(210,7969930299079226761349),(211,8523620444),(222,534855084593248318369779728436),(224,2150145891370613264440178894028844),(226,69826371182633),(228,15503564852),(237,126455515504777),(238,794653),(239,5838905369),(240,123705259704344),(241,14295523389),(242,14295834787),(244,134155989524643),(246,136903559741526),(247,2662693),(249,1315075283132653572),(250,127549053509657),(251,95119098552372),(253,92919806599220),(254,11342749748),(256,11611185204),(257,11074052148),(258,774711505958502453),(261,3837359658831538552840),(262,65894427121817113412665477),(265,57181517258799),(267,262474118076930293647676858374),(271,70125704383946569150660660),(272,126455112851590),(273,1958015),(276,1035947774888738918),(277,1013428127953821748),(282,9408956492909435781240),(283,8523368657784918974599),(284,9408969982263881269300),(285,117658012811350),(286,631424986976031819071848169606),(287,4706053881015717916507464719810692),(294,32988906004525),(296,4706091024053079385222146354610201),(299,1769972931565568044),(301,5172559208745083154613084496306308),(302,7248502869),(303,2080959),(304,1819512527466602528),(305,14610042008051426590736),(306,6174498869),(307,102266259734690),(308,14832099425),(310,490931946432856068),(311,999469),(313,1148538315999994006),(314,8523669551),(315,2150175606163313076630331983208480),(316,32040113270984077713154073),(318,123155503292440),(321,3557179428),(324,117658213859389),(325,204808),(326,15053115179580162408514),(329,53332018831392),(330,16040190086),(340,102266460979345),(344,9076770979995400216723),(350,12550823988),(351,12013690932),(352,74357940935334443680751763),(353,2576135922632365863268659201687596),(356,262472305979648617592566333456),(359,103916265316404),(360,101715899752500),(362,846777896022474804),(363,9002857885867223318580),(364,9002857885867223187508),(365,9002839868169239298100),(366,9002857882567748780084),(367,963886877013450836),(372,101716168220724),(373,136901614182452),(374,136901614051380),(376,9371959417022582866041),(378,434208),(380,4381532850872712662539311218983007),(381,76775866442615785679896731),(382,74357940935343789932167343),(385,8301998720048258031644),(395,8560329651540451844118),(396,103916399468596),(397,103915459944500),(398,8043748802220925706402),(400,12819316903),(401,68010121097625910757654649),(402,40878426359450087458611458900663386260),(408,80273342496835),(409,490925348289355796),(410,6376087612),(411,262471096758649569837196713990),(412,2150187976193165593699170983927814),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(420,8265109703064537825376),(421,1459208065542299652),(422,53331616145440),(425,4021755042524284944400),(427,116558702321757),(432,954875284611965060),(434,3911146639524423548953),(436,851275997957562420),(438,56630687637529),(439,134155922415817),(440,876597),(441,1112492474402897972),(442,74659729605326637284753460),(443,77078097834465200302645448),(444,604180029024783579567373393972),(446,67073766473773),(449,1013428677710028948),(453,7248191539),(457,224857241919534),(458,436895898267099168),(462,702645114753835061),(466,116558702215229),(471,1013431426018943123),(474,127008023060646),(478,50033618231368),(479,9076843046387410395302),(480,6510051357),(482,15053020595190753755202),(484,923326993851793540),(485,59377654865940),(486,14966317094),(487,932334193106534532),(490,986377388634980484),(491,119860593524899),(493,127558516842548),(494,468425493705203782),(496,477434892520013849),(497,7969952819276588228761),(499,434196),(500,1368151),(504,14227767321),(506,5151984607508616071993987365961800),(507,7933059331129169125523),(510,794711),(511,8523472967),(515,7969952822025635733657),(517,4464440867097980248089),(518,9150598491985956544632),(520,40878264097695863098152565068404097049),(521,9076798001594171441305),(522,9408852906269715611783),(527,53331481591825),(530,14647043593584213434388),(535,103910359081028),(539,7563957791725995524232),(546,32039928803546089866297350),(556,8781713155605829156916),(568,434198),(571,11275567144),(572,544992184458616854),(574,1112490274037334068),(575,1040449724912705683),(578,10537345173),(580,999917878962077846),(583,1013428127551529110),(598,14966317178),(603,11275534376),(605,69827176030247),(606,972894631258988692),(611,52232909922324),(612,69825834008629),(614,114905475416096),(618,123708548259973),(619,972894631258988697),(622,53332421550112),(625,116556286443604),(627,491537),(630,959348643239198744),(634,2211045119104011747347490360803356),(635,9150598488138068492316),(638,134155586871497),(645,1044942876696084540),(647,981897982155915325),(648,1144050659156230229),(650,53332018855961),(652,2007092),(653,16443416628),(657,995412629462950021),(660,53332488560657),(667,968391031027605556),(680,74357239909522245437104278),(681,491545),(682,1022420481855488052),(684,14610298739071461736514),(686,1022418281489924148),(687,7748474768760792842387),(688,17047683169),(691,129757942939812),(693,571993587560425658023180025988),(694,828755250102034484),(696,4685945929314257789010),(697,434193),(699,8117535783463230349364),(701,4058752127208774099017),(702,544994385696464934),(706,9371959420870940672028),(707,7859141735599247138868),(710,7748326147773932134452),(713,129757943079075),(719,968391031362986036),(722,9187523500929902125108),(725,65289927187891973176582196),(726,7859209280796557885492),(727,702645110458195989),(728,55617007907890002828402740),(740,8560302678878136615108),(743,69823546729544850930417811),(746,8744801644812623724740),(748,69824827506767),(757,572015433637969980),(760,6510313559),(761,8523620377),(762,532373459644927459483718492212),(763,1013430326977044532),(764,5756068781163868618805),(765,8117540287063797563444),(769,572014334193623081),(770,8117526774614708133940),(774,972894630654926900),(782,7895895596213285339188),(783,73752592536779443454320692),(787,7933005276386017091719),(788,631423777755100336306609701014),(793,1148541614467260563),(795,46733271146501),(796,8523096087),(798,9002853371271070253108),(799,73753035168549273930465332),(800,9408839394920943370390),(801,1148536116775346377),(807,117108927897625),(808,616561847453757594453954560153),(809,972895730300797055),(811,4990007617582904262690735348285575),(813,14647097636780345860113),(814,884795),(818,4685936907269716787244),(819,9224480049370997866674),(827,572024229798355023),(831,3020103697),(838,2150175606767148711559750597574688),(839,544992182982221832),(840,1751936540138848260),(841,5839044630),(842,1787965337157812228),(843,1121526065158439108),(844,1751958533056086060),(845,1823994134176776196),(846,1842008532686258180),(848,19949489871648497254678534),(850,8265100695865148883040),(851,4899151889),(852,6510215197),(856,3219749),(857,136354542370936),(858,712723),(860,549710364621833915466157047953),(861,14352044320389790793794),(863,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(868,393245),(871,17114652838),(872,549711271869839665271319838870),(875,14942340130748496445506),(876,756685010740740136),(877,14610298737421724516418),(878,981897982156013608),(879,1121517267924459668),(880,3837283095438514528281),(882,3318097),(884,80273342496875),(886,17046929534),(887,900800198816596040),(888,954843394345042004),(889,1143994578694602878),(891,963850593599782998),(892,123314344693284656625762348),(895,65287897924442826694860933),(897,1765472083670319150),(899,1035908187637710950),(900,8302012232496072245382),(902,684627416702812184),(903,1008886589873487968),(907,657604719426961424),(917,88255421988844984502124548),(918,68010268698602296885616785),(926,129757875970212),(927,1044952222478098492),(934,262463237744544753136515039236),(937,1040455222470844551),(940,6912548889),(947,4095636594410358423596),(948,68010121102126211715899494),(952,6510272597),(954,1176501089039917271056484411686916),(955,67625804152854),(961,2150158271677774314972788484948017),(968,1117012568181407864),(975,6509895697),(996,4026966036),(1004,1116972980930379896),(1012,6107603004),(1034,3911101603527679746068),(1040,262471398990104473494356344876),(1043,463922444504809545),(1044,382835107532316694),(1045,1040478),(1047,59379802611780),(1048,8523538457),(1049,8523710524),(1050,9408812373322977894598),(1051,468430990793293846),(1053,1040481),(1056,1007638),(1058,6308945942),(1059,434212),(1060,712757),(1062,9408839395470833500310),(1064,88517196365916),(1071,833250051756556328),(1072,977365238222061640),(1076,9187469458837173674137),(1078,1148555905367113890),(1080,8191327264457543041159),(1081,140203236450505),(1085,3557064724),(1089,262470492037476332793191841836),(1093,7933005284632488460420),(1097,977365239832690760),(1099,7969952819276588228755),(1103,7969714099905477402633),(1105,46733808001044),(1108,1121531561642492073),(1110,29),(1111,64987179116064012466552977),(1114,69823657410009289765077124),(1115,8523579445),(1116,10470227992),(1118,8523579452),(1120,136354542321751),(1121,7674552683927042113669),(1122,8560262140434176311432),(1123,6510329948),(1125,604184865207614306664413732902),(1126,136899399237656),(1127,434214),(1128,794672),(1130,53331481927712),(1132,75264118773201901591314632),(1133,53332488708128),(1134,95668719894569),(1135,4026966052),(1136,572013784035156009),(1138,13825794191),(1139,8264843959346146222100),(1140,13758963876),(1141,15905800284),(1142,6510313552),(1147,8523710556),(1149,50583239688243),(1150,53332622876704),(1153,83015275585544),(1155,794677),(1157,69825498677280),(1159,1237030),(1160,74357940935341591244529842),(1161,50583239565337),(1163,32947139699609123953328172),(1164,81919790981188),(1165,9002984003701568995476),(1166,1148541061422694496),(1168,5704687641),(1171,60480119693350),(1172,59379802611732),(1174,9371594577066536345673),(1176,50583239688252),(1177,382843355278901268),(1180,311321),(1182,1368089),(1184,122602056810528),(1185,6510051353),(1186,12684369945),(1188,139652338819167),(1189,9187586561773334503608),(1190,463918595274252313),(1191,1044959372659425413),(1193,8781695128561727701157),(1194,67075913981981),(1195,2147688456),(1196,468396903785209861),(1197,1368117),(1208,3959857188),(1209,1121523864994226360),(1215,123314344747336098625716290),(1216,47834460299284),(1218,7563957791726800871560),(1221,314470321470415540720478142508),(1222,483366),(1223,7969822193993922060423),(1224,1237045),(1225,1040471),(1227,468400752277233669),(1229,1035937873579024425),(1231,126455716831366),(1232,9076843046387410083975),(1233,712742),(1242,434205),(1246,1040494),(1247,126454307012669),(1249,382843355748802580),(1251,74357719601440902302277839),(1252,204819),(1258,2147688468),(1259,6912647209),(1261,15717068780757343856017412),(1262,8302034753247350743200),(1268,328785314934104086),(1269,17114652870),(1270,53332018855968),(1272,876636),(1274,1013398437112283152),(1280,50583239442452),(1285,1040453574143418569),(1287,6107603012),(1289,6174416941),(1290,753723),(1295,8523595835),(1297,1148544913740849353),(1299,4021867631414518071340),(1300,207993875794555024665588318212),(1301,108312969494662),(1302,328785314934104084),(1303,483360),(1305,7248511027),(1306,1819512527668027438),(1308,1148555359436914878),(1309,1117007620042850320),(1315,139653009899607),(1316,9150490359409638965264),(1318,1819512527466668073),(1321,2576128491365168170659189658861612),(1326,262471398990104467996261335084),(1327,8188076061),(1330,53332622442525),(1337,8560262138234951311495),(1340,25390246427791075900964868),(1345,66498484090639526938181777),(1349,136349643374625),(1352,6912622639),(1359,1148538315999994054),(1361,8188166197),(1362,972894631594852500),(1363,8523620439),(1368,4990042280206309504225034221305990),(1371,972891882211803272),(1373,262470492295739760873408970758),(1374,47834460635161),(1375,135805256892580),(1378,134156258173092),(1379,9076770979996407218326),(1380,53332018757692),(1383,136903627710648),(1388,6174384160),(1389,53332622778385),(1391,8302034750497363271830),(1393,50581092057133),(1397,9187469459386929922181),(1400,127007486189734),(1401,6510329941),(1402,6510256195),(1403,6509994009),(1408,9150490368207477612664),(1409,69824693108765),(1410,9076798002144061571125),(1412,335889),(1413,1548320),(1415,8301827550826086908040),(1416,8117540287063193264261),(1418,1108012517094449353),(1419,8523522077),(1428,8523579421),(1429,53332153114644),(1434,122606351818844),(1438,434201),(1442,139644487000149),(1443,9076770979996205965462),(1446,9076798002144061571207),(1448,9002984002601856114836),(1449,9408879927867479834831),(1453,617050326306177060),(1456,9371914347487110922366),(1459,67075914219597),(1460,1008892084880678937),(1462,85771571437601),(1463,74959046177398833338679416),(1464,26296571781038489540403204),(1465,9408852905719624155286),(1467,999917878961578119),(1468,5030572427419076916943468037718136),(1469,119861063303365),(1470,85772108308513),(1471,53332622811168),(1472,977398225181523992),(1479,1008926177124515936),(1481,6510329885),(1483,6912647215),(1484,67103352950413652806238343),(1490,127007083225174),(1494,9076870068535266394247),(1495,9150485859658302169097),(1498,9076901588234025877654),(1499,8486511133005321936967),(1505,7858997604460735463448),(1507,65289669010057028514816145),(1511,25388807397082652290990086),(1513,69825498636313),(1517,1450037),(1518,1315075283132653589),(1521,262173),(1523,8486403077402872586264),(1524,69520614010084332227272737),(1525,200118431686700),(1530,3837251568588701106181),(1531,15944596504584),(1533,40878466961410820707698436323297886343),(1534,25388475337674377253666820),(1540,40878264097695863098152565067800059912),(1545,67103352950434543460040838),(1548,17114652807),(1554,609133602681357510002217107588),(1557,6509994013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577582 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a201ec16b0889 0x245c03840498b7a 0x15141498ad90a26 0x136c3c7879d07f6) (w 0x1e5400f83910062 0xc426d88c70212 0x19601884db11da 0xb72038c59502e5)) (q (w 0x4843cc40919232 0x13e436e40a580ca 0x1943cc80310a02 0x3a626d88bc8187) (w 0x123c0a181a50db1 0x13e4061831d084e 0x12dc06c84770a02 0x1e6405287970936))) (q (q (w 0x1dbc018801f00ca 0xc606e82dc803f 0x1963c880810451 0xd82052c52f0f21) (w 0x10244e340c38406 0x415a86a081f3 0x1fac44988708213 0x233a086c14508e6)) (q (w 0xb0c33d41138976 0x5760dc85488243 0x56a017c02f1235 0x24a20adc68d069a) (w 0x4c4348416189d2 0x7f400f41318252 0x64e124801e831f 0x6662ce856d003d)))) (q (q (q (w 0xb620d2c597016d 0x1fea0d5c6190c5e 0x18c416c41b19076 0xafc16d41cb8c36) (w 0x2e942b541fd8206 0x189c2d587d88423 0x5143ec42278946 0x72c24642298286)) (q (w 0x72e0a2816d00aa 0x1fac0e784210a8d 0x2ddc042872f0a1a 0x2cd4244408580fa) (w 0x73e0a2808502d2 0x144c36b8a2f04c1 0x1e441ec88510a3a 0x206c00081cf070e))) (q (q (w 0x19240e5885f04e6 0x51404281690352 0x73e2868af2810b 0x2132042c0850475) (w 0x146c2258b51046a 0x7ac151822e8493 0xb742cd820f0e5e 0x186c318881703ae)) (q (w 0x105445a810d1732 0x240a581410a6a 0x19240e5885f028a 0x203c27480848013) (w 0x51412487f90012 0x3cc07140098476 0x2fc189809d030e 0x1cbc0e882a90ed6))))) (q (q (q (q (w 0x153429483c5082e 0x13a440d8001072a 0x124402a805b02ce 0x146416c8631057a) (w 0x9da020c1450082 0x217c274881b0376 0x2bcc28e85130082 0x19240a581410376)) (q (w 0x203c24c87f9039e 0x8ec0048893093e 0x106454801e8013 0x15623980e10a21) (w 0x7a02dc083003d 0x91400f40838b7e 0x11cc23f8210810b 0x100c3b3409d8946))) (q (q (w 0x3ce0128bfc81c7 0x1d1a086c471007e 0x1d1a0c3c1bb0366 0x1c8a0e5cb7d16d2) (w 0x73e392872f01c2 0x462108c1bb0e1d 0x6fc3a741198376 0x10f45e341bf8ed6)) (q (w 0x14bc29983d6848b 0x124c1ad8c130493 0x1a2c3c442618296 0x176c28c856484ef) (w 0x1992150c8f71226 0x1cb451787170cfe 0x13c42ab801b0352 0x1bcc15084db09e6)))) (q (q (q (w 0xd442dc82490d12 0x10e40a087070de2 0xd045d2817d0936 0x11cc19d8a2b0662) (w 0x176c0f188328037 0x6c19d83610b26 0x1bc40fa85188493 0x1bcc124835b03d2)) (q (w 0xcec0a086890676 0x102c1b1826083d3 0x5042dd801f0686 0x1a2c3ec833b03d2) (w 0x1562124c01b0dde 0xdac19b82c90cb6 0xf6437083a307f2 0x1e412486f106c2))) (q (q (w 0x168c00f81410e0e 0x1ba40f485950b76 0x14fc19d83430662 0x102a00dc01b0dde) (w 0x7c0a0870706ce 0x16dc2dd85a30fb2 0x78c39f833b0686 0x1bdc19d81e50dde)) (q (w 0x1a243c541e38036 0x9da0f1c33b03c6 0x1bdc0f186f101c2 0x50200dc33b0036) (w 0xbfc01841e38c9e 0xc62748ac908c6 0xc423180f10281 0x2b220f2c1e709d2)))))) (q (q (q (q (q (w 0x1bc40f28519061a 0x6c3878a2b0686 0x6c38781e30676 0x171400f401b8676) (w 0x68e29a81a283c7 0x1bfa0f2c08111b1 0x46c10641e783a2 0x7a628d861e8237)) (q (w 0x289a106c64906ed 0x146431f42498b96 0x9de0d9832c84c3 0xde2150c01b0be9) (w 0x172c48b42a58a36 0xb0e27482c8855b 0x7a091c1d10245 0xaac00f42c985de))) (q (q (w 0x7de0fb801e8557 0x7a166c5c7003d 0x16a400f42d38b76 0xb962da801e85b3) (w 0x7a157c2af003d 0x25400f42a7854e 0x26604c801e812b 0x7a04dc09b003d)) (q (w 0x22c00f408f811e 0x1fe03f801e8117 0x7a0fdc1fb003d 0x86c00f42198432) (w 0x87610e801e8437 0x7a0fcc1f9003d 0x24c00f41ff83fe 0xba6174801e8127)))) (q (q (q (w 0x7a175c2eb003d 0x91c00f42418482 0x7e121801e848f 0x812110c2250441) (w 0x8941794205844a 0xcb406a832a844b 0xcf4487848c81ab 0x49417c4243867e)) (q (w 0x90a177c2e71056 0xf3c17786f30c92 0x1bca121c707041e 0x2bcc3878b731056) (w 0x1c32177c33f067a 0xe5403d42f39272 0x2e3c2748af30422 0x1ba410782f3093e))) (q (q (w 0xf3c1ea83c90662 0x1bc412186ef0e0e 0x16542dc82d30b46 0xc3e26f88da85f3) (w 0xcde2d189d70e0d 0x14dc179433b85a6 0x1c1c17c820f0676 0xbce00d82d30b46)) (q (w 0x15a217cc49b0b91 0x175219dc519031e 0x1ec2a443458942 0x1c1c2a6841d00f7) (w 0x1ba40d386f313d6 0xa840dd833d0662 0x2dcc384848686bb 0x68e23986490346))))) (q (q (q (q (w 0x143c11580b10de1 0x1f640d186f31066 0x1ba41ae870f0d16 0xf2419f833d0662) (w 0x158c2ed83cf07aa 0xbcc1a0801b0a32 0x81613d82048163 0x9ee31a86970ad2)) (q (w 0x8162b482050ac5 0x7d4387849f0e19 0xe442b7824302e6 0x2c4102863b0de2) (w 0x7d61a0801b05e6 0x88e2c482230de5 0x18540fa870713d6 0x6c1a080b1040a))) (q (q (w 0x2b7a058c2f3067a 0x2cf4238870d024a 0x20ec415870f0a1a 0x6c179833b067a) (w 0x1bc20fac0b10682 0xcec19e841302e6 0x90e1a0801b05e6 0x126424082ef0de1)) (q (w 0x264424642ef8a1a 0xcec324824305de 0x68c5c783410036 0xf5419f82f30162) (w 0x1c1c2cb83c9079e 0x34a121c33d13d6 0x143406e854909b6 0x6d424886f113aa)))) (q (q (q (w 0x90c386814706ca 0xcc437481a3171e 0xf541e4833f0036 0x51e19e8649079e) (w 0x1b6c23780dd0849 0x15245bf84db09be 0x1934260863b069a 0x90e0da853f0722)) (q (w 0x1ba412186850fb1 0x90e386801b0662 0x20a406e8aa50de1 0x90c246812502a6) (w 0xcec19e8649067e 0x6d41a0801b05e6 0x51c37941538e1a 0x1bc2121c1f5028f))) (q (q (w 0x12440f281251052 0x19141e7833f067a 0x14340a9853c83cb 0x6d412187d903ca) (w 0xe441e783d50e1a 0x6c179833b0a7e 0xb2432a41538682 0x90e31a8645094a)) (q (w 0x90c3ec883b028d 0x2c40a9414785e6 0x167459e833a82a7 0xbcc00d834102a6) (w 0x192c11142c98e1a 0x1bca111c34113d6 0x1c1c2cb81f50346 0xf2419f833d0446))))))) (q (q (q (q (q (q (w 0x167405841a385e6 0x68e0d1870e83eb 0xf845c742238592 0x1bbc00382f90de2) (w 0x6c19886e90446 0xf3c1ea83c9067a 0x14f2111c70d05e6 0x166c19d81e50d0a)) (q (w 0x1943868153036a 0xf3c1ea868b171e 0x1a5c1a286ef0792 0xcf417987d90682) (w 0x9ec12140658036 0xd043ec80650152 0x1332032c2f30036 0x2e3c108823f0542))) (q (q (w 0x2c437782f90946 0xf541e4833d0036 0x19411182f3079e 0x288c05c86f28163) (w 0x1bbc3b48707171e 0x1ba4058859d0b32 0xf541e483410662 0x572058c065079e)) (q (w 0x309427487170a1a 0xbe42518b8f048a 0xf541e4833d0036 0x19411182f3079e) (w 0x54e31d86f10c2a 0x8140a981f50ddd 0xbcc00d83410162 0x51c0d140b180ca)))) (q (q (q (w 0x51e05880650446 0x54e251809b076d 0x88c05881470dde 0xcf400d82f300ca) (w 0xb4c31d856880cb 0x7ac423818e8163 0x176c1c58282828f 0xb4c058856303d6)) (q (w 0x2c61a0801b0c76 0x8120aec14b0281 0xd0400d863b066e 0xa3c46e40b18162) (w 0x14dc2f886f68347 0x12ac302870f09b6 0x52c0a0833f08da 0x6c05881170a36))) (q (q (w 0x7d6169833a83cb 0x1bca102c3410036 0x1c1c2ed89eb11ee 0x13a42ca85990ac6) (w 0xc8c37b870f0196 0xf3c102851900ca 0x50419e83c907aa 0x1bc40a583410036)) (q (w 0x1c4065420583ca 0x79437880650dee 0xc8a102c15d040a 0xf3c102870f00ca) (w 0x7940ae83c907aa 0x1a140d386f280cb 0xf2432886f109d2 0x5041ea801b067e))))) (q (q (q (q (w 0x1f64345870f0296 0x2484378406580ca 0x2c6032870d0162 0x4b403281570e19) (w 0x7d20f2c0650e1a 0x1c341a0801b00f2 0x7d60f280b100ca 0x1bbc21c849b156d)) (q (w 0x794031801b03ea 0x1940d9870c8037 0xcc40ba401b8036 0x796032870d0dd2) (w 0x10da0fac51b05b9 0x2044094205855e 0xa9c13342119036 0x224c36842238556))) (q (q (w 0xf1c23987890fd6 0x78c1dc423f87a2 0x14cc05242458136 0x177c1ad8566814b) (w 0x31402780c084f7 0xa0e15981f4809f 0xadc4b88bdd058d 0x95e3588257060e)) (q (w 0x96a147c5231621 0x190c1478a9f09f6 0xa860bb855e84b7 0x5fc51c817b0641) (w 0x83427d85390cc6 0x165c41b417b8222 0x2d4c1b181251012 0x5ec5c78835168e)))) (q (q (q (w 0x192422587e3040e 0xaae17f82d482f7 0xbd419582e903f6 0x230c2cb80b70232) (w 0x101420783491012 0x20d45a38b5306c6 0x444324844b0fc6 0xb263f887470ffa)) (q (w 0xb245c786cf0419 0x1fc43a387fd02f6 0x1ff4088844b0302 0x90a088c7f10e8e) (w 0x22b43b1417b8106 0x90e1af85368303 0xeec47283f3017d 0xf1c0f182af048e))) (q (q (w 0xabc0c940bf8866 0xbbe5588ac68593 0xb642ad81ff129d 0xbe600387e285e7) (w 0xc861a885b91189 0x1692198c3cd0191 0x63c16d4337831e 0xbbe22582ee8677)) (q (w 0xcea017c033005d 0xce28d82e9057e 0x21219bc083066d 0x291a19dc193133e) (w 0x239c3f8433d8d0a 0xcfe06e8117021e 0xa6014802710f5 0x794423833f0331)))))) (q (q (q (q (q (w 0x26c04781eb0fc6 0x203c123824100b6 0x24720ccc595067a 0x7c04d87e30b2e) (w 0x664174884703d6 0x204419e880f0b2a 0xd9c01a41999326 0x31c3678809019a)) (q (w 0x26c04787e303ca 0x1f1c00f806300b6 0x66406589931022 0x211c1f3802503d6) (w 0xb4c19e880f05d2 0x7944238032806b 0x16c04781eb0d4a 0xd416982470482))) (q (q (w 0x203c0cc80cb0fe2 0xcb201ac3e9067a 0xd415782990232 0x6660d0832a806b) (w 0x24720d0c98d1499 0x268c123c207041e 0xd601a89931022 0xb22166c2cd1295)) (q (w 0x7dc0c9408b8116 0x14e10c805304ce 0x6d4164c07912ad 0xcfe00387ec867b) (w 0x86e16c821b077d 0x1a3a1a0c20f124d 0x159a03bc0770546 0x7921a2c2d3031e)))) (q (q (q (w 0x18cc1a4c4d501b2 0x2dec2ef834486a3 0x14e029824086b7 0x6400a800f03c9) (w 0x7e42f0873c801f 0x6601a87fc802b 0x356000812d01a9 0x7e615780950325)) (q (w 0x84c3b2818f0b61 0x1be4361827f065a 0xcac18982e90002 0x152450a89f107f6) (w 0x13a41498ad90a9a 0x5760dd815d05ea 0x98416a8343085d 0xd7617482d3031e))) (q (q (w 0xd162ed83430689 0xd7406e816108c6 0x5742ca84e902e6 0x5ce0c382f482bb) (w 0xd1412e435d82ba 0x27c43a48045141e 0x49c37c434589d2 0xa4c4f88001068a)) (q (w 0x15342a483fb15b2 0x3bc136412789d2 0x1140218a0f04ba 0xfec09387e50e82) (w 0xa4c56c854d0a92 0x61c27489f10002 0xd4a021c15d06ba 0xacc51980310736))))) (q (q (q (q (w 0xcb414e828105c2 0x15341fd86f90d86 0x2bd42a4829315b2 0xc627489f1142a) (w 0x1c40c7851917d2 0x792021c15d0086 0xa9c0298193011e 0xb4c08785b10c7a)) (q (w 0x63c174851903fa 0x1c61d2832a808b 0x241c0dd877d008a 0xff43f740ef8086) (w 0x7343fa80d4824f 0x10e02180ef0e86 0xc3446782150211 0x602077c3e701ca))) (q (q (w 0x3bc084c781008a 0x10c3f880731012 0x5760d980d48087 0x10a136c2e900ad) (w 0x15cc13140438d12 0xca401f826b02d6 0x1dd20b5c847061a 0x9dc129806f00d2)) (q (w 0x40ba828b0d4e 0x4c00d40699392 0x20da00dc017001a 0x1be1b5813b042a) (w 0x2024548816b07cd 0x5ae15a8001120e 0x5aa10acb3d0e8d 0x7bc0f9416b8d12)))) (q (q (q (w 0x270c27882710696 0x244c06786370596 0x3fa067c0f1061a 0x163268991000a) (w 0x37400289430e85 0x1fc418682b5058e 0x16344816b0086 0x241c00c80cf0e8d)) (q (w 0x1a2400280430722 0x1d7c0e38070819f 0x33c42487ee80e3 0x7ec0f24005800a) (w 0xba40a281430676 0x3c60ae8746819f 0x5841fd84c70559 0xa4c2a4854d15b2))) (q (q (w 0x5bc0b681a901ba 0x26c25182e9019e 0x1ea07fc4e90002 0x13a44f880010526) (w 0x78c07f8749030e 0x1ee27489f102ba 0x128c17480cf02dd 0x42407840ff8136)) (q (w 0x10c03d80f19016 0x32c136407b800a 0x5ae400815c82c3 0x140b087450196) (w 0x11a03dc07b0196 0x1cb40ea83b909f2 0x126c00d843b0132 0xd0c31780908037)))))))) (q (q (q (q (q (q (q (w 0x11e28c85670aca 0x1a2403d40918bb6 0x43c067816c80f7 0x58604d84a305d2) (w 0x14640b7c1870061 0x16540b08747031e 0x586002804300f6 0x10f405f831d0489)) (q (w 0x3fc067827303b2 0x2fe04d84a305d2 0x2fc0e58be30e65 0x50403d859502c2) (w 0x3c205fc0050086 0x61c0c785190062 0x2fc002807b0296 0x3400981e4817f))) (q (q (w 0x1a2405f400d802e 0x24c41a1850a8027 0x1d1a05fc313002f 0x63c28c804502de) (w 0x73401840cf801a 0x1464067803901e3 0x33e03d8005031e 0xaf416b82ff002d)) (q (w 0xba40c983570446 0x63c006809b0032 0xc43a340ff8a32 0x1ff40c488148063) (w 0x72c01880f11016 0x16540c7851901fe 0x1402180cf0002 0x82018c01300f6)))) (q (q (q (w 0x20043e1826d02ea 0x10c009803101c2 0x5d43a14013800a 0x1fc402280708063) (w 0x1ee009877d000a 0x18604280610675 0x10e42598245031e 0x10c04d81e300f6)) (q (w 0x1d0a002c00505d2 0x16009800507e2 0xa52009c2ff0121 0x23942c5858f0712) (w 0xfc03a83388087 0x6ec46880030502 0x643a3407b919e 0x54c1ac809c8123))) (q (q (w 0x8741bf82e50136 0x256c367409d876a 0xd0c41740cf800a 0x14642b285690bb6) (w 0xb6a078c55b031e 0x86c01d8267057a 0x156c0e4818f0a32 0xb5a07fc2d9001a)) (q (w 0xb640784141857a 0x5d43a340f189d2 0x1406780f082a7 0x81c49c874681e3) (w 0x1406786cf0212 0x112078c68901e2 0x1fd4018800d019e 0x1a243f880710f7e))))) (q (q (q (q (w 0x744541403181e2 0x3c65da82dc819f 0x42628c831b02a9 0x24420aac5550075) (w 0x111c3094161857a 0x23540ad416f8576 0x53c357872a8313 0x19ca098c9590262)) (q (w 0x53e2748ac917d6 0x8e011899708c5 0x2420e3c247045d 0x21cc1b187fd157a) (w 0x167440487e313d6 0x18a20e5c0310b32 0xb9c2f18363024a 0x19241078341016e))) (q (q (w 0xb5c087822483ab 0x18ac0e381eb05ba 0x7544048a390c2e 0xbfc32688d10ec6) (w 0xc41948313061a 0x276c3a68a00838f 0x8c083813b026e 0x1d8c08780cf09b6)) (q (w 0x3c0a588d11016 0x14ec29c81870232 0xc341898305038e 0xc4196832905fe) (w 0x30640d140238002 0x7ac07840cf8d9e 0x8bc1b181250566 0x83c05b82e705c2)))) (q (q (q (w 0xb9c087815081e3 0x3c6347820f01e2 0x192407880cf1011 0xc3417f832d0046) (w 0xc419483130ec6 0x8e011868111a2 0x32c01188d10ff9 0x8c18883288047)) (q (w 0x2d9c12440238d12 0x23440e540f19466 0x1be2011c6890046 0xa4c2a680df0832) (w 0x1b9437d814f064e 0x285436086990d86 0xa8c14d8af509d2 0x13a450989f101bf))) (q (q (w 0x4660188023020f 0x182c30882b901e1 0xb8420082b914ba 0x202c0008341016e) (w 0x202414f8213041e 0x3c601880230232 0x204c2748a1301bd 0x72c01880230b32)) (q (w 0x3d4018402381e2 0x198c29c8a3881bf 0x33c22c85df001e 0x37c078c5ed01ae) (w 0xc406581190ffa 0x4640e540238046 0xcba011c6890046 0x62206fc29f0622)))))) (q (q (q (q (q (w 0x23440dd81198536 0xae435c826f0fbe 0xb8439181250c16 0x1fd4006879f05ce) (w 0xc4038820f0f7e 0x24e43a140718046 0xc4107802300e2 0xae40ad842280e3)) (q (w 0x152c5bf86e50802 0x6841a080b705c2 0x6ec151829b053e 0x1fd4038850d11a2) (w 0xc410780230f7e 0x49c01187f30fe2 0x1fc2038c0230fe2 0x4620a7c023120e))) (q (q (w 0x6ec4688a2f01be 0x8c07887ee81bf 0xff40a7803100e2 0x1c634480230fe2) (w 0x16743ef8873024d 0xc403885990fe6 0x8c34487f10046 0xe6448186408047)) (q (w 0x2dec2bb403186c6 0x192424c8b0480e3 0x5cc08cc0230896 0x6440178170824f) (w 0xfbc28481bd03ca 0xba41068b4d0066 0x126429b80bb022e 0xbe28d844b0c92)))) (q (q (q (w 0x28bc03a82130311 0xd6c007414f91a2 0x61c3a5814e82a3 0xbc3a0874917ce) (w 0x49e0118001024e 0xbc08889b50ec5 0x115c09387470932 0x7a017c4730046)) (q (w 0x2fd2093c18f05a6 0x5646048a290062 0x112c324845702ae 0x1a43f3414f8046) (w 0x574034c255049e 0x90c032402f805e 0x78c0ff81928313 0x28c10240938126))) (q (q (w 0x222c44b831c8323 0x190c24a828f04b6 0x1c01741a3801a 0xdc403d402f8046) (w 0x4643a341bd8ade 0x40de880b02ea 0x4341f34119805e 0x5c2086c84703ba)) (q (w 0x5fc047808b03b2 0xcc00780651456 0x45c1748b5316a2 0x112c24c82370a6e) (w 0x199a045c2d90a36 0x9fc4368267057a 0x112c324832b0726 0xa0c1704171801a))))) (q (q (q (q (w 0x56c0b8828103ee 0x1d417f811d078a 0x1ccc1a6830f11aa 0x6ec4688003145e) (w 0x22c3a58741115a 0x352001c0231416 0x400181b500d2 0x8c08c802f1416)) (q (w 0xc40581528007 0xbc08c80010116 0x432001c6890046 0xa017c02308ae) (w 0x39c53c406981ea 0xc4094814f0816 0x10444f4820b00ce 0x8c22584570c92))) (q (q (w 0xc60da800300f2 0x126415289f101bd 0xc03480230896 0x19c3a580de80cf) (w 0x167401880030002 0xc600080690006 0x122c5a681430311 0x8c22586490932)) (q (w 0x1d63f3815c80cf 0xc403480670e82 0x2022018c023000e 0x49423c800f16a6) (w 0x2d440c0836309f6 0x104c05d81170916 0xc22586490932 0xc401180690a36)))) (q (q (q (w 0x2fda001c03100e6 0x1a240014031825a 0x19608a80648007 0x602033cb7b01a5) (w 0xe4422b802f0222 0x126423980030a6a 0xc29a81730046 0xbc0a58172805f)) (q (w 0x2d42017c0030a6a 0x146c2258499022e 0x14ec29c815080d3 0xbe011802f0006) (w 0x152406e84db00cd 0x29341974067945a 0x1b5c37d808d061a 0x3c1ec83710d76))) (q (q (w 0x1064000853b0a72 0xbc2a484df0a96 0x1ce0dd80030a1a 0x136c27780710e65) (w 0x1cc034850d0a92 0xc29d8539001e 0x1cc03481870046 0x14e400785350046)) (q (w 0x19a038c0030a76 0x14340118071036a 0xbc00185390a76 0x3c17a806880cf) (w 0xc011853b0a72 0x6b4088876280e3 0x11cc3a3849900e2 0x19c1c8802308ae))))))) (q (q (q (q (q (q (w 0xb24033c0030a6a 0xbe03381b3005e 0x1d72033c0070e81 0x3c28684d714ca) (w 0xbc001853b0a72 0x8c0a480230932 0x8c017806680e3 0x101c3ae407180e2)) (q (w 0x1264017844b035e 0xc29d8539001e 0x41405840738046 0x120c05e81690142) (w 0x25c21983b30702 0x1cc1a783e316da 0x14e400780230932 0x1ce0d480030a76))) (q (q (w 0x2b1c1d980510161 0x10cc0d183f70236 0x12541a787130e66 0x1cc3a081b9035e) (w 0x3c324802300e2 0xbc001853b0a72 0x222c0ca865680a3 0x18342fd811d09da)) (q (w 0x12542cf834f16a2 0x14428d80690e82 0x14d4011844b0c92 0xc29d8539001e) (w 0x1d2028c00d005e 0x8c0038051005e 0x8c01782f880a3 0xe001853500a2)))) (q (q (q (w 0x114c0a181010541 0xc28f87ec805f 0x1b6c01f803c80a3 0x10642a0881f0a26) (w 0xf61ca800313da 0x152421084190585 0x207c3fd803d0a96 0xf641d80010006)) (q (w 0xf43ef805111f9 0x17442e68678807b 0xf60dd803c80a3 0x1c6125898b0cf9) (w 0xbba039c2850ecd 0x1d62fc839d0316 0x1d2045c1d1115d 0x112c24b86df15d6))) (q (q (w 0x25ca03ac6450102 0x1a2c10a408d8306 0x2c634587f08143 0x241c26d80a110d2) (w 0x28449087468143 0x275c40440a1920e 0x241c050817b0102 0x1d405840a18d16)) (q (w 0x1d8c18587c880eb 0x136c03a868b0b5e 0x23203ac0a1120e 0x23634587f10b6e) (w 0x23434584f30ec5 0x1d648380a100ea 0x1d41868a8b0655 0x2d412c805e811b))))) (q (q (q (q (w 0x261402780c102c6 0x2f6c0278b790146 0x139c397404f8146 0x10d4114804f00bf) (w 0xc3429980a50016 0x1cba027c49f03a6 0x155c21f80a19612 0x13e24f81d3009e)) (q (w 0x29402f80950321 0x1cba02fc30d03a6 0x17c2ab843f0ae6 0x2340e9849f009e) (w 0x1d426d8907101e 0x13c4da876a809f 0x13a43a1404f80ea 0x1d6485882280bf))) (q (q (w 0xda2046c00d04cd 0x341e74095801a 0x2d600685ac8163 0x16205ec00d0b9d) (w 0x341544059801a 0x356006812281a7 0x88a022c00d0089 0x3402940e7801a)) (q (w 0x14e29d823e801b 0x356192845301a9 0x1e42086c907101d 0x208a029c05304e6) (w 0x13c344830d117a 0x6ec03a410d821a 0x1a8409d82e280eb 0x2c40a28b468223)))) (q (q (q (w 0x9040ed81928163 0x2bdc45b8810822b 0x1a2c13e41198d16 0x1a14086804f0232) (w 0x3d40bd404f821a 0x192027c10d009e 0x2245b74065820a 0x4163b887f88113)) (q (w 0x43602788491009 0x7b208cc23b0e89 0x436027810d120e 0x43208dc689100d) (w 0x1a1440c410d83be 0x1a1419f41238102 0xb1c5e788de8253 0x212408c413b856a))) (q (q (w 0x1fca027c04f021a 0x1d0a086c08111c2 0xfc10b414f80ce 0x287c0cf82f682a3) (w 0x54e32c8307056e 0x56e40c80030ffd 0x9920b1c52f001d 0x2042099c13309ea)) (q (w 0x5d20b8c7fd0006 0x5ac00187db103e 0xcd4296813282d7 0x207a099c307143e) (w 0xf2a0b9c8010006 0x13220bdc3150666 0x66433d41818002 0x934194418388e2)))))) (q (q (q (q (q (w 0x13243a841878612 0x402787450006 0x60a0c4c849167a 0x28ba0c1c30d0cb2) (w 0x137c52988830a86 0x19920c5c6590cee 0x422b89b50266 0xc3445e83e50e96)) (q (w 0xc3a886591546 0x1fa40904133809e 0xf940c581330e86 0x196418688bd1546) (w 0x6243a5800104ea 0x13c3a280030ea2 0x209a090c187167a 0x182407d857b0806))) (q (q (w 0xdf40f883dd0c0e 0x5ec46f813915c6 0x165c1b382b5019a 0x98a07dc315009e) (w 0xca409d86950386 0x211c01286b505ea 0xad40668a9107ce 0x13c2cb80cb0002)) (q (w 0x6240908b3d061a 0x3ec3bb837c819b 0x4840668367056a 0x3d459e874b0312) (w 0x3ee0a888ce819b 0x4ce3f080030fd9 0x4e63b680030ec1 0x25fa09dc0230ff5)))) (q (q (q (w 0x2554399415189d6 0x5ee59e87430cb2 0x6c190853302c5 0x6e24d81e30132) (w 0x5ec00d85730e25 0x1d44066874102fa 0x6e59e804f0006 0x6c04cc83b0e8d)) (q (w 0x13c3a280030ea2 0x1c010401b967a 0x11cc06687410e8e 0x58e59e801b009e) (w 0x58c28b813f062d 0x6c066874103c6 0x19c011417b967a 0x13c0bd817d8ea2))) (q (q (w 0x15c20bdc0cd167a 0x145c0a780cb0886 0x2cf40bd8749019a 0x5f4027801b02c6) (w 0x6e02780cd167a 0x1d0407e89d70e91 0x1d1c59e801b019a 0x19c010414f967a)) (q (w 0x3343a0804f029e 0xfd2010cb3d0e8e 0x19642cc85d916ce 0xef406584430a2e) (w 0x19c01187430ea2 0x6c59e80cd0242 0xb0200dc021009e 0x8dc03281e50706))))) (q (q (q (q (w 0xbcc00a844b011a 0x86c06b849f0c76 0x1c0a00ac64b0ab6 0x20ac4de82570a5a) (w 0x19607281108043 0x3360808179032d 0x56a072c4c90235 0x392080c04f0306)) (q (w 0x44c01040e58002 0xf9a010c12b0cb2 0x543fd830d00ca 0xc0808181056a) (w 0x6c000804f01ca 0x202c0108170802b 0x212400ac015009e 0x1962b783fd0043))) (q (q (w 0x1940b9807b0041 0xb1a032c04f0ade 0x6c0a582c501e6 0x126422580da80f7) (w 0xa1c33e850d1292 0x14403d830101f6 0x30ac0c382e1007e 0x8400d8471024a)) (q (w 0x19d415a84570ade 0x20ec010406580ca 0x27401e40db8ade 0x1fec3b8880681cb) (w 0x15bc010804f0046 0x6c07280db00ca 0x13c032856f0042 0x1bc03d82e28043)))) (q (q (q (w 0x13c2cb82b5136a 0x4cc22b8065861a 0x13c010884902b6 0x36e4c9801b0292) (w 0x6c03281490fc1 0x36c01087ff08ae 0xbc45a2801880cb 0x8403280050ff6)) (q (w 0x36e4c9801b009e 0x70417a819d08e1 0x19c44de84f10bca 0x2e5c15a80010256) (w 0x1ffc400830d0cb2 0x13c0108005100e 0x1606d80650fde 0xa340a9826f0d85))) (q (q (w 0xc3432c80010656 0x2a8c45e83e51056 0xc3403d4065861a 0xad44da8471007e) (w 0x1964032407b88ae 0x3dc0f5893280cb 0x78c34d801f0052 0xa641038137146a)) (q (w 0x233c171803f0656 0x26c00088d10376 0xad4548881f0036 0x8400280031032) (w 0xc41d87fb009e 0x13c03d8005007a 0x5413a80648037 0xdc400d800508e6))))))))) (q (q (q (q (q (q (q (q (w 0x7c07787fa803f 0x11cc03d801b002a 0x3d402780050006 0x5603e81e4800b) (w 0x2c200dc20f0661 0x63c174803308fa 0x90c2258499022e 0xac40f2401f800a)) (q (w 0x863258237070a 0x582014c005066d 0x1440ae4033800a 0x86403f8126807b) (w 0x10201fc005054e 0x1914020c00505d6 0x2afc166404f892e 0x20c175818f06aa))) (q (q (w 0x2f4c3f14051800a 0x1ee3a580b880cb 0x3c0f284cb0155 0x2ec121847d03fa) (w 0x45c174801f0932 0xb4c13d807b003f 0x4002818f0a32 0x14136874480f7)) (q (w 0x63c28c801e80fb 0x8ac45c401f800a 0xb4c13d801f0e8e 0x1ec002807d031e) (w 0xf6c18f401f80fa 0x1ee00282d3008a 0x159200fc993003d 0x1fe17f85db0aaa)))) (q (q (q (w 0x26fa055c6750ac1 0x143406488090456 0x2c6002882b117a 0x79405e802116f5) (w 0x14dc24c844b046e 0x1daa010c0050486 0x2c4407822b1652 0x126405d84db0042)) (q (w 0xa240744021800a 0x10ac0eb801d0aae 0x143425580770e4a 0x277200ec23b1056) (w 0x17ac14481d309fe 0x3c415850d003a 0x1f8425585f70706 0x401088010ffa))) (q (q (w 0x2ac0a48117003e 0x7ac0fa401d800a 0x824170822f0566 0xbfc18280730ece) (w 0x173430185eb04de 0x1432c8001137a 0x764c9801c8043 0x1ccc06483130bd5)) (q (w 0x20ec3a3822b0926 0x1d2c000882b0a1a 0x82058c0050e8a 0x17ac29383131786) (w 0x19c2ce86031056 0x14058874b0002 0x7600f801d0e9e 0x157416a82bd00f5))))) (q (q (q (q (w 0x45c0c782e90b0e 0x406f401f800a 0x860a4813302e6 0x1409c822b0235) (w 0x860108171115a 0x19e00e801f07fa 0x143434485850aad 0x22b4584884513ea)) (q (w 0x3c21584ab027e 0x17dc08b84ab0706 0x840338035000a 0x213200fc01f003a) (w 0x1a412182350452 0x1408c8b810896 0x11cc1fe80188043 0x80c4a740198d66))) (q (q (w 0x640104067800a 0x6600e801f1046 0xc3a283fd0e8d 0x643a7801d0ea2) (w 0xe00c801d03c2 0x6615f810b05b5 0x76001803d02d5 0x115c45681b30099)) (q (w 0xa00ec003003a 0x24f4001401f825a 0x2ebc15781268043 0x55a026c00500c6) (w 0x8402681cd003e 0x203c001801d000e 0x6fc195401f803a 0x1dac18980030296)))) (q (q (q (w 0x74402801f0456 0x1400c4021800a 0x7c46080208033 0x4c40ac401f803a) (w 0x4107859b05ce 0x8600281cd00f2 0x1dac115833d101d 0xc3f5801f000a)) (q (w 0xc2026c01d000e 0x1fac001804d00f2 0x201400f801d000e 0x1644a94031803a) (w 0x94411e80190c1a 0x27ac067822501f2 0x264c41186471832 0x7242d185ef00ce))) (q (q (w 0x7c4a688170ab6 0x14640bf800f0fd6 0x11cc29f84bf097a 0x1c001814b0062) (w 0x136002811d003a 0x203c34488311045 0x740018031009a 0x1664c98030809b)) (q (w 0x89405a82390479 0x191c60c89eb019e 0x11cc0a580591046 0xc018894d102e) (w 0x7400387eb003e 0xe4a001c005009a 0x137c0a8830500e2 0x147c0d3832b09d6)))))) (q (q (q (q (q (w 0x16dc0548098803b 0x7e00280030d16 0x16dc34280a90ea1 0x193408c801f000a) (w 0x1d643f2401f8006 0x112c13481e88063 0x297c3b2404d800a 0x2bc32c8021009a)) (q (w 0x13c00380810062 0xc3458003092e 0x1663ac8818809b 0xc02780810d0a) (w 0x17fc08a404d809a 0x11f42b2811d027a 0x20c02083730c42 0x20428c818f05d6))) (q (q (w 0x7b2020c0050006 0x1ffc00387e10042 0x13402080030102 0x251410f4007803e) (w 0x1ff40c782eb0106 0x13400180070952 0x1ffc3ac8005003e 0x7c0018081009a)) (q (w 0x1c4c01f8094800f 0x145c1e08adb0e66 0x47c28c801903ca 0x20c0c7821f05fe) (w 0xa4028874105d6 0xc25484730122 0xa400388cd000a 0x1a4a00fc0030082)))) (q (q (q (w 0x4d44a18065176e 0xc64153800c8043 0x1aa2014c005012a 0x4f408a82af125a) (w 0x4a440880290eda 0x12a410f80810d0a 0x63c00c81e50082 0xbac041811f0a32)) (q (w 0x20401080050006 0x7c17f8051000e 0x1040c7821f0952 0x1400182eb0106) (w 0x7e4c980068033 0x1a143a8802b0b49 0x1400184570b6e 0x1c00c836d003e))) (q (q (w 0xe00f80030246 0x1e00b801311ed 0x1d0c011875100be 0x63c00182e90e9e) (w 0x263a009c00505a6 0x21419d8a7303b2 0x63c04e809b00c2 0x128c002804505a6)) (q (w 0x18b44a084908033 0x2db415e82db0076 0x64c03082af01ce 0xd5c28c805b028a) (w 0xb4c0c7837501fe 0xc29f80450032 0x23c19d401f800a 0x2fc3b6402183ca))))) (q (q (q (q (w 0x7c01040298ff6 0x7f400c837501fe 0xb4c0c780030a32 0x5a00fc0050a7e) (w 0x1d4402f88f700fe 0xc28c801f0e86 0x1f400982d3031e 0x14a4397401f800a)) (q (w 0x8402d8193055e 0x7f400c87eb01fe 0x19243fc874f09d2 0xb4c009801f0046) (w 0x63c29f80030a32 0x1d42009c00500fa 0x1d3c3a580230172 0x1e00280068033))) (q (q (w 0xc0d8810711a1 0x14a015c013003f 0xeea01fc4a30722 0xcb41ac82a31476) (w 0x16e4251822902be 0x25c3cf872e8083 0x6ec020803f0642 0x10600180230946)) (q (w 0x146416e82b305c1 0x6ec5858005021e 0x13e456876a809b 0x1460018023009a) (w 0x2614007842d0165 0x5e4069808d02ca 0x163415081d101aa 0x794027800508a6)))) (q (q (q (w 0xb4416782290012 0x1cbc02882010406 0x83c02087eb0a52 0x1fe407884e9102e) (w 0xc01580230c92 0x7a004c0050026 0x8a200fc0030046 0x23a4130803f06b2)) (q (w 0x1632015c0050b72 0x2c0431681ab031a 0x89c01f816d09fa 0x43c01582030452) (w 0x128c28c88ad0ed6 0x1fe42748075000a 0x2d6c0b3402b8006 0x7440f582030452))) (q (q (w 0x14a4397810f009a 0xc3fc84e90fd6 0x83c2cd804f000a 0x69c41180f1102e) (w 0x1fe401587eb09d2 0xc0098009003e 0x2e44034009800a 0x2440288010046)) (q (w 0xc00c80010006 0x2a9c01440098002 0x63c169804506ae 0x1400480030046) (w 0x19b45b888408027 0x61459585db004e 0x116c2cc83431032 0x13a422180cb03ba))))))) (q (q (q (q (q (q (w 0x14640098aa70ff6 0x2400180230002 0x2a9c3a84013800a 0x2400180230026) (w 0x260048003020a 0xc01185f30ff5 0x8c40f83e08027 0x400980ab0006)) (q (w 0x13a43fc40138012 0x23ac02340198006 0x63c45e82ff000a 0xcb200fc0050cb2) (w 0xfec26e8a2f0f06 0x107c0e685490a2a 0xc0e687f91036 0x24f409340278032))) (q (q (w 0x9c3978a49055e 0x1fe41b280050fd6 0x2b2013c81b0006 0xa60e688bd0622) (w 0xa441180871271 0xc3fc881b0032 0x4c0008009004e 0x1145c9875e8013)) (q (w 0xc3fd810d0a2e 0x1a142db80a900ae 0x15c3b8800505da 0x2417685b70152) (w 0x20ec4664013800a 0x502009c0090026 0xb5200cc0050632 0xb7c3fd402782aa)))) (q (q (q (w 0xc1758685159e 0xc2718759000a 0x13a400f402b8c9a 0x3415f81e4803f) (w 0x37407382db0126 0x110c3b6845d0032 0x2b3c00f880701d6 0x14640c782eb0d0a)) (q (w 0x1401584e90b6e 0x13a44f88028801b 0x6404080588033 0x4c342802b001a) (w 0x1fd400e400d8012 0x1fec32c86770006 0x193427181cd0d0a 0x37415540198006))) (q (q (w 0x140e689d50aa6 0x76002818f05d6 0x7e00e80810061 0x9e449c820f0421) (w 0x193400c801d003e 0x24009800d0002 0xc28c80268013 0x127c00d400d800a)) (q (w 0x1142cc86030fde 0x1400187430276 0x4c456875e8027 0x4e00180090fe2) (w 0xcac0e181f90e45 0xba4022875f074a 0x140018743031e 0xc8c17f80cc8033))))) (q (q (q (q (w 0x81c1168af10652 0x12b42ab401d83a6 0x19643ef88610872 0xc3f881d30276) (w 0x82401b88ca803f 0xc4403987670336 0x20ac20182ff060a 0xe442ce89bd0bd6)) (q (w 0x1fd40008519003e 0x1fcc2d1855b0276 0xc00487f103a6 0x4ba00fc005021e) (w 0x2bc446e82910a9e 0x9e2f7875306f6 0x176c56280c30309 0x13e4007802711ee))) (q (q (w 0x146400f84db0a02 0x1fcc09d80090fe2 0x17aa00fc0050006 0x168c00c801f074a) (w 0x1fe409d80130fe6 0x1d0c3fa87f10d16 0x4e00480010006 0xb6a00cc00505ad)) (q (w 0x1416e401f800a 0xae00281028053 0x1462018c005057d 0x1415e4037800a) (w 0x1060028202807f 0x1632023c00501a1 0x141ba404d800a 0x14600280a8809f)))) (q (q (q (w 0x1872029c00508b1 0x140e44059800a 0x196002863c80bf 0x12202bc00500ad) (w 0x141744049800a 0x1a600281fc80cf 0x3fa022c0050089 0x140844071800a)) (q (w 0x78c06c8020800b 0x51c01b806700d2 0x1d600d880e80e7 0x51c3b184f3002d) (w 0xec3168550802f 0x127c039898f009e 0x21402e80610006 0xdc034802100b6))) (q (q (w 0x13da01dc14700ce 0x1a2c01d807d1302 0x7c17f80dd002e 0x64c073803f0032) (w 0x114034802100b6 0x24001803700ce 0x5e16981470ade 0x9bc00384f11041)) (q (w 0x1d2c4de85e70bca 0xc01187510cb2 0x1a2c3a781470002 0x5c16980090e8e) (w 0x1a2c3a740078026 0x5c200bc74501c2 0x124251880f00ea 0x2aec52e88fa8033)))))) (q (q (q (q (q (w 0x4dc1378a2f05c2 0x1bc17385250c72 0x196441585e70bca 0x202c1078171038a) (w 0x14200fc7e30b36 0x6400f880f0b6e 0x240008091006a 0x1cc200cc0070026)) (q (w 0x50c015808b1612 0x7e24f801b0dda 0x50c015808b0141 0xee58b876a8043) (w 0xd2400f88230042 0x5200fc68b06a2 0x56242816903ce 0xb841a380251145))) (q (q (w 0x8c40d0806f0d36 0x5403180c70466 0x243c2be848502d2 0x75c376820f0b32) (w 0x6c09980770e62 0x86011849f08e6 0x27c03280d30189 0x22400a82290082)) (q (w 0x194a012c485006e 0x234069829700d6 0x50c110800502ee 0x940088031008e) (w 0x97c584872f087e 0x74c3458675093e 0x19e42f1803b090a 0x4010856f0cb2)))) (q (q (q (w 0x1acc345801f0006 0xc345801f0042 0x256423040058002 0x1afc3328695029a) (w 0x184415c804b14ba 0xb84173826f02de 0x2dc2f385e50aea 0x15f41788659038a)) (q (w 0x4610780230b32 0x1aca00fc9930231 0x4400f80218d16 0x6400280030002) (w 0x1d42002c013000e 0x1d3c00180230036 0x117a008c7470d16 0xa3455d869d12b2))) (q (q (w 0x184415d8b670a4a 0x20ac17083ff06d6 0x166432c820f034a 0x1d44008849b0e82) (w 0xc345874f0046 0x1d1c3a580130002 0x5c0038009000a 0x4c00480050e8e)) (q (w 0xcc13f808c800b 0x19740078767000f 0x100c02985db0bbe 0x26f4415826f0bc6) (w 0x192c40781710cb2 0x2042ad805f01ae 0x20243a38091006a 0x140048003006e))))) (q (q (q (q (w 0x45414c86c88023 0x34038813d0eca 0x1140348349009e 0xdc0a382d300ce) (w 0xc44071400d8006 0x17ac41589bd060a 0x22c5848728802f 0x2c0a00cc1430056)) (q (w 0xd2400c8765137e 0x227c173401981fa 0x8240e984850466 0x17ac00b89bf0536) (w 0x237200dc8131336 0x162c5d6801704fe 0x44de85e30b9a 0x794036800e803f))) (q (q (w 0x30401689a10146 0x74c325849f161e 0x192c00f4025887e 0x6400d855b0b46) (w 0x44006849f0002 0x5200cc013000a 0x230c0698b61005e 0x1cc44fa843f004a)) (q (w 0x10c4568b090272 0x156c2d180d70c96 0x14006801902b6 0x4c07080030046) (w 0xa2006c011093e 0x82417f822f03d6 0x5600b85eb0536 0x3c18184f90039)))) (q (q (q (w 0x81c1168af10d92 0x5a200bc75303ca 0x660e984b3121e 0xc8c0db802701d9) (w 0x73c053804d02f2 0x188c00c809702be 0x1d4c0f280590c9a 0xbf42ab401983a6)) (q (w 0x3c1d7808d08aa 0x74c00c8b150582 0x17c2ad80570006 0x12cc21c803706de) (w 0x1d4c26a81e50062 0xc0c1448b028033 0xc400a80170032 0xdbc26a805903ca))) (q (q (w 0xbc400080370ea6 0x1f440080030046 0x4c070800d0ffe 0x5200bc0050022) (w 0x17ac3128289090a 0x5c3f0859d003e 0xbc4400855b0b46 0x384006807d0ffe)) (q (w 0x400180370046 0x3600980050022 0x192c0f2822917f5 0x2942fe8556802b) (w 0xdc020800b158a 0x35c20681d3093e 0x114c17d400b8d16 0x2c00a8031008e)))))))) (q (q (q (w 0x2c5c3b581d3090a 0x168c32586891046 0x1a2c24f88170ab6 0x1a2402a400b806e) (w 0x4c00581190d16 0x2e0068011000a 0x3c27880071105 0x100c47b825d0cba)) (q (w 0x9bc41585db0bbe 0xdc4de85e300a6 0x17c2ad80010006 0x1d1432580d70cb2) (w 0x1d3c34480e10ea2 0x2c3a587490102 0x1600880050026 0x12003c0090072))) (q (w 0x5cc0ba4009807a 0x400486b308e6 0x6003868b000a 0xc011803d05e1) (w 0x60008005000e 0x1c00080090041 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h62 h64 h91 h114 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2577582 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4127,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u114 Z927 114),(R u37 Z1970 37),(R u120 Z2901 120)⟩,⟨Z174,(R u21 Z1130 21),Z2203,(R u128 Z3247 128)⟩,⟨Z486,(R u32 Z1501 32),Z2370,Z3817⟩,⟨Z671,Z1800,(R (R Z2619 u59 59) u179 179),Z4000⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z986 u91 91),Z2029,(R u121 Z2936 121)⟩,⟨Z286,(R u32 Z1196 32),Z2257,Z3351⟩,⟨Z506,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2394,Z3906⟩,⟨(R u15 Z731 15),(R (R Z1840 u44 44) u164 164),(R (R Z2670 u50 50) u56 56),Z4031⟩⟩,⟨⟨Z88,Z1037,Z2064,(R u121 Z3026 121)⟩,⟨Z403,(R u121 Z1280 121),Z2275,Z3524⟩,⟨(R u27 Z532 27),(R u101 (R u65 Z1704 65) 101),Z2437,Z3928⟩,⟨Z790,(R u37 Z1878 37),(R u114 Z2689 114),Z4082⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1068 85),(R (R Z2142 u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z463,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2333,Z3689⟩,⟨Z600,Z1760,(R u114 Z2586 114),Z3951⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),(R u120 (R u114 Z2792 114) 120),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z941 27),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨Z178,(R u85 Z1156 85),Z2218,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z492,(R u32 Z1511 32),(R Z2379 u126 126),Z3824⟩,⟨Z698,Z1811,Z2641,Z4012⟩⟩,⟨⟨(R u1 Z45 1),Z992,(R u120 Z2043 120),(R u121 Z2940 121)⟩,⟨(R Z298 u69 69),(R u120 Z1218 120),Z2261,Z3417⟩,⟨(R u27 Z515 27),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R u15 Z2400 15),Z3911⟩,⟨Z777,Z1845,(R u114 Z2677 114),Z4038⟩⟩,⟨⟨(R u1 Z102 1),Z1041,(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨(R u1 Z408 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3613⟩,⟨(R (R Z564 u79 79) u91 91),Z1730,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3933⟩,⟨(R u32 Z794 32),(R u101 Z1890 101),Z2700,Z4086⟩⟩,⟨⟨Z150,Z1076,Z2165,(R Z3155 u126 126)⟩,⟨Z471,Z1434,(R u62 Z2341 62),Z3756⟩,⟨Z613,Z1774,(R u114 Z2591 114),Z3956⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R Z2829 u56 56),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨Z182,(R u85 Z1167 85),Z2222,Z3318⟩,⟨Z498,(R u62 (R u32 Z1515 32) 62),Z2385,Z3868⟩,⟨Z713,Z1818,Z2645,Z4021⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1013 u28 28) u148 148),(R u120 Z2049 120),(R u121 Z2944 121)⟩,⟨Z333,(R Z1229 u96 96),Z2265,Z3489⟩,⟨(R u27 Z520 27),Z1659,Z2411,Z3917⟩,⟨(R u15 Z782 15),Z1865,Z2681,Z4043⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1050 21),(R u121 Z2102 121),(R u128 Z3091 128)⟩,⟨(R u65 Z437 65),Z1328,(R u101 Z2316 101),Z3644⟩,⟨Z570,(R u114 Z1750 114),Z2468,Z3939⟩,⟨Z814,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z4092⟩⟩,⟨⟨Z157,(R u21 Z1083 21),Z2169,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z475,(R (R Z1442 u91 91) u96 96),(R u62 Z2346 62),Z3773⟩,⟨Z617,Z1785,Z2600,Z3983⟩,⟨Z900,(R u101 Z1937 101),(R u120 Z2839 120),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,Z2016,(R u121 Z2932 121)⟩,⟨Z186,Z1182,Z2253,Z3323⟩,⟨Z502,Z1532,(R u15 Z2389 15),Z3900⟩,⟨Z722,Z1825,Z2656,Z4025⟩⟩,⟨⟨(R u65 Z69 65),Z1020,(R u120 Z2054 120),(R u121 Z2976 121)⟩,⟨Z359,(R u57 (R u27 Z1248 27) 57),Z2270,Z3500⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1678 1) 37),Z2420,Z3922⟩,⟨(R u15 Z786 15),Z1869,(R u120 (R u114 Z2685 114) 120),Z4049⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1060 85),Z2135,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u65 Z450 65),Z1337,Z2325,Z3663⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u114 Z1754 114),(R Z2511 u50 50),Z3947⟩,⟨(R (R Z827 u79 79) u96 96),Z1905,(R u101 (R u85 Z2746 85) 101),Z4098⟩⟩,⟨⟨Z161,(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z480,(R u85 Z1481 85),Z2359,Z3800⟩,⟨Z651,Z1796,Z2613,Z3992⟩,⟨(R u114 Z922 114),(R u37 Z1959 37),(R u128 (R u120 Z2893 120) 128),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4128,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u114 Z929 114),(R u37 Z1972 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z175,(R u21 Z1132 21),Z2214,Z3263⟩,⟨Z488,(R u32 Z1503 32),Z2373,Z3820⟩,⟨Z684,Z1801,Z2630,Z4004⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4166,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z988 u91 91),(R Z2034 u56 56),(R u121 Z2937 121)⟩,⟨Z288,(R u32 Z1199 32),Z2258,Z3384⟩,⟨Z510,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u15 Z2395 15),Z3907⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),(R (R Z1842 u44 44) u164 164),(R u120 (R u114 Z2674 114) 120),Z4033⟩⟩,⟨⟨(R u1 Z90 1),Z1038,(R u57 Z2067 57),(R u121 Z3027 121)⟩,⟨Z404,Z1288,Z2276,Z3525⟩,⟨Z542,Z1712,Z2439,Z3929⟩,⟨(R u32 Z791 32),(R u37 Z1882 37),(R u120 Z2691 120),Z4083⟩⟩,⟨⟨Z141,(R u85 Z1069 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z466,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R u62 Z2335 62),Z3690⟩,⟨Z605,Z1765,(R u114 Z2588 114),Z3952⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),Z2806,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨Z179,(R u85 Z1158 85),Z2219,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z495,(R u32 Z1512 32),(R Z2381 u126 126),Z3825⟩,⟨Z699,Z1813,Z2642,Z4016⟩⟩,⟨⟨(R Z61 u130 130),Z995,(R u120 Z2045 120),(R u121 Z2941 121)⟩,⟨Z300,(R u120 Z1221 120),Z2262,Z3418⟩,⟨Z516,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R u15 Z2401 15),Z3912⟩,⟨(R u15 Z778 15),Z1848,(R u120 Z2678 120),Z4039⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1044 21),(R u121 Z2093 121),(R u121 Z3039 121)⟩,⟨(R u1 Z414 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3632⟩,⟨Z565,(R Z1735 u50 50),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3934⟩,⟨Z795,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),Z4089⟩⟩,⟨⟨Z151,(R u21 Z1077 21),Z2166,(R u62 Z3168 62)⟩,⟨Z472,Z1435,(R u62 Z2343 62),Z3765⟩,⟨Z614,Z1775,(R u114 Z2592 114),Z3958⟩,⟨Z883,(R u101 Z1933 101),(R Z2830 u56 56),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z954 27),(R u101 Z2000 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z183,(R u85 Z1168 85),Z2250,Z3319⟩,⟨Z499,(R u62 (R u32 Z1516 32) 62),(R u15 Z2386 15),Z3895⟩,⟨Z718,Z1819,Z2646,Z4022⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1014 u28 28) u148 148),Z2050,(R u121 Z2945 121)⟩,⟨Z336,Z1235,Z2267,Z3491⟩,⟨Z521,(R u37 (R u1 Z1666 1) 37),Z2413,Z3918⟩,⟨(R u32 (R u15 Z783 15) 32),Z1866,Z2682,Z4044⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1052 21),(R u121 Z2106 121),(R u128 Z3097 128)⟩,⟨(R u65 Z440 65),Z1331,(R u101 Z2317 101),Z3645⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1751,(R u128 Z2471 128),Z3942⟩,⟨Z816,(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101),Z4093⟩⟩,⟨⟨Z158,(R u21 Z1085 21),Z2170,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z477,(R (R Z1445 u91 91) u96 96),(R u62 Z2348 62),Z3774⟩,⟨Z618,Z1787,Z2604,Z3984⟩,⟨(R Z906 u50 50),(R u101 Z1938 101),Z2850,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4156,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,Z2020,(R u121 Z2933 121)⟩,⟨Z187,(R u32 Z1187 32),Z2254,Z3325⟩,⟨Z503,Z1543,Z2390,Z3901⟩,⟨Z723,Z1830,Z2657,Z4027⟩⟩,⟨⟨(R u65 Z70 65),Z1023,Z2055,(R u121 (R u114 Z2980 114) 121)⟩,⟨Z363,(R u57 (R u27 Z1251 27) 57),Z2271,Z3517⟩,⟨(R u27 (R u15 Z529 15) 27),(R u101 (R u65 Z1692 65) 101),Z2425,Z3923⟩,⟨(R u32 (R u15 Z787 15) 32),Z1870,(R u120 (R u114 Z2686 114) 120),Z4079⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1061 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z455,Z1338,Z2329,Z3665⟩,⟨Z593,(R u114 Z1755 114),(R u121 (R u114 Z2516 114) 121),Z3948⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),Z2753,Z4101⟩⟩,⟨⟨Z164,(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z481,(R u85 Z1490 85),Z2362,Z3810⟩,⟨Z654,Z1797,(R (R Z2615 u59 59) u179 179),Z3994⟩,⟨Z923,(R u37 Z1960 37),(R u128 (R u120 Z2894 120) 128),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,Z930,(R u101 Z1985 101),(R u120 Z2908 120)⟩,⟨Z176,(R u21 Z1133 21),Z2215,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z489,(R u62 (R u32 Z1504 32) 62),(R Z2376 u126 126),Z3821⟩,⟨Z690,Z1808,Z2636,Z4007⟩⟩,⟨⟨(R u1 Z43 1),Z989,(R Z2035 u56 56),(R u121 Z2938 121)⟩,⟨Z291,(R Z1205 u56 56),Z2259,Z3412⟩,⟨Z512,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u15 Z2398 15),Z3908⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R (R Z1843 u44 44) u164 164),(R u114 Z2675 114),Z4036⟩⟩,⟨⟨(R u1 Z91 1),Z1039,(R u57 Z2070 57),(R u121 Z3028 121)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3545⟩,⟨Z547,Z1723,Z2444,Z3930⟩,⟨Z792,(R u37 (R Z1888 u5 5) 37),(R u120 Z2692 120),Z4084⟩⟩,⟨⟨Z146,(R u85 Z1073 85),Z2158,(R u121 Z3144 121)⟩,⟨Z469,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u62 Z2339 62),Z3694⟩,⟨Z611,Z1770,(R u114 Z2589 114),Z3954⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),Z2823,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z944 27),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨Z180,(R u85 Z1159 85),Z2220,(R u128 (R (R Z3313 u96 96) u126 126) 128)⟩,⟨Z496,(R u62 (R u32 Z1513 32) 62),Z2382,Z3854⟩,⟨Z700,Z1814,Z2643,Z4017⟩⟩,⟨⟨(R u65 Z62 65),Z996,(R u120 Z2047 120),(R u121 Z2942 121)⟩,⟨(R u15 Z305 15),(R u120 Z1224 120),Z2263,Z3447⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R u15 Z2402 15),Z3913⟩,⟨(R u32 (R u15 Z780 15) 32),Z1855,(R u120 Z2679 120),Z4040⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1046 21),(R u121 Z2096 121),Z3052⟩,⟨(R u1 Z420 1),Z1316,(R u101 Z2310 101),Z3639⟩,⟨Z566,(R Z1737 u50 50),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3935⟩,⟨(R u32 Z796 32),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37),Z4090⟩⟩,⟨⟨Z155,(R u21 Z1078 21),Z2167,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z473,Z1436,Z2344,Z3767⟩,⟨Z615,Z1782,(R u114 Z2593 114),Z3960⟩,⟨Z894,(R u101 Z1934 101),(R u120 Z2837 120),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z956 27),Z2009,(R u121 Z2930 121)⟩,⟨Z184,(R u85 Z1171 85),Z2251,Z3321⟩,⟨Z500,(R u62 Z1518 62),Z2387,Z3896⟩,⟨Z719,Z1821,Z2647,Z4023⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1015 u28 28) u148 148),(R u120 Z2051 120),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 (R u27 Z1239 27) 57),Z2268,Z3495⟩,⟨(R u27 Z522 27),(R u37 (R u1 Z1672 1) 37),Z2414,Z3920⟩,⟨(R u15 Z784 15),Z1867,Z2683,Z4045⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1057 21),(R u121 Z2109 121),Z3102⟩,⟨(R u65 Z443 65),Z1335,(R u101 Z2320 101),Z3651⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u114 Z1752 114),(R u128 Z2475 128),Z3943⟩,⟨Z818,(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101),Z4094⟩⟩,⟨⟨Z159,(R u85 Z1104 85),Z2188,Z3211⟩,⟨Z478,(R u21 Z1456 21),Z2351,Z3794⟩,⟨(R Z643 u5 5),Z1788,Z2606,Z3989⟩,⟨(R Z908 u50 50),Z1957,(R u128 (R u120 Z2887 120) 128),Z4118⟩⟩⟩,⟨⟨⟨⟨Z35,Z4157,Z35,Z35⟩,Z972,Z2022,(R u121 Z2934 121)⟩,⟨Z247,(R u32 Z1190 32),Z2255,Z3327⟩,⟨Z504,(R (R Z1548 u96 96) u126 126),(R u15 Z2391 15),Z3904⟩,⟨(R u15 Z725 15),Z1837,Z2667,Z4028⟩⟩,⟨⟨(R u65 Z71 65),Z1029,(R u120 Z2056 120),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z401,(R u121 Z1268 121),Z2273,Z3519⟩,⟨(R u15 Z530 15),(R u101 (R u65 Z1698 65) 101),(R Z2432 u79 79),Z3926⟩,⟨Z788,(R u37 Z1875 37),(R u114 Z2687 114),Z4080⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1064 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z459,Z1339,Z2330,Z3668⟩,⟨Z594,Z1756,(R u114 Z2577 114),Z3949⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),(R (R Z2776 u50 50) u56 56),Z4102⟩⟩,⟨⟨Z172,(R u85 Z1110 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z482,(R u85 Z1493 85),Z2366,Z3813⟩,⟨(R (R Z666 u69 69) u79 79),Z1798,(R (R Z2616 u59 59) u179 179),Z3996⟩,⟨(R u114 Z924 114),(R u37 Z1961 37),(R u128 (R u120 Z2899 120) 128),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨Z177,(R u21 Z1142 21),Z2217,(R u128 Z3296 128)⟩,⟨Z491,(R u62 Z1507 62),(R Z2378 u126 126),Z3823⟩,⟨(R Z697 u142 142),Z1809,Z2639,Z4008⟩⟩,⟨⟨(R u1 Z44 1),Z990,Z2042,(R u121 Z2939 121)⟩,⟨(R Z296 u69 69),(R u120 Z1215 120),Z2260,Z3415⟩,⟨(R u15 Z513 15),(R u32 Z1620 32),Z2399,Z3909⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R (R Z1844 u44 44) u164 164),(R u114 Z2676 114),Z4037⟩⟩,⟨⟨(R u1 Z92 1),Z1040,(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨Z406,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3547⟩,⟨(R (R Z559 u79 79) u91 91),Z1727,(R (R Z2457 u44 44) u176 176),Z3931⟩,⟨(R u32 Z793 32),(R u101 Z1889 101),Z2693,Z4085⟩⟩,⟨⟨Z149,(R u85 (R Z1075 u69 69) 85),Z2164,(R u121 Z3150 121)⟩,⟨Z470,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2340,Z3742⟩,⟨Z612,Z1773,(R u114 Z2590 114),Z3955⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1915 37),Z2824,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z945 27),(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨Z181,(R u85 Z1166 85),Z2221,Z3317⟩,⟨Z497,(R u32 Z1514 32),Z2383,Z3866⟩,⟨Z705,Z1817,Z2644,Z4020⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1011 u28 28) u148 148),Z2048,(R u121 Z2943 121)⟩,⟨(R Z323 u5 5),(R u120 Z1227 120),Z2264,Z3488⟩,⟨(R u15 Z519 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2409,Z3915⟩,⟨(R u15 Z781 15),Z1859,(R u120 Z2680 120),Z4041⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1048 21),(R u121 Z2100 121),(R u128 Z3085 128)⟩,⟨(R u65 Z434 65),Z1325,(R u101 Z2311 101),Z3641⟩,⟨Z567,Z1749,(R u128 Z2464 128),Z3937⟩,⟨(R u32 Z797 32),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z4091⟩⟩,⟨⟨Z156,(R u21 Z1080 21),Z2168,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z474,Z1440,(R u62 Z2345 62),Z3769⟩,⟨Z616,Z1783,Z2594,Z3982⟩,⟨Z897,(R u101 Z1936 101),(R u120 Z2838 120),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,Z959,Z2011,(R u121 Z2931 121)⟩,⟨Z185,Z1180,Z2252,Z3322⟩,⟨Z501,(R u62 Z1519 62),Z2388,Z3899⟩,⟨Z720,Z1822,Z2655,Z4024⟩⟩,⟨⟨(R u65 Z68 65),Z1016,(R u120 Z2053 120),(R u121 Z2975 121)⟩,⟨Z353,(R u57 Z1242 57),Z2269,Z3496⟩,⟨(R u27 (R u15 Z524 15) 27),(R u37 (R u1 Z1677 1) 37),Z2416,Z3921⟩,⟨(R u32 (R u15 Z785 15) 32),Z1868,(R u120 (R u114 Z2684 114) 120),Z4047⟩⟩,⟨⟨(R u65 Z125 65),(R u21 (R Z1059 u5 5) 21),Z2117,Z3105⟩,⟨(R u65 Z446 65),Z1336,(R u101 Z2322 101),Z3661⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1753,Z2483,Z3944⟩,⟨Z821,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),Z4097⟩⟩,⟨⟨Z160,(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z479,(R (R Z1470 u31 31) u157 157),Z2356,Z3795⟩,⟨Z650,Z1791,Z2610,Z3991⟩,⟨Z920,Z1958,(R u120 Z2889 120),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z983 u91 91),Z2026,(R u121 Z2935 121)⟩,⟨Z284,(R u32 Z1193 32),Z2256,Z3328⟩,⟨Z505,(R (R Z1550 u96 96) u126 126),(R u15 Z2392 15),Z3905⟩,⟨(R u15 Z728 15),(R (R Z1839 u44 44) u164 164),(R (R Z2669 u50 50) u56 56),Z4029⟩⟩,⟨⟨Z87,Z1036,(R u120 Z2057 120),(R u121 Z2982 121)⟩,⟨Z402,(R u121 Z1271 121),Z2274,Z3521⟩,⟨(R u27 (R u15 Z531 15) 27),(R u101 (R u65 Z1703 65) 101),Z2435,Z3927⟩,⟨(R u32 Z789 32),(R u37 Z1876 37),(R u114 Z2688 114),Z4081⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z462,Z1340,(R u62 Z2332 62),Z3670⟩,⟨Z599,(R u114 Z1758 114),(R u114 Z2583 114),Z3950⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),(R u120 (R u114 Z2791 114) 120),Z4103⟩⟩,⟨⟨Z173,Z1129,(R (R Z2196 u59 59) u171 171),(R u128 Z3240 128)⟩,⟨Z484,Z1500,Z2368,Z3816⟩,⟨(R (R Z670 u69 69) u79 79),Z1799,(R (R Z2618 u59 59) u179 179),Z3998⟩,⟨(R u114 Z925 114),(R u37 Z1969 37),(R u128 (R u120 Z2900 120) 128),Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
