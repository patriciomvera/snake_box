import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (lf 57727112241161) (lf 98531217785703672605851654) (lf 9298226494919463764140)) (node (node (lf 112710479126669) (lf 116558836432926) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 15906480269) (lf 25233924200)) (node (node (lf 30238650327059) (lf 138550679928886) (lf 30238650327059) (lf 30238650327059)) (lf 136351657132200) (lf 188022327394326) (lf 3522841)) (node (node (lf 6510092321) (lf 15772450916) (lf 6510092321) (lf 6510092321)) (lf 12953575599) (lf 15101272225) (lf 3260743))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (lf 385069) (lf 57729796874249) (lf 130857723101360)) (node (node (lf 96217938911367) (lf 14227767331) (lf 96217938911367) (lf 96217938911367)) (lf 11879686289) (lf 53331750412361) (lf 8389615677)) (node (node (lf 2214780937) (lf 14228676692) (lf 2214780937) (lf 2214780937)) (lf 16845856923) (lf 1008925627905638600) (lf 3424553)) (node (lf 811043) (lf 12953575613) (lf 1099008066820260004) (lf 3244369))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 972888033719779464) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 123156577386536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 15101206729) (lf 211114555015264)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 68725718605909) (lf 3309875)) (node (lf 125906229502117) (lf 1613893) (lf 1108012517094375590) (lf 3277149))) (node (node (node (lf 2751602697) (lf 116558702215196) (lf 2751602697) (lf 2751602697)) (lf 7449485359) (lf 1794255) (lf 16980549845)) (node (node (lf 696325) (lf 126455917625396) (lf 696325) (lf 696325)) (lf 12282388647) (lf 14430134419) (lf 3383707)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 15101190303) (lf 3162431)) (node (lf 127005338443943) (lf 117111747289221) (lf 1007723) (lf 3506535)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 89464347790445215167578120) (lf 127008023060679) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 126454441230366) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 7449747535) (lf 2056315)) (node (node (lf 47832446984199) (lf 116561118134336) (lf 47832446984199) (lf 47832446984199)) (lf 4228358203) (lf 14564384919) (lf 3408159)) (node (node (lf 106113677910161) (lf 15772467302) (lf 106113677910161) (lf 106113677910161)) (lf 12819325087) (lf 1859683) (lf 3408201))) (node (node (node (lf 13221601413) (lf 3309953) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 12101532530700077023240) (lf 1007715)) (node (node (lf 26939175854089) (lf 15435874339) (lf 26939175854089) (lf 26939175854089)) (lf 7084346957107568115856) (lf 53331750395921) (lf 14020088513050138345532)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311931) (lf 1794139) (lf 3162411)) (node (lf 29139809902597) (lf 12953559201) (lf 1099008066820014244) (lf 3391829))) (node (node (node (lf 11208351879) (lf 15771762704) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 630851) (lf 2056419)) (node (node (lf 1812127763) (lf 15771959336) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125476) (lf 8265082710607389065360) (lf 3187075)) (node (node (lf 87971467575436) (lf 125357748158536) (lf 87971467575436) (lf 87971467575436)) (lf 106115557138605) (lf 68725987057741) (lf 3506485)) (node (lf 1026919682631049348) (lf 55531042086981) (lf 57731273498697) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 126454307012636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243471) (lf 1053962173398220994) (lf 16443416757)) (node (node (lf 5704687621) (lf 105565330604086) (lf 5704687621) (lf 5704687621)) (lf 12953510069) (lf 6241820741) (lf 3244301)) (node (node (lf 2214846493) (lf 126458199326806) (lf 2214846493) (lf 2214846493)) (lf 34638576148511) (lf 1794207) (lf 3350935)) (node (lf 127005875364007) (lf 8412634141899923931268) (lf 2056427) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 127007486173319) (lf 16040714415)) (node (node (lf 43432789794823) (lf 138549069316126) (lf 43432789794823) (lf 43432789794823)) (lf 11215908654132681342992) (lf 14027448519) (lf 2072827)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 136903762043093) (lf 3178789)) (node (node (lf 123705863938193) (lf 16644923512) (lf 123705863938193) (lf 123705863938193)) (lf 12819226783) (lf 1876069) (lf 3162443))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 119311039013063) (lf 811059)) (node (node (lf 82209907356971112272592904) (lf 98967321215016) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3557187603) (lf 14027448521) (lf 139105000063164)) (node (node (lf 10404369013426366930962) (lf 15436636262) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311925) (lf 1794259) (lf 3309867)) (node (lf 55528357404677) (lf 565315) (lf 13208364209916567371846) (lf 3408215))) (node (node (node (lf 13356032135) (lf 10469269532) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 745539) (lf 1859763)) (node (node (lf 237587) (lf 105565196386356) (lf 237587) (lf 237587)) (lf 1499191) (lf 5704933395) (lf 3260675)) (node (node (lf 103364831715468) (lf 136352864600136) (lf 103364831715468) (lf 103364831715468)) (lf 139101174472877) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 30239321546759) (lf 97926681115943859833552900) (lf 57731273269289) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 10603487262) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 6241755205) (lf 16712130743)) (node (node (lf 3691175955) (lf 116560447045686) (lf 3691175955) (lf 3691175955)) (lf 16711688375) (lf 134154915848402) (lf 3522833)) (node (node (lf 4362346527) (lf 138552827412566) (lf 4362346527) (lf 4362346527)) (lf 11732412989545260630046) (lf 1695903) (lf 3522881)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 13429788191944845393964) (lf 3244399)))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (lf 11879653541) (lf 1646665) (lf 16040960209)) (node (node (lf 96216999387271) (lf 12885426211) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 16040714439) (lf 2056379)) (node (node (lf 819742003734659206) (lf 138551351017536) (lf 819742003734659206) (lf 819742003734659206)) (lf 12819325107) (lf 123709622493385) (lf 3227943)) (node (lf 1008911880453079184) (lf 4362592305) (lf 13134568224772871192612) (lf 3293515))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 119310502109321) (lf 2056437)) (node (node (lf 7674566190327676371080) (lf 13087604776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282405043) (lf 14027432137) (lf 8389599329)) (node (node (lf 981871590655615122) (lf 1925315) (lf 981871590655615122) (lf 981871590655615122)) (lf 95509714816837451367415836) (lf 16846119067) (lf 3244337)) (node (lf 125905692598437) (lf 1614019) (lf 127008828350631) (lf 3359067))) (node (node (node (lf 40134925950983) (lf 105563585773596) (lf 40134925950983) (lf 40134925950983)) (lf 1433647) (lf 1679555) (lf 16712114405)) (node (node (lf 237573) (lf 116560312827956) (lf 237573) (lf 237573)) (lf 1396149973036711958) (lf 14430150867) (lf 3416479)) (node (node (lf 10551816850933027127318) (lf 125358553464916) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 139100905971869) (lf 15101255887) (lf 3359035)) (node (lf 56628540137479) (lf 125908377215173) (lf 66527500509225) (lf 3539301))) (node (node (node (lf 900812293645844612) (lf 105563719991326) (lf 900812293645844612) (lf 900812293645844612)) (lf 12819226767) (lf 14027432133) (lf 16577781975)) (node (node (lf 5838725143) (lf 126456051843126) (lf 5838725143) (lf 5838725143)) (lf 16711590057) (lf 1761367) (lf 3408153)) (node (node (lf 4362346525) (lf 15772418144) (lf 4362346525) (lf 4362346525)) (lf 106115691372719) (lf 6510321697) (lf 3227973)) (node (lf 26940786663461) (lf 56630687948871) (lf 16980484301) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (lf 26940786647049) (lf 98531217821735768159698950) (lf 1957999)) (node (node (lf 112710479093893) (lf 117658348077086) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622121) (lf 1062963875027648652) (lf 16712130777)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 136352328237224) (lf 1540278906820018198) (lf 3244315)) (node (node (lf 88521357631633) (lf 136354743648356) (lf 88521357631633) (lf 88521357631633)) (lf 12953575583) (lf 15101206689) (lf 3293511))) (node (node (node (lf 11074084997) (lf 3178881) (lf 11074084997) (lf 11074084997)) (lf 368675) (lf 12101532530700077023300) (lf 130857723101360)) (node (node (lf 113811198828687) (lf 14362001443) (lf 113811198828687) (lf 113811198828687)) (lf 12953460905) (lf 53331750412305) (lf 8389501021)) (node (node (lf 270345) (lf 14362001475) (lf 270345) (lf 270345)) (lf 9224227824150620029082) (lf 1117015867454570708) (lf 3457321)) (node (lf 1351717) (lf 12953575601) (lf 1062975421309026468) (lf 3293521))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 972891882211819656) (lf 2023651)) (node (node (lf 188435) (lf 125355600674856) (lf 188435) (lf 188435)) (lf 837769598330101906) (lf 123709085524113) (lf 211114555015232)) (node (node (lf 4093878299) (lf 116561655005256) (lf 4093878299) (lf 4093878299)) (lf 103916399665309) (lf 53332555767885) (lf 3375413)) (node (lf 125906229436549) (lf 55530505183301) (lf 1108016365720617126) (lf 3318163))) (node (node (node (lf 4899086345) (lf 117658213859356) (lf 4899086345) (lf 4899086345)) (lf 4228243495) (lf 1925327) (lf 16980549813)) (node (node (lf 696373) (lf 12080472116) (lf 696373) (lf 696373)) (lf 12819292327) (lf 14698569875) (lf 3490055)) (node (node (lf 10671579279) (lf 138552693194836) (lf 10671579279) (lf 10671579279)) (lf 35738356244535) (lf 1843359) (lf 3211583)) (node (lf 127005875314855) (lf 125907840311429) (lf 1941739) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 118210990497927) (lf 16040911023)) (node (node (lf 918828892453707908) (lf 10604077086) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605713) (lf 5436465167) (lf 8389615707)) (node (node (lf 84023517546408279781031942) (lf 117660629778496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228341787) (lf 9076770979996205891734) (lf 3440927)) (node (node (lf 123705863954577) (lf 136354877866086) (lf 123705863954577) (lf 123705863954577)) (lf 105015642808479) (lf 6913040483) (lf 3457353))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (lf 876603) (lf 12101532530700077006856) (lf 1007699)) (node (node (lf 44531361898505) (lf 1925155) (lf 44531361898505) (lf 44531361898505)) (lf 1466419) (lf 53331750363153) (lf 139105000128748)) (node (node (lf 50029859659795) (lf 15301640259) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860085) (lf 8255152219) (lf 3195179)) (node (lf 55528894308389) (lf 12953460897) (lf 1892455) (lf 3473749))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 745549) (lf 2056403)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (lf 12685058213) (lf 1728595) (lf 3195139)) (node (node (lf 103364831715482) (lf 126457259802696) (lf 103364831715482) (lf 103364831715482)) (lf 106115557138589) (lf 53332555702301) (lf 3522869)) (node (lf 1368103) (lf 55531042021381) (lf 57731273498665) (lf 3473761))) (node (node (node (lf 92918464454791) (lf 10469859356) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 1679437) (lf 2040055)) (node (node (lf 10182981059645553131524) (lf 12214362166) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 12282405033) (lf 1531274456545771588) (lf 3211535)) (node (node (lf 35736342749213) (lf 14362173526) (lf 35736342749213) (lf 35736342749213)) (lf 34638307647519) (lf 1761487) (lf 3375425)) (node (lf 127005338427527) (lf 8412670172895966150788) (lf 1941613) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 11879653543) (lf 127008023044231) (lf 16040911055)) (node (node (lf 9961593105863934074886) (lf 11274616867) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702697) (lf 1712335) (lf 16980599003)) (node (node (lf 100615985488007) (lf 12885778496) (lf 100615985488007) (lf 100615985488007)) (lf 12685107379) (lf 123709622509769) (lf 3227941)) (node (node (lf 123708011454621) (lf 16912449643) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 13134568226422340206660) (lf 3195211))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 119310502125705) (lf 679987)) (node (node (lf 82209907429036952849072136) (lf 100066832859176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959873587) (lf 15101206735) (lf 139104597409980)) (node (node (lf 87421711769747) (lf 876611) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311917) (lf 2056411) (lf 3326251)) (node (lf 88253503491431971867082756) (lf 581699) (lf 13208364209916567371814) (lf 3473751))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 876635) (lf 1728691)) (node (node (lf 434195) (lf 12080144436) (lf 434195) (lf 434195)) (lf 30239992635415) (lf 6107619411) (lf 3293443)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 15101288663) (lf 3473719)) (node (lf 56628540153895) (lf 117111747322053) (lf 66527500738633) (lf 3375461))) (node (node (node (lf 110510650499205) (lf 92369580261406) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 7315497029) (lf 2023655)) (node (node (lf 5838659603) (lf 117659958689846) (lf 5838659603) (lf 5838659603)) (lf 16711606441) (lf 1098997070630109380) (lf 3277077)) (node (node (lf 6509830175) (lf 125359358771296) (lf 6509830175) (lf 6509830175)) (lf 106115691405495) (lf 1008926177661403294) (lf 3547567)) (node (lf 1035927981128999046) (lf 56630687899719) (lf 16980484325) (lf 3260783)))) (node (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (lf 11342749833) (lf 40136939708425) (lf 16040960177)) (node (node (lf 96217938927759) (lf 548899) (lf 96217938927759) (lf 96217938927759)) (lf 11879686313) (lf 1958095) (lf 16846119099)) (node (node (lf 963857191810515078) (lf 13422362691) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819325083) (lf 136904298930389) (lf 3309863)) (node (lf 303139) (lf 4362575905) (lf 13134568226422339960868) (lf 3342667))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (lf 128655344124076) (lf 119311039013001) (lf 2007267)) (node (node (lf 7674638247921714299016) (lf 109962437656616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 15101206733) (lf 8389599297)) (node (node (lf 981886983952629915) (lf 16643981379) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899516968988) (lf 53332555817045) (lf 3309873)) (node (lf 125906229469349) (lf 1630403) (lf 131407143297191) (lf 3391835))) (node (node (node (lf 1140924421) (lf 10469531676) (lf 1140924421) (lf 1140924421)) (lf 3288719399) (lf 1794253) (lf 16712114389)) (node (node (lf 434205) (lf 117659824472116) (lf 434205) (lf 434205)) (lf 1396146124410372118) (lf 14698586323) (lf 3482023)) (node (node (lf 10551816850933027127310) (lf 126458065109076) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 139100905906333) (lf 1843415) (lf 3522875)) (node (lf 88858040197222780681601030) (lf 117111478853765) (lf 893035) (lf 3359079))) (node (node (node (lf 9887797121271134789636) (lf 10603749406) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 15906513101) (lf 16577781943)) (node (node (lf 3691175943) (lf 12214689846) (lf 3691175943) (lf 3691175943)) (lf 16711688361) (lf 188022327492678) (lf 3424537)) (node (node (lf 6509830173) (lf 136354475212896) (lf 6509830173) (lf 6509830173)) (lf 106115691372703) (lf 6510223393) (lf 3293509)) (node (lf 22542605918217) (lf 56630151012359) (lf 16980484269) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (lf 10920688686960707141640) (lf 127007486189767) (lf 1648378493627121710)) (node (node (lf 112711552835717) (lf 123155906297886) (lf 112711552835717) (lf 112711552835717)) (lf 26941189333009) (lf 1695823) (lf 16712114393)) (node (node (lf 47830836371463) (lf 13087801408) (lf 47830836371463) (lf 47830836371463)) (lf 136352328220840) (lf 119311441748167) (lf 3277083)) (node (node (lf 106113677910173) (lf 138553766936676) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309471) (lf 123709622460577) (lf 3342663))) (node (node (node (lf 13221568645) (lf 3211649) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 12101424440460528091144) (lf 15973613744)) (node (node (lf 927837190414786694) (lf 15033172003) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 53331750395977) (lf 8389500989)) (node (node (lf 153933775552520) (lf 14362894422) (lf 153933775552520) (lf 153933775552520)) (lf 1548349) (lf 1117012018962530504) (lf 3506473)) (node (lf 29140078370853) (lf 12953575585) (lf 1099004218327990436) (lf 3342673))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 972891882211803272) (lf 2023635)) (node (node (lf 221203) (lf 126455112319016) (lf 221203) (lf 221203)) (lf 1482805) (lf 14027399313) (lf 211114554818624)) (node (node (lf 6241361947) (lf 117661166649416) (lf 6241361947) (lf 6241361947)) (lf 139100906021045) (lf 68725987057749) (lf 3391797)) (node (lf 810742502202318980) (lf 55531042054213) (lf 9076870067985174806694) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 123155772080156) (lf 40134926016521) (lf 40134926016521)) (lf 3154436111) (lf 1794243) (lf 16443547861)) (node (node (lf 3557007365) (lf 136351522422836) (lf 3557007365) (lf 3557007365)) (lf 12282290327) (lf 8043744303020015894674) (lf 3178761)) (node (node (lf 7010483411371519295630) (lf 123159664394326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356211759) (lf 1794263) (lf 3244351)) (node (lf 127004935774343) (lf 125908377182341) (lf 1958123) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 10920940892388331929608) (lf 127007083520135) (lf 1958095)) (node (node (lf 1171471) (lf 15771877406) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 7449731143) (lf 8389615675)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 3959840795) (lf 123709622509781) (lf 3490079)) (node (node (lf 123708011454623) (lf 138553901154406) (lf 123708011454623) (lf 123708011454623)) (lf 12819292335) (lf 15504023779) (lf 3490121))) (node (node (node (lf 1105927) (lf 86871082516496) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 114912455614661) (lf 1007667)) (node (node (lf 44533509529617) (lf 16643981347) (lf 44533509529617) (lf 44533509529617)) (lf 3691421747) (lf 12396576851988690042896) (lf 1139548161054703804)) (node (node (lf 50031738740763) (lf 15302418532) (lf 50031738740763) (lf 50031738740763)) (lf 35738221977645) (lf 6241869851) (lf 3244331)) (node (lf 55528088969221) (lf 869299194305052832) (lf 57731273482311) (lf 3539285))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 647235) (lf 2056371)) (node (node (lf 14161240211) (lf 138549740404776) (lf 14161240211) (lf 14161240211)) (lf 16443154597) (lf 5839167571) (lf 3227907)) (node (node (lf 846764701413228684) (lf 13422649416) (lf 846764701413228684) (lf 846764701413228684)) (lf 139101174472885) (lf 68725987057693) (lf 3359031)) (node (lf 30239724216359) (lf 97926090784102505085681668) (lf 66527500755017) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 136349911810076) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 5436448837) (lf 16712130791)) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (lf 16711606453) (lf 1098997070630109380) (lf 3293455)) (node (node (lf 53328528793629) (lf 15772336214) (lf 53328528793629) (lf 53328528793629)) (lf 11732417495893935570990) (lf 14430101663) (lf 3408193)) (node (lf 127005875298439) (lf 1630279) (lf 68726792429645) (lf 3162479)))) (node (node (node (node (lf 106662426886276) (lf 3187075) (lf 106662426886276) (lf 106662426886276)) (lf 97318121824393) (lf 7896134315035445444742) (lf 16040911023)) (node (node (lf 9961593105864873598982) (lf 12080021539) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783057) (lf 16040730831) (lf 16980598971)) (node (node (lf 118209782210711) (lf 15772155968) (lf 118209782210711) (lf 118209782210711)) (lf 12685107355) (lf 136904298930391) (lf 3309861)) (node (node (lf 123708011454609) (lf 16913358972) (lf 123708011454609) (lf 123708011454609)) (lf 1581121) (lf 13134568226422340206628) (lf 3244363))) (node (node (node (lf 4764852231) (lf 100065222246416) (lf 4764852231) (lf 4764852231)) (lf 1532079) (lf 119311039013061) (lf 1666398938913718322)) (node (node (lf 82209907429036952849055752) (lf 105564391079976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691405331) (lf 14027448465) (lf 1958079)) (node (node (lf 102815008792731) (lf 1925187) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 1794203) (lf 3178801)) (node (lf 88255274378863047984037892) (lf 680003) (lf 13208337187768711561254) (lf 3490135))) (node (node (node (lf 2751537159) (lf 98966515908636) (lf 2751537159) (lf 2751537159)) (lf 15906349229) (lf 12175328519692063703106) (lf 9224480056518695862450)) (node (node (lf 696339) (lf 13087703092) (lf 696339) (lf 696339)) (lf 34638307581975) (lf 5839151123) (lf 3326211)) (node (node (lf 86440483642843358226989070) (lf 117661971955796) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 103915996946589) (lf 1843419) (lf 3506487)) (node (lf 56627600613383) (lf 125907840344261) (lf 66527500738601) (lf 3391845))) (node (node (node (lf 110512261111941) (lf 98966650126366) (lf 110512261111941) (lf 110512261111941)) (lf 11745419407) (lf 5167947789) (lf 2023639)) (node (node (lf 2080563207) (lf 123157516910646) (lf 2080563207) (lf 2080563207)) (lf 12953493673) (lf 134154714497220) (lf 3277079)) (node (node (lf 53330676293663) (lf 126458870415456) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405471) (lf 1843297) (lf 3178821)) (node (lf 1035927981531652230) (lf 47833655336967) (lf 15906676941) (lf 3285391)))) (node (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (lf 11879653513) (lf 44535120453641) (lf 15973843152)) (node (node (lf 113810124972175) (lf 1597475) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766673) (lf 1695887) (lf 2072701)) (node (node (lf 270359) (lf 13423370312) (lf 270359) (lf 270359)) (lf 16845889723) (lf 136903762026697) (lf 3375401)) (node (lf 319523) (lf 4362477601) (lf 130307497435301) (lf 3178833))) (node (node (node (lf 79187223900077411688054791) (lf 109960827043856) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417261) (lf 972891882211819716) (lf 2007251)) (node (node (lf 7674638256168252850316) (lf 116559507521576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 123709085556881) (lf 8389402689)) (node (node (lf 981886983818403986) (lf 16644595832) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187765) (lf 68725987057755) (lf 3326257)) (node (lf 125905424130181) (lf 1728707) (lf 1108016365720846534) (lf 3490139))) (node (node (node (lf 2751537157) (lf 13087506460) (lf 2751537157) (lf 2751537157)) (lf 4228259887) (lf 1925325) (lf 16712114357)) (node (node (lf 696349) (lf 123157382692916) (lf 696349) (lf 696349)) (lf 1396149973036613654) (lf 14295916691) (lf 3514795)) (node (node (lf 10551816850933027094542) (lf 14227955796) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 7084401006900703232156) (lf 15101255839) (lf 3244349)) (node (lf 88859811084653856798556166) (lf 125907571875973) (lf 909419) (lf 3408231))) (node (node (node (lf 86321394720901) (lf 13087522846) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 15906480325) (lf 16577650871)) (node (node (lf 5838659591) (lf 15772074038) (lf 5838659591) (lf 5838659591)) (lf 105565331554472) (lf 188022327492630) (lf 3473689)) (node (node (lf 4362346513) (lf 138553498501216) (lf 4362346513) (lf 4362346513)) (lf 12953575607) (lf 1585320401323032608) (lf 3342661)) (node (lf 57727112241189) (lf 56630687883271) (lf 15906480301) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 113812943986823) (lf 1958119)) (node (node (lf 112711552966797) (lf 125354929586206) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 5436465223) (lf 136905708437720)) (node (node (lf 47832447049751) (lf 109964048269376) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 14564384967) (lf 3359007)) (node (node (lf 123705863954589) (lf 15435915366) (lf 123705863954589) (lf 123705863954589)) (lf 12819325111) (lf 123709555343520) (lf 3375433))) (node (node (node (lf 11074117765) (lf 3244417) (lf 11074117765) (lf 11074117765)) (lf 385059) (lf 12101532526851584983048) (lf 15839396016)) (node (node (lf 927837191354310790) (lf 15301640227) (lf 927837191354310790) (lf 927837191354310790)) (lf 12953460881) (lf 44535388905489) (lf 8389369917)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 1117015867454570696) (lf 3522857)) (node (lf 55528357437477) (lf 12953559217) (lf 9003074083391570215076) (lf 3375445))) (node (node (node (lf 10134610055) (lf 126453501706256) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 647245) (lf 2023603)) (node (node (lf 679955) (lf 11275165736) (lf 679955) (lf 679955)) (lf 4094074917) (lf 15101206673) (lf 3162371)) (node (node (lf 846764701413228684) (lf 123158724870216) (lf 846764701413228684) (lf 846764701413228684)) (lf 139100906021021) (lf 53332555767837) (lf 3473717)) (node (lf 1026915284316102788) (lf 55530236715013) (lf 66527500755045) (lf 3408225))) (node (node (node (lf 4899282953) (lf 125354795368476) (lf 4899282953) (lf 4899282953)) (lf 7449468967) (lf 1925339) (lf 16443547829)) (node (node (lf 5704687645) (lf 138550545711156) (lf 5704687645) (lf 5704687645)) (lf 9076653868811560468630) (lf 1744981) (lf 3178765)) (node (node (lf 1318945) (lf 125358687682646) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 14698602655) (lf 3277119)) (node (lf 100617059360903) (lf 7822338331541218279556) (lf 1925347) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 10920940892388331913224) (lf 127008023109831) (lf 1958063)) (node (node (lf 43432789811215) (lf 136350046027806) (lf 43432789811215) (lf 43432789811215)) (lf 11215841098488869093392) (lf 5302181903) (lf 8255135803)) (node (node (lf 118208171532435) (lf 125357211287616) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665754) (lf 119311441764553) (lf 3522847)) (node (node (lf 106113677893777) (lf 16643981419) (lf 106113677893777) (lf 106113677893777)) (lf 12819292319) (lf 1053968771944571074) (lf 3539273))) (node (node (node (lf 1543577607) (lf 9663963152) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 119310502125765) (lf 811091)) (node (node (lf 82208726765350394861289480) (lf 16912449571) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3959857203) (lf 12396644407632502292496) (lf 139105000128700)) (node (node (lf 10404368998033204142098) (lf 15435874371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977629) (lf 12765696388745191374874) (lf 3260715)) (node (lf 55528894341157) (lf 1597507) (lf 57731273252903) (lf 3359063))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 745551) (lf 1859795)) (node (node (lf 945853788618670227) (lf 100067638165556) (lf 945853788618670227) (lf 945853788618670227)) (lf 1098981675319574692) (lf 6107603027) (lf 3252619)) (node (node (lf 103364630364300) (lf 15772221512) (lf 103364630364300) (lf 103364630364300)) (lf 106115557073053) (lf 68725718556749) (lf 3408183)) (node (lf 56628003282983) (lf 97926681079912863791333380) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 138548935098396) (lf 110512261111943) (lf 110512261111943)) (lf 12819243183) (lf 7315529805) (lf 16712130775)) (node (node (lf 2080563219) (lf 109963377180726) (lf 2080563219) (lf 2080563219)) (lf 12953510057) (lf 118761551708356) (lf 3490065)) (node (node (lf 2214846481) (lf 136353804124246) (lf 2214846481) (lf 2214846481)) (lf 11732417495893935505438) (lf 1761439) (lf 3440961)) (node (lf 819750800968704134) (lf 47834058006599) (lf 68726792429613) (lf 3211631)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 11342766217) (lf 8486466157489704943750) (lf 16040714415)) (node (node (lf 87420906365063) (lf 12214255651) (lf 87420906365063) (lf 87420906365063)) (lf 12953460911) (lf 1695943) (lf 2056411)) (node (node (lf 118209782145159) (lf 136352327729216) (lf 118209782145159) (lf 118209782145159)) (lf 16845873339) (lf 136903762043081) (lf 3211559)) (node (node (lf 1008911880453079196) (lf 138555109113976) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738356162593) (lf 13134550210374361710628) (lf 3260747))) (node (node (node (lf 2617434119) (lf 105562780467216) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 114912455598217) (lf 2023669)) (node (node (lf 6493974569610265067656) (lf 11274838056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 123709085556937) (lf 137455464202430)) (node (node (lf 120407194837147) (lf 1597547) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 14698569883) (lf 3211569)) (node (lf 88255274414894044026257412) (lf 811075) (lf 13208364209366475784230) (lf 3539287))) (node (node (node (lf 4899020807) (lf 100066027552796) (lf 4899020807) (lf 4899020807)) (lf 15906218125) (lf 1695949) (lf 16980582645)) (node (node (lf 5704687635) (lf 109963242962996) (lf 5704687635) (lf 5704687635)) (lf 1396149973036711974) (lf 6107586579) (lf 3350935)) (node (node (lf 10551681742394114621454) (lf 123159530176596) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 139100905971885) (lf 15101288607) (lf 3522871)) (node (lf 56628540203047) (lf 112713432342661) (lf 57731139051561) (lf 3457381))) (node (node (node (lf 110512261177481) (lf 100066161770526) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 7315628109) (lf 2023607)) (node (node (lf 3691241495) (lf 125356540198966) (lf 3691241495) (lf 3691241495)) (lf 16711688373) (lf 134154915848388) (lf 3375385)) (node (node (lf 2214830097) (lf 15033262176) (lf 2214830097) (lf 2214830097)) (lf 12953575611) (lf 6510321745) (lf 3195205)) (node (lf 1384489) (lf 56629748359175) (lf 15906676909) (lf 3309935)))) (node (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 57729259986953) (lf 15973843120)) (node (node (lf 113811198713999) (lf 13422362659) (lf 113811198713999) (lf 113811198713999)) (lf 12953460909) (lf 1712209) (lf 8389615709)) (node (node (lf 188425) (lf 14227767363) (lf 188425) (lf 188425)) (lf 12550824091) (lf 136904298930377) (lf 3408169)) (node (lf 417827) (lf 11806208975238779502624) (lf 1099008066820260036) (lf 3211601))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 936859236700815496) (lf 2007219)) (node (node (lf 7674638256168252850312) (lf 117659019165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 14027432081) (lf 8120967233)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187741) (lf 53332555816989) (lf 3277107)) (node (lf 99517413499013) (lf 1859779) (lf 1108016365720846502) (lf 3244381))) (node (node (node (lf 4899020805) (lf 109961632350236) (lf 4899020805) (lf 4899020805)) (lf 3288719375) (lf 1695939) (lf 16980549861)) (node (node (lf 434181) (lf 125356405981236) (lf 434181) (lf 434181)) (lf 11437260579116744491030) (lf 14698602707) (lf 3547567)) (node (node (lf 10805829783) (lf 15772319828) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 1843407) (lf 3277117)) (node (lf 88859811120685952352403462) (lf 125908377247941) (lf 876643) (lf 3457383))) (node (node (node (lf 95118293082253) (lf 109961766567966) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 13758931085) (lf 2039929)) (node (node (lf 5838921751) (lf 136351656640566) (lf 5838921751) (lf 5838921751)) (lf 136352328237236) (lf 1540278906820018198) (lf 3490073)) (node (node (lf 6509830161) (lf 126459138850916) (lf 6509830161) (lf 6509830161)) (lf 106115691307167) (lf 15101272273) (lf 3211591)) (node (lf 26940786663433) (lf 98530627489893313900199942) (lf 139104127590573) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f24ccc3f309f5 0xe0411d499b899a 0x20743ea499d86ee 0x1b843d78500933f) (w 0x268e09286f71343 0x1ac2044c47f0111 0x1eba358c6b30c72 0x26963c386b39042)) (q (w 0x18c416d49a78a02 0x1f7c3aa89a98b6a 0x1ecc3da86db0dba 0x17440e986db8a02) (w 0x20843a649ab87e6 0x206a4d7c6f7135b 0x11fc0a749b1903a 0x168c31d85a89367))) (q (q (w 0x191c32885be8b47 0x26d633084f08b53 0xc5409f49b789b6 0x1bda4dcc14902a2) (w 0x49427e89bb8d66 0x18cc27e49bd80c6 0x13dc31e84ee937f 0x13de32584f089df)) (q (w 0xb624e0c6610d56 0x271608389c3855a 0x19844e3c6910d55 0x272e09981469393) (w 0x13344e6c10709fd 0xb0415f813c939f 0x274e07c850093a3 0x239c4e3c657138d)))) (q (q (q (w 0x17cc46f49d591ca 0x17cc4ac49d791ce 0x198c4cb49d992c6 0x190435549db8cba) (w 0x24640c6889093bb 0xdfc11d49df92fa 0x162c2d8437586ea 0x235c28e88d886ff)) (q (w 0x147448449e191ca 0x1aba4f1c917120e 0x20843d349e58d22 0x20743b649e78f5e) (w 0x27ae307827e93d3 0x115437588170f25 0x27be1a689e493db 0xd344f8c66313c9))) (q (q (w 0x1b843fe863493e7 0x27d632b86868ffb 0x1aba4fbc65b0d0d 0x1a1a4fcc69106ae) (w 0x25d44bd89fb8cda 0x1f7c3fd87b293fb 0x28064d6874293ff 0xdf4501c6070d6d)) (q (w 0x2244502c67b0d22 0x1ea2503c8771112 0x10242e04a09903a 0x1f363e787cc9417) (w 0x13b2506c4090a15 0x1a443564a0f87a6 0x284e2e389729423 0x15f250ac9ad0ed5))))) (q (q (q (q (w 0x257c4ce452d8a5a 0x28662fc89c8942f 0x9a6134826505ad 0xb5a50dc3d309dd) (w 0x13042c34a1d8e9a 0x2886043814c943f 0x288e32e865711cd 0x1ab2512c5f30d61)) (q (w 0x19844b04a278c9a 0x198446c4a298cae 0x1f0c3cc4a2b8cc6 0x28b611684550e62) (w 0xd442f2860f0475 0x28be356861f0682 0x187a518c40b0029 0x19843574a338c1e))) (q (q (w 0x198c1a686ae946b 0x28e619286ae946f 0x1cce11686d70e65 0x165a51dc4d909e1) (w 0x198c3574a3d8c62 0x8ea520c359147f 0x290e1c3838d0bf6 0x110a522c6950475)) (q (w 0x8ea523c44108f2 0x20743a24a498492 0x24f649e80148e8b 0x1eaa525c5f90d61) (w 0x2902526c7d70ff6 0xe1c11d4a4f8d22 0x27d633589f494a3 0x1ac2518c3bb1461)))) (q (q (q (w 0x20344054a538bd6 0x295641087da9017 0x1cc41164a578fa6 0x296633089e48e63) (w 0x189252dc47d0c39 0x21f400a4a5d8546 0x206e4f4881a90fb 0x1c86390880d0edd)) (q (w 0x19524f4c3d90b49 0x14743434a5f8d36 0x298e109862494c3 0x18923a8c80d0ea1) (w 0x1b32532c1ef04da 0x1c3968a67900a 0xd141ab823a94d3 0x1c533879486af))) (q (q (w 0xab41644a6788aa 0x1ea440e878894d7 0x29be15682d694db 0x29c61a3835b0475) (w 0x1b52539c1ab0b2d 0xaf406746d58dae 0x13ac31785928daf 0x1b6636c87a90faa)) (q (w 0xafc32a47a98f12 0x29d63e787b48fab 0x29e627d8a778eaa 0x189253dc1ab040d) (w 0x175c2cb4a7d893e 0x10c43124a7f8356 0x2342541c4151503 0x2a1617c82fb0d7a)))))) (q (q (q (q (q (w 0x2a1e028827303de 0x2a2648783c5120d 0x2a1a545c6bd11d1 0x17d42cf4a8781c6) (w 0x2a3e17d88b2951b 0x2992548c4cd09f5 0x148421880e3150a 0x1adc31c86870a0e)) (q (w 0x1442ba866d150e 0x11a2532c4e70b76 0x189430f84910bfa 0x17f430e4a858776) (w 0x8ec28385210862 0x1a5c34c84690d0e 0x1adc24b85e90c72 0x139c2ba83bb05c6))) (q (q (w 0x1894126861c950f 0x29940f48a869527 0xe4a532c5bb0cda 0x18e43434a8785f6) (w 0x1a1a54ac6b70a0e 0x140254bc65b0a22 0x1a5c2b94a9994ee 0x2a7635b84971537)) (q (w 0x195432c86010c3d 0x84c1c982310632 0x180218cc27305f6 0xc6254fc61d1526) (w 0x15cc22d84670a62 0x14413981ef092e 0xc6434c8a868633 0xc66028827303de)))) (q (q (q (w 0x196c4af8a850475 0x84c543ca810d0e 0xe2424b8569082a 0xeec13981ef0632) (w 0x13e434e80510aea 0x9b410981ee8633 0x10543438a811543 0xc6435b84970c72)) (q (w 0xc6627c80510776 0x2a1c12684310c39 0x1a6420a823b0d0e 0x125c2b485e90c72) (w 0x2a1e1dd86b7153a 0x2a1a54ec4311525 0x13e418c81e905c6 0x16ec02885750cda))) (q (q (w 0x242218cca650b72 0x7bc17d8a878d7a 0x196c35b827305c6 0x8ea551c0510c72) (w 0x125c20a4aa58d32 0x1a1c28389550a3a 0xeec53283191546 0xc662dd80510cda)) (q (w 0x1404532ca7705b5 0x1892551c0ff055a 0x2a0420a8aa78922 0x3e44d14aa98776) (w 0x20e40c1885a9557 0x2abe1408624955b 0x1c943c6c7cf0f19 0x1c0636f87009563))))) (q (q (q (q (w 0x2152559c3c509d5 0x1b340034ab581ba 0x1b8450e46cd8d9e 0x287632c859e8d9f) (w 0x187c312847b0c01 0x2ae62eb8426956f 0x297a55dc0610249 0x19c55c4a5f89be)) (q (w 0x235c1e288de9573 0x2afe39987f8957b 0x2b0647b83c511dd 0x2b0e429806710bd) (w 0x834393c6df0e4d 0x1b7c3ab4ac58f1e 0x2b1e0f0823a8eaf 0x1d2a564c1350299))) (q (q (w 0x29a411646df8dbe 0x1cb6396822c8e97 0x109a534c63105ad 0x1e5422a4acb80ce) (w 0xcf619e823a8f2b 0x2b361aa83430475 0x1a1a567c91510b2 0x2b4e32b8ad18a0e)) (q (w 0x8ec0f786950fa9 0x1894549826d0426 0x2b5e3368ad295ab 0x8c454285690725) (w 0x7bc17d8213156e 0x265454a827305c6 0x16ec028866d15ae 0x19b432c8ad095af)))) (q (q (q (w 0x2b6e2f985a095b3 0x1e2256bcad915ad 0x267c38f4ad9933e 0x2b5e18c8ad695bb) (w 0x1bf43c5c7fb0f15 0x2b860718ab495bf 0xb3a571c07d02a1 0x17fc2d04ae58556)) (q (w 0x2ba607b82dc95cf 0x17e4542824b0d61 0x1a4c34a84690476 0x5ec42c4aeb8caa) (w 0x26bc0924aed8302 0x2bc62a184ea95df 0x1b1e36486c7000d 0x2612364c0e311cd))) (q (q (w 0x288e32c8a230356 0x2fa579c2f71231 0x3744378183098a 0x9b44488953109a) (w 0xd9c033806104ea 0xbe448c88cd03de 0x1b743aa82dd05ee 0x240407f84ff0f6a)) (q (w 0x133402881cb07da 0x60457946dd80a6 0x1b8437b8af3824a 0x1b7407f84ff0f5e) (w 0x13341f682ed1202 0x1c8a36ecad712e2 0x1ebe37e87238ff6 0x1b2257ac9bb09fd))))))) (q (q (q (q (q (q (w 0x299427f46dd8dba 0x1ada57bc0ff055a 0x3b42804af986fa 0x2a962f48aa495f7) (w 0x49257ec0611081 0xc6436e4aff81f6 0x2c060b98aaa8dbb 0xb7237dc80d0df5)) (q (w 0x68c102480d86ce 0x2c1634886b69607 0x2c12583caa10c49 0x2c1c3368b0985c6) (w 0x148421885bb00a2 0x19b436e86570d0e 0x1b762ba84e715ae 0x2b5e48582f111e5))) (q (q (w 0x233a583c0f910ed 0x147420a4b0b81c6 0x2c3e1dd8955161b 0x19b42dd82731609) (w 0x13e455486869623 0x2c5606d885e9627 0x16ec0288b0903dd 0x2c4a584cb110cda)) (q (w 0x14458482130cae 0x2552584c66d0b76 0x2aa2589c4090a3a 0x16ec028821315a6) (w 0x2aa632b866d0d0e 0x1484207850515d5 0x16ec2ba83bb12be 0x1440f782e10b72)))) (q (q (q (w 0x141606d886285c3 0x2b5432586af14e2 0x2c3c4b688db0922 0x7bc17682e10a22) (w 0x2c445848b131552 0x1b742dc85bb00a2 0xb8632b866d0d0e 0xb6a2dcc2ad05b5)) (q (w 0x1692554c4ff0c66 0x19c0924ad387ca 0xc6618c896295d7 0x2c260d585d70415) (w 0x1b86370874d05b5 0x1b7418c474d81ee 0x4cc0a542e185c2 0x1b7603f80bc8633))) (q (q (w 0x2c2256fcadf0249 0x4cc0674b0f80ce 0x1a1c54b8b0c9623 0x125c586c65b0776) (w 0xb86028866d05c2 0x1c72589c8210f0d 0xc7c32a4b179042 0xc541af431f8642)) (q (w 0x29613a80a49633 0xb7c58dca7709fd 0xcf61a4833c85bf 0x18e424b8a830d0d) (w 0x7bc1398a950d6e 0x2a0e0288aa10776 0x17a434b8a851549 0x8c411c8ab6963b))))) (q (q (q (q (w 0x1a1c1c986570cb2 0x105435b851f0ac6 0x78417d8b1d092e 0x16ec3368aa11506) (w 0x2372550c0510776 0x2a8447a89651546 0x2a0c17c83ed0396 0x2a8633685bb05c2)) (q (w 0x237458ec0e312ad 0xbe45508a970ab6 0xb842dd866d1506 0x1a1c54e84149507) (w 0x1adc31c8aa5092e 0x2a0c0f482e3152a 0x16ec02883bb0cda 0x83455884269507))) (q (q (w 0x13ba54ac067078a 0x1c9c1034a9d8782 0x2ac631885949543 0x2c7e312847b0c3d) (w 0x2c8607b8aef15d1 0x832591c275014d 0x37442b4b2580ce 0x2ca604d80be964f)) (q (w 0x2cae336858d0b81 0x2cb600580090235 0x8ea597c07f02a1 0x29b42154b318c2a) (w 0x4fc1a7814e94db 0x822042c231010a 0x138428542098e4e 0x20f2599c67d0222)))) (q (q (q (w 0xcf259ac06700c2 0x220259bc34d132a 0x2b8446c4b3981f2 0x8ea59ec65b1677) (w 0x169a59fc33f069e 0x205c3bb4b418782 0x2d0e4ff84fe8eef 0x16d25a2cad9084d)) (q (w 0x13042224b478c5e 0x26964d284269693 0x16d25a5c58d0b7d 0x1ed431887cf0fc2) (w 0x161a16fc4ff05be 0x29342c944b7896e 0x29362f586ac8f6b 0x161a3efc7fb0fbd))) (q (q (w 0x2c5c3ed4b4d8976 0x1f5e3fd87d6962f 0x13fa3fdc09b04fd 0x1acc4034b4f968e) (w 0x4d41914b518a02 0x2d561e0859696a7 0x2d5e2ec85cf1295 0x29225acc5f30d59)) (q (w 0x1142e04a4984de 0x2d7632486b696b7 0x18925afc6730b8a 0x12040454b618982) (w 0x1b5636a800696c7 0x17025b2c1d31315 0x2be25b3c58d0cf2 0x2fa57cc6390c6e)))))) (q (q (q (q (q (w 0xe345284b69812e 0x2dae30186b694a3 0x110a5b6c58b0b65 0xc5c32a4b6f881a) (w 0x1dc63b9877096e3 0x16d25b9c4c70181 0x2dde1f98b758b16 0x110a5bccaa50d6d)) (q (w 0x12405b4b7b8982 0x2c4c2134b7d8086 0xf542cf47db8fb6 0xd0411d4b138bea) (w 0x16342de4b7f86a2 0x2e0e14b8b7e9703 0x2dea387c7730e1d 0xcd442f4b85881a))) (q (q (w 0x41c4804b8792a6 0x9440e34b899122 0xa40444b8b804e 0x2c8e0248b228113) (w 0x105a052c0490149 0xefc2c744178776 0x10561dd84148b1f 0xfaa272c3bd09c9)) (q (w 0xee41f343eb8772 0xfa61dc83e887cf 0x2a5a300c5e30c01 0x195c5114a978cde) (w 0x17c62ed85f09447 0x77a0edc19d03b5 0x6740ee41df833a 0xade0cf82b683bb)))) (q (q (q (w 0xf3a1e8c3b107a1 0xecc1ff43cf8762 0x100e1d9840287ff 0x6ca200c3b30801) (w 0x177430241b38336 0xf361d883cc8c0b 0x6da0dac19b0369 0x198c4fc41b78336)) (q (w 0x27a633289e893f3 0x2b4a573c65f15cd 0x17245bb4ad38cca 0x2e36083880c96ef) (w 0x2a52542c2331509 0x116c0424a958bae 0x2cf632e8b3c810b 0x1a369c6d3000d))) (q (q (w 0x1b4400346cb8d96 0xf6371803c800f 0x8b2368c7290459 0x1cbc11646e38e56) (w 0x1ca639f82b6845b 0xc3a15bc741056d 0x1d6c187472b8eb2 0x1cbe3c88454861f)) (q (w 0x115239fc79308a9 0x1e6422a47418f2e 0x11563cd84548eb3 0x14ba3adc7b90a5d) (w 0x1ef429747918f76 0x1e4e3ff86348a5f 0x18d23cbc8030c69 0x208438346359002))))) (q (q (q (q (w 0x1cae410872a8e0f 0x1e423adc8210eb5 0x20743c94791903a 0x1bbe3e786ee8f27) (w 0x1c3237fc7cf0dfd 0x1f3c01e470d8f9e 0x14be3e7852e807b 0xc3a378c7730de1)) (q (w 0x20543b0430f8ee6 0x1dce40a87ec8ec3 0x1cba368c8150da1 0x205c3f3472f902a) (w 0x1b2e40b86ca8f33 0x1cfa371c8170dc5 0x2014389473f902e 0x1c6640287188e27))) (q (q (w 0x1fca3bcc8050ef1 0x1fd43c0479b8fea 0x1e3fa80068f03 0x1d02116c7f50459) (w 0x1f0c37647418fea 0x1dee3e1877a8ddb 0x1e8a3c1c7c30f05 0x1f0c36947a38f86)) (q (w 0x1d663e187588da7 0x5239ec7690e79 0x117c00a47699272 0xef61de801488bf) (w 0x521dcc3b90029 0x24dc00a47b9913a 0xebe1d780148f77 0x521ddc3bb0029)))) (q (q (q (w 0x116400a43bf877e 0x1196232801488b3 0x523dec8b90029 0x247400a47c3925a) (w 0x1f9e49080148f9f 0x523f6c9050029 0x249400a47f39282 0x1ffe47680148feb)) (q (w 0x52400c9310029 0x235400a48039252 0x205641d8014900b 0x11a200ac85d0029) (w 0x3423440138026 0x460088468801b 0xef2042c00b0109 0xe7a234c011001a))) (q (q (w 0x205e1b389c5142a 0xb2240ec1ab0b35 0x11a2410c1ab147a 0x136c2f185f90abe) (w 0x198427889c109ba 0x13741ed83bc88d3 0x20ee33084f109de 0x21762ec85d51291)) (q (w 0x227626083d90889 0x20863a2899f1041 0x3400880131279 0x41c16c48b99322) (w 0x19ec2e048d586ce 0x24163ab82d891db 0x24762fa84bb0c39 0x24862aa855f0021)))))))) (q (q (q (q (q (q (q (w 0x28b2492c2550d5d 0x165c2ed824308e6 0xfcc47049298b2a 0x181c30f492d91ae) (w 0x13541fa86cc9263 0x250a49bc4fd0a02 0x23ba49cc9590ba6 0x237a4a0c87f06ce)) (q (w 0x254a50ac8d70ba6 0x16a2516c9850ba6 0xcbc40b4a3d8c0e 0x17dc0f08aa4865f) (w 0x181c49886b70b7e 0x16fa40bc58d0ce6 0x19dc2c6860703c6 0x2e461e084f4971f))) (q (q (w 0xf325c9c0ed0a15 0x2e2c0a84b958eea 0x13442678a66972f 0x2e6e55882d89733) (w 0x1ac4357824d1489 0x73c0ea874a849b 0xa7414a823a948b 0x83c02980c0853b)) (q (w 0x2e760fb81a31716 0x4ba5cfc0f10d99 0x74c5b640c98192 0x2e8e15d8b529743) (w 0x2e9609282d50419 0x6b45d3c2b30e95 0x81a5d4c20b05ae 0x33a5d5c19d0336)))) (q (q (q (w 0x4cc15e84e1021e 0x1c9c3808ba4819f 0x42c00386f4821f 0x35407d86d4974b) (w 0x1b525d6c12501c2 0x3545d6805d00aa 0x2ec615a82d8975f 0xba447f4bb381e2)) (q (w 0x2ede29d84ea976b 0x2ee61be838310ed 0xb625ddc5651171 0x1a543574bbd8c66) (w 0x1bce00386f2977f 0xf325e0c0f70249 0x2f0e2c98595035a 0x2f1641b818310b1))) (q (q (w 0x11f4167802b07d1 0x13c427a864d0a1e 0x136433186af0d62 0x2f260e985b4978f) (w 0x198c2784bcb8b16 0x15b42b388b8979b 0x2f3e06886d28adb 0x1fb25e8c6631475)) (q (w 0x2f4e00680110026 0x66c16d81210415 0x1c9c3ab819d033e 0x19c1e2842a8243) (w 0x2f5e0e882da97ab 0x2f6603e80730181 0xeb25b4c06d16d1 0xba442b4bdb8706))))) (q (q (q (q (w 0x4925eec17b15da 0x229a5efc05501ea 0x2f860cd81a10b2a 0x20b25cfc0fb173d) (w 0xb625f1c18f030a 0x1c3c0ac4be581ee 0x38406a86cc97cf 0x2fae04b87f297d3)) (q (w 0xc241b7822d0ecd 0x1d9e1b083ac845b 0x13d423f802907d1 0x13c25f6c66902a2) (w 0x19a44838bef8a1e 0xec42754bf189b2 0x2da43f94bf3876a 0x213406784c517b2))) (q (q (w 0xc0a5fac86f1122 0x82a5fbc2cf0572 0x1c0402a8125006e 0x17ec4ce4bf98e4e) (w 0x5cc0bf8bf497f7 0x2f6a5fac16702f6 0x1e6439b4bfd830a 0x11bc5ffc2910be2)) (q (w 0x1f942f84c018486 0x2202601c5db0e5e 0xeb2602c34d178e 0x3014603c5fb06ea) (w 0x1cd2604c5e3069a 0x166a605c2910da2 0xedc5e14c0d803a 0x12b43cf87770e7e)))) (q (q (q (w 0x18c40fc82d6981f 0x204c3ab85930b36 0x17c2608c809133e 0x1b543be4c138486) (w 0x30561d8801d079a 0xd3433185eb1421 0x303c2ef8bc2982f 0x1e7c3bb87991826)) (q (w 0xe2c3fd4c19895a 0x4940ff82da9837 0x303260ec7010eae 0x3ec3658c0d835a) (w 0x2f0c3188c1d01e2 0x1ddc3cc8c1317c2 0x12b460c879f08a2 0x1e66404899f1026))) (q (q (w 0x2f0e1d983b11571 0x165260cc1a315c9 0x9dc1ab4c1f8bbe 0x2f6c43b4c218bca) (w 0xb72611c34b05d2 0xb5a612c25d04b6 0x66c1054c2784ba 0x2acc2564c29833a)) (q (w 0xf2436c4c2b899e 0x6245ed4c2d8bda 0x3d40d686cc985f 0x19c092820b01de) (w 0x1cbc3ca879d095a 0x3ae37980ea8e5f 0x16d2379c56f10f1 0x96c5b6479d8072)))))) (q (q (q (q (q (w 0x3ec60e4c3184c2 0x302c39b82b30d96 0x1f5c4074c338522 0x162c3408595186b) (w 0x30e61748902986f 0x6b409280c30da9 0xd2c4374c3b8406 0xdc3ce4c3d869a)) (q (w 0x24fc60b85928f3b 0x1a0261fc3b1076e 0x20443404c419012 0x1c044094c438dfe) (w 0x311e3408c45824a 0x2f760b38c2317b9 0x2e92503c56f140d 0x80c092879d0186))) (q (q (w 0x164c2ca83b1003a 0x30c42be8c0117c2 0x1c044cf8a550f9a 0x204c40488071022) (w 0x2f74503858b0d02 0x16c25d2c2810de6 0x1e6c3c0860507fe 0x12ac251810b0dea)) (q (w 0x4942be879d0186 0x20443808a550f9a 0x162c3408813100e 0x2e940308285140e) (w 0x42e14086f317ba 0xeb41c18c051121 0xdbc5cd46f5987a 0xa441128243047e)))) (q (q (q (w 0x1e0661287650e72 0x1bd448c8a4f15d9 0x1cd237ac17b02ce 0xacc148836f0ec2) (w 0xb7410582db047e 0x1e045f4812303a2 0x1bd408e8bf3184a 0x1d5c140817f0242)) (q (w 0x30042ca41218e4e 0x307461282030c62 0x48e3808757024a 0x22244ce86071609) (w 0x15bc44886f5911a 0x8f411f8c370cea 0x1cd63798c010522 0x198c3b0c56f1121))) (q (q (w 0x82c15581a3059e 0x1cd412e825b05ae 0x47c06e86f3187a 0x3845f986cb0e6e) (w 0x3ec50487270eae 0x20244cf812301e2 0xf3239ac6811026 0x11bc609478188da)) (q (w 0x1df43c0859b0f37 0x223636686d50fd2 0x223422684490f31 0x267c033805d0406) (w 0xb5a503c6811012 0x1ce4148825d15ca 0x8fc0fc81ad0d9a 0x15bc37a4ae58346))))) (q (q (q (q (w 0x177c619823d0cea 0x30042cd8595003a 0x2b94105825b03a6 0x1bcc3b08663069a) (w 0x3c407d87270eae 0x1ae4404899f0246 0x1bd634088130d7e 0x11342248bc30f31)) (q (w 0x1e3439a8a070dea 0x48c07880fb1022 0x20244cf8a090242 0x1afc35c86811026) (w 0x89c6008be08deb 0x1ae435f86f50e6b 0x1bd63408809133e 0x18923ccc5e317f5))) (q (q (w 0x15bc4448a078c0e 0x2ebc3fc86051742 0x30a4504828117e6 0x2e6e2c5859295cb) (w 0x1154396830b0f21 0x18a431785df0d9a 0x30442c981ad1876 0x1d8461f8c170b36)) (q (w 0x3c45728c150de6 0x12a40928c2901f6 0xa2414284ab0946 0x15f424f86f500c2) (w 0x267c52a87cd0242 0x204438087271412 0x1a044098809100e 0x42e35c86bf0216)))) (q (q (q (w 0x122c1b6813102b5 0xa442568225089e 0x300436c846d078a 0x113c2258c2a8243) (w 0x97412f815b0262 0x1ce43d081210452 0x37436687650e06 0x2fcc0708bdf01aa)) (q (w 0x19c10541219412 0x30dc44681df02b7 0x1ce438b8291047e 0xdb660086cd0d96) (w 0x177c236875b0e5d 0x122c2ca859b0c52 0x4940ab820303fe 0xdb406380c501de))) (q (q (w 0x7fe6008c0d17be 0x11242288bc3181d 0x30040ff844d1266 0xdb650388f883ff) (w 0x24543318357059d 0x114615c82e91232 0x47c10581a306da 0x96c12f8c3102ba)) (q (w 0x4840ff825904ba 0x1f342be849f0e6a 0x1c3c4cf8a550f1a 0x201c40887010e4e) (w 0xa0434088131012 0x1cdc148412182e6 0x183c1c68b0483ff 0xdb622882e91232))))))) (q (q (q (q (q (q (w 0x23a2228c80b0d01 0x2842245c90113e6 0xb3448c89151486 0xae417382e90596) (w 0x1c8c4078680859b 0x72c37ac20b0947 0x3b41b681a3059a 0x310c245867d024a)) (q (w 0x486090806102e6 0x48a397c2e91131 0x1f34092857d00c2 0x20244088701133e) (w 0x48407b86811026 0x1afc35c810b02e6 0x11c423b859a8217 0x35406885508243))) (q (q (w 0x1e543a086cd0f82 0x11c61218bfe8247 0x1ac239ac4d917dd 0x19343574739980e) (w 0x198c1a68741859e 0x264c4f989128ecb 0x1f062748c148f23 0x2422405c5790215)) (q (w 0x290e174888d97e2 0xba43794ae58a76 0x122c33e836c974b 0x97412f815c86db) (w 0x2f7623b859284bf 0x1d823a0c6630e81 0x3dc3798be18eca 0x1a044098701024a)))) (q (q (q (w 0x80e0d1820306da 0x290a5f7c66912c5 0x2b940918a438a86 0x494033805d00aa) (w 0x1de43df85508247 0x13a43e083cd01a2 0x97c238859a8aa3 0x204c404870f133e)) (q (w 0x1efe334873488e3 0x1a025f8c95312c6 0x113c5d2855108e2 0x17402a8061088e) (w 0x310c092812300ce 0x1152091c48b0f22 0x17436a8ae51486 0x3bc3c886f500ce))) (q (q (w 0x2ea238cba517be 0xba441b8907098a 0x82c029806700c2 0x11c42428b230946) (w 0xdb416681cb0502 0x3b45d281530cfa 0xdb45c58c430916 0x48e10181f70246)) (q (w 0xad403387c10b2d 0x1c0460e81250c62 0x1d82090c12117f2 0x1bcc09080f713e6) (w 0x20244cf812101ee 0x80c09186811026 0x2262085c10b1016 0x240a090c8af13e6))))) (q (q (q (q (w 0x484085893f13e6 0x181c20485bc8217 0x48e26c84f48243 0x42a101cc130b35) (w 0x19c214410b8d7e 0xdb62ed8c1e859b 0x2f0c48f87bf1235 0x1546250842888e3)) (q (w 0xee23c8c0c301d5 0x1efc440480b8056 0x1efc4774a4390fe 0x12ac21547bf91e2) (w 0x42e35c810a95cb 0x2944591c1e905cd 0x1abc12a858f06ae 0x198c34886ab0caa))) (q (q (w 0x15457f4ba58572 0x2fe600d820a95ff 0x3400980110f85 0x2c1424d856517f7) (w 0x28442fc85fb133a 0x2614331834d0cea 0x243c5ffc9810d72 0x48a085c10b0d7e)) (q (w 0x1741074c018782 0xdc3c84c05835a 0xde5d5820d024a 0x2e923c8c66317dd) (w 0x14242784ba5922a 0x246448484d9174a 0x1426174867d0f22 0x242442c8359178d)))) (q (q (q (w 0x1e344084ba59232 0x122c35c8508978f 0x2fb2284c6bf0d72 0x13c4287883d031e) (w 0x170a5f7c34b09b2 0xfaa603c6750c0e 0x5445ec843f08fe 0x63c26282a70812)) (q (w 0x2fbc4a1883f12b6 0x3ac15a82db03a6 0x11fe1a58aff058a 0x303606780970fcd) (w 0x258c1538c090d61 0x290c0c28bef107e 0x30f43c8847f01ee 0x217c39a886088ff))) (q (q (w 0x184446847f1813 0x11c401b805300ce 0x1e446028bab058a 0x1284600842a806f) (w 0x1e5439a890700ce 0x240c48989090d9a 0x2fc2238c79115fe 0x1cd63c8847f93de)) (q (w 0x258a5f8c9e512a5 0x1cd2600c79113de 0x1c043c6847100ce 0x303e34088111026) (w 0x109c608c4a10805 0x48c39a83c10856 0x3004607820d03a6 0x11c461f86cb0efe)))))) (q (q (q (q (q (w 0xdc29f854b01a2 0x2eac60286b90f22 0x1c9c4cf878d15fe 0x202440887570e02) (w 0x42c28486811026 0x293c48c40378d7e 0x1514284c85908e3 0x1d04480453f8a8e)) (q (w 0x83a2a5cc3d05d2 0xba424547358946 0x151435f853f1803 0x2643f9453f806e) (w 0x265415d82bd0476 0x2fc060807f059e 0x13141538bd9173a 0x30f4437884d031e))) (q (q (w 0x4fa04cc06100a6 0xa5c11d4b9d830a 0x2fc44f28098981f 0x204c3938099987a) (w 0x2faa5f8c0670d02 0xc2c0984beb819e 0x224407b815702ba 0x2f6405f808d17d6)) (q (w 0x21340c784c5054e 0x2fc4331886f12a6 0x1c3c029806700c2 0x2eac06a80070e0a) (w 0x1c0457f80e10e4e 0x1cb2185c6811026 0x164c31485df0e56 0xb4c097833b0be2)))) (q (q (q (w 0x3dc27481a7039a 0x43c092820f041a 0x1c143af87e90616 0x142461f80070d9a) (w 0x2bfc07080d51756 0x201c3808727133e 0x14fc34088131012 0x15142a185470a76)) (q (w 0x42c16286bf006e 0x2f6460680be806f 0x4be4a184c5054e 0xb4e6048bef107e) (w 0x19a441f812f10c1 0x19c521812f85a6 0x1cc3f342d380a6 0x33c41f894300da))) (q (q (w 0x256a067cc0917de 0x18ec33489431416 0x1efc0e980cf0c6e 0x72c52182e9025e) (w 0xd645cb8bf6819f 0x59c57689190cc6 0xa9c39c412f8302 0x254c4a7883d10fe)) (q (w 0x21341538bf48617 0x15e401b433b82fe 0x142635c8ba4806f 0x242229fc91517a5) (w 0x15ac2b2853f1432 0x15e635f86b91232 0x166a382c6b90f21 0x1ae423f459b8346))))) (q (q (q (q (w 0x68c3a0876088ff 0xba4245873501ee 0x1cae6218395024a 0x265414b860f156d) (w 0x1cac1a68349166e 0x15e423f80670d72 0x1b6223fc7050216 0x2162237c46d08de)) (q (w 0x1ae4238857981ba 0x2462238c47f0d7e 0x262382c6bf0d72 0x1a04409872701ba) (w 0x83c0d18be08133 0x3dc34088130e4e 0x26409282e90916 0x267204ccc43072a))) (q (q (w 0x63c06083ad00fe 0x122e4ca8c3d10de 0x1cae1ca80f71801 0x213426282a70915) (w 0x494029806101ba 0x254c3b0872b1886 0x42c35c80990cc6 0x304204cc47108fe)) (q (w 0x2f54213878503a6 0x1e3457f8baf041a 0x204c40887010e4e 0x1d942a5893f0d02) (w 0x1cd40d1819b0d72 0x26403383c501ba 0x266085847f08e2 0x33c238c4a30419)))) (q (q (q (w 0x1422067c88d05a6 0x2fb2169c17b0302 0x27944b1886f09b2 0xb4c35c8791187a) (w 0x59c08580cf0832 0x5fc0b9818102f6 0x1ae409740cf8132 0xec533412f83ee)) (q (w 0x133c268846f0942 0x8342758bd5084e 0x20443938a090f1a 0xf1403388131012) (w 0xc2c4f8833a85a7 0x5ec0b386b9187a 0x4be097817f02e6 0x1b645f985db05a5))) (q (q (w 0x1a041e288091412 0x19c39a819b035a 0x42c04c80cf025e 0x177c2c94037806e) (w 0x3dc16d40998bb6 0x42e3ef880e819f 0x1afc487412f8d02 0xdc5ff803705a7)) (q (w 0xdc2ea82d2806f 0xde01b85d517fe 0x1cc2169c60f06ad 0x16fa185c283050e) (w 0x242a19dc60b03d2 0x1fd2237c0370d7e 0x25b4009800d0022 0x1ae44f9897088ff))))))))) (q (q (q (q (q (q (q (q (w 0x245a01bc03708de 0x2792237c0370d7a 0x27e45288b0505a6 0x19f44ed89971322) (w 0xb9c0e5820a85a7 0x133c275448b8e4e 0x152e1e289608a13 0x25bc23782d30605)) (q (w 0x832169c03703ee 0x262c0e98ba1162e 0x10aa237c6030c0e 0x49425586fd0f16) (w 0x223c0c780f71096 0x48c5fe8bed0782 0x21b433484d90696 0x25442a2854d12c2))) (q (q (w 0x165431486a88bb7 0x267c121823f0482 0x4b439f472b9362 0xa441b4873702b2) (w 0x1284252872b1816 0x1f2412f857d0956 0x1be437b86fb0e0e 0x223a096c0f7024a)) (q (w 0x176c096825f8ade 0x24ec4c788ad0502 0x19c4c185d7072a 0x4b617488ff12a2) (w 0xa7c14b899d16f1 0x13b42a584268e6b 0x141c31c864b07da 0x11f44ce86b716be)))) (q (q (q (w 0x15942b588b90bfa 0x74c24f898b0c46 0x1f24106857d0396 0x1bf437d87230f16) (w 0x19d42eb846f0e6a 0x3dc12f454b9322 0x1cd42ed854b024a 0x175c4c8812d08de)) (q (w 0x19d44a880671306 0x27ba096c2e911fe 0x25bc096899713b6 0x109a096c2d3006e) (w 0x2b74105425f878e 0x11be2c581d30b2e 0x82a2a5c5fb0d61 0x2bbc16e45db83a6))) (q (q (w 0xa9c0c483ac8e73 0x2e8424685b48ebf 0x1e460e9858b0b96 0xacc15a836b0e95) (w 0x1efe07b80cf05ba 0x1652446c607163d 0x1efc0d382070486 0x1f743ab8727133e)) (q (w 0x14bc31a47bf8fc6 0x135c345853d0256 0x1b2c39f8997056a 0xffc311877f0bf2) (w 0x2e842da87910c06 0x24ec4c788ad0f7e 0x172c0e9858b08d6 0xa9c446898b0257))))) (q (q (q (q (w 0x17402a80611096 0x2232297c4b90832 0xf231ac6070e6a 0x6b4095809107f6) (w 0x1c9c106820b0502 0x3dc3c887e30fc2 0x69c55f403d83a6 0x82c159836b0c0a)) (q (w 0x1c8c06782dd1742 0x1bdc37e89ad14aa 0xf4048c1d301ee 0x18d44c581250b96) (w 0x22e407b84b90a5e 0x15942b7856b111e 0x22b433a82e911fe 0x25bc4c18991131e))) (q (q (w 0x4b420c82d3006e 0x4ae33484f0807b 0x17042de82770475 0x1abc2fd86490d2a) (w 0x127c2be412d8d62 0xfee204844285a7 0x14be25884b91171 0x12fc05e8163028d)) (q (w 0xa9c1a5856d0102 0x21b448b888f1096 0x5ec0c0817302fe 0xdc4b7803d02ce) (w 0xf634a86ac806f 0x254a0b1c9af1765 0x136428886bd179a 0x2904561456d80ce)))) (q (q (q (w 0x1af44a9869101ba 0x19c0fb856d1286 0x15b60338907006e 0x258a3dfc6bd12a5) (w 0x182c2e147dd8d7a 0x1c8c1cc820c93df 0x17ac36c4a0b8dfa 0xd5c2fd86ac8db3)) (q (w 0x14442784a438476 0x2b0e32e8abf89b2 0x202a577cbdf17d1 0x341f4480b8022) (w 0x1af4527890096f3 0x2b0c47880dd10ae 0x2b0e01b82ed11d2 0x2e7c36681630249))) (q (q (w 0x2e5e2678bb682c7 0xc2c25084a50eb2 0x1c8c3c5820d17aa 0x175c37c86fd1412) (w 0x12845ea4759878a 0x43c237878f0806 0x1cb41cc81a7152a 0x3845d68b9f0f0a)) (q (w 0x1d663ac812515fe 0x1e2c2c9879b17a9 0xb5c3a78753133e 0x58c3f4872d0566) (w 0x175c2c5846f035a 0x1e6e39c80fb078a 0xacc367c6cf0e39 0x69c3cd872d041a)))))) (q (q (q (q (q (w 0x175c23781ad02c6 0x1e6e39c80fb078a 0x834390c721073d 0x1e6c11482830672) (w 0x6b40d381630eba 0x3ec1e285d708de 0xd643a041638e72 0x30a456e85968f37)) (q (w 0x83a56ec19b0342 0x1e0c371830b034e 0x109c25084030efe 0x1bf4391878b17aa) (w 0x2b741b182d5024a 0x7340e985d7078a 0x103c29f42d583a2 0x2904525812d0d26))) (q (q (w 0x19742a2891906b2 0x22023bfc9150cde 0x144427947838ade 0xd9c5d2c78309b2) (w 0x1ce407b8ba4975f 0x2e961e0865d175e 0x2e4a5d7c56f1281 0x1bfc55c812507da)) (q (w 0x83408787250f1e 0x1e0c2eb84d90a22 0x19bc1b38399175e 0x15bc43f410f85a2) (w 0x3dc55f87828733 0x19745d2810f0e72 0x15bc443410f806e 0x2e4a5d2c3671727)))) (q (q (q (w 0x43c5d2873901ee 0x2b465688c06821f 0x74c55f866f12b6 0xdc32e810f0396) (w 0x43c55f8908821f 0x2b0c2b680370cba 0x14ec3d48ab8821f 0x1fac22a84031826)) (q (w 0x1ea62eb83c50f0a 0x2c82445c56f1115 0x15bc43d4b2186ce 0xd8c1b287589727) (w 0x1d661e285d715ba 0x1c9c10682871751 0x12845ea878f0eae 0x2ea61e285d715ba))) (q (q (w 0x150c25287cb0af9 0x2a5455c87a90f16 0x1ea63c283c50806 0x2ea45ea82831589) (w 0x3c42eb87a90942 0x82a3d4c73901f6 0x1b5437e81ad0e46 0x3c407d87a9175a)) (q (w 0x1af43ac81630e72 0xf142eb8add01ba 0x80e0fc820282c7 0xe7c0d183250e81) (w 0x1c9c4cf8203041e 0x2f543c787890ee2 0xf1435e84470942 0x12942be42038bae))))) (q (q (q (q (w 0x2e645db47598a86 0x28243e5875908aa 0x100c55c87890f16 0x2eb43c287eb0406) (w 0xf142eb8add01c2 0x58c16a81d103a6 0x3845cc4203858a 0xb562bb84a109d6)) (q (w 0x1e2c3e4842b0eb2 0x1be437e86fb1412 0x2b740b181d10406 0x2e4c3b083c50bae) (w 0x1af416283991116 0x19bc568894a82c7 0x26416a842a8407 0xf142eb8bc30eb2))) (q (q (w 0x267c3c587c90406 0x72c0e981d11412 0x1be437e86fb033a 0xd9c07b81250e72) (w 0x25fa04cc65d02c6 0x1ce40e581d315a2 0x2e942b7888701ee 0xdc337865d0132)) (q (w 0x1dfc36c861c8133 0x127c04889110c0e 0x1e2c213842b090e 0x3dc09286f90dfa) (w 0x175c48988990de6 0x292a048c0dd10b2 0x2a24048416386b2 0x43c04c890f120e)))) (q (q (q (w 0x2462b680371586 0x83404cc7af0249 0x80e14f8c0e821f 0x24216ac74d0ded) (w 0x2402048c03705ee 0x1f1c2be456d8a8a 0x5cc0c086f28db3 0x1d364cf85928df7)) (q (w 0xdc04882f70df5 0x1d6615d82ce8123 0x1dfe52383eb0881 0x17042de827703dd) (w 0x163e2f3858e8f53 0x1ebe22180250879 0x151c3e3ca4110ad 0x1f2e1928a4c8f93))) (q (q (w 0x145c337865d0d0d 0x24601b80911117 0x129429489ed0125 0x10a42b984ab0942) (w 0x170c0ae83ed092e 0x1c1c3c589690c0e 0x72c0e981cd03a2 0x49439c86f70dfa)) (q (w 0x15d444180f706ce 0x19c0c0896b1246 0xe2435b44a58cd6 0xa8414c8aa50476) (w 0x1c1e3068a9e8a53 0x25c24f6c60f0d6d 0x2a560488a4d8d7a 0x15c42b48a1908fd))))))) (q (q (q (q (q (q (w 0xbb447984a5152a 0x259c4a285d71216 0x2442ba8521006e 0xdc335865d0d0e) (w 0xa6404d80bc894b 0x183c1c886b6952b 0x244526890a9587 0x14a62948624949b)) (q (w 0x194e5c58653059d 0x13c2562c66b0d0d 0x2e963438ad18c8a 0x2eb632e8ba98a3a) (w 0x218a5d7c35713e1 0x25545278bb781ba 0x197433586870a3a 0x29342528091006e))) (q (q (w 0x293607b8882894b 0x129601b82f70949 0x164a572c06315c9 0xf0e1e18bcd8bda) (w 0xb625e9cbf3123d 0xfa25efc0f706ce 0x68c10f4be188fa 0x2fae30285b097d3)) (q (w 0x2fbe07b836702b9 0x2e7c5f8c1d905b5 0x2fd6398872d0da6 0x122624484870b61) (w 0x246a5ffc7ef0c09 0x30061d983b10846 0x2032090c6750241 0x2a0c2df480d81ee)))) (q (q (q (w 0x4fa541c66b0b7a 0x840454c098196 0x105a010c0bd017e 0x196c279408b892e) (w 0x303e33b8b04981b 0x197c608c5f30d55 0x267260ec693182f 0x181c39a4c1f8bee)) (q (w 0x17b43544c238ce6 0xfcc1e284269857 0x2d6e0218b5a9867 0x164a61dc5f50c4d) (w 0x17cc5084c3f8bd6 0x312e083899a9893 0x313645d85cd1189 0xf3e3638775079d))) (q (q (w 0x13d2627c07f0181 0x2d1c4cc4c5189b6 0x17dc0e085a0968f 0x16f417085be98a7) (w 0x31562c685a085c3 0x142a62bc58d1439 0x145c45d4c5989b2 0x31761f9850098b7)) (q (w 0xb8262fc35313c9 0x1b52630c66d0b1a 0x115449b80f301fa 0x27fc2d84c638f2a) (w 0xf642764c658a02 0x28ea634c51918cf 0x9b40f84a3b8a1a 0x31b6260862698d7))))) (q (q (q (q (w 0x52262cc11718b1 0x2e9a0afc15f02c2 0xb7416c8bb303ae 0x6740cf82d682c3) (w 0x2e9e07f84fe85af 0x10945d9c0631071 0xec41d9849f098e 0x31c62cc892a98df)) (q (w 0x21ec030816f1781 0x80c15381351072 0x26b44034c73926a 0x31de32d84f098eb) (w 0x247a63cc0db10b5 0x31f62888c7b81c6 0x216a63fc0dd123d 0x1af449f4c8181ba))) (q (q (w 0x2fce2a28bf29907 0xbdc642c0e311a5 0x322617c88b6990f 0x235442d813710f5) (w 0x234a09bc2ad01b6 0x22dc09b8c8b85f2 0x4de0c0812500ce 0xd341a98c7911a5)) (q (w 0x49403388b6991b 0x29046424c8f85f2 0x324e35e89029923 0x32561da83b3174d) (w 0x31da64bc2f711a5 0xbd445b4c998d06 0x173428c891a9937 0x327e4038680993b)))) (q (q (q (w 0x2e9c4914ca18d66 0x13ba652c50d1947 0x174c2c94ca787b6 0xec42f585f31256) (w 0x30d42c94ca9876e 0x130448d4cab8d02 0xed41d989cc995b 0x184c20285bc939b)) (q (w 0x240a658c673195f 0x2f9c3db4cb38d7e 0x27364e6810717cf 0x24fa65ac6bf124d) (w 0x20c4dc4cb78d76 0x24d41d78139001a 0xecc5f385029373 0x4c4dc4503876a))) (q (q (w 0x2f9e234893e9373 0x157c2b184bb1371 0xeba4dcc9350b0e 0x12cc65cc013001a) (w 0x2d6632f8b589977 0x32f618a834b0279 0x17543408c350b2d 0x1ae449f4cbf916e)) (q (w 0xecc2ec84269983 0x267c6204cc38762 0x331612981c49883 0x2832663c3530d61) (w 0xecc5e44a0d8cf2 0xd4c3574cc9876e 0x32ee25d8cba9997 0x333635c89f3127d)))))) (q (q (q (q (q (w 0x2e9a2cec59d09e9 0x290409e4ccf9942 0xb3c32682bb057a 0x33461a686630a6a) (w 0xec449582f5197d 0x28940d18cbf876e 0x281a668c34d19a2 0x24bc669c4c11846)) (q (w 0x1a042ec85cf1236 0x248c5d386b3100e 0x22dc35c89270ab6 0xed449a83b30376) (w 0x32fc668893f11d6 0x332464d4cbf8346 0x171c340880714aa 0x2f0c64d4cd59256))) (q (q (w 0x174c34088110f1a 0x334c4934c9b9256 0x246c66a892f0d72 0x326e49f89351936) (w 0xc541a585630275 0x32f45fe4cd5859e 0xaf409e813f0406 0x1ae44938cd50576)) (q (w 0x24fc65f8c9b0cce 0x23ac29a893519a2 0x248c2e98cce9937 0x32f628c850d1236) (w 0x1ae449381931372 0x246a65fc3b50766 0x198462f4ca99952 0x24ac65f893f199f)))) (q (q (q (w 0xed41d98cbc997f 0x14d465f8c78997b 0x31ec64d88d311d6 0x4ea65fcc9b11a6) (w 0xc541a98b7f1586 0x197c34886751892 0x312649a86b9127e 0x1a44668c3510d59)) (q (w 0x156c4934cd58cbe 0x14d465f8c4919af 0x33562ff8cd49893 0x205c4dc8c9d125d) (w 0x216c45b81930546 0x2f4c16480db03fa 0x1ae434f86a1124e 0x26e662f885a83fb))) (q (q (w 0x24fc32f8bd381b6 0xb64340836103fa 0x1b7c5048793100e 0x1edc3d886b30eae) (w 0x248c57b8ba701fe 0xedc1da83b31892 0x234c47582ad0a6a 0x1aba0feccbf1936)) (q (w 0x31bc6564c49862a 0x7f465b890298df 0x4ec18a89e49937 0x198c35f89270ac6) (w 0x241648287b6993b 0x240c29a8a4f1939 0x13c264ecc9b03fa 0x247c53a8661194a))))) (q (q (q (q (w 0x21ec5ef80e30eaa 0x3341da83b30266 0x14344da4ca5855a 0x249c6528c78995b) (w 0x23ac64e88d30d7e 0x327664d81fd1206 0x13d41f28cbd1255 0x30444954ca589e2)) (q (w 0x270265ec661197a 0x267c65e883b1952 0x13644918ba70f62 0xecc3308ca50c96) (w 0x1aaa41dc3af076a 0x290442d49c18bf2 0x1a4407180dd11a6 0x326c475883b123e))) (q (q (w 0x7f44818cb5193a 0x195c624813c83fb 0xec4539483b8d22 0x2a843ec4c49876e) (w 0x326e32b89e49543 0x2b0a64ec1fd1276 0x32a63358ca58d22 0x327418a8a71027e)) (q (w 0x7f449d89351076 0xd64642483b8a6a 0x32fe06d88d2993b 0x247a66cc6570d5d) (w 0x146c63d4cdb89e2 0x2f961568be499bb 0xd5a66fc7930e9d 0x2e4a654c8d31952)))) (q (q (q (w 0x2afa670c13b02a6 0x32746704abf8cae 0x2afe18a8abf123e 0x32a2640cc9d1901) (w 0x216c09d893501b6 0x5c44e6413b862a 0x4ec099887b06ce 0x4ee0938abf1246)) (q (w 0x326c09d8c8d1205 0x24ec29a88eb1076 0xbdc481413b83fa 0x249c06d88d30d7a) (w 0x320a41dc93f10b6 0x22da4e6c9270276 0x1ecc3c58bc305f6 0x2afe1da83b3174e))) (q (q (w 0x234c3c4899f1891 0x22dc25285d71572 0xec41d98abf05f6 0xf941ed891b1256) (w 0xebc4e6890309de 0x249c47581fd1276 0x246c55f8922939b 0x74c595892e957f)) (q (w 0xbec24d88b7082a 0xd84344866b0d6e 0x2bdc16c87930396 0x1ec407f83b7055a) (w 0xed45d387b70eae 0x24ac64b89230766 0x14746498abf957e 0x249c49f89cd0a22)))))))) (q (q (q (q (q (q (q (w 0x23ac0fe893b0276 0xd9c55f8902939b 0x248c07f81730a06 0x13c449385110a3a) (w 0x2734066813310f6 0x49c475865b1076 0x20ee09d81fd1276 0x240a4e6c5d11991)) (q (w 0x321c4814abf8302 0xbe46424b2b8d7a 0x249a641c8b71893 0x24ec48f893f1656) (w 0x4ee09d883b03fa 0x2fcc3d386b31929 0x2cae30185b09077 0x2712643c9351975))) (q (q (w 0x21ec491836714f2 0xed41d985630ab6 0x325e204892294f3 0xed41d985151945) (w 0x1a1c32d8c7a993b 0x7f449d866b1947 0x24ec09d88d319ba 0x158c43d4ca983fa)) (q (w 0x19c380812502e2 0xbdc48d87b71206 0xbe428f8c9d116e 0x3fc32e866b0d0e) (w 0x32ee28a8686993b 0x32a432e8c9d1246 0x7f449d813b0cd6 0x244493413b91d6)))) (q (q (q (w 0x24664284f90a2a 0x320a0fec7db1399 0x2fcc3d38a55139a 0x18f434347db9236) (w 0x32a63868754993b 0x5c466ec36702b2 0x74c5c980f7101a 0x3dc66e8bde99c3)) (q (w 0x249c0c08b9319bb 0x22dc64582ad14f2 0x234a5c9c12719c2 0x322e33782f71946) (w 0x145c49387db123d 0x240c64585150a22 0x31f434347db9726 0x1a1a5c9c6570cde))) (q (q (w 0x2e4c4694c7d8cde 0x322e2e88c889727 0x322c48d85170d0d 0x7f2645c6570cde) (w 0x145c45b891b00ce 0x2e4c645868705f2 0x19bc47583b10766 0x23ac3ed893f0cae)) (q (w 0x1f6e52583e683fb 0x142c24984df0021 0x19bc28b8443148e 0x16f226fc043009a) (w 0x24ac2c68a478c0e 0x22dc26f891b0bae 0x104c337893503ca 0x322e3378cba9727))))) (q (q (q (q (w 0x2e4e2098b93180d 0x320a603c63b18f9 0x301c288891f0122 0x18f46454c078b1a) (w 0x170402685150a16 0x142a641c66f0826 0x24fa64ec66f193a 0x82c5f981a315b6)) (q (w 0x1e3c3c487271412 0x2440338659084e 0xecc64e8511123e 0x19bc2e081cb0762) (w 0x22dc48d8c83124e 0x170402681e509be 0x24bc2098b93180e 0x19bc09d893503fa))) (q (q (w 0x140c1b389028123 0x7f608381670326 0x4fc190831b1405 0x19b400785350ac6) (w 0x279c5f945038276 0x195c48f893f1522 0x249c56283b30cb6 0x140e04889230a06)) (q (w 0x1e2664782f7157d 0x2792501ca251255 0x2fcc42d893f06b2 0x1ec4504865d01ba) (w 0x248c1d983b5174e 0x31bc2944a91923e 0x5f443d88390c0e 0xbdc647890302e2)))) (q (q (q (w 0x1c0407f866d126a 0x2e9c3d9878b0f6e 0x147c48d83b3076a 0x14743c4891a957f) (w 0x1c0455f89271522 0xecc07f8ba70f6e 0x2a0a3c4c923076a 0x181c6304a918c0e)) (q (w 0x1adc3248a829727 0xb641b08c078c0e 0x3fc5d387b70eae 0xecc3c488d3055a) (w 0x140c3368923076a 0x3222281c8eb0122 0x234c3d987df139a 0x146c48f8c9501c6))) (q (q (w 0x249c3c4c51f1236 0x2e9632b8ba49907 0x1ab4644c2cb0b41 0x124c25d8010993b) (w 0x49265dc5870a6a 0x7f409c4ce180c6 0x32ec43d81270a6a 0x320c493800f126a)) (q (w 0x32520fec923125e 0x158c0fe4c8394ea 0x23ac048813b124e 0x20ec48f41fd8a06) (w 0x338e562865b1077 0x74c57b4ce5927e 0xbdc17d88d3116e 0x339257bc3b50766)))))) (q (q (q (q (q (w 0x23ac048892313ea 0x172c5014ce583fa 0xbe445b8a039992 0x24fc469885b06b2) (w 0x1f7c5f980e301ba 0x2e9c3d887b31412 0xecc672851d123e 0x23ac0488923076a)) (q (w 0x33960fe8503125e 0x320e4e68c830fc1 0x180c41c82a50c49 0x108c2d8849f0956) (w 0x339e1db83b10766 0x240c0c080ff0249 0x1edc380842115ee 0x1ecc3c587df19ce))) (q (q (w 0x2bdc6494421992a 0x2bde31385f3127e 0x240a5d9c2a51765 0x12d400882fb026e) (w 0x3fc0318839097e 0x10842128bb315ee 0x1f7c67385c91256 0x1ecc3ab87010f16)) (q (w 0x320c45b8c950f6e 0x24d41d98ce51236 0x244491813b0762 0x7f4281892f11d6) (w 0x4de3328c668123 0x7f634a85390279 0x1a02210c61b0759 0x2f4c49f44258bb2)))) (q (q (q (w 0x140e66688d30d72 0x140e28186611981 0x1ae449f80dd1371 0x321257bc91f1373) (w 0x1ae449f8af70cc6 0x24ec6598503123e 0x14d409e45038122 0x19840fe86af062a)) (q (w 0x216c63f813b001e 0x290453c88d2827b 0x297445b41fd8d22 0x164c00885d50936) (w 0x2894525892b0a6a 0xedc1d8893518de 0x240c1a986b10bd6 0x1ecc4cf878b03fa))) (q (q (w 0xecc09e8ba70f62 0x24449d813b076a 0x4f6281892711d6 0x335a52ec6911921) (w 0x4f609e89230a06 0x2bde0ac8ca905b1 0x24449d813d196d 0x1a045e38cc28123)) (q (w 0x24d465d413d8bb2 0x14d409c818d1767 0x249c0488903001e 0x22da5e3c13b0a06) (w 0x1edc151870118e6 0xed41d98ba7075a 0x2eca18ac31b062a 0x2444818bc70326))))) (q (q (q (q (w 0x2ece09d8503124e 0x4fc18a855b1245 0x158c29a85810272 0x2444818bb3001e) (w 0x23ac09d8503124e 0x64c1a5814a8123 0x1aec0fe893e8273 0x234c09c89030277)) (q (w 0x247c06e885b01c6 0x7f647580910a32 0xc5635d8a5d127d 0x32f209dc13b11d5) (w 0x31fc35d893f0d22 0x4ee475813b10b6 0x374469813910b5 0x281a281c91f01c6))) (q (q (w 0x22dc4978a5d8546 0x31bc34085d90b9a 0x1ecc359878b100e 0xecc2868923174e) (w 0x244281891b076a 0x4ec48181fd11d6 0x4f6033813c8277 0x10f426e80450779)) (q (w 0xf6463489e90046 0x4f448d84c1113a 0x7f63488c10827b 0x64c48186bb127e) (w 0x4f448f80dd10b6 0x1aec17a8902827b 0x6ec2d085f3127e 0x199c09d813d116e)))) (q (q (q (w 0x15540088c86827b 0x24d42c384bb0966 0x2ece1ec84ee913b 0x4f609d813d1139) (w 0x240c06e831510b5 0x24627380910a06 0x4ec09e864f19b6 0x19c661413d8cce)) (q (w 0x4bc66443159236 0x248c6508c94825f 0x24bc2e38b7b0816 0x2ebc49f440b970a) (w 0xa8c14989030d76 0x2fa42cc4503926a 0x31b431285eb0b76 0x22c26083b70762))) (q (q (w 0x13e42058b7b0a06 0x102e64a87b1133e 0x22dc2ddc5d50d01 0x325435988070816) (w 0x1b44183823a8817 0x1884388829b0526 0x91c30182670366 0x164c2d885b50bd6)) (q (w 0x201c4cf8a550b2e 0x4bc45b86811012 0x248c1fd892f0b8e 0x226c49a83b30816) (w 0xedc1d880031266 0x13c21fdc4c1058a 0x189a205c66909ba 0x102c1f5847d0a06))))))) (q (q (q (q (q (q (w 0x94260806f075e 0x4ec09e892b07f6 0x1364506402591d6 0x2e9c48f80ed1246) (w 0x1c043598091024a 0x1a044978813100e 0x9445b85d5025e 0xed41d983fb00a6)) (q (w 0x161c0b3813d1256 0x96475813b0982 0x1acc21e8ba7192d 0x4bc340892f100e) (w 0xed41d988b70baa 0x24448f412f8982 0x1d41d7840b0123 0x94097844500de))) (q (q (w 0x24ac09d88eb0982 0x18c2574025827a 0x112422687150f46 0xc540d940758aea) (w 0x3004213824700ea 0x267c3c685970b26 0x174c34088091022 0x4f449580251236)) (q (w 0xedc1d880030766 0x4465c4003858a 0xf62f9803c804b 0x188a012c9350049) (w 0x137409b407584de 0x4f62c685a4825f 0x64c48186bb17cd 0x246048813b113a)))) (q (q (q (w 0x24442d8003197d 0x246202843c8007 0x23aa09dc4790b0d 0x64c63c424794f2) (w 0x91e2c382471206 0x20e417c8061116d 0x3744d1885b0322 0xc560b380ff0766)) (q (w 0x13bc1e98c8f1235 0x161c0b38315123e 0x325407f87b70e02 0xc5463e8922862b) (w 0x23ac12388d30cba 0x92123c0031276 0x91e12385550abe 0x91c24985550049))) (q (q (w 0x24ba123c2470976 0x38c4698789157e 0x247c47585151246 0xc49d82470a36) (w 0x234c28e8c7a8007 0xb22123c2f90d0e 0x137c2e043158662 0xfee204866f0f52)) (q (w 0x234c28b866f1945 0x147441d440b9116 0x248c001892711d6 0xc4938ce30816) (w 0x1126475840b1246 0x31c2226ca0311d5 0x1a445088b590bd6 0x137e32b83b70762))))) (q (q (q (q (w 0x2a0c0d18651059d 0x1134497860709be 0x234c3418247116e 0x1ecc071899f0fbe) (w 0x247c64a8c810f62 0x24fc32b89f50a3a 0x102c49188eb0892 0x102e04080c0848f)) (q (w 0x15a40128449897e 0x20e455682a50ae2 0x21ec029806310b6 0x6045ef812501b6) (w 0x234c15682fb1206 0x1c043ab80ff05f2 0x91c48d8c950f6e 0x964758003124e))) (q (q (w 0x2f0c4978b931255 0x1f7c01288b7139a 0x23ac64a87b30f16 0xc49382471236) (w 0x11361ac8a24804b 0x29544e68b93125d 0x113449f8bf30f4e 0x37442d8025094a)) (q (w 0x246c001892711d6 0x2a5c48f8c85048e 0x248a123c0251246 0x247a012c025152e) (w 0x91c45b80251892 0x234c33189b8804b 0x249c35c893f01c6 0x91e012893b0006)))) (q (q (q (w 0x9449d80031969 0x137c123890289bf 0x137e2588624848f 0x91e1238a59123d) (w 0x125631384950c3d 0x240c49f8c8d048d 0x24ec00189270d72 0xc49386bf004a)) (q (w 0x187a001c0251276 0x183431240258c22 0xec42e38592848f 0x193c2cf43b7876e) (w 0x1694662859e8a07 0x13fa310c63d0c9e 0x18f61da83b31942 0xb9a3c4c5f70b45))) (q (q (w 0x197c0fe47a38cfa 0x1ea6133860483fb 0x31b241cc66109d9 0x2c1241dc5f70536) (w 0x1c640ef488b8c06 0x226e12881c48e33 0x227633b838f05cd 0x10f43d7847d07d5)) (q (w 0x115c259870691d7 0x2d645c1861e8e0f 0x26fc16d492b8be6 0x3400987e69267) (w 0x2e8a49ac95f0022 0x2a9456689b98712 0x273615082990476 0x187a501c0810291)))))) (q (q (q (w 0x1ac4538860b0526 0x12640228416941b 0x16f253cc43d088a 0x7ec2134aad8ce6) (w 0x1f5255fcb7707e6 0x19cc2e147d58cf6 0x27da5c1c6070b87 0xac0e249f78a36)) (q (w 0x168450e824f170b 0x17cc51286ab0c92 0x2ebe1ac88589747 0x16c42da826703b5) (w 0x2f0e5288c0e83b7 0x3fc5e3c9bf05b1 0x8ea5e9c6b3135a 0x1abc35582550622))) (q (q (w 0x193c31d8a0e97cf 0x8bc11a835e941f 0x3006243840097e7 0x266a607c65d1589) (w 0xb6c608c75514ea 0x145c45088a301fe 0xbb444b8c0f0a3a 0xc52607c19f033a)) (w 0x304218ac19b033e 0x624c9c5020e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,14794586003383372529668),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(16,515044718053547161499015979150),(18,129756265054383),(27,9150611980787290652713),(30,1139544861512794299),(58,1071986467646464175),(66,7564034360067358957701),(68,108313439240333),(69,126458200121478),(72,8523368653936427344068),(76,163279624388616),(82,113260906021007),(100,10404368998033204142103),(103,1396146124410372127),(117,207993875794582049011930284036),(133,3088743),(135,31433842382079912250097672),(144,127008761372873),(145,134154848739524),(149,118761551708341),(150,76473634987716527842181308),(151,1031443076219478163),(155,1031443076219551945),(156,1013416031178432666),(157,1013428677173092512),(158,1099005318040944804),(173,10920940906132227276836),(175,87421711736972),(176,421967749342159460831587756573731900669956),(177,139101979713693),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(237,7261830578286269596025549368918022),(238,10847144907794660253702),(239,10847144912193109417990),(254,2072805),(255,14462535611105562427408),(257,128655813984433),(260,130870057112246264401264648),(278,262462633466178950501803245598),(291,13960339632),(294,9335151508261589885102),(303,99135754586070623149162501),(308,1396146124410445839),(334,1053948428160475281),(347,14905230450026009223186),(358,12101532530700077023273),(361,1585381974309830688),(362,1265541735216627743),(363,170428463505443),(367,2109625640725028670359478737354774),(368,9187586565073077551201),(389,122105418783587037975224354),(391,130870721258093759498174490),(394,1387177409069359139),(396,846764701547470995),(399,9076897086833086128283),(407,215421213909605470835264708637),(413,1108012517094252719),(414,1053948428361834670),(427,1139539361270243502),(438,1603340298196131876),(442,1053948428495978655),(447,13208364209916567396422),(460,118210922348574),(471,80273342496835),(475,13134626775416653520963),(476,108311694327940),(477,109411205955716),(478,116008275722372),(479,124804368744580),(481,107599010100150317097787465),(486,11953868503918762827780),(487,2028429149014349121198275170451460),(488,11953940565911115702276),(499,954875284611965060),(500,1026932878649892996),(501,1026937276964839556),(509,616564870247980526487073112232),(511,12027664488512367419398),(512,12027736546106405347334),(513,12027736550504854511622),(517,62871706577752443885592712),(522,963883583378350214),(523,1035945575865442438),(528,8818611126460476784800),(530,206716306792489),(548,7563957791726800871560),(550,139103590326429),(552,28253823080),(554,15053020595190753755202),(556,112709740839044),(559,113809252466820),(562,120406322233476),(564,139103322177749),(567,257522661737762751783578664968),(568,4464580466589988864008),(575,981902380337037398),(580,13208337187768711651407),(581,71949455215093599784251209269962375176),(586,15839387824),(593,19932323944),(594,1026920227353051177),(603,1013428677173125280),(623,130855776886960),(626,981902380739747986),(631,14497259716),(635,138005085618389),(641,1099008066820137156),(642,117658213859381),(644,1531274456948449348),(660,9076870069633233969297),(662,12986944727088527310875),(663,1117012568382709880),(671,981897982156210240),(677,16980082861),(680,99135754568059523376398344),(694,9297978721614351212598),(700,105563585945664),(711,15436906723),(717,13134824933800324931652),(718,9003078586990325285029),(721,129757741613220),(724,130857387319462),(732,1396146124611698710),(733,206716307021865),(737,130857387475110),(749,89464348038150891455676424),(760,1639378441399271468),(768,1135037413527748780),(770,201218077605934),(784,8449559153044570308740),(794,1108014166697418945),(798,544992735355494422),(809,73752887662152878828880013),(856,16980476092),(857,3383639),(867,14351864145614343290884),(868,138550545711189),(869,14499438098204019703812),(870,14647012050793696116740),(871,1337603177880895526),(872,14352044302795457003554),(873,14942159955973048942596),(874,15089733908562725355524),(875,945855437886111891),(876,1873550777474744352),(877,31435871731111196889497622),(878,62870636653085369849487502),(879,3547445),(880,1860016886029533206),(881,14499618255385133416482),(886,3318031),(887,3514641),(888,3547409),(889,118210385412126),(890,4464580462741496823816),(893,118210385682465),(895,3514649),(896,3547417),(898,138551350992993),(899,1135035764260479183),(902,3514655),(903,3547423),(905,3252517),(908,14647174191377277050886),(912,10957658747848140128288),(913,3481897),(915,3547433),(916,14757656497436332810258),(917,126035128849273411609174061),(918,14610298719827390726178),(919,100617461170211),(920,14905446625006743552034),(921,15089914065743839068194),(922,1108016365921902769),(924,2287643984012358369288),(926,3350833),(927,14499618272979467206722),(928,139100838863012),(930,3416373),(933,2150098843603384418178676142686212),(934,15385071003414905503812),(936,3449143),(939,3547447),(940,1098981675722252452),(941,15237560094622271291418),(943,869299194304913553),(944,138552894521374),(946,139101174407332),(947,869298093987987519),(948,129202415255684),(952,3547457),(953,3187055),(955,3219781),(956,3252549),(957,3318085),(959,68916741666347340694356100),(960,11953868506667541897220),(961,118211727753246),(964,125907236135076),(965,3481929),(966,3514697),(968,13208332683068297371689),(969,1878068121400131634),(970,14610298737421724516418),(971,1945622115810689074),(972,139104127295679),(973,139100368961693),(974,13208337187768711176199),(977,7932955736241568268438),(980,201218077605927),(983,972891882211819653),(986,12581165904211053658180),(988,80273342496803),(989,80273342496875),(990,756685010740740136),(991,1135017063770292289),(992,28110329535436440767447046),(993,1026900988382969956),(995,9335178501271581016092),(996,626473224457558381117762609206),(997,1139548161053663293),(998,3514721),(999,900800198816596040),(1002,75566866777478066511241399),(1003,3481957),(1005,9335007374382420426884),(1006,1135023660840157249),(1007,3481959),(1011,954843394345042004),(1014,864771401797632064),(1017,1134987379439861884),(1018,963850593599782998),(1021,71938096822548198350643345),(1022,1860053722890649650),(1023,819735405523927094),(1024,1035908187637710950),(1025,1008886589873487968),(1026,810728206269186100),(1029,70730204155725630730969234),(1030,1396151622304055327),(1034,657604719426961424),(1035,1040457420756091049),(1037,3121473),(1038,107598382910851808959569961),(1040,126034354072493372836585513),(1052,1139529467276443844),(1053,1031448023216267433),(1070,1026930674324283433),(1086,711649014467035166),(1093,139104731250799),(1094,15503827120),(1101,810740302977540228),(1102,824256599485046934),(1116,1117012568181407864),(1130,11437373174605322534943),(1141,71637267500358471861739718),(1142,1040455772025577638),(1154,1544768760739938326),(1166,130857253478605),(1168,128657961615495),(1170,1139548161054711981),(1172,3969674219586581375372662935562599130225475618),(1173,9335178532061464797377),(1174,8486403092793753395252),(1176,15839584432),(1177,12618969110134265266198),(1178,981901280825409620),(1179,983027757560231256948767637508),(1180,8412670170691841892436),(1182,1116972980930379896),(1184,7379517371482253041727),(1228,1540287703248683081),(1229,188022327517206),(1230,128655814025388),(1231,3416421),(1232,227054990180374),(1233,391851652635869192),(1234,12654934849062871531528),(1235,180875501813782),(1236,886458763716739087168616841238),(1237,3800421132487614603286),(1238,3383607),(1239,2547993),(1240,3416445),(1241,923346238124040346),(1242,139102718173394),(1243,139102919524565),(1244,9224218816401206665373),(1245,2810137),(1246,3210102804129228439569),(1247,188022327238678),(1248,139105000128717),(1249,1396149973036736534),(1250,11437373172956055117855),(1251,16980582636),(1252,16980476117),(1253,6936696435076882391180),(1254,8633891475346074869905),(1255,12617964806318856790047),(1256,981885336094474395),(1257,188022327394335),(1258,1062948476428419124),(1259,1067452076055625780),(1260,1067469668241670228),(1261,134702322122872),(1262,139104798802156),(1263,9297884160865784561694),(1264,8006697641899207491636),(1265,8006751685094735937600),(1266,16980541628),(1267,2810197),(1268,1031448573777617060),(1269,855780697969049742),(1270,137455463809199),(1271,1108012515215138982),(1272,16980082869),(1273,16980123829),(1274,16980582616),(1275,136905708282069),(1276,16980025517),(1277,136905574113496),(1278,9003020033042101878880),(1279,2941271),(1280,2548021),(1281,923325895078527121),(1282,139103724642487),(1283,15503851696),(1284,3416405),(1285,84930876043463644256976904),(1286,9335115479467456536733),(1287,1022435876964769993),(1288,139104597409980),(1289,8412724170455587283040),(1290,8412616116501197168692),(1291,954869236693827668),(1292,16980287693),(1293,118761551667401),(1294,1121526064957112516),(1295,123709555286176),(1296,7564011842069356322970),(1297,1121531005711491109),(1298,16980418748),(1299,1139544861982556339),(1300,139104663568468),(1301,139104663273524),(1302,9298185943824139755625),(1303,9335178535360133603504),(1304,968384434159108228),(1305,15839133871),(1306,139104999874748),(1307,139104999710901),(1308,139105000128573),(1309,134155519844565),(1310,15503614118),(1311,139104999669941),(1312,139104999612573),(1313,76473782561669114498556078),(1314,17614360195764927671581866039235985412),(1315,135255434215622),(1316,1053947328648847525),(1317,16980222140),(1318,963857187447693335),(1319,16980025501),(1320,128655679742124),(1321,16980082797),(1322,3383655),(1323,2941285),(1324,16980287676),(1325,130855844028613),(1326,127007553233065),(1327,74357940935341591244529842),(1328,1121531563521777865),(1329,130855843733671),(1330,1544764912113598486),(1331,2150158270771006118228631549427716),(1332,1396170314471628838),(1333,1387141674270367780),(1334,12581147876616525348872),(1335,1396149973036736550),(1336,1139539361270186141),(1337,107598235323386771133603881),(1338,3514711),(1339,2810167),(1340,72241804197143180798927044),(1341,89464348029142593159110694),(1342,15973351505),(1343,107598124629397786098835497),(1344,1071976021816303792),(1345,136905171460322),(1346,1071976571437711533),(1347,954868682508214356),(1348,8412616123095850721344),(1349,864791192402665526),(1350,1099004218328064196),(1351,1121502422301589544),(1352,16711999714),(1353,15973613741),(1354,7674633752569565028492),(1355,16711868629),(1356,170979897163798),(1357,1130526666135290014),(1358,14497259589),(1359,9298230998519091167436),(1360,13171443669380897226788),(1361,391851654179627046),(1362,16845750444),(1363,130855776870576),(1364,103374594950228148538884118),(1365,391851652635942920),(1366,130857387704518),(1367,15973613617),(1368,13134568226422339821604),(1369,12544240884268099321929),(1370,98966516178996),(1371,9298230998519090905260),(1372,12101519016052702871593),(1373,1261030437799772177),(1374,8412616116498780954676),(1375,59489605699247644798192750719882567717),(1376,8412616117598292582454),(1377,137455463686303),(1378,16712106200),(1379,8634116660276118233255),(1380,6936818032816711508108),(1381,12101532526851584983081),(1382,1053946228801650845),(1383,7084401004151520624668),(1384,135806062362837),(1385,1031448573777313925),(1386,42041825443647141683133989366386712710),(1387,1121513960731312182),(1388,2924873),(1389,1139544861513105572),(1390,3837377668280098250760),(1391,180871810433032),(1392,12080873557),(1393,846764701413154949),(1394,12101532540045925842961),(1395,1139536614974136484),(1396,1396149973036613663),(1397,1261048030589878294),(1398,105563586043937),(1399,983009019136208714960434626591),(1400,12544222866021097775172),(1401,693322593513742443997657481224),(1402,1265559329550417942),(1403,18740379571072435893780502),(1404,134706147893431),(1405,188026622500934),(1406,963849490866184201),(1407,1261038134985228295),(1408,436896997308620808),(1409,10921215611965601529864),(1410,139104731644094),(1411,819741999438938135),(1412,89464237222577360865640456),(1413,100067638419510),(1414,9187586551327504261254),(1415,10920927395334150496294),(1416,7748434239113395355795),(1417,1099004218328064201),(1418,109961632350261),(1419,2941225),(1420,9298023808193998979227),(1421,1400667318371532822),(1422,123159530176565),(1423,15973589168),(1424,2398324448454615752712),(1425,74357461157846294518423702),(1426,10920940906132697063462),(1427,100066027806774),(1428,62870636662092569238446216),(1429,13208945174268498165830),(1430,117658348609669),(1431,846771848440160401),(1432,1076488969305669804),(1433,972895730301067411),(1434,109960826789897),(1435,869298644079460476),(1436,954849988260298775),(1437,116560313417780),(1438,136905640607796),(1439,1053948428361777309),(1440,9003074083391569952837),(1441,1616840100485316630),(1442,13171443683126738976776),(1443,886468435123296013549071548454),(1444,1013428676904648840),(1445,1108016365720871078),(1446,123709555318944),(1447,886468435123296013548869959702),(1448,207263780880406),(1449,75564874335441879278280861),(1450,13134969046789176180772),(1451,1035937873579024425),(1452,139105000005820),(1453,1108012517093875847),(1454,135255903985854),(1455,1071983718196297894),(1456,130856984846512),(1457,1067447680156934276),(1458,9150620954448621805607),(1459,1040457422433992870),(1460,62871559003799854343397511),(1461,137455463809135),(1462,13208364209916567396390),(1463,8523368653936024158343),(1464,74357940935336641697374386),(1465,8301827554674377588872),(1466,13208337187768912887846),(1467,13208332683068834390054),(1468,70730573144651400432124101),(1469,1013428676904665224),(1470,6494006103054195196039),(1471,1139539361538744494),(1472,1108016365720871110),(1473,15503769766),(1474,887308094182588581),(1475,9298059818841827450941),(1476,9297978755151536250903),(1477,125355601207437),(1478,11437373174605322436639),(1479,127008962437289),(1480,134154714497093),(1481,136904701681761),(1482,14315051745353585434628),(1483,1531277205727518788),(1484,2150145892881844370974053398265860),(1485,13134568226422474448964),(1486,65893578449967793822720146),(1487,14647012062339642089476),(1488,108202919607636520111366185),(1489,9335174031760036364456),(1490,139104932790485),(1491,1540278906820018231),(1492,136905573966025),(1493,1333122667527872547),(1494,136903493492917),(1495,9334917296341484306460),(1496,1396149973036482579),(1497,125908578640073),(1498,1116998822607650870),(1499,117658213859413),(1500,106115690315806),(1501,1117010918913966200),(1502,1396161518378606614),(1503,139104597016763),(1504,1261038134381240328),(1505,1139541563313414316),(1506,7084274891259944075280),(1507,12618969110134735167510),(1508,108202698242201285109932073),(1509,108202698242202934377373737),(1510,107599010100150317097787460),(1511,14942159955973787140100),(1512,1139529467410686133),(1513,227054990114871),(1514,99135754586077220890550313),(1515,11437229051169969717255),(1516,62871559003799854209179781),(1517,869298093987987615),(1518,107598235323386772811522116),(1519,1396151622304153631),(1520,1067478469435760772),(1521,869283249304879120),(1522,1396149973036736543),(1523,9335178535359999369390),(1524,792726454290939941),(1525,906280311455140562511805857838),(1526,564565040962561218607280554141),(1527,10551830374376360108046),(1528,11437445226701466550279),(1529,1135012671898681519),(1530,3456759802610970293228846808983953707645419524),(1531,74962403692009473789198500),(1532,10920940888539839660037),(1533,8634103167071704154212),(1534,869298093987979421),(1535,215511728767022),(1536,12027736547755672788998),(1537,37480722203628425615786028),(1538,10920940921525859852293),(1539,136905708331198),(1540,981886983952621719),(1541,262462633281657466569179283472),(1542,1121515068766961860),(1543,136902688022563),(1544,170979897286678),(1545,1639378441399271473),(1546,25390246441303525124358150),(1547,16980590821),(1548,1098981675318534181),(1549,71937838568131166416920721),(1550,16980418779),(1551,1067481769916768447),(1552,1139542110049312935),(1553,128658364178609),(1554,1396146124343336982),(1555,11437229051170506792998),(1556,1333122667058061320),(1557,114852565098902885036040252),(1558,126035128849273411609469005),(1559,869298093987979409),(1560,13208337187768912715823),(1561,812120101643003631273360564232),(1562,3088741),(1563,4464598511778985189412),(1564,100617461194816),(1565,125908041703600),(1566,869298644079050780),(1567,13135149190774271000644),(1568,23958855784),(1569,18858582120),(1570,207260089499656),(1571,544992731664138248),(1572,3210116308882340356127),(1573,1540278907021221919),(1574,8486403086198965608488),(1575,62870636653085369849487496),(1576,134155117174980),(1577,1099004218327867565),(1578,1099008066954502308),(1579,1121526065091354820),(1580,74356907868130567932797063),(1581,9187455948035270967336),(1582,1540287703248609302),(1583,139104597057693),(1584,1121527164602982497),(1585,56826646978078644729682147108987355140),(1586,33249297426094277419122710),(1588,9003042555994283065545),(1589,1035925232349929606),(1590,129757473218736),(1591,180335008161859),(1594,3088695),(1595,136903694917842),(1604,9003074083391570157749),(1605,136905574064343),(1612,136905775292626),(1613,16980582588),(1614,76473782561670216896233653),(1615,27649843304),(1616,23019331688),(1618,139104731127967),(1619,118761551634565),(1621,4464598511778850947140),(1622,1139534415213011154),(1623,1108012517094449353),(1624,127008761307337),(1635,139104060186781),(1637,1139548161054351517),(1639,139102516682909),(1640,9335178535360133603501),(1641,1053969321498845377),(1642,139103590424749),(1644,139105000169660),(1646,2398324455051685519386),(1647,1400686560898859058),(1648,1261048029985816593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc5bb89ff0a01 0x31c635e88a498cf 0x2c025a1cb430b69 0x56a639c06707e6) (w 0x22620adc19b033a 0x1ae44524c798d76 0x165a63ec51918f7 0x1aec4564c7f878a)) (q (w 0x31e663c88ae9903 0x2d2a251c4a302b5 0x17ac2ca4b4b83d2 0x22bc3078bc29907) (w 0x226411788ab0d76 0x321617688ad05d2 0x2292643c60716c1 0x165c4534c8d99a6))) (q (q (w 0xcf41ab8c78991f 0x321417688ad1156 0x4c00687b898f3 0x27c445747b99242) (w 0x31e417688ad0d76 0x17e4508472f8e5e 0x32162f98c5498f3 0x173445388a90376)) (q (w 0x327a648c6630ba6 0x31d416d4c93935a 0x67c0ce8c958d02 0x327e2638586992f) (w 0x156c16d80ff1145 0x2142651c19f033a 0x32a63488a4101ba 0x13c25e8c51917a1)))) (q (q (q (w 0x228c07f84fd0996 0x29d4331851917a2 0x1cbc44b8ca30eaa 0x224a5e8cca91142) (w 0x2f4444f8c910bb2 0x328c4d688070d02 0x224a648c72f112e 0x1c9c0ad8ca385ea)) (q (w 0x229a654c6811026 0x224c44f85d7144a 0x303c64888ad05f2 0x229a659cc91115a) (w 0x17442eb88a9190a 0x32cc1658bd1113e 0x22b433182f91126 0x158c4384c859922))) (q (q (w 0x82c38e89ad101a 0x32145e8889f00ce 0x1cbc44b819b033a 0x321607f82da97a3) (w 0x2f44659c2f71131 0x224a5e8cc91115a 0x32444568bd105f2 0x299653284fc97a3)) (q (w 0x16cc33583611115 0x1c744d68a5505ae 0x227c2e880670416 0x66c0ce88a9181e) (w 0x225c17c88930342 0x341f342d78e5e 0x58c3048567143a 0x22ac06e88510be6))))) (q (q (q (q (w 0x2f444528c610b1a 0x70457345679142 0x2c842b388709117 0x2a5c28b889f00ce) (w 0x6040ce88a3094a 0xbe444982f71132 0x1cbc44b8bd1114a 0x198c16b866d0d0e)) (q (w 0x19c607889e85af 0xb6c3aa86ff024a 0x22640c082d701fe 0x225c0cf819d05ee) (w 0x224c5e888a50e5e 0x3fc64b42d785f2 0x136428781368acf 0x2d64252889295cf))) (q (q (w 0x1afc44c834d05ea 0xb5c4568bd1114a 0x33c2b78870981f 0x303a648c19f033a) (w 0x16ec4534c0f8d22 0xd3417a8b591126 0x229434886bf1132 0xb6c4d6880717a2)) (q (w 0xb5c4568c0f01fe 0x67c0ce872f112e 0x2f463398b0485af 0x156c6384c0f8c0e) (w 0xb5c45782f71132 0x27dc4cd88a098e3 0xb6c3aa8a750cd6 0x225c63888a301fe)))) (q (q (q (w 0x31c60cf819d0e5e 0x325e0cf819d1909 0x229416b86bd115d 0x3204638ccb318e2) (w 0x328a640c2d7115e 0x226463888ad0bb2 0xbd444c4ca39902 0x328c6544cb39902)) (q (w 0x31c44568c811132 0x27be0f089ee9953 0x32d66548121113d 0x2dec1e0805315b9) (w 0x229428984c1087a 0x163445380370baa 0x10246598893196a 0x22b427c8ca9113e))) (q (q (w 0x159c44b403798e2 0x1cbe63888ad0e5e 0xde01b88a31946 0x22b445586b91919) (w 0x226416b88af18e2 0xde01b889f1902 0x1a0216bc607156d 0x32cc4498add8b9e)) (q (w 0x31c445680371152 0x1e1439e82909947 0x16d4030848d07fe 0x29545d58c290b66) (w 0x328c40988070e4e 0x88c0d08005033a 0x173c640872f044e 0xdc4548cb31126)))))) (q (q (q (q (q (w 0x173c2518c71115a 0x31c44568cb31126 0xf32002c0371152 0x42cb85950bda) (w 0x2252000c1a10336 0x4da01bc005062a 0x418ac8a718fa 0x132c4cf88a10eee)) (q (w 0x227c0cf81a10f26 0x19941ec84f48003 0x175418a889e87ff 0x40ff43158bb2) (w 0x2eac0ad82270446 0x204c393820b00c2 0xbc445683150d02 0x67c0d087930996))) (q (q (w 0x224c0cd819d1142 0x1d1401b889905de 0x4dc1e08c8e8003 0x6840cd851d181a) (w 0x56c17d889283ff 0x159c45681ff113e 0x3fc16d87530e46 0x24c20ffc19f033a)) (q (w 0x229c1518817183e 0x22b42e685d31152 0xdd2111c8ab05f6 0x5fc438882f165e) (w 0xeb44fb88a502e6 0x22a414081670cda 0x17441028125115a 0x88c44980670bb2)))) (q (q (q (w 0x8160cd88ab033a 0x229c2e589fb1151 0x22b432d851d026e 0x64c2c34223862a) (w 0xc562608519044f 0xbec45686b9114a 0x81444f82231126 0x214439186ff03fe)) (q (w 0x36c19287530eaa 0x225c07f82c905b6 0x132c01b88990002 0x66c0cf819d0f26) (w 0x228400288950342 0x137a000c99f0e8a 0x196c5d440378c1a 0x229c5c988a88343))) (q (q (w 0x1a8416441ff8ba2 0x1444a819b033e 0x22a2000c7450002 0x173c35c889f191a) (w 0x224c45686810bb2 0x81645582ef05e2 0x19c435e89f71149 0x81444c86bb115a)) (q (w 0x81600088091142 0x6741028c85112d 0x6000874f033e 0x81600280e31129) (w 0x2111c51f0d0d 0x6002889501c6 0x128e35f8a051131 0x29c226fca390591))))) (q (q (q (q (w 0x214443886af194a 0x146c56889f68acf 0x22843bbc6610e5f 0x1e4e00088af040a) (w 0x66c0cf864109bd 0x22843308005112a 0x20be00088af040a 0x56c2eb8ba3114d)) (q (w 0x20bc343851d113e 0x1d3c3a987450e46 0xbec44b8893192e 0x2284330800505e2) (w 0x20be00088af040a 0x1d3c3a2869109bd 0x22540cd819f192e 0x8144508661000a))) (q (q (w 0x159a428c001115e 0x1bfc09280f901b6 0x198400288951156 0x1a4403382051142) (w 0x7fa2b3c001115e 0x159c392815b1612 0x19c0028895033a 0x214444b82f31126)) (q (w 0x1a1c28e8181113e 0x81445086610cd6 0x1e4c4528001115e 0x13d20adc82f1132) (w 0x183c5bf419d8c96 0x1a444958b5903ff 0x124c2c345679156 0x155445587b88f27)))) (q (q (q (w 0x9545e1849b0bf2 0x198445589e51392 0x20be28c85868f73 0x19ec5a548518982) (w 0x325c3dc889690e3 0xc941648743135a 0x19840cd819f13ca 0x445782051142)) (q (w 0x22a23dcc005112a 0x159c30388a70b8e 0x226433b837d160a 0x325c35f8681112e) (w 0x1d0c3a289ad1012 0x56c4568001115e 0x1a4426f87b9114a 0x2284330819b033e))) (q (q (w 0x225400088af040a 0x18ec5484001800a 0x42ad88a282b7 0x81454b88a089bf) (w 0xf9a102c0011146 0x28d445047b98056 0x67c16480e3064a 0x1600288950336)) (q (w 0x159c45385c70d01 0x1afc25188991152 0x1d1440484df114a 0x8144568691000a) (w 0x324450080048337 0x228c0cd88970d22 0x12ec31340018002 0x136465640058bf2))))))) (q (q (q (q (q (q (w 0x67e1a98a4a8337 0x31ea000c001115d 0x814456800109be 0x81632b8a108003) (w 0x2dd2251c519141d 0x171c5b644df8b8e 0x224e1538c2e8acf 0x31a2170c66d05c1)) (q (w 0x197c01e48958cca 0x19f633e8c58807b 0xcba44bc1911405 0x171c61b432f82d6) (w 0x227e0b88bee9133 0x2f52383c4630e0d 0x19cc31a48a18bae 0x228e0b88cdc8c6b))) (q (q (w 0x290a452c6591745 0x172c23748a78cc6 0x22a62e58ba088df 0x30b231ac45d0c69) (w 0x17544bf48ab8a9e 0x1dc42548ad8b9e 0x150c22a40779196 0x162c53945438a76)) (q (w 0xcac19b8c0a915f 0x3645e7492b8002 0x192c2ce4a018002 0xd6435786b10e82) (w 0x202e009880a8b3b 0x86421a86250c22 0xac23e81c707d2 0x94c27884f50476)))) (q (q (q (w 0x17a432586950d26 0xd6452087410d62 0x2d5c6264a038cc2 0x171c62088ae940b) (w 0x290e3d88998941f 0xc24061879d0e95 0xb6c10382c904ba 0x1d5c39386df14de)) (q (w 0xc2600081d3055a 0xc2410382410591 0x74c15687270dbe 0x9ac36782068483) (w 0x22a40e985cb1862 0x1e7406186d28613 0x26b42cb82db003a 0xab438f871d133e))) (q (q (w 0x6ac2c582d10006 0x30e00081d30b96 0xb4400180170481 0x1a2c26887968483) (w 0x11cc60986d3079a 0x165449480190836 0xcc12087d90b2e 0x1f94061820b040e)) (q (w 0xc39886d10ef6 0x172c2da879105a2 0xab4184858b03a6 0x445485dd0356) (w 0x1a3c26b87968187 0xf345cc87968613 0x1e5460187790d1a 0x2e5226bc00108e6))))) (q (q (q (q (w 0xc243cb86c7099e 0x90c06184d70d1e 0x165c2ca841b08e6 0xb4400182410fb2) (w 0x81c45485dd0f22 0x172c2da820b0066 0xc26000858b03a6 0xf1426bca6d09d5)) (q (w 0x15410546cf899a 0x41e7474b83aa 0x2c0c3813e879f 0x2e2c0e3814f02a2) (w 0x1dee3498a408ef3 0x74c3db80610411 0x266c41b81a30b96 0xa0414c87411222))) (q (q (w 0x242c31282e101fe 0x147c28b84b1121a 0x22d43088a25121e 0x82617688e905f2) (w 0x2a2423781a30e81 0x11be4838067121e 0x16fc248841115a9 0x8242378911025a)) (q (w 0x289432b89150d0e 0x23a417c88b50c22 0x17ec11d890905da 0x192432586951406) (w 0x290451286b10c82 0x1872104c359122a 0x82429f4411886a 0x165a104c1630ef6)))) (q (q (q (w 0x29543c587d7157e 0x133455987a70f56 0x374484446f8b16 0x24a623e86b08f2f) (w 0x4b2536c0ff1355 0x72c2e1860b06ae 0x19b44d686b31266 0x49448883ed0dee)) (q (w 0x245403389ab1346 0x24341048aed0cae 0x2a5c48580ff0eee 0x24ca539c2ed11d2) (w 0x241a499c9ad0d66 0x29ce45a8a73175a 0x29ca53ec60314f9 0x130c2c34a7385f2))) (q (q (w 0x216453987968987 0x3cc27f42098412 0x266a3cbc3f309aa 0x29a42d949bb9376) (w 0x16c212ec26104ba 0x29ce2c58a6987e6 0x195255fc98117f5 0x13f256ac6910cee)) (q (w 0x31d416c4b4b81e6 0x299a5bac0f70d02 0x266c27d80f307f2 0xfcc27f4a678002) (w 0x13d421784f09717 0x11542a084ea885f 0x2e5600086d5079e 0x2e8608182b505b5)))))) (q (q (q (q (q (w 0x201a5d1c23f036d 0x3fc2dd8bab9266 0x2f3e650899a975b 0x2cc25eac3e909e9) (w 0x19cc2e28b318bca 0x34009881497df 0x20e240ac8490022 0x3e427e48498a1a)) (q (w 0x300e3c2840097f7 0x307e31d864f09e9 0x30a607c81710249 0x1b1a522c0011489) (w 0x400346c78002 0x1b2e00086ca800f 0x1b525ccc0011731 0x436646d58002))) (q (q (w 0x1b4e00086d28d9b 0x1cca398c0010e61 0x439647338002 0x1b4600086d08e5b) (w 0x24da371c0010dc5 0x418549378002 0x302e0008c0a8617 0x1f02577c00115dd)) (q (w 0x407547c18002 0x30560008c1481d7 0x2e7a116c0010459 0x45fa4b9f8002) (w 0x586000816097eb 0x22fa000c00118c5 0x1b92616c9670356 0x1c52617c0690d8e)))) (q (q (q (w 0x200a0dac1b50da6 0x25e4009800d0022 0x17e425c861c986f 0x316636a8454989b) (w 0x16ca631c18f0759 0x1d5c52a82db0c62 0x2c12634c813100e 0x36c43041ff83fe)) (q (w 0x54263dc0e318e3 0x170a63ec25704aa 0x2d142c94c81958e 0xb2400d81b4968b) (w 0x8bc11a835c8037 0xab407f82d8836b 0x323615188c8990b 0x178c2f284c10c39))) (q (q (w 0x167c3dc85a0991f 0x32462f385e308ba 0x30da64bc6b91329 0x11420a4ca38d72) (w 0x32b664989c49953 0x16f2659c1ab041d 0x29ba65ac5bf00a2 0x173c6464cb783a6)) (q (w 0x32e60e98ae8991b 0x28742d082f71709 0x179c2f182330cb2 0x17a43558c969977) (w 0x11742318c370bc6 0x68c5a04c9788ce 0x1c9c3c6820f0856 0x178c21288131022))))) (q (q (q (q (w 0x264403284ab0bce 0x32f60b781249683 0x2d061ec8b41129d 0x32466488c8f192d) (w 0x325e2f385e30b3d 0x143433e8b330ed1 0xfb41f988fd08fe 0x1e34106842703a6)) (q (w 0x1a0440988110e4e 0x194233846308ba 0xf641f28979129e 0x324464b83c11682) (w 0xa9c40a88c90502 0x323422e846708c6 0x1ada22eccbb1322 0x117431b85e50bd2))) (q (q (w 0x1ada22ec9810746 0x74c5d644638cd6 0x19dc4b688fd08cf 0x264446486b70cea) (w 0x17a42f283a308c6 0x74c106445d88ba 0x1da655085948cfb 0x161a22ec2a308b9)) (q (w 0x19cc35b4815832a 0xe8c22e89891193 0x24ca22ec5e90bca 0x1b5460148fd81fe) (w 0xb9c1f68afa9303 0x1aaa550c67b0b8a 0x2bee2f185e90cae 0x2cce2d08b850b3d)))) (q (q (q (w 0x18725a0c10309f9 0xb844bc8c03898e 0x32362f385e30bca 0x300e2f185e51805) (w 0x117411b82330552 0x324435f89789923 0xaa448a8c8d1322 0x323611b845d0466)) (q (w 0x178c2f486610d55 0x2ef65de8ba69923 0x16fa424c4d91091 0x84c6464c978ce6) (w 0x179e2f385e5192e 0x13ea5aacb5509e9 0x13344038c8d8d66 0x25b4648868112be))) (q (q (w 0x156c4b683f30ab6 0x25e4647894f0b9a 0x245435d86bf132a 0x179e2f3898908ba) (w 0x265422e86bd1229 0x253e2f3899115f6 0x1adc2b182f30725 0x17942f4894f12f2)) (q (w 0x19ac22e8239046e 0x291211cc5e71322 0x2d1a2f4c2af0562 0x4245a7494f87e6) (w 0x1af44ca495f87fa 0x25e42f3899115f6 0x8cc11c82a91806 0x8ce22e8915046e)))))))) (q (q (q (q (q (q (q (w 0x83a11bc1711555 0x29544a7423980ce 0x1ccc3fc445d8d66 0x68c16445e78c0a) (w 0x11be2e8846e8e67 0x245653d8b1716d9 0x8cc2f185e50c3d 0x178e3598b8a8467)) (q (w 0x76e0ed86d30e35 0x108a2f2c4cd09d5 0xb224a7c59315b2 0xd84642496d8356) (w 0x26260698bf492f3 0xb224c8c0d318b1 0x24ac6058995855e 0xf463be83d09257))) (q (q (w 0x29ee1e285410a11 0xa1e0d38287041d 0x1374160810d1621 0x6b41e585969557) (w 0x7541fe84de8797 0x1cb40e886cc95f7 0x3cc07e86d49623 0xcc0188aa8968f)) (q (w 0x188a554c0ff0067 0x26fc46a4b4f898e 0x4243664c03820e 0x257e0ec895e991f) (w 0x3246131826b0b65 0x6ac2c582410415 0x325e0e4821e8483 0x13fa074c0e90d99)))) (q (q (q (w 0x32ee5a386d507fa 0x263265fc3590d5d 0x1d6a660c869149e 0x1ff43e0830d861a) (w 0x299c2f8868f0b26 0x38465d87eb0b16 0x1a3e26686b301aa 0x1d6e1e48bdd09d5)) (q (w 0xa1c106868f1489 0x384359899b023e 0x2274427468f81aa 0x1ca43fe47c190ae) (w 0x1812115c5e10456 0x7e45b684df091a 0x1fac3fc8c131132 0xd6435841f99862))) (q (q (w 0xedc42d893f0bd6 0xedc65d81f8876f 0x3744038a550d66 0x162c3ad80d501c2) (w 0x1a044048a09133e 0x8ac53341f9899a 0x178635984cd000e 0x110421f84c10a45)) (q (w 0x216e35d88cc8e53 0x114c40987270d1d 0x37435d83b70bc2 0x38452a8afb01aa) (w 0x2024504899f0eb6 0x1a0440382c50b16 0x19c61943b7899a 0xedc35d81f888a7))))) (q (q (q (q (w 0x1a04408878d08a6 0x98c19c839e83f3 0xa1c10681df0452 0x1c5c4cd811d023e) (w 0x37436686cb0eba 0x3f435d80e101aa 0x204c39387711336 0xce634088070d66)) (q (w 0x83443d81cb1139 0xae4076811f01f2 0x204c39380030c7a 0xce616283390d02) (w 0xede434879b1319 0x303a229c5631121 0x215c427863d871e 0xede1db84530f36))) (q (q (w 0x22144be863d12e9 0x82c0d183b711ea 0x1c9c5e7811f01f2 0xede06e86811026) (w 0xeda115c5df0455 0x384365871703be 0x4921dbc28301aa 0xedc07e8055073a)) (q (w 0xce434088130e02 0x31bc503439d8d76 0xa041ce8927125e 0x1a04408878d0672) (w 0x10020fcc6bf03f2 0x1b543c2845514f6 0x214c527885a8673 0x266a0fcc1f901ba)))) (q (q (q (w 0x201c359839d81fe 0x7e60fc83b78d02 0x100648082e91231 0x114e42b82e910b1) (w 0x1ff22efc34d175d 0x13a429585971832 0x14ae404899f100e 0xade316830d056d)) (q (w 0x1ff43448a4108a5 0x198c2ef852b056e 0x1a0440384cd058a 0x1a2c15b87fc861b) (w 0x37418684010a82 0xf2c3ad86d30bc2 0x7e416284cd0b16 0x20244cf8a09100e))) (q (q (w 0x2f3c07e80f30d02 0x83c12d81de856f 0x19343e3430d8416 0x177c1678bf705d2) (w 0x3740fc867f0cc6 0x1b2c38b830d0346 0xadc08f80f301c2 0x204c3938bcf01fa)) (q (w 0x20429f452b8d02 0x7a456681510ad2 0x20dc15c8bc5113a 0x114c47488791222) (w 0x224c41a45e18466 0xd2c31ec2e910ee 0x123c05884530bc2 0xce403d8485090e)))))) (q (q (q (q (q (w 0x69c29584011156 0x1c5c373822b061a 0x47c36586c7000e 0xadc06e80e1023a) (w 0x3b407980fd01f2 0xb142668bcf09f6 0x204c378872703f2 0x201c35988091412)) (q (w 0x293c42b42b78d02 0x14ae030820e8673 0xa2f0c2e91201 0x1d8c1b746899872) (w 0xe7415b436f8dc6 0x1a0440386b30d12 0xba445942b783f2 0xadc0fc88b50d13))) (q (q (w 0x1a0440386b3073a 0x23dc226885683f3 0x224415c889c856f 0x177c512439d9202) (w 0x158c486468f921e 0x153c275846d0afa 0x28241f983f9172a 0xecc40887cd1012)) (q (w 0x201c35984cd09f6 0x83411081de8dcf 0x1d761868ba3036e 0x21e434786e71231) (w 0x1c543ae80070456 0xecc36587170da6 0x201c35984cd09f6 0xb1434088130e4e)))) (q (q (q (w 0x9141b8839e8d1f 0x2e8c0db82250442 0xae452787c0836f 0x1aec1ce4221856e) (w 0x6dc10581cb0442 0x1b4c3b187150d1e 0x38408e811f0d96 0x1dc40fc82c501ba)) (q (w 0x3fc07688130e4e 0x2f3c07c80fd01e6 0x1acc26684fb0766 0x23da0dbc681100e) (w 0x215c66382e90be6 0x2d431e422185d2 0xeb205ac2c51746 0xa0404a80b117c6))) (q (q (w 0x2d4105820f04b6 0x11d42298bb90696 0x2e542a784eb08da 0xfcc1fc82210802) (w 0x1c5c38a822b0eba 0x1b2c36980070dd6 0x374070811d023e 0x3e41d981b7072a)) (q (w 0x13ec07f80f301fa 0x7e416284cd179e 0x282440986f10e4e 0x1a0440386b31012) (w 0x6140c98884800f 0x82c5d1820c812b 0x2d607f86888163 0x1afc43985631181))))) (q (q (q (q (w 0x1c07c80b5116a 0x1a0440386b31336 0x2d615383ac800f 0x23720dbc6b91199) (w 0x21d20fcc8750ac6 0x38c0fc42218ac6 0x8960038bcf01f2 0x197c34889d70d55)) (q (w 0x10f2115c8df11ce 0x15f41e08abd093e 0x239a122c53b172e 0x121c2be8545181e) (w 0x2d1c533845511c2 0x47435f88d106f6 0xecc07e80e111c6 0x20443e684cd09f6))) (q (q (w 0x233c34088070d66 0x2f3c07c887501fe 0xadc1e48af0856f 0x20245048591048a) (w 0x19fc27c85750a46 0x2f3c08e83ed09ce 0x20443e684cd09f6 0x91634088070d66)) (q (w 0x13ac2be846d079d 0x1d741f983f90a86 0x1b4c38b8715048a 0x47408f8b470d96) (w 0x204c39388e301c2 0x20443e688091412 0x2f3c07e80f301fe 0x1acc26684fb0766)))) (q (q (q (w 0x3ce0718681100e 0x3ca08fc6b911cd 0x22c2079c225000e 0x1e00380f301c6) (w 0xd5a079c4c10879 0x198c34886af1586 0xacc39842258466 0xade38c872c848b)) (q (w 0x17021b8c6bf11a1 0x17ac2cd439d83da 0x2fe21e4c6b10e82 0x1c5c1864401802e) (w 0xa16142872c861b 0x114e303858d1559 0x2f0a23ac67705cd 0x8cc528453b8466))) (q (q (w 0x153c2a087948b37 0xa1614482848b83 0xe7a144c32b1329 0x181445441438286) (w 0x24640fe890e8c7b 0x1a3e013889a8d13 0x181c46445a78b4e 0x163430385be8dcf)) (q (w 0x16421346eb8ce6 0x19242cf405987ea 0x1c660818bb0884f 0x1d7646f86eb11c1) (w 0x72c0e986eb1319 0x1e6e2c6859e8ec7 0x8ea3e0c2331339 0x8cc1ba423b8466))))))) (q (q (q (q (q (q (w 0x1f1e1198ab686eb 0x2b3242dc23314e1 0x8cc19e487b8466 0x226e1198b3e867b) (w 0x2922497c233153d 0x8cc5bf49958466 0xd5e1198356933b 0x932006c2330019)) (q (w 0x8cc14e424d8466 0x461198010853b 0x2482009c2330025 0x8cc09649218466) (w 0x1cd61198734825b 0x2de2453c233114d 0x8cc1014a498466 0x14a611985288407))) (q (q (w 0x2f9a528c2331845 0x8cc1fd4a678466 0x28361198a0c87f7 0x202a4e6c2331399) (w 0x8cc16b480b8466 0x29c61198c8085af 0x7fa54fc233158d 0xacc3fe41ff8466)) (q (w 0xa0410342338d1a 0x344024ab78346 0xd961b28730958f 0x2b3600680130ffd) (w 0x2002578c0130fe5 0x2cfe00680130022 0x1a5a3c2eb11d1 0x23425a3cb4705ea)))) (q (q (q (w 0x279c5c54b6d81c6 0x21940c6884e93cf 0x183c5b04b79812a 0x2e5e2fb87c096ff) (w 0x2e8e0098011158d 0x1ef23c4c1b90f11 0x16523dec00d0026 0x38c43a4baf8b16)) (q (w 0x2f0e17580069763 0x2bc25e2c607125d 0x1cc2578c00d0022 0x8ea5eec327065a) (w 0x23725f1c3910712 0x183c1ab4be781c6 0xdfc3d484de97ef 0x2fe62f985a28f53))) (q (q (w 0x237a60cc58b0b2d 0x6444194c2381c6 0x30ce35d890c9863 0x4f261cc6bb10b1) (w 0x290a09ec6670376 0xb145f34c6f9412 0xa4c14d823a9903 0x21da662c21f1987)) (q (w 0xbbc4684cc9831a 0x1c5a388cf199b 0xedc07186bf000f 0x334e2f088e6968f) (w 0x335e582849b0ae5 0xd5a66dc60f0c49 0x3134356862704e2 0x337633185f90972))))) (q (q (q (q (w 0x338e2b485710a7d 0x198c4e0c6911381 0x4c008801499cb 0x2041f54ce7801a) (w 0x1e1db800699d3 0xce2675c3570d5d 0x7e219cc90101ba 0x1aec19c41f981f2)) (q (w 0x2d1c5e781f91786 0x30da003c3b7000e 0x24320fcc5690ae2 0xb2219cc8c105de) (w 0x1a1dbc32d035e 0xa6c30f400781c6 0x443de4b478c0e 0x2b360088acc8f7b))) (q (q (w 0x7721b9c3730475 0x332447a41dd84c6 0x2f3e34a823a9787 0x187a1b9c37906e5) (w 0x44c4014cc993ae 0x38436a4ced821a 0x162c3ad4cef81aa 0x2e8a678c99f1412)) (q (w 0x1702679c5570ac2 0x197c2134cf58d9a 0x2dda213cc170be6 0x21b267bcb8b13fe) (w 0x27fc5c54cf981ba 0x1064470892d06fe 0x33ee1e0843e93ff 0x2aca67ec0dd10c9)))) (q (q (q (w 0x3744274c6f98de 0x340630585be99ff 0x26e611d8aa51371 0x5c407f84cd1379) (w 0x340e0c88c9e937b 0x22e2682c6110c45 0x29044364d078ad2 0x279c5594d098a8e)) (q (w 0x5fc42549e7899a 0x17fe2ff823a9a17 0x1e1c35980ff1715 0x343626683f30846) (w 0xb7a687ccef08a9 0x2e2a16fc3fd03b2 0x235c470892d134a 0x1ed63da84ea9a23))) (q (q (w 0x3fc16f854f1a1d 0x158c4474d13899a 0x340c42589bd1a2b 0x13e427389510a4a) (w 0x26f60038cf912f6 0x16fc43d863b059d 0x84c10c8293147a 0x28f6339860716c2)) (q (w 0x164c07085ef02c1 0x1edc3d88757133e 0xb7c68983f9174e 0x162c2a080ff099a) (w 0x223c1b384e989d2 0x26f451e898b0ac6 0x260c17a891719f2 0x340e00382f912f6)))))) (q (q (q (q (q (w 0x265c3488cbf19f1 0xbe46818cbf93b6 0xfbc67a4d03800e 0x26964d28ba699eb) (w 0x168423c81bd07cd 0x19643558649143a 0x345e2fd82049a27 0x23fa637c4cd18dd)) (q (w 0x346617c800705d6 0x1d322f1c5e30ded 0x31bc521874d8d46 0x290e1e284cd0b16) (w 0xd9c168800309d1 0xccc2f786a889d3 0x1d5c5ef81610c5a 0x266c5e987b71032))) (q (q (w 0x3841b382d10006 0xd9c0b0c2df01fe 0x260c6818563111e 0x3fc1688003099a) (w 0x245c67c8a3d1316 0xb7e003897b05ea 0x2066307829316c1 0x28f62fa83d50b45)) (q (w 0x31be2aa855f1171 0x26f416f81bb147a 0x1c17a891712f6 0x1a445208cf885bf) (w 0x346416f8cbe937b 0xbd448b42df800e 0x266a65fc0070d7a 0x133455987a70d66)))) (q (q (q (w 0x341e2b88d069a07 0x23aa68dc44d19f1 0x284429788b9092e 0x33e44a883590ef6) (w 0x3fc68d89831a06 0x33943488d090a46 0x276c2ba84f909ce 0x346416f8cbf132e)) (q (w 0x1d343d842df800e 0xb7e17c82de8a5f 0x1f1a3a6c2fb11a1 0x226c1a78cbf8c1e) (w 0xd9c27481609a07 0x13342c3818710ea 0x290c46b84c101fe 0x18ec3428a9111c2))) (q (q (w 0x2b8435e88dd11ca 0x14bc5c54161800e 0x13a6266858b13ce 0x2f4c30e87d3187d) (w 0x162446483610afe 0x238454886070c92 0x147c46b8abd09d2 0x239446f8161158a)) (q (w 0x1af446e800701fe 0x18c4632416191ce 0x1adc43a860317be 0xd7c55283110ac6) (w 0xd7e5f980ff11a2 0xa6c12a857f0c4d 0x2e2c3db875706be 0x18c419435f81fe))))) (q (q (q (q (w 0x14be0b38191024a 0x5c41b3812702b1 0x14bc2b188750296 0x1edc380870f06be) (w 0x19ac470892d1716 0x235c26680ff15c2 0x58432c8ac50a3e 0x1af446e82f3119e)) (q (w 0x239447382fb11a2 0x2a421afc2df000e 0x5841af852f8b1a 0xbcc17d88cf11a2) (w 0x58600382df11ca 0x127c31282a51065 0x3444686860300c6 0x3fc26688e113fe))) (q (q (w 0x16244a7435f91ae 0x189468083ed093e 0x330c54f860b13de 0x1a16336834710b6) (w 0x253e11d8a9f1a01 0x1a1435786490d2a 0x19b450685eb0bf6 0x2af406e885506be)) (q (w 0xbcc467865711be 0x164446b800711ca 0x1a74562822b0a3e 0xb7c0b088e50cae) (w 0x9c0e4435f800e 0x14d410f81990292 0x15cc21d84c504e6 0x329401b8625160a)))) (q (q (q (w 0xd1c42d8cc30c1e 0x2b14290866b06b6 0x1abc27384f90cae 0x1c47286570d22) (w 0x183c664419995c2 0x1a741a3885b1986 0x6642c88b59156a 0x5841ca835f0d22)) (q (w 0xb7c472874d05be 0x190c2d24161800e 0xd9c62441998c6e 0xb6c131822c8393) (w 0xb7e35e8996845b 0x189a1afc38b05cd 0x147c50f438b8972 0x14c1f6843e8d0b))) (q (q (w 0x279e15688d48e9b 0x273e4e78a7711a9 0x25ca4ffc6bd12e9 0xfe462c4a438d7a) (w 0x304446a4a7787fa 0x24144cd4ab5820e 0x171620a85c4920b 0xd9255ec5fb0475)) (q (w 0xe44582436386c6 0x2b6a1b2c6730c2a 0x2fce32f8c170c92 0xd1c42d8cc30049) (w 0xf46618494804b 0x8ea012c5f3004a 0x216c09644959a02 0x141f5412d93de))))))))) (q (q (q (q (q (q (q (q (w 0x10f410d821d15b6 0x86e2608b7b0f5e 0x1ebe2b485711599 0x299a61fc85b0d5d) (w 0x2b0c61f43918722 0x29541844c598d22 0x9e01381469993 0x3322684c2c51149)) (q (w 0x16543ec87d30e4e 0x3326156858b0356 0x2794686c3a103fd 0x1a4424d86b69a23) (w 0x346e2c889d69a33 0x2aea68ec20911a1 0x34864198d1f82fe 0x22ca679c4b719e5))) (q (q (w 0xd345704d2385e2 0x349e64d8d2586a6 0x34a617b82f1119d 0x14ea695c0dd10a5) (w 0x34b642d835b0c1e 0x349e69380e31a39 0x1a443558799181d 0x23d428f88ee9a5f)) (q (w 0x34ce0c688729a63 0x80a69ac6090c49 0x279269bc3ad16a6 0x2f4430a8d39933a) (w 0x2f4632f8cd50f82 0x2e141f383511251 0x17cc2cf85a10056 0x170a5c2c58d0cbe)))) (q (q (q (w 0x1e6430f4cd584da 0x1e665288607181e 0xf761ee81c30b49 0x167c69dc1c30fb5) (w 0x260c2c685f30b42 0x189a69ec4190bae 0x80c1ea880b0962 0x202e2d0859f0d26)) (q (w 0x34fe46085d512e5 0x2b6a6a0c60b1339 0x19244054d438cbe 0x17cc32f8b59007a) (w 0x26741018a329017 0x22b42f98b590682 0x17544584d458d22 0x35144624d4791be))) (q (q (w 0x167c1a68d3a9a8b 0x16342f98b850b42 0x2e1650288c30cbe 0x17cc0de87db0b3d) (w 0x1f6e32f858d15b6 0x230a169c7c505a5 0x223a56dc8bb1016 0xbd44654d3b81f2)) (q (w 0x5942ab89d09a93 0x352e07188e493a3 0x224c4254d4d9a4e 0x35464f98d4c9a9f) (w 0x173c0fb87991a89 0x443e74d53800e 0x2f0a6aac013001a 0x35125e1c0ff01f2))))) (q (q (q (q (w 0x2b6e56d87990b8e 0x171c071879911c1 0x2d646114d45800e 0x2b6c17a8d450d22) (w 0x34946a88d53000e 0x1f6c6a0861e95b7 0x285447089d70546 0x17345c280e30d3a)) (q (w 0x353400385d90ba6 0x1f6e56d841909ce 0xf261e2899f0791 0x3fc1e487b11335) (w 0x174469e898a8793 0xbd43ed4d258cc6 0x2f444d5898a8fb7 0x349407f83c91306))) (q (q (w 0x35242738d4b069a 0x349c6a582e911fe 0x1f6c5c243c995b6 0xf2400385d90ba6) (w 0xf262738adb0832 0x187c34986090a7d 0x93c124892916b2 0x16342d08b330b3e)) (q (w 0x243c488865f0be6 0x93e0fb85d50b9e 0x1a223edc3c916d9 0x17ec5a34adb8b8e) (w 0x2e16339894e968f 0x189a5e8c4b11a69 0x2f4429f84b90bf2 0x349634986951986)))) (q (q (q (w 0x15f251fc8b5147e 0x243424f854702da 0x177c1498b610c4a 0x1acc3e28a3f06ae) (w 0x14ec43c88e91896 0x33744fc860719c6 0x22d448389111a4a 0x1c2ea85d30b8e)) (q (w 0x1f6c69383c9122e 0x182c258861c8a8f 0xf4349823b0a7e 0x335201ec5f316b2) (w 0x182c30e861f085a 0x167c1ea803d06ae 0x241c488858d1116 0x17cc33185d90b9e))) (q (q (w 0x308421b8cc4807b 0xa4c483861f0c4e 0x24441ab83450b9a 0x1684324858d16b2) (w 0xf445a81bb17f2 0x1c2a3890f0be6 0x198c69383c9122e 0x2cc4170403d8fb6)) (q (w 0xf262fd86490d2a 0x2e0a216c2990c49 0x10de54982e30862 0x17ec2a3c24b0c3d) (w 0x1f6e14c8b288bbf 0x2eba445c4ad0af9 0x34b45704a3f8b96 0xf41ca8c9b05fa)))))) (q (q (q (q (q (w 0xf41ca83049653 0x5e44324b299652 0x2ccc12485a09663 0x19c429086869667) (w 0x2fe60e585c2975f 0x1ee2610c33b0475 0x192450e85a11252 0x24a62f9865716b2)) (q (w 0x88a662c2e30b85 0x1a542ff4cd58cda 0x15a42b88d548bff 0x349e1b382209a4b) (w 0x2cfa69ac0550249 0x17fc3584d3d8ad2 0xd7a2ffc85b0d5e 0x694164435f83d2))) (q (q (w 0xd7e33d835e834b 0x139209fc535027d 0x1f5419180cd0a6e 0x9f42e240cd857e) (w 0x31e2050c0a30142 0x172c45740a38cae 0x14de333859c8647 0xf72111c6590445)) (q (w 0x19ec19d43dd8cce 0x16761da8b988677 0xf3a2e2c4d317f5 0x173c33e43cf8762) (w 0x26061d98980915f 0x7e24dcc87b1371 0x197c2ff4b998ac6 0x10be334842e8bff)))) (q (q (q (w 0x28253bc3b314ed 0x75c12e40a184ea 0x24562e5891484bb 0xc225fdc5cb1991) (w 0x16745ca43098356 0x14de29b8a02972b 0x11ba501c5c914e5 0xd4c681446f878a)) (q (w 0x31e632b8cd494e7 0x9cc1378a811705 0x303c2908c9b06ae 0x2a0632b8ac50c0e) (w 0x33263488cdd0f5d 0x229a66ac51f1589 0x17cc64e43898712 0x1ac434a8abc993b))) (q (q (w 0x189255ec85b0d5e 0x189a681c4b10c22 0x1a1a689cd130526 0x1c8c1844d418ce2) (w 0x19341734d4594aa 0x2fdc29d4d498c82 0x27e45fbc66313ca 0xd941c48c0e9a9b)) (q (w 0x1b8437b43658d22 0xb3c2f58a268713 0xf041f5802b0f6a 0xac3a046e189ce) (w 0x33da3dac4e707d6 0x14845624a2783a6 0x33de33184e709f2 0x125c0928053087d))))) (q (q (q (q (w 0x1b8425887b70e02 0x162c2e58acd09fa 0x33741ac877b01f2 0x23dc0c0887711f2) (w 0x33243e48a81164e 0x139c27c8cf705da 0x198c01e8691099a 0x19ac65289b88dc3)) (q (w 0x2c27247c993f2 0xaac1678655038e 0x1f2466b8361120a 0x139c27c83590ef6) (w 0x27e433586630d22 0x150c3ad888a920b 0x162c2e587910f4a 0x21ac433886919de))) (q (q (w 0x60406e8aff1a3e 0x8922a1c2d10006 0x1f142a142258cd6 0x1c04504899f0fbe) (w 0x1edc3d887b30d66 0x89467f8ab5137e 0x2a042c780ff120a 0x133427384f90832)) (q (w 0x21a2112c03d0dc2 0x3fc42f8867144e 0x14844fd8a4f01ba 0x139c27c86e1044a) (w 0x1042112c663099a 0x229c2d185210c1e 0x2d641a282cb0d0e 0x198c34884e70be6)))) (q (q (q (w 0x13e411284118cd6 0x28c69242259652 0x19ac43f8ca506ae 0x2414540858e8147) (w 0x104445984e709f2 0x22cc06e80ff10a6 0x89459484f905da 0x10466a68302844b)) (q (w 0x894594803d072a 0x303c13986ea844b 0x32e454089748a87 0xd844cd87b70eae) (w 0x1dec3e48cd7110a 0x139c27c8cfd01fe 0xbb446088f50cd6 0x896594822512f6))) (q (q (w 0x184e2c686131505 0x1d0434a82530ef1 0x29041ac877b0d62 0x1d5453a84fc8dc3) (w 0x2e342b18cfe8e83 0x3fc43481d30e82 0x1d0601e84cd01ba 0x299c3adc26f0c49)) (q (w 0x303c30389fb0afe 0x2c9c3a086910cae 0x1a445208d2b05da 0xe4a3a0c2251652) (w 0x1b8411247798622 0x8963a08cf91652 0x1c343b5814302b1 0x50e0b58755135a))))))) (q (q (q (q (q (q (w 0x33e4071844d11c9 0x896112874102d7 0x19ac570865718b1 0x17244fd88e0889b) (w 0x195c11288e302c2 0x1a4055852c8e83 0x1b1c38186e50262 0x227c0ac80310d9a)) (q (w 0x1d5c3878c29171a 0xacc3db86f70f8a 0xd9c55a84fd17a6 0x7dc26682f31616) (w 0xf40c08ae10282 0x3e406a80e117ce 0x894469844d1762 0x27d2018c41901c6))) (q (q (w 0x13e401880698a42 0x241f5403189ce 0x125c5b0841714f2 0x130410d85f91986) (w 0x1aac1a38d1b09ce 0x1a1c320864319b2 0x1a7427c8c790a3e 0xc411280e315c2)) (q (w 0x15fc31240ab8cae 0x2af4149860b0437 0x308c3a085c911c2 0x894471816115c2) (w 0x2ac46b86570062 0x4c563403181c6 0x344a226c5551242 0x1644273869d13ae)))) (q (q (q (w 0x2ac0188ae10bfe 0x89417c822501c6 0x26f2055cd4b0063 0x22ea018c0ab0062) (w 0x171c46240ab90ba 0x25d2112c8ad1186 0x892296c8c10b9e 0x27e42cd8c0f03fa)) (q (w 0xe541828303000e 0x17fe018867f007a 0x217405585d31185 0x16fc31d86ac8157) (w 0x166c17185fb0bbe 0x19ec3488c0f0c0e 0xf3e23683ce8bbf 0x11b66078b470b35))) (q (q (w 0x31340e481f91109 0x181c236894711ea 0x1c46e89730ba6 0xc401e85ff0d7e) (w 0x21f462488048393 0x2b34490800d0026 0x18720fcc5550ac6 0x11b40fc84bb0bf2)) (q (w 0x303c303855f06c2 0x23820e4c5ff0392 0x25d20fcc8df0b8e 0x1b9635f86439426) (w 0x1c0e480e303f1 0x84449841c98062 0x17cc32f8c550dd6 0x7260fe81c88e83))))) (q (q (q (q (w 0x14ec24d8531167d 0x2afa3e4c9f919ca 0x339429d849b0a62 0x2b544fc87c90b8e) (w 0x198c15c846d0b1e 0x14c61b288768937 0x15cc02984050e51 0x251c37b81250f6a)) (q (w 0x3fc0b883590ef6 0x221443285d317a6 0x37435f897311ea 0x1c33f84e709f2) (w 0xd94018803d0392 0x303c1b081c919ca 0x1c2ff81c90936 0xf400386e50062))) (q (q (w 0x171c433403d8062 0xd5c2f98a3286b3 0x19245ac83451986 0x7241b2c1bb1a86) (w 0x8ea01ec5ff007a 0x126e3318357177e 0x1b962e985c71295 0x1b944a485cd12fd)) (q (w 0x1ca6009887c8dcb 0x341df83bb1559 0x15542af89210026 0xf40e4860719ca) (w 0x293c1ac8cc0807b 0x1c01e80dd0d3a 0xefa018c1c90062 0xf60088013001a)))) (q (q (q (w 0x17fc0e483650061 0x192431d86ae8063 0xd664fb89468393 0xdf468c43659286) (w 0xeb414a824c8bff 0x1a4449289c88ef7 0xa5c1d647b58cc2 0x130a3e4c353157a)) (q (w 0x7a46a444c38a32 0x9361d686af049a 0x2744050851919e5 0xd4c4ce835f0ca2) (w 0x3e443a837b049a 0x198433d84f901da 0x936137823a8143 0x24d21e4c3c90d5d))) (q (q (w 0x19b453048058aae 0x24163308a389117 0xee2492c661187d 0xf941ef80110026) (w 0x26f61de84f487cb 0x440068a490026 0x275e1e0882093a3 0x284e02b83f51345)) (q (w 0x1dea186c6cb0619 0x54463e808906e6 0x3f469a408986a6 0x289e07e8a128ef7) (w 0x331c35780890339 0x2c32044c3530326 0x307c24883e90012 0x34042fc85f30c4a)))))) (q (q (q (q (q (w 0x283409681e10526 0x182c4fd851d0cda 0x331a096c657157a 0xf2632b83530792) (w 0x27ea506c17d19c1 0x34b45254a338a36 0x29061e984f49473 0xbf2524c0ff160d)) (q (w 0x15ca096c3c9025a 0x24da1e4c45708b6 0x2d02082c6cd020a 0x4245eb493789aa) (w 0x232c4b68982949f 0x6ac558896c9503 0x305c35589730bd6 0x19845c888209507))) (q (q (w 0x208654e8820955b 0x299a54ec2ad12d9 0x19dc2ff41e183c2 0x2ac652a80c28bff) (w 0x17cc1ec8503026d 0x74c49945038cc2 0x2b1e06d886c956b 0x132c4da4b07999e)) (q (w 0x1d5453a8b0d89fa 0x2ca615680ff17be 0x2d064e485f91a0d 0x2b1a594cb29111e) (w 0x2ca447f89e51a5a 0x299a594c9170cc2 0x2ca25a3c6610d22 0xe345a34b29960e)))) (q (q (q (w 0x22625d8c8ff168f 0x284443385eb058e 0x2846348832516b2 0x32441b481af17e9) (w 0x1b7c52a8bd30592 0x1a0440988070eae 0x7f443385c70b16 0x213c50880df01a6)) (q (w 0xab433080db10d6 0x2efe1688ccf0006 0x2efc5ebc0db10d1 0x14c5f44bbf999e) (w 0x198450881250592 0xb6c0e586df0e02 0x171c34088130eae 0x333c15181fd10ce))) (q (q (w 0x27aa508c2ad01fe 0x20ac4ce89eb8136 0x28440b3817f075a 0x204c3ab82db0396) (w 0x7f443385c70d02 0xe0c66782ad0546 0x74c64a482b81fe 0x214a508c2ad0b9e)) (q (w 0x36c4348a111056 0x20ae5df8ccf01fe 0x1a0440386b31619 0x243c2818906961b) (w 0x41c58685c70b9a 0x2f9e50c8ce28a07 0x24442818ce310f1 0x215a281ca191056))))) (q (q (q (q (w 0x7fc33b882b81b6 0x19844f283510f82 0x140e2818be9999e 0x2c3256dc69d15b5) (w 0x299c66b4b0d81f2 0x2c3261fc6770d22 0x140c488887915b6 0x1052281c50317ce)) (q (w 0x78445a4adb892e 0x1a041f6824f0b86 0x26b453a88070a02 0xb144e281070eaa) (w 0x338c43c8c0f06c2 0x181c3488d2f1432 0x23a20f0c5030cc2 0x303c69781e1168e))) (q (q (w 0x198459486bf0a06 0x140e1a98ac683c3 0x1aba586c2c50601 0x41c55a4b2989ee) (w 0x312631784fa968f 0x19846978bbf17d1 0x11760e9845c977f 0x15c42b480db19cd)) (q (w 0x2c1c5df8a19199e 0x2d465a88680960f 0x3fc5084bbf820e 0x132c3178b5497d3) (w 0x25b41ff890e96ab 0x3e427e89bf0996 0x201c36f86b30a4e 0x22d412786811026)))) (q (q (q (w 0x21e4162857509f2 0xc4c56a424f864a 0x7f43da858f06ba 0x6d461f8ad589b6) (w 0x17345df88e91a5a 0x198427c891107e6 0x32b261fc879058a 0xd8448788e90ba6)) (q (w 0x30fc607874108da 0x10d4628474190f2 0x183c68186250a7e 0x36c42c8abd0526) (w 0x19841278741120e 0x19843578a190aea 0x1afc50c8ce30d22 0x23520f0cb0703c2))) (q (q (w 0x93e15681071532 0x150c4f787451501 0x27141c983ed0e9e 0x245c16882ad049e) (w 0x303c1b08673111e 0x241460783111762 0x2a414747418d22 0x30a41db8737113e)) (q (w 0x1d0c365870d073e 0xff43aa876b0dee 0x93c4e28bfb17a6 0x260c2f582ad06ce) (w 0x7f44e488ff04b2 0x37c4368d2d157a 0x1d044c580db01a6 0x245c482893b0cc2)))))))) (q (q (q (q (q (q (q (w 0x5d4357888f0d22 0x1a4448b8661111e 0x2a658381e11682 0x5d608383f316a1) (w 0x13d40f0c4350c49 0x7f40fc817511ae 0x183c3228677119e 0x1f04101823b03fe)) (q (w 0xd441a0887511c2 0x27943308d2f069a 0xf0465547418cc2 0x13b40fc858b0bd6) (w 0x19140fe822b1392 0xd4447087c103fe 0x1984697869d069a 0x227e5a388068457))) (q (q (w 0x8ac4f249058b76 0x8ae05486610e82 0x13c4483843509e9 0x2c140ba86450c4a) (w 0xa4c2e3860f0cc2 0xd5c43c8905116a 0x1d5c3598bc682eb 0x10d63408813100e)) (q (w 0x10d23a0c3c70d95 0x41c2e3817506c2 0x1a7434488d110f2 0x1a262ea843482eb) (w 0x1f140ac81450af9 0x14043db86b30e1e 0x29c431283ed093e 0x9bc4878689116a)))) (q (q (q (w 0x2444607854306c2 0xd141ab860f02ea 0x14dc42c816d13f2 0x27c443c810711a2) (w 0x2fdc474414591a2 0x8ac46889f9028a 0x2e8a0a2c6bf0152 0x27942b8834d0ad2)) (q (w 0x1a020bac6611432 0x3fc68f422b98d2 0x51405481748a87 0x51635f814517ce) (w 0x2d1c37b8aff1401 0x1b0c465898b1052 0x1a741ca82f51a5e 0x14dc436893b0cc2))) (q (q (w 0xc2a0bacd4d11fe 0x123c01a80930dda 0x5640ae85010252 0xe7c3868a75051a) (w 0x2d1c5c6876b0eaa 0xd61b3810703a6 0x24e4d686b31805 0x8403384c512a1)) (q (w 0xa344258197024a 0x303c1378279073e 0xd5c12c80351316 0x5b44c78575064a) (w 0x27e450c853710da 0x1bdc3b58367020e 0x23fc48b88cb0126 0x239452c888f1a9a))))) (q (q (q (q (w 0x13c40f085268043 0x18c4a8403589ea 0x124c31241979096 0xd426d88b903c3) (w 0x330c50c866109f2 0x15d4010860f068a 0x5d452c88e506ae 0x14dc436888f02da)) (q (w 0x860a280a911ca 0x8601081451681 0x3442054c4db0ca9 0x1f020a2c66b0cc2) (w 0x5b63358d0d1a2e 0x335a0bac1450041 0x299c3308c0f15aa 0x13e417e8d2d036a))) (q (q (w 0x1984348866b0aea 0xc4e189865484f3 0x7f43da858f06ba 0x19846078cd709b6) (w 0x6d43bc848f8d22 0x1bb60058be0836b 0x163a3bcc2c309ea 0x136c3bc8655025a)) (q (w 0xd1c0fe89c90ae6 0x9e41798a61036a 0x1a44335857509f2 0x1a4433086af0cc2) (w 0x17ec1258622825b 0x34b43ad8392836b 0x346418881b506ba 0x4b430684930cd6)))) (q (q (q (w 0x8434886610d5e 0x2494247412d82ea 0x1984582860f0d5e 0x31445141758d22) (w 0x8c41c940c5856a 0xef41894279845e 0x4c00680110476 0x303c2b885690b1e)) (q (w 0x299c3358ca50d22 0x19840fe87b50d5e 0x19ac6528a190d22 0x4b609680210627) (w 0x10021aec6910721 0x2fec51f87d90e4e 0xe460e985cb0356 0x23ba1c9c0671601))) (q (q (w 0x219a200c87718e6 0x1b7c4b6448f81b6 0xe443e5896c8eb7 0x2c5c5844779855a) (w 0x198466547cb96ee 0x24163228c989147 0x26d2540cadf0851 0xf9254cca610c8a)) (q (w 0x109e60b84270d26 0x315c3048c1d07c9 0x126a56ac5f318c2 0x2a43de4adf84e6) (w 0x181416c84850556 0x1d5c58287f706c2 0x1edc30182671402 0x284c2808c6518ce)))))) (q (q (q (q (q (w 0xc07f86910cc2 0x16ac2c783f305a2 0x7f4461858b0b92 0x286433589ab10a6) (w 0xbdc07f853715da 0x564094830a8153 0x1543868a010286 0xd9c40687390eaa)) (q (w 0x253442f81d30146 0x19ac53080a91176 0x3fc104853715da 0xb4433082f70006) (w 0x13d40048be08147 0x2e0c24b84151392 0x2a44607864f15be 0x29844fc84f9118a))) (q (q (w 0x2222054c6610cd6 0x19ac6078d191a7a 0x4a41b08bd28253 0x19c09286f70126) (w 0x14dc5768a190152 0x2a617b80ff0412 0x125c20a800917a9 0x181c3278adf0b86)) (q (w 0x2a44a58a91181e 0x29844fc8a1909f2 0x7f405186610cd6 0x22cc3d784008147) (w 0x2b7c5c140a985da 0x303c2988b0107da 0x22cc47c88ef00ce 0x298405180a905da)))) (q (q (q (w 0x19843358a1913f2 0x49450587388147 0x84051812c8153 0x28c17c812c8147) (w 0x192c54140218042 0x204c36f8661155a 0x2072051c809133e 0x192c2f584f50782)) (q (w 0x4a619286af0d62 0x1984404899f0146 0x25cc69f80210d02 0x8446e897b1182) (w 0x2af41bc87c88147 0xc0406d88530326 0x320c355412d8cc2 0x2ab44b6864b0c62))) (q (q (w 0x4a40d5899f0cc2 0x123a094c99f0cc2 0x64c247414386a6 0xdcc10183ad02b3) (w 0x1ac435785fb0d2a 0x202436f81290286 0x198442e86811026 0x64c56341298a32)) (q (w 0x1a541b98203075a 0x140c35886af0bf6 0x4b418086610252 0x12ec4e841298146) (w 0x21442c38793136e 0x4b659486610752 0x4a605186610252 0x24b45018a7d0599))))) (q (q (q (q (w 0x351c46f88b111c2 0x20ca0a1c8d711ca 0x5a40bb88751836 0x182c0f480a1024a) (w 0xe9c4ce88550286 0x19c18083530752 0x3522050c8b111ae 0x7a4092837981da)) (q (w 0x80c1d6814302ce 0x17ec34a83730476 0x19c05086b10d5e 0x22c4180866111ae) (w 0x20cc07c8aba8143 0x59c0c6819510ea 0x29543c680a110a2 0x204c40388110e02))) (q (q (w 0x23944588d470d02 0x2192050c0a30252 0x17cc66380a381b6 0x80c682412991ba) (w 0xf942598341133a 0x1aac325869309ea 0x2842f981290d62 0x5d2050c0210cc2)) (q (w 0x286433b8b990b36 0xd7446a88848253 0x25d43a18c0f135a 0x23d415683910592) (w 0x1ed44e485eb0252 0x6ac486866109f2 0x29ba0a1c32511ba 0x28418241759926)))) (q (q (q (w 0xc160338c288143 0x41c21a434192a2 0xea60e98b7686bb 0x282200c1070d11) (w 0x1044050448593e6 0xf1c2cb40a1890a 0xf1e2eb81ad835a 0x10e413b83db192d)) (q (w 0x13c427a80350a4e 0x228c0514277845e 0xa8c27c82770c96 0xbd446e86611a72) (w 0xbfa13bc0210142 0x13f2094c7b50252 0x201c35980350996 0x10ba01ac4f90d02))) (q (q (w 0x29c44a38b850c9e 0x3fc01a85d30c86 0xa4c307853b11ea 0x1abc094849b068a) (w 0x25cc33084f90f6a 0x28413b897b0d22 0x124c30e40358042 0x2862f984270c1a)) (q (w 0x2464b4035806a 0x2742094c4151952 0x9de3308a190aaa 0x34c06f8aa90da5) (w 0x11a217fc363024a 0xbfa13bc2770a32 0xab407f8c85076e 0x204c36f87010eae))))))) (q (q (q (w 0xbfe34088070d66 0x28401a855f04ed 0x26643178a68806b 0xd1607f86da84ef) (w 0x19ac68843db83a6 0x10be5ce814e8823 0x1aba0a2c1450069 0x50e33086910286)) (q (w 0x19c5e986f71851 0xc4c442843986ce 0x25d2234c90d1182 0x11a401a448583a6) (w 0x29d408244698042 0x27143aa80d301be 0x209c44288dd06ce 0x1a74360831305f2))) (q (q (w 0x8448689270cfe 0x251c0a28469006a 0xbb40a141058042 0x41447a82f31182) (w 0x8401a8973028a 0x22943248c88820b 0x50e2f98c17144a 0x51601a81050cc2)) (q (w 0x219406d82f911b9 0xd40a28427004a 0x2a62010c1050042 0xd4010851d0cc2) (w 0x43 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6936846554941240811728777723265028),(1,1491011),(2,139103322087600),(3,66527433515093),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,51177306242105847302383458256748167174),(16,139103255044183),(19,6936718953624775114885),(24,16979255381),(25,103374594950219899986845703),(26,139104865656919),(27,13893181616),(30,124809201172684),(44,99135754523020228232028167),(52,9335174020763913715912),(58,1071986467646464175),(59,9150490359409638965264),(66,7564034360067358957701),(68,76473561115160292661584029),(69,126458200121478),(72,8523368653936427344068),(73,1860034479222349855),(74,869283249305419806),(76,163279624388616),(80,16980418773),(81,123155772080181),(82,113260906021007),(84,257511175245254351488748273672),(85,1026930677478531177),(88,6004316231099598000573751083728900),(90,869299194304921745),(97,886396201694690895436865437737),(98,35737819144211),(100,10404368998033204142103),(102,41543324348218522390642658449754120375),(103,1396146124410372127),(116,14647097636781151109126),(117,25389877416327517323706372),(121,1013428676904665284),(133,3088743),(135,31433842382079912250097672),(143,1135006070264832052),(144,127008761372873),(145,134154848739524),(148,37887338825617033654401516684835102886),(149,118761551708341),(150,76473561128677690157211841),(151,1031443076219478163),(155,1031443076219551945),(156,1013416031178432666),(157,1013428677173092512),(158,1040457421158785193),(159,102265185853586),(161,1139547611298832552),(172,8412728713641391325237),(173,16712114407),(175,87421711736972),(176,6235476935654773530676),(177,139101979713693),(181,1139547060535492693),(182,139104932602047),(186,4464580474287509905446),(203,1117002668415320073),(204,135805055565988),(205,139103322169557),(206,138005085593796),(207,139101979811997),(208,16711852233),(210,11363464594523139973161),(214,107598235323386771469049861),(217,10773132750418941878276),(218,1139541561568633005),(219,1134999473195065384),(228,16980402364),(237,487301631484059930168359232224634370834436),(238,10847144917140509089798),(239,10847144912193109417990),(240,15973605552),(252,8486529193585601749044),(254,2072805),(255,1139545958608519357),(257,12953534641),(258,139104932954300),(260,1139547607808778304),(269,130856984977584),(272,123707138146334),(273,1121531562515243209),(274,1035953269896061033),(275,1013428677374386333),(277,36574064795469738422878230),(278,51509734930558845013025570053903597590),(281,15237573608719084118071),(283,391851654850535432),(284,10920940906132697063460),(285,12483674284),(288,589428548463732511108972005697780283940902),(290,14905446623357811671084),(291,13960339632),(294,105015844151468),(295,3210048756537197240351),(302,108210298305266000844955695),(303,99135754586070623149162501),(308,1396146124410445839),(315,108211478923908868997832777),(316,864796144030818462),(322,14610298719827592028177),(323,89464348029149190027550728),(324,1387177408666705956),(334,106115355779217),(347,262474118076966323544475885574),(358,12101532530700077023273),(361,1855597951952060448),(362,1265541735216627743),(363,1135034114992636076),(367,1135043453593067585),(368,1121527164602957921),(383,20106723629186896413070128899743457312),(386,10330568534581466963999),(388,7261835529744121302002566739337220),(389,14905446628855839596585),(390,402911604467305548626650698080924291088388),(391,130870721258093759498174490),(394,1013427027637182621),(396,846764701547470995),(399,9076897086833086128283),(401,13134545706772720951337),(407,26296534901074886576562205),(412,1008906928287907880),(413,127008761110703),(414,106115557138606),(416,693321382779867170224564674591),(418,3837386685926659776550),(427,139100905971886),(428,9187586551327100764232),(430,4464580488031875031071),(431,8523220018653901873302),(433,14905446628856175190060),(434,9187586544173295763528),(438,1603340298196131876),(439,32038895686787773401235486),(440,864790092622602292),(441,106115691372716),(442,106115691282591),(444,1130507972356915223),(447,13208364209916567396422),(452,1265541735216627734),(453,129756131041456),(456,3984960646211910934569),(457,3579060203604106616863),(460,118210922348574),(462,9076838540037124972679),(468,108202661339699891323461673),(471,80273342496835),(475,11363649248705133297709),(476,108311694327940),(477,109411205955716),(478,116008275722372),(479,124804368744580),(481,107599010100150317097787465),(483,13134536697924534214661),(484,123159665287326),(485,107598235323386772274356229),(486,11953868503918762827780),(487,30226134187202777844858884),(488,15052993570294320373764),(493,3837386685926659776553),(494,1031448572972146821),(498,1031444175731146949),(499,954875284611965060),(500,1026932878649892996),(501,1026937276964839556),(509,75264155684704446714396840),(511,125908377288905),(512,36573732677492677997305887),(513,12027736550504854511622),(517,62871706577752443885592712),(520,139104933019841),(522,963883583378350214),(523,1035945575865442438),(528,8818611126460476784800),(530,206716306792489),(534,130855843782801),(535,539800194736035735480403378316),(538,4464580488031875031062),(539,71939609640224122585145517),(540,3210062267336079253535),(548,7563957791726800871560),(550,1013423179547705396),(552,28253823080),(553,15504023750),(554,15053020595190753755202),(556,112709740839044),(558,124825428261896389149515817),(559,113809252466820),(561,137455665529022),(562,120406322233476),(563,4464575992130506776617),(566,139103724560553),(567,31133566511758590756855849),(568,4464580466589988864008),(570,855784546461073558),(575,981902380337037398),(578,8486511133003174191143),(580,13208337187768711651407),(581,71949455215093599784251209269962375176),(586,9076838540036319576230),(589,139100369043628),(593,1022440824767094985),(594,1026920227353051177),(603,1013428677173125280),(609,1013427027636912273),(619,257519336601526065335468851208),(623,13208413748962578186278),(626,981902380739747986),(628,2535558723118196651330077731618838),(631,14497259716),(635,138005085618389),(642,117658213859381),(644,1531274456948449348),(660,1108016364176793745),(661,10920940892388331913233),(662,8486511172590022500448),(663,16711999717),(669,139104194322604),(671,981897982156210240),(673,10330613578273650974737),(675,130857722945709),(677,16980082861),(680,99135754568059523376398344),(691,13208413752811003355174),(694,9297978721614351212598),(700,105563585945664),(711,15436906723),(717,12819292332),(718,32039670540121858879045636),(721,129757741613220),(723,604186074244249544311061151885),(724,130857387319462),(732,1396146124611698710),(733,206716307021865),(736,119688268305299409180672066),(737,130857387475110),(738,188022595969055),(749,89464348038150891455676424),(751,16980435127),(752,1135013221117165622),(753,10367534088020646502422),(754,1531274456680013892),(755,4095654608808867905580),(756,2150190453584401461496005454520324),(760,1639378441399271468),(767,139102114029751),(768,1135037413527748780),(770,201218077605934),(777,136904701681871),(784,8449559153044570308740),(794,15503827137),(798,906280311418238056168472035369),(801,8486529217774857560160),(809,73752887662152878828880013),(830,89464348038150891925479432),(834,136904298799264),(836,36573732677492677997305878),(839,98967322140813),(856,16980476092),(857,3383639),(867,1751936540138848260),(868,138550545711189),(869,1769950938648330244),(870,1787965337157812228),(871,257522056942897136030431387656),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,945855437886111891),(876,1873550777474744352),(878,62870636653085369849487502),(879,3547445),(880,9335079445719279796381),(881,1769972931565568044),(882,1035953272043544681),(883,16779108542),(885,15504023718),(886,1067478469435760787),(887,3514641),(888,3547409),(889,118210385412126),(890,4464580462741496823816),(893,118210385682465),(895,3514649),(896,3547417),(898,138551350992993),(899,138553767764175),(903,3547423),(905,3252517),(908,1396163717401862163),(912,10957658747848140128288),(913,3481897),(915,3547433),(916,65894058146376852752597022),(917,126035128849273411609174061),(918,1783483730447679532),(919,136905574064341),(920,1819512527466643500),(921,1387199398966370354),(922,135255903707313),(924,2287643984012358369288),(926,3350833),(927,14499618272979467206722),(928,118780688348240916122845190),(930,3416373),(933,10920940922624901677063),(934,936859236565573641),(936,3449143),(939,3547447),(940,1098981675722252452),(941,15975335264383742132265),(942,810739199237718068),(943,869299194304913553),(944,138552894521374),(945,9298190405637694103591),(946,139101174407332),(947,869298093987987519),(948,267426484283635801780595769380),(952,3547457),(953,3187055),(955,139104932864213),(956,6247608631151459093943436681060393),(957,1261055727171272711),(959,68916741666347340694356100),(960,11953868506667541897220),(961,118211727753246),(964,125907236135081),(965,3481929),(966,3514697),(968,13208332683068297371689),(969,123709555335328),(970,14610298737421724516418),(971,1540287703248609299),(972,16980435137),(973,1099008066954502340),(974,13208337187768711176199),(977,7932955736241568268438),(980,906280312082334367367880622150),(986,16980287661),(988,954875284611965093),(989,80273342496875),(990,981897982156013608),(991,1135017063770292289),(992,12953575596),(993,1026900988382969956),(995,1135037963283333292),(997,255046176679795866753950859272),(998,3514721),(999,900800198816596040),(1002,75566866777478066511241399),(1003,3481957),(1005,7674633752569565028488),(1006,1135023660840157249),(1007,3481959),(1011,954843394345042004),(1014,864771401797632064),(1017,1134987379439861884),(1018,963850593599782998),(1021,71938096822548198350643345),(1022,1860053722890649650),(1023,819735405523927094),(1024,1035908187637710950),(1025,1008886589873487968),(1026,8301989709553689944148),(1029,1139536613296578748),(1030,1396151622304055327),(1034,1013428677374386321),(1035,1040457420756091049),(1036,123708548440233),(1037,3121473),(1040,1032507282617047744532183425065),(1045,100066027552821),(1047,1013427028107010208),(1052,1139529467276443844),(1053,1031448023216267433),(1060,1139534415213011140),(1064,123709353959584),(1069,139100905914525),(1080,1071983720276615343),(1085,103915996954781),(1086,711649014467035166),(1093,1121530463137734857),(1094,15503827120),(1097,106115489849489),(1098,1031448024021876937),(1099,1013422626637562001),(1100,544994935452770340),(1101,106115557081245),(1102,824256599485046934),(1103,13909308950171068211231),(1104,12101519022650443767849),(1105,1139548158973976733),(1107,1139548157161939118),(1108,13208364209366676987945),(1109,15385147564608570695757),(1110,1035953266741813289),(1111,89464975227449398050234376),(1116,1117012568181407864),(1124,137454927274174),(1130,11437373174605322534943),(1141,71637267500358471861739718),(1142,1040455772025577638),(1150,227054990057510),(1154,16712130773),(1162,33249260523574189116170278),(1166,130857253478605),(1168,15101165703),(1170,1139548158973821085),(1172,9335174023512558469308),(1173,51177813401382350662789591059287801872),(1174,8486403092793753395252),(1175,1135037963283595468),(1176,15839584432),(1177,1860034478551121942),(1178,981901280825409620),(1179,188022327271443),(1180,8412670170691841892436),(1182,1116972980930379896),(1184,7379517371482253041727),(1191,9076838540036319576233),(1199,108211478896886720403791879),(1206,11363649245956354228265),(1212,1396220893684228149),(1216,30830486416546749686530052),(1220,421967749342159459622661977500297076244484),(1224,262470492037476332792855969796),(1226,105015844151461),(1228,1540287703248683081),(1229,188022327517206),(1230,139101174472878),(1231,3416421),(1232,227054990180374),(1233,391851652635869192),(1234,257517825333530544712203034632),(1235,180875501813782),(1236,886458763716739087168616841238),(1238,3383607),(1239,2547993),(1240,3416445),(1241,923346238124040346),(1242,139102718173394),(1244,815247201609703581),(1245,154487222870038),(1246,9002970482452829618308),(1247,188022327238678),(1248,16980541645),(1249,1396149973036736534),(1250,11437373172956055117855),(1251,16980582636),(1252,16980476117),(1253,6936696435076882391180),(1254,815248850004713617),(1255,26297272838398426908868639),(1257,188022327394335),(1258,1062948476428419124),(1259,126037785180420023637155881),(1260,1067469668241670228),(1261,134702322122872),(1262,139104798802156),(1263,9297884160865784561694),(1264,8006697641899207491636),(1265,8006751685094735937600),(1266,16980541628),(1267,11437373174605322559519),(1268,1031448573777617060),(1269,7010555477762455625873),(1270,137455463809199),(1271,1108012515215138985),(1272,16980082869),(1273,16980123829),(1274,16980582616),(1275,136905708282069),(1276,16980025517),(1277,136905574113496),(1278,9003020033042101878880),(1279,1035951067986968641),(1280,222655534047238),(1281,13208364209366677250121),(1282,1035937876733272169),(1283,15503851696),(1284,3416405),(1286,1261048032200409105),(1287,4464575992129231691817),(1288,4464575966839457521686),(1290,8412616116501197168692),(1291,954869236693827668),(1292,16980287693),(1293,118761551667401),(1294,1121526064957112516),(1295,123709555286176),(1296,7564011842069356322970),(1297,1121531005711491109),(1298,16980418748),(1299,47833655017479),(1300,139104663568468),(1301,139104663273524),(1302,9298185943824139755625),(1303,9335178535360133603504),(1304,968384434159108228),(1305,1121530463137833173),(1306,139104999874748),(1307,139104999710901),(1308,139101979730077),(1309,134155519844565),(1310,125907840344228),(1311,13134568225872583925796),(1312,1098995421161300169),(1313,1026943868732211265),(1314,2150190453584585897409895756611588),(1315,135255434215622),(1316,100066162040855),(1317,16980222140),(1318,963857187447693335),(1319,11437373169107428777991),(1320,15503728817),(1321,16980082797),(1322,3383655),(1323,2941285),(1324,16980287676),(1325,130855844028613),(1326,127007553233065),(1327,74357940935341591244529842),(1328,1121531563521777865),(1329,130855843733671),(1330,3210102794234831880214),(1331,1139548161054335150),(1332,108202919607636519910301769),(1333,1387141674270367780),(1334,463918595274367017),(1335,1396149973036736550),(1337,1026926830597570717),(1338,3514711),(1339,262474421489161483201370275844),(1340,72241804197143180798927044),(1341,12544348975607361216585),(1343,107598124629397786098835497),(1344,31435023117833409923301384),(1346,1071976571437711533),(1347,954868682508214356),(1348,8412616123095850721344),(1349,864791192402665526),(1350,1099004218328064196),(1351,1121502422301589544),(1352,16711999714),(1353,15973613741),(1354,7674633752569565028492),(1355,16711868629),(1357,1130526666135290014),(1358,11363649245956488470569),(1359,1040433780048076967),(1360,6937173413731375992851509940633687),(1361,391851654179627046),(1362,16845750444),(1363,130855776870576),(1365,959367336615452819),(1367,15973613617),(1368,1022569606016082725675769102377),(1369,12544240884268099321929),(1370,15237474523478155927574),(1371,10921269719486788083750),(1372,12101519016052702871593),(1375,1026940575633997924),(1376,8412616117598292582454),(1377,137455463686303),(1378,16712106200),(1379,136349911810101),(1380,6936818032816711508108),(1381,12101532526851584983081),(1382,981897982156128310),(1383,7084401004151520624668),(1384,135806062362837),(1385,1031448573777313925),(1386,9335174024613211054177),(1387,1121513960731312182),(1388,2924873),(1389,117661167575174),(1390,206716307038249),(1392,12080873557),(1393,846764701413154949),(1394,12101532540045925842961),(1395,125908511531209),(1396,1396149973036613663),(1397,1261048030589878294),(1398,105563586043937),(1399,119996218156275477900427295),(1400,1135026966690889852),(1401,693322593513742443997657481224),(1402,1265559329550417942),(1403,18740379571072435893780502),(1404,134706147893431),(1405,108203325431501441642864647),(1406,963849490866184201),(1407,1261038134985228295),(1408,436896997308620808),(1409,10921215611965601529864),(1410,139104731644094),(1412,89464237222577360865640456),(1413,100067638419510),(1414,136351657033781),(1415,10920927395334150496294),(1416,17613609726801645310645872814238875652),(1417,1099004218328064201),(1418,109961632350261),(1420,9298023808193998979227),(1421,1400667318371532822),(1422,123159530176565),(1423,15973589168),(1424,2398324448454615752712),(1425,74357461157846294518423702),(1426,10920940906132697063462),(1427,100066027806774),(1429,13208945174268498165830),(1430,117658348609669),(1431,846771848440160401),(1432,1008892084880941089),(1433,73753182891143742128267432),(1434,109960826789897),(1435,869298644079460476),(1436,954849988260298775),(1437,116560313417780),(1438,136905640607796),(1439,1035947774888738918),(1441,257522661627167870579594543126),(1442,267426484283635815526437519368),(1443,15237474523478155927583),(1444,1013428676904648840),(1445,188022327492627),(1446,123709555318944),(1447,1071986468787191953),(1449,75564874335441879278280861),(1450,107603400916133868823273508),(1451,1035937873579024425),(1452,139105000005820),(1453,1108012517093875847),(1454,135255903985854),(1455,1071983718196297894),(1456,130856984846512),(1457,1067447680156934276),(1458,9150620954448621805607),(1459,1040457422433992870),(1460,62871559003799854343397511),(1461,137455463809135),(1462,105565196558400),(1463,8523368653936024158343),(1464,74357940935336641697374386),(1465,8301827554674377588872),(1466,4464580474287509880863),(1467,13208332683068834390054),(1468,869283245211238428),(1469,1013428676904665224),(1470,6494006103054195196039),(1471,123708548448431),(1472,1108016365720871110),(1473,15503769766),(1474,1040455771220181161),(1475,9298059818841827450941),(1476,9297978755151536250903),(1477,12618036865013211799574),(1478,11437373174605322436639),(1479,127008962437289),(1480,134154714497093),(1481,136904701681761),(1482,3791296842547965798876687812898302277837701124),(1483,130307497402559),(1484,13691510880),(1485,13134568226422474448964),(1487,1787965339640979460),(1488,1396163716931960851),(1489,981897982156111924),(1490,139104932790485),(1491,1540278906820018231),(1492,136905573966025),(1493,1697904891965784086),(1494,4464566977232523042854),(1495,75264635291042614890528951),(1497,125908578640073),(1498,1116998822607650870),(1499,117658213859413),(1500,106115690315806),(1501,1117010918913966200),(1502,103374594950228149008785430),(1503,4464580488032411901983),(1504,1261038134381240328),(1505,7121262956101197553687),(1506,1135034114992898252),(1508,108202698242201285109932073),(1509,108202698242202934377373737),(1510,107599010100150317097787460),(1511,139105066664108),(1512,127007486189744),(1513,227054990114871),(1515,126454307012661),(1516,62871559003799854209179781),(1517,869298093987987615),(1518,14905446628856040955950),(1519,1396151622304153631),(1520,1067478469435760772),(1521,12819202207),(1522,1396149973036736543),(1524,4464575984431777882153),(1525,906280311455140562511805857838),(1526,564565040962561218607280554141),(1527,8523413684433733386406),(1528,11437445226701466550279),(1529,16980418724),(1530,421967749342159459622661963987299036446724),(1532,130857387474983),(1534,869298093987979421),(1535,215511728767022),(1536,12027736547755672788998),(1538,10920940921525859852293),(1539,136905708331198),(1540,981886983952621719),(1541,32038895664264827462058000),(1542,1121515068766961860),(1543,16980435134),(1544,170979897286678),(1545,1639378441399271473),(1546,3099395317541934088198),(1547,16980590821),(1548,13134550211474074664996),(1549,71937838568131166416920721),(1551,15235457220),(1552,9076838540036319666348),(1553,125356405981269),(1554,1396146124343336982),(1555,11437229051170506792998),(1556,1261055728781877256),(1557,114852565098902885036040252),(1558,8412679160296561352741),(1559,178283314408939000453610389508),(1560,8301845569623447470096),(1561,1008911878036856928),(1562,3088741),(1563,1008926177124515936),(1564,864776898751701020),(1565,125908041703600),(1566,869298644079050780),(1568,23958855784),(1569,18858582120),(1570,207260089499656),(1571,544992731664138248),(1572,188023132840006),(1573,1540278907021221919),(1574,139104194502857),(1575,62870636653085369849487496),(1577,1099004218327867565),(1581,9187455948035270967336),(1582,1540287703248609302),(1583,139104597057693),(1584,1121527164602982497),(1585,7121298999746992775313),(1586,33249297426094277419122710),(1589,1035925232349929606),(1590,129757473218736),(1591,136354543009912),(1592,116558702215221),(1593,3800466176181677662239),(1594,3088695),(1595,136903694917842),(1597,14228357173),(1598,130303739035805),(1599,107598235323386772274618404),(1600,123151745458229),(1602,1396163717401862197),(1603,127008694149296),(1605,136905574064343),(1606,227054990278726),(1607,119989097627488584571437060),(1608,13208337187768711503919),(1609,20871848040),(1613,16980582588),(1614,9335178535359664111797),(1615,123709554950289),(1616,23019331688),(1617,8265123243004034785401),(1618,139104731127967),(1619,118761551634565),(1620,963883583378350217),(1623,1108012517094449353),(1624,127008761307337),(1625,89464348029142593159110664),(1626,1108016365720846471),(1627,11437445230550093045801),(1628,11437445230550092947487),(1629,1012738319093439253098075930628),(1630,1261024939570503688),(1631,1135032462235525292),(1633,12483698857),(1634,1071983718196306103),(1635,139104060186781),(1638,824257699197222964),(1639,139102516682909),(1640,9335178535360133603501),(1641,1135013217291386932),(1642,136905574064329),(1645,13960085679),(1646,1139548158437171381),(1647,1400686560898859058),(1648,1261048029985816593),(1649,112163072237632),(1651,981897982155915292),(1652,68916594024816563794845828),(1653,1139548161054253230),(1654,8264965591174996852832),(1655,224855832674310),(1656,126034354081518715711144013),(1658,170158797617892902265811495991849829580804),(1660,136349911810133),(1661,936859236700323909),(1662,123155772080213),(1667,136353133355128),(1668,1139547610291699765),(1669,1116971880478941217),(1670,139104731275453),(1671,32039855016569795229794310),(1672,139104731693249),(1674,136354542321694),(1678,1139547607807819828),(1679,1261061224729329681),(1680,84631448849462253813309462),(1681,1121502421362065448),(1683,8301845516840581128244),(1684,136902150111284),(1685,92369446412328),(1686,139100905988253),(1687,139104597369025),(1688,9187455929888497270838),(1689,8301904120267162320926),(1691,619028357324096065914090545309),(1692,139104597057710),(1693,1116979577060253719),(1696,136905573990583),(1697,139103590695076),(1698,8621046651157975999391358970568708),(1699,8412526037911579992116),(1700,1130507972356915350),(1702,16980041909),(1703,9150454358652784410640),(1706,981897982156275784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82012c6610259 0x27da010c0350eee 0x24cc37b4035920a 0x343433b88f0820b) (w 0x17ac36f86ad0ef2 0x6ac21288991026 0x16ea096c8bd0d22 0xba447883a90216)) (q (w 0x34bc4ad812d11b2 0x4b60108031117a 0x226450b8c0f12b5 0x2be20a2c5eb0bf6) (w 0xea450188f10c06 0x23c44e288808627 0x303c57c83610706 0x2954189895b0c0e))) (q (q (w 0x109440988070eae 0xc445e812d1456 0x3fc280412d8042 0x109e40383138d66) (w 0x256c1f985d30d02 0xc435f89091a5e 0xbbc47844698042 0x1afc484812d08d2)) (q (w 0x2202234c0210062 0x180c5828383177e 0x1a044038a551406 0xfcc2e980210062) (w 0x132e3cc895a891f 0x18dc17788f1091e 0x1afc484812d08d2 0x1042096c0310042)))) (q (q (q (w 0x1a2208c9611452 0x255c096896109f2 0xc4010894312b2 0x11a61a98c70825b) (w 0x158c1b0835d1101 0xea41aec95b181e 0x29540108031117a 0xea62e98681100e)) (q (w 0x17e4247c5551269 0x140e2af86910d56 0x17ac29d85470d61 0x256c5018a3f0c06) (w 0x201c52a8809133e 0x28ac0d585d30d02 0x250c1d488f10a06 0x256445e812d12c2))) (q (q (w 0x6d2298c0310042 0x17ec49a86b10976 0x14c4303853b0aaa 0x250c1d488f10abe) (w 0xc44b0812d12b2 0x1d0421141b58042 0x99c3028489126e 0x162c5018b7712be)) (q (w 0x29543c684cb07e6 0x1dcc40388110d66 0x1b1441288230d02 0x8448f869d072a) (w 0x2e2a1d4c5d30062 0x220408388d50c66 0xd7401080310ac6 0x204c40387570d66))))) (q (q (q (q (w 0xc41d489090d02 0xd762e985750042 0x155431184bb1269 0x180c29d85fb0536) (w 0x1a044038a551406 0x174c236855f12b6 0x84018835d11e2 0x25644a18961036a)) (q (w 0x6d609680310042 0xbf21aec5631101 0xfb45de43a9858a 0x1bdc2e189ad0d66) (w 0x3fc39c81250396 0x11b64fc849a8847 0x140a24dc2ed11b1 0xc401084cb8cae))) (q (q (w 0x50a096c12d036a 0x1a4451741438cbe 0x1afc48489d90546 0x6d632f85910d3a) (w 0x6d60da82fb12c1 0x902096c1fd0259 0x2562120c72703a6 0x1e644ad88bd08ce)) (q (w 0x1ac2298c0210062 0x343446c81ab028a 0x14c4478867705d2 0xc40108959117a) (w 0x51601880210822 0xd3443080db11b1 0xc4010880b06a6 0x10b20a2c145025a)))) (q (q (q (w 0x1d6445344118c1e 0xfac015841106ae 0x337441f84c5087e 0xbf4029806107da) (w 0x74c07f80a907b6 0x1a44484812d05a2 0x844ac88bd0b96 0x34b463840a98062)) (q (w 0x10b6018802106af 0x23c417688d90d5e 0xc401086910152 0x299c26284108153) (w 0x23c42118061107e 0x303c2ef860706c2 0x28a445e80a912b6 0x4b44b081810d22))) (q (q (w 0x51448489570d7e 0x2a60fe80210062 0x87c220802b0efd 0xeb40b3812500a6) (w 0xfb41b081cb08d2 0x3fc2138c8505b6 0x204c3ab87010a46 0x256c15685c70d02)) (q (w 0xa8c3cc88d911e2 0x13e44b082f505de 0x844ac80a9025a 0x6d405482fb0062) (w 0x2a4010803112ae 0x87c3a18732836b 0x2204139843b0126 0x183c6528b050c4a)))))) (q (q (q (q (q (w 0xc941a3885b1986 0x36c43082ad0cd6 0x236417988f113ea 0x1afc4b0812d05f2) (w 0x255c05481b51212 0x1a4435780210062 0x6d448486bf1452 0x24e010803112ae)) (q (w 0x1ac4054c5f91269 0x19dc2ff8d0d0aaa 0xe6c3ad8812836b 0x247c15682ff0b76) (w 0x17540a2890912ba 0x5160108031117a 0x1a442af8cdd091d 0x24c096814511b2))) (q (q (w 0x516018802112b2 0x8401884cb0125 0xc4010814512c2 0x22642168a52828b) (w 0x23c42818a2b0356 0x256445e8093028a 0x166a1a3c0310042 0x303c303839b9526)) (q (w 0x4b4260834712b6 0xc40a288f10126 0x147c6a043478042 0x23c41a38a2912c2) (w 0xc4049812d028a 0x123a0a2c1fd0042 0xd1e1518005006e 0x5c42af88051101)))) (q (q (q (w 0x25644ae891f05fe 0x2184197888085ff 0x183c140885b0ac6 0x17e462680050d62) (w 0x5141a3890905fe 0x84018812d0126 0x17e41ab86b0828b 0x23c42af8555126a)) (q (w 0x24c0108031028a 0x15546268934828b 0x140a17fc55f0c0e 0x256c2e381451456) (w 0x2564049812d05fe 0x27d20a2c0210062 0xc40a289610a3e 0x7f4049812d0042))) (q (q (w 0x6ac1b682408043 0xecc1da84fa8127 0x5161408766825b 0x542120c6031405) (w 0x323a17fcbed0ca6 0x280c4c341038206 0x99c5ff432f8bba 0xcbc5018b770e7e)) (q (w 0xd1e1f98426865f 0xd5e06f80d30da9 0x29a21d9c3d9087d 0x16c53b43b58c06) (w 0x24cc2d7850080b7 0x171c48744118d66 0x174c483442d9222 0x173446b443b921e))))) (q (q (q (q (w 0xfcc565444191c2 0x13ee69988b488d3 0x140e22280450879 0x109a298c11305cd) (w 0x17c12f4537925a 0x3f41fe850084bf 0x17fe26a8b4a8a8f 0x76e1f9879703b5)) (q (w 0x16f42df80510829 0x14c60f685308ca7 0x87a34ac23508d9 0x8ec5ad85a904e2) (w 0xaf415d83b9153e 0x29540ed42718c8e 0xff44d141db8d66 0x8ea07ec0fd00aa))) (q (q (w 0x1a6419d85bd150a 0x294446486490d2e 0x27ea19dc37d0c0e 0x196c53045a982b6) (w 0x1b0617889128d5b 0x2e0236dc1670b0d 0x295c1b646098c12 0x17742e581ab06fe)) (q (w 0xdfe0e68b1086db 0xb222eecc490911 0xb6a386c2070bd2 0x34c06f837f173e) (w 0x1440f74733855a 0x2d4a3a0c5bf0b7a 0x2552323c6410c8e 0x305c4b347598042)))) (q (q (q (w 0x1dce06d88da8eb7 0x5c4416477990c6 0x5bc41b477f82fa 0x152a3d7c77f10f2) (w 0xc446d435186a2 0x28dc3b947c991b2 0x154c43185530d26 0x38c3e447738042)) (q (w 0x1dcc34988a3146e 0x1dcc45187590aa6 0x218a3b9c6930aa6 0x236c33080db0112) (w 0x2c2412d820e8113 0x22212dc1ab00ce 0x8417481b50336 0x6d61e28b9a8113))) (q (q (w 0xc407182e911b5 0x2b8404448058112 0x38c5d1480b85d2 0x5442408559103b) (w 0x202c1a98cc70326 0x2014044877305d2 0x1dce0308cbc8113 0x22fc4b785d512cd)) (q (w 0x11fc0188934900b 0x208e25d8ba29017 0x462413c63713b9 0x49208cc50b0aba) (w 0xff41a2450b802e 0x6c42ca485d83b2 0x131415080c08363 0x230e0ca80be914b))))))) (q (q (q (q (q (q (w 0x241622980510dd5 0x26ae33283e509d9 0x28ea0d2c3370349 0x1afc3f649b78cd2) (w 0x23cc01888f093a3 0x194390820e93b3 0x6b42f44065851a 0x1d0c3e9828712da)) (q (w 0x6b62e4858b0e3a 0x6b2390c2f31179 0x22f403387cb1342 0x257448f833105e6) (w 0x2564265896307e6 0x277617889088997 0xfcc4d144cb8996 0x132e265849a9417))) (q (q (w 0x132e26580f906b9 0x1892509c671180d 0x20fc30384c70542 0x2424198817100ca) (w 0x175c1b0837d0b36 0x284c2b188810356 0x22f424d802112c6 0x2564265895b05e6)) (q (w 0x56e0ad8bae80cb 0xa8641f818f10c1 0x256c27c841902b5 0x295412086b682b7) (w 0xcc407681ad1a92 0x60401089631416 0x72c1c782f11212 0x19c58087cb1102)))) (q (q (q (w 0xfcc17688d90e42 0x247c032895702b6 0x1964ac867112ba 0x2e8a0adc4a5117d) (w 0x236a0d6c56b0aca 0x196456242418042 0x132e35d87ec8937 0xf3206bc0d701d1)) (q (w 0x35143a340e98efa 0x2fd2390c2ad0e86 0x384369425d84ba 0x14446064a1381aa) (w 0x28be33484ec942f 0x205251dc021132d 0x3dc68f4815898e 0x295e06986ca94a7))) (q (q (w 0xc38c8c8501d5 0x3fc27e471985a2 0x17c02b81da94c3 0x29a604c820e83b7) (w 0x27ea304c40f0c11 0x162c3b44a718cb6 0x74c2dc476983a6 0x7641c4812494fb)) (q (w 0x136450b438980ae 0x176e03385da942f 0x311a541c6650245 0x2645844a8580ce) (w 0xcac1bf409980ce 0x1034036843e9533 0x176411c4a9f898a 0x52458c81508473))))) (q (q (q (q (w 0x8b611682d89553 0xe2a556c50d09e1 0xf7c277438b8bfa 0x2af601088e69577) (w 0xad45d084d519bd 0x2b7e26c8c769597 0x2af654b8abd11b5 0x6b213dc27b0475)) (q (w 0x17e44ea4b07963e 0x2af43e4867f035a 0x19f469449d591ce 0x208a33ec3ad0502) (w 0xa3410648238966 0x2c460c88586957b 0x21d258bc1691781 0x2c661b083831972))) (q (q (w 0x19bc594c6590d0d 0x95413d4b418a2a 0x9ee18886270c4a 0xb825a5c38113d9) (w 0xeb2170c66b16ba 0xacc1bf4b519136 0x294410d85a896bb 0x235c53688e10c0e)) (q (w 0x34a446d81930d0a 0x86e47282fb1162 0x95c1d285350299 0x187c17084930ae6) (w 0x1f1c3128a7317fa 0x2a443038a510b1a 0x15ce46e89d50d3a 0x131441981051a3d)))) (q (q (q (w 0x183c5a8410581fe 0x2c6441986b7054e 0x1edc37b87571a3e 0x19ac07f899b1266) (w 0x68446c81d311ba 0x15cc4708a6d11ae 0x22c469488db0436 0x2a92342c8e505f6)) (q (w 0x18945d1860f0716 0x1a6434b8203006e 0x63c37b8d208717 0x4141c586851266) (w 0x238453681d311ae 0x3fc10d88dd0ae6 0x236c17d8d291162 0x145c46b410591ca))) (q (q (w 0x19642d986870ba2 0x22a406788df0c62 0x1adc301860711c2 0x1bdc1b089ad14aa) (w 0x3dc0308d1f0e72 0x6140c788751066 0x156c46e866b02ce 0x19f210dc8e5020a)) (q (w 0x226c30388e10ba2 0xd8439186b70c1e 0x19c57587390dfa 0x3dc2ad88dd02e6) (w 0x19ac082856f10ea 0x22a21c5c21b11ca 0x26b452a8b1916d6 0x30467484448ae7)))))) (q (q (q (q (q (w 0x14c15384c517b2 0x1bdc68f81251066 0x238432c88df0ae6 0x145c54b85a9158a) (w 0x5cc10d838b11ae 0x21d407b855b11ba 0x239433581050ade 0x181c5288b068437)) (q (w 0x15ce28b8ac48717 0x2b941fb801f0da5 0x8fc60585b50e62 0x176c1068631056a) (w 0x2954391878b05b6 0x1bf41b4836b135a 0x2bac2e887390dee 0x18e42b988d700ce))) (q (q (w 0x234c07b81d30436 0xe2c470839511c6 0x23742b7887502e6 0x34a447281050ab6) (w 0xbec458410591ca 0x222a082c8e5020a 0x2a5c472421b8cb6 0x2b821c5c1051676)) (q (w 0xb822dac8d9020a 0x2384303842306c2 0x34a4458806714da 0x27841c588db05f6) (w 0x146c46e817b09ce 0x23942da810510aa 0x41459e8ac48717 0x165a082c8e50716)))) (q (q (q (w 0x182c3e3438b83f6 0x52a2dac89b069e 0x237233ec1351136 0x19ec19d46858d72) (w 0x1c2e788e10677 0x1a5c35b4855820a 0x181c0f78ba30702 0x29444828cb1111a)) (q (w 0x163442a875d0ce6 0x17642e788d711c2 0x41400385d51a8e 0x7fc525485583ee) (w 0x6b446e86b911ce 0x215446d86750ab6 0x4120ffc37d020a 0x7fc18048558d72))) (q (q (w 0x7fe082867f03ee 0x1822445c4b91875 0x17d43cd46098cf2 0x1b323cdc3e50cf3) (w 0x27a2446c05f00ae 0x241420a4ae5837a 0x110450a8b0788a6 0x285635d88e68883)) (q (w 0x23923cec79d17e1 0x33ec2754b198d7e 0x12de25b8ba29677 0x2dae1eb80830905) (w 0x47a5c0c2a718c5 0x13aa08fc4f90482 0xeca275c0e10b3a 0x2d3a1d9c06f080e))))) (q (q (q (q (w 0x5fc6704407854e 0x2e7625f80bc969f 0x2b2204bc0970179 0xa5614a829d1136) (w 0x295a14ec31b0499 0x121c2ee4a5781be 0xc44125824c8bbb 0xb9c05281648497)) (q (w 0x120a052c2bf026a 0x9362fa86650b4e 0x72c2488aaf0419 0x24143758607082a) (w 0x16ac197431188a6 0x6600c83cc865f 0x3be07780f50d99 0x1b5a248c1910985))) (q (q (w 0x2c4c20a44c385ca 0x23b424c85a78026 0x138400786670b1a 0x32bc00946d789c6) (w 0x16942d0847d07ce 0x163433d80cd0596 0x1374325800b0cce 0x16fa066c4e309c2)) (q (w 0x19ec06682e30dae 0x4442d340cd8b1a 0x23b42df82e70932 0x195418e869b001e) (w 0x19ec2c682b9019a 0x33418f84c30cce 0x336333858d0cf6 0x16340f48c530475)))) (q (q (q (w 0xb3a088c0cd0cce 0x199c0e085a104aa 0x3340888495063b 0x33615c858d0cf6) (w 0xb3c11d84e516e1 0x168420a85f708c2 0x199c00481c307ba 0xc7e35e89648223)) (q (w 0x21c40f681110775 0x163433d85bf0b7a 0x44630380cd0572 0xc7615c858d0639) (w 0xee2230c66718a5 0xeec0e185a515a6 0x16342df85bd03da 0x19ec08880cd0cce))) (q (q (w 0x104c1ce41118c0e 0x19ec52341ed8cf6 0x297c610439d8b1a 0x70c2d283e3001a) (w 0xae433d831d0776 0x16340f680cd0cce 0x336088839d081e 0x14c2088c69917dd)) (q (w 0x5c442741ed8cf6 0x22f401888be863b 0xf8e1f2859e873b 0x236a207cd490d6d) (w 0x125646c88e5000e 0x25ba1f1c66507c5 0x120a24cc9610062 0x1af44bd44c38d1e)))))))) (q (q (q (q (q (q (q (w 0x204c3ab803289c3 0x1b32019c8070d66 0x2e1206cc0d90ef6 0xb6a271c6490d32) (w 0x1e12272c2d903ba 0x2c6c16e453199de 0x27ea2d0c4cd01fe 0x196454645a78cae)) (q (w 0x11a62e884688d1f 0x44213dc24b04f5 0xab418441118c92 0x176e2e885da8613) (w 0x327214ac18f0529 0x172c3b4469b8cbe 0x24e2e580928daf 0x76a1c4c0fb0711))) (q (q (w 0x17344c641db80ce 0x171c4c2476992a6 0x206443d4871931a 0x206456748ed90de) (w 0xb3c17a88ed0d76 0x1184138803101ba 0x6ec09e858d07ba 0x844375413d8cce)) (q (w 0x2e8a108c4c1140e 0xfb40e58acd1546 0x114c3758cb10aaa 0x28f409e858d171e) (w 0x130c51e413d8422 0xf5433c42118bea 0x130e1dd845284e3 0x19e60098011001a)))) (q (q (q (w 0x842523c58d1962 0x291c1ea82710cce 0x4f62aa813d0982 0x37442982f515c1) (w 0x8ea523c0070b9e 0xb3c32882bb08c2 0x1b2447686670376 0x173c466881901ba)) (q (w 0x173c45a48ed931a 0x8644454a5f9222 0xc44764219947a 0x2db2476c13d000e) (w 0x28f40dd82a30d76 0x14fc17a881c951b 0x1aec4458555006e 0x157c29f481d91da))) (q (q (w 0x2a3415185550d76 0x1ef240ec81d11da 0x35453b846b0abe 0x2e52546c8c701c2) (w 0x5bc0ab81d9011e 0x180c41881270b6e 0x187415381390b12 0xf542fa888b0b3e)) (q (w 0x157c43987bd08d6 0x164426084190ac6 0x3544588667118e 0x1f7c070808f81c6) (w 0x1ec43d9870f1412 0x291c54684ff0f6e 0x22d407f8555099a 0x23b409e88c50d76))))) (q (q (q (q (w 0x214c00e808e8273 0x28243ef80dd0a12 0x1edc3d887b30e1e 0x3fc2aa84cd09fe) (w 0x4f446286bb116a 0x7647681390a82 0x3845ca84110f4d 0x112c22780ff118e)) (q (w 0x16bc2d683fd1596 0x231409c868b003a 0x1064003881d1166 0xc476813d0b22) (w 0xa9c3b98846803b 0x2cfc3db888b0e02 0x158c2af899b1112 0x23e407f86bb14be))) (q (q (w 0x1c00e81f70b9e 0x764768555027a 0x211c17787731189 0x21a435d80811222) (w 0x1edc38080dd0906 0x3e41ea85f51336 0x158c2af8889167e 0x4f447685550982)) (q (w 0x28f43de408f803a 0x31b4306829b0492 0x4e626085f71526 0x10fc15f821708e9) (w 0x22c1dc823b0236 0x158c4908013001a 0x4e426082190abe 0x22d20abc8190b9e)))) (q (q (q (w 0xf5410882e90d76 0x157c2cd81570f7a 0x4f426084f90272 0x173c00e88ed0aaa) (w 0x1c1a00ec007011e 0xeb2047c01d0062 0x4f60c9813994e6 0x21a407382f511c1)) (q (w 0x189c2fe87c1027a 0x1c00e82250546 0x155459f41578982 0x308a047c08f02ae) (w 0x89404785c705ea 0x10b2047c01d000e 0x1c438808f0d76 0x2332047c01d0062))) (q (q (w 0x243a0abc9850baa 0x281c52888b50baa 0x24ba10bc1570d76 0x2944503421994b6) (w 0x23c2608a5c844b 0x53c61c886e89ff 0x232413d831b01ba 0x2a4c661848109c6)) (q (w 0x181c503892f0c3a 0x1c018821709fe 0x76047801d0982 0x53a047c0dd10dd) (w 0x16fa10bc27b053a 0x19cc3248aa504da 0x19e42e98abe8637 0x2a4c25984bb1aaa)))))) (q (q (q (q (q (w 0x32271c6070aaa 0x12cc25d83e70aaa 0xa6c2fb87890c4e 0xf9e2718a050dca) (w 0x30ec15186bb1221 0x138e4c68b3f0976 0x30ec15186bb120d 0x17344a98d550976)) (q (w 0x138c00e8031000e 0xc40038a050dca 0x1aec21d44e3803a 0x2c1c51687c714a2) (w 0x157c2aa84e30c0e 0x741f3803109f2 0x23321f3c4e7000e 0x22f221dc9530bb2))) (q (q (w 0x33ba271c95b0b9e 0x33ba27fc12501f6 0x120a02bc4ff00ae 0x1652043c0870bfa) (w 0xf9c48544ff847e 0x81a284c9171212 0x29b44a345ad984e 0x2bbc2e287948b6f)) (q (w 0x1d5445586ff14ea 0x844b446798e9e 0x1e2608b87a28d17 0x31c16d8c150715) (w 0x3fc53086330c5e 0x2332063c06700aa 0x9d43a0438b8042 0x19cc303858d0dd6)))) (q (q (q (w 0x7dc2e78157131a 0x207628a8ade8f47 0x322a476c0e312c5 0x276c3644a239446) (w 0x196c516c9630cfe 0x291c3978962948f 0x291e46682f90d92 0x291c2b184391121)) (q (w 0x297e2eb8cb294b7 0x69c38f899f18fd 0x18c4159837f050e 0x2a362eb82d905ba) (w 0x43a309c613160d 0x28b2557c06102fa 0x28b628f8ac5006a 0x25c2201c5310805))) (q (q (w 0x28b44a98a5b0ab6 0x296e2ae88908a63 0x288c2ed4abf81ee 0x2afc16d87530e46) (w 0x25c417b88e7055a 0x74c298891914da 0x37c1844a23948e 0xc263a987df0e46)) (q (w 0xb6a55fc2f713a9 0x2afc1568ac98612 0x14c448c8223130a 0x288c4a98a4703a6) (w 0xb6c1568abe959f 0x291c0e985311232 0x1b2409b896295a7 0xbdc4738309130a))))) (q (q (q (q (w 0x291c567864515a6 0x254c28f85311232 0x296c4b841379446 0x4de09b80ff01ee) (w 0x258a511c8ed157d 0x246455f80e314e2 0x4de09b898d0a62 0x246409b851b1445)) (q (w 0xbb44ea41378a62 0x38c09b85319202 0x296e28d89631447 0xf0453f8ad908d1) (w 0x162c54b84ef12e2 0x27ec176898d11ce 0x254c09b8901148e 0x258c32d898514b6))) (q (q (w 0x19c452d8b291446 0x4de51681371202 0x201c3ab8a551351 0x173c0e98add1026) (w 0x225626d88949353 0x2242511c17f1099 0x74c48a4a2d82e6 0x229603f88a4948f)) (q (w 0x296e09b83e7132d 0x10ea538c0ff19a5 0xa9c3d180bf098a 0x347c42682e9031e) (w 0x49402982f5119a 0x29c44cd87b70e02 0x38c06e86c910de 0x1c140038a5b12fa)))) (q (q (q (w 0x1e8e4cb8a5b12fa 0x183c58f856915e1 0x1d7c15385711136 0x24640bf884d0706) (w 0x22440bd886f0302 0x296c4be87a302e6 0x24c45cb88168f47 0x2e4c4be48178546)) (q (w 0x166a538c7a314b6 0x2bca21bc607086e 0x321416e89d50402 0x266c37b87b70eae) (w 0x10dc48080ff17a6 0x16a430382e106c2 0x29c44c285d712a6 0x23343d18a5b12fa))) (q (q (w 0x29c660882dc8403 0xbb448081d301fe 0xf543474a7f8f46 0x1924299857115e2) (w 0xd841b386b71122 0xbdc48c866b14fe 0x14ce3d182ed1202 0x28f444582491371)) (q (w 0x15a406e8af110de 0x3fc608880c8493 0x29fc124889094ff 0x74c299860d0c1e) (w 0xbdc17689191202 0x9264a986c90f46 0x26342e585d1130a 0x24ba100c8cd0402))))))) (q (q (q (q (q (q (w 0x1634299c5290792 0x14842628a910c0e 0x1c042a1884d13f6 0x13e407f899b0f6e) (w 0x233452d897d09ce 0x19b433f86c913b6 0x21324edc7a3131a 0x29b41244a5b8a86)) (q (w 0x1b5a124c9db119a 0x304c10346d7834e 0x1fac39881a70b2a 0xb7436a86d31922) (w 0x1d5c67887df01c2 0xad4159871d0fa6 0x24cc3db87b10f66 0x26142c5899b14ca))) (q (q (w 0x264c07f885d0492 0x74c10084cd127e 0x2d0a100c8cd13b6 0x14c2084c3fd0212) (w 0xb82100c7a30402 0xb1436442078c0e 0x2752100c2010493 0x1e8c10080e305f2)) (q (w 0xbe01780328403 0x1fcc097843308a5 0x55c1ec8a9f00e6 0x23342e7898d0876) (w 0x2bc426d83fe8067 0xcc21f8405025f 0x55c33283d904e2 0x10ec26285cf131a)))) (q (q (q (w 0x4844b84033919a 0xcc4b187a30243 0x26342c6843b0cfe 0xce0ab88cd0b9e) (w 0xf64279843108a5 0x9c42588af109b6 0x263410089630cca 0x55c21d88cd0b9e)) (q (w 0x2c042b488908867 0x32c42298af107da 0x18433282710b1a 0x8044b18033109a) (w 0x10ec46685cf131a 0x244578403382ae 0xcc4be88950a32 0x19941ec82710866))) (q (q (w 0x10ec0ab820112c6 0x48446685cf131a 0x10ec2e7898d0b1a 0x4ba019c8cd02ae) (w 0x8044b1866504e2 0x114c204840512e2 0x48613782a88123 0xa42097c3cb0b39)) (q (w 0x82c11f8c25015a 0x1cf402b81d1041a 0x1e5422a86cd173e 0x29ec4508ab9090e) (w 0x1c9c50488ab0f1a 0x202440887570e02 0xba447985bb1026 0x1b844b882f712de))))) (q (q (q (q (w 0x25ac49184a512ca 0xf142eb859103ee 0x236c06a80e100ce 0x242c06e886301c6) (w 0xc2c1bf8b2480af 0x55e25784d6815b 0x354033811d1519 0x133c0ab430b81c2)) (q (w 0x324227844b0a82 0xa34185812501ee 0x3743808757078a 0x1b343818cef0f4a) (w 0xa1c1b180e101aa 0x284c2eb80670e4e 0x27342638a068193 0x5c44b488411106))) (q (q (w 0x2c941cf81d302fa 0x1a34159830f0192 0x25944b58363015a 0x164407188db094a) (w 0x19c39382870ee2 0x218c07080d50bae 0x3264918a1301ba 0x23cc17686bb12dd)) (q (w 0x38c46d80c902af 0xca405681568193 0x25ac4918a130192 0x1c9c14380e311b6) (w 0x38406a85d700ce 0xb741cb8b24815b 0x23cc07d8aff03a2 0x2b435d896f05da)))) (q (q (q (w 0x1d5c07188db0bae 0x218a056c7270e02 0x2b44b880dd0dc2 0x236c252896503ee) (w 0x2592056c59101c6 0x236c43184a50dc2 0x16440fb80e301ba 0xf0c09740c992e2)) (q (w 0x2aca097c5d70c5e 0xe409786cd0b82 0x1f644508ab9090e 0x15c056878f0f5a) (w 0x25ac49180d501c2 0x343a01cc0c9078a 0x4be2c583f70786 0xf0c2a7862f1565))) (q (q (w 0x5f4146810e82af 0x55c39f879f095e 0x121c09784030076 0x1f644508ab914f6) (w 0x2b4252878f0f5a 0x236c06480570072 0x25ac491806701c6 0xe61e285d70b22)) (q (w 0x23643e486bd0401 0x1204300405791b6 0x28ac68840ad84ae 0x139c33a885511ce) (w 0x4be1208a148193 0x27da0abc6bb11c9 0xc2e47281d18ce2 0x305202bc4e700ad)))))) (q (q (q (q (q (w 0x5c4110430f8ef6 0x278402b88dc872f 0x234446b85170a3e 0x232202bc67f020a) (w 0x155432488230736 0xf1a1cdca910c0e 0x15421e5c0010c5e 0x120410b440387de)) (q (w 0x2324312861d1526 0x19242bf8ba315c2 0x16a430385550e0e 0x236434e852f1522) (w 0x19ac35e88dd13ee 0x275433f810511a2 0x24b469385a0842f 0x23644678419042e))) (q (q (w 0x19ac35e88dd13ee 0x19fc08288d113aa 0xfb40298b7a880b 0xe5c69385a10e72) (w 0x236420288d70a3e 0x237446780ff13ee 0x414468866b0d7a 0x2ef2202c9d50cfe)) (q (w 0x13ba204c9ad0d66 0xf0423443e187c2 0x23ac10e8c6c8867 0x147c11184c116f6) (w 0xfb401a85ab125a 0x2e0c2bf8a62843b 0x87447085a90c0e 0x113210ec66b07da)))) (q (q (q (w 0x131c3128c3b0c1a 0x237c5068833054a 0x234447181610b92 0x1c0407f867f020a) (w 0x2e9c3db821711c2 0xd446c84cd043a 0xa2c1cf4161919e 0xb6415987310666)) (q (w 0x349c50980d5185e 0x5841cb81250a16 0x85c47081d903ae 0x10143b887570e02) (w 0x3fc10e8ba70f6e 0x275446988e3119e 0x7dc33f810511a2 0xbcc01a88d9099a))) (q (q (w 0x3e457a8c2882c3 0x23642668221042f 0x19fc08288d113ee 0x19c40b088b100ce) (w 0xbf41cd8419125a 0x8760b0867f020a 0x1c042c387731861 0x3e459e84fd0f6e)) (q (w 0x1a1c260856310ea 0x133445880570ce2 0x58417e830b11b2 0x87446b867f020a) (w 0x5862ad88da80af 0x284c398405780ae 0x237435e89d4843b 0x19fc08288d100ae))))) (q (q (q (q (w 0x416380877280af 0x193c310802313d1 0xc2e2a285e48443 0x55a1cbc18d10a1) (w 0x55e12088e700ae 0x55e0ab833b11a1 0xe6e11d8aa50fa9 0x15c472855b0d09)) (q (w 0x55e0ab8c0f11ce 0x2372202c0571631 0x239409784050ab6 0xf9c0b0412f80ae) (w 0x101609788d082c3 0x29da0abc15706fa 0x274c07c85ff0a16 0x13145b4443b82e6))) (q (q (w 0x20405e444b854e 0x113e0978ccc889b 0x55c47085cf1162 0x274a240c05711ca) (w 0x158c46d8875125a 0x157c25b44cf8ab6 0x3e462344b78a32 0x22c4030855b11b6)) (q (w 0x65443a8833089e 0x23442408167031a 0x113e02b88e5025e 0x201c25b86b3099d) (w 0x113c2ad8681092a 0x23940ab85550902 0x7fc46c415780ae 0xbbc12088b10192)))) (q (q (q (w 0x55c46e86b911ce 0x15c472812f11a2 0x15c08f88e4825f 0x67c570411f91ba) (w 0x239435c88e7035a 0x237406488d900ae 0x23741b8811f11b6 0x2d8a064c05711ca)) (q (w 0x2f4c46d411f84ae 0x32409788cf0ab6 0x6b62ad80c882af 0x7fe0978537119d) (w 0x1d72120c55f0191 0x1c5c53b81dd018e 0x1b2c0e584d308d6 0x24cc28084fd1746))) (q (q (w 0xbc2aa8157126e 0x234c4718c470a16 0x3fc12084e70192 0x1c043ab81ad11b6) (w 0x1acc404899f1026 0x4bc4678681100e 0xc02017c05711ca 0x7fc2aa882314ba)) (q (w 0x1a04017816710a2 0x236c02b88e50192 0xbe0978405035a 0x31e02b844111c9) (w 0xf4c0fc8a791239 0x14642aa8ba30c6a 0x90401780c70982 0x239420281ad0192))))))))) (q (q (q (q (q (q (q (q (w 0x58446c402f80ae 0x15c47280c9005e 0x18c0b78c46805f 0x31e2e3896880af) (w 0x7343ab87270b59 0x4be2aa847e8193 0x14642c3879308f6 0x39c43141579392)) (q (w 0x6b60fe896682c3 0xbd40eec0e3005d 0x1a442e3875a83f3 0x1aac33181dc83ff) (w 0x157c2aa880b0bf2 0x55e348815712aa 0x12ec50c85250b0d 0x19fc2af855508fe))) (q (q (w 0x92c311415782ae 0x2622120c5f90d62 0x2f941568c9106d2 0xbbc01788f3035e) (w 0x162c491896b05ea 0xda42f343718b8e 0x22a465c879104d6 0x69c01782e911e6)) (q (w 0x7c1b888bf185a 0x1d5c4cf8a550b26 0x22644098809100e 0x162c4b585eb0d02) (w 0x21021b8c9670b8e 0x22a43b98603080e 0xba4479840581ee 0x259c44c8c2d005e)))) (q (q (q (w 0x201c52a88130e02 0x1012203c8bf15ba 0xa1442044058e02 0x1d2c040870d0d9a) (w 0xabc241877901be 0x25b461683c10562 0x23cc174802f141e 0x101c35285ef080a)) (q (w 0x201c39386df14aa 0x25ac45f8add1026 0xdc44b385c71246 0x158c441863512d2) (w 0x25c435d890b0976 0x226c28242af82ae 0x188c30786b5075a 0xabc17a82a3005e))) (q (q (w 0x220c31a896906e2 0x1aec48584bb0ac6 0x4ba157c15712e2 0xabe15782b18abe) (w 0x4bc51e8ab71115 0x204c393855f03a6 0x8944b48add0b9e 0x226c431412f8982)) (q (w 0xbc3e083ad01ce 0xbd415188191076 0x220a097c12f117e 0xdc61b083831972) (w 0xeb4180834b176d 0x25a4457828106e2 0x204c3ab87270622 0x22fc2ec80670d02))))) (q (q (q (q (w 0x19fc097894503f2 0x2d8456d412f85a2 0x181c5288453120a 0x181c2c6874083f3) (w 0xba40ee43018ce6 0x4be09788f30623 0x11fc60f84bb0499 0xba42aa855f07ca)) (q (w 0xdc633f8b0c849b 0xa041538afd115d 0x101e19e802e880b 0x1c9c2028371075a) (w 0x93456e88f31026 0x25a40978955117e 0x226c3bc412f83f2 0xbd415183ad049b))) (q (q (w 0x11fa097c60f025e 0x4bc2aa855f123a 0x32e463a8adc825f 0x23cc45f830112d2) (w 0x173402b884086e3 0x25a43138945098e 0x3dc1b888171076 0x23cc44182030bee)) (q (w 0xdf41c183770f82 0xabc09783610702 0x55c4b886bb1216 0x1f044ce854a825f) (w 0x2d6425241578702 0x24c0d642af869a 0x2024403899f14aa 0xabc01786811026)))) (q (q (q (w 0x303c4b485cf0d22 0x2104393852a8127 0x30b414082a71026 0xbc5ac83ad0d02) (w 0x23cc33b82e91a1a 0x1a4445f85cf0126 0x24e0ab8c0f12d2 0xa8c1d683530ef1)) (q (w 0x25c40ab809305ea 0x259435f86b91216 0x38c4aa4093825e 0x20144a780c6825f) (w 0x27e434a864112ce 0xd3451b8a250392 0x64c5db40c78cfe 0x36c01741578126))) (q (q (w 0x64c43180c7035b 0x2d844a240c78126 0x17e423f861100ae 0xd3451b86b10d26) (w 0x64c43180db005e 0x220c07b81951082 0x2244798093031a 0x25543308d39052e)) (q (w 0x2e6a063c0c702ae 0x171c3228c411722 0x27942f589691a1a 0x259c33089c91a5e) (w 0x317c0b0415783fa 0x29e20e4c9f3005e 0x2e6c4a283c10a46 0xabe4aa85ab036a)))))) (q (q (q (q (q (w 0x18641578c0f12d1 0x17ac2fd87c10d6e 0x72431b8d0d0d62 0x19fc3408809133e) (w 0x25540fe89670d22 0x171c3cc89688393 0x7f44b381570392 0x130411240c7818e)) (q (w 0x7261d2809282af 0x157c27783d308fd 0x15a157c5190aaa 0x255415789450b9a) (w 0x21040c9886301ba 0x63444180f7032a 0x31c4b886b912ca 0xbd401742af8126))) (q (q (w 0x64c174877885eb 0x259415788f30126 0xabe06389710d72 0x11f401c84ed12a9) (w 0x2974311847f117e 0x157c4a286390c96 0x23244b385830b02 0x181c52881f902ae)) (q (w 0x72415789690aaa 0x31c4b886b912ca 0x160c12041c98126 0x1554303855f08fe) (w 0x216c0b04241981e 0x92c4138b050c1e 0xbc50c89550d62 0x1a442fc86ab0cc6)))) (q (q (q (w 0x72448586bb12e2 0x242c35f89650562 0x11443b741618392 0x59c4f88325073e) (w 0x24c120896903fe 0x25942b1888306ce 0x242c35d89710d7e 0x30d40da42af8392)) (q (w 0x17ac5b089450d02 0x1a4423686ab0c1e 0x25a40ff81fd12ce 0x1afc4b280930482) (w 0x1aec4b8866302c2 0x1b4a0b0c1c91216 0xacc16c879d0202 0x6cc38887150da2))) (q (q (w 0x16542c9823f003e 0x201c3ab899f14aa 0x1a042c588131012 0x272423685eb04b2) (w 0x25ac0fb816112aa 0x7fc0fe89671246 0xd9c049824112d2 0x1afc4b285631106)) (q (w 0x72448586bb12e2 0x203200fc02f055e 0x7c45f81d31926 0x24c120896903fe) (w 0x1afc4b285631106 0x72448586bb12e2 0x14ec3078cea803f 0x198c4fc801f11e6))))) (q (q (q (q (w 0x1aec4b88691005e 0x7e07181c91216 0x7c4aa8a190561 0x1aec4b886bf12ca) (w 0xba00fc1c91216 0xcf41264093869a 0x58601c89548203 0x165c2ca8473061d)) (q (w 0x7fe07f8a848367 0x1a04120c8fd100d 0x7ec0d9424d83a6 0x311a0d9c62f05b6) (w 0x213407b82af80c2 0x6140c788910563 0x1d844b8430f82ce 0x18462380ff01ee))) (q (q (w 0xcf6426897d02fe 0x165c3be84470799 0x7ec31786d51302 0x119c27e89370a02) (w 0x15403380ff175a 0x2d419e41fb80ba 0xcc437830f187a 0x118205ac8cd0bc2)) (q (w 0x2294426433d8b1a 0x2bac529805312a6 0x3dc0b98c43024a 0xc3c3e083831122) (w 0x17844be80b510de 0x1f0205ac033119a 0xb6415582cf04a2 0x25c407f88130eae)))) (q (q (q (w 0x544334868106c2 0x80a128c9b70326 0xa9c426430f826a 0xeb418788910ee6) (w 0x94462181930296 0x2d44db897101fe 0xcc4668c3d10de 0x74c11540b58bc2)) (q (w 0x4ee09d8a2e8297 0x154c09d855915e1 0x129209dc4d90a1a 0x7ea128c4f915ce) (w 0x2024403899f0d66 0x2444c285bb03f7 0x24fc0ff8c4712a6 0xc3e07b8033119a))) (q (q (w 0x254a126c24d12e1 0x9466218aeb04a2 0x3dc128813b12f9 0xc3c4c6413b9122) (w 0x5a409d8971049a 0xcc46684e71122 0x311a09dc0b50bc2 0x26140fdc5bb03f6)) (q (w 0x233449f84e70122 0x254a187c0ff0066 0x25c407f830f150a 0x1784019824d131a) (w 0x182c3fd430f919a 0x72c1b0875f166e 0x1e6c4c28bad0d12 0x3fc3348af1054e))))))) (q (q (q (q (q (q (w 0xd36126898d12e2 0xd321b8c5610275 0xcc09d83710aae 0x5dc42688cd0bc2) (w 0x6ca187c0b5061e 0x267c35984fd0c66 0x201c06887570e02 0x16ec62388131012)) (q (w 0x7fc4a98091130a 0x2634187897d02f6 0x139c4b8824d01fe 0x2d42f08033119a) (w 0x6ce0a98760816b 0xac205ac13b016a 0x12944be89df032a 0x4ee0b3839509f2))) (q (q (w 0x59c49f80ff03f5 0x4ec4b841fb930a 0x1a0209dc4e703f6 0x59c0308c450066) (w 0x25f20fdc8cd016a 0x7ec426819504a2 0x233401980b502ce 0x94607b876083f7)) (q (w 0x254a0fdc5e103f6 0x9344c6809103fe 0x59c09d81fb12e2 0x23342f08033016a) (w 0xcc17b89968067 0x2d601089448067 0x14fa09dc56b1775 0x2d720fdc6650f36)))) (q (q (q (w 0x8044b141ff856a 0xbdc017424d92e2 0x2c1421082048563 0x2b220b6c16d1a1a) (w 0x19ac0b6420583a6 0xb6c4d7854282db 0x256c15381d3107e 0xc3e07f8207075a)) (q (w 0x347c0a3807f107d 0x2bdc37f8861024e 0x22043aa817301b6 0xd843e08383190a) (w 0xab417d88bd061e 0x131466d412781fe 0x347c430883f1136 0xb6c3aa86ff01b6))) (q (q (w 0xe84103895b03a6 0xab407f8127074e 0x38c4aa88bd11e2 0x24aa093c2f105f6) (w 0x1b7c68f820f034a 0x29120a3c7010e4e 0x84480420f81a6 0xd36254857c861f)) (q (w 0x49e15881a1024d 0xdc631f86391a6d 0x291c1bbc0e311e1 0xb5452944058502) (w 0x221c15681d305ab 0xa9c20288f7108a 0x12e40718934880b 0x15bc30184050c4e))))) (q (q (q (q (w 0x2ca454b84630aca 0x19bc343856b0c72 0xc2465b44058a2e 0xe8c35a861e8843) (w 0xdda1d1c2f1080a 0x38c4ac44418722 0xe8c2f58441088f 0x19bc28b8b29152e)) (q (w 0x38c4ad43a385e2 0x18ec1fd8a970746 0xbc433785170d0e 0x38c45e43a385f6) (w 0x49c54b83a3089f 0x250a093c2b105f6 0x114632d83a381c6 0x2512236c3a70b69))) (q (q (w 0x2cca23dc943152e 0x1a5c6aa44818c36 0x17dc3e084630926 0x1cd430f8625163e) (w 0x226c58a44958cd6 0x2d4c16a887e896f 0x2a9432880db10be 0xa7c1018481107a)) (q (w 0xab416283ad054e 0x217a16ac60f1176 0x1ce406d8b35165e 0x1f0443f817301ee) (w 0x12dc16a83610706 0x252c0e984950c1e 0xbc447789490a5e 0x108216ac8bb08a2)))) (q (q (q (w 0x183c4a5889b0ece 0x2340ae44218c0e 0x1fc0b980f7016e 0xd841c187c110fe) (w 0x1c844a5415d854e 0x19241928a9112da 0x1740ae8463075a 0xa9c21082ad00a6)) (q (w 0x5762c8813880bb 0xe0c43f81731781 0x176153805d02ba 0x294c2a183991289) (w 0xd84574887e82bb 0x37c1bf83ad1126 0x694144832501a6 0x1c2c3a2875112da))) (q (q (w 0x20f4153805d0e12 0xab44a6891b02ba 0x31f430f405d8356 0x181c52882d702bb) (w 0x69414480c31296 0x1be437b874514aa 0x164434e82ad00ba 0x22ec16a8b150356)) (q (w 0xac409382f111de 0x2a5c1d1405d85f6 0x5b44a940c3928a 0x255202ec12700ba) (w 0x18ec32d895b07f6 0x1a1c3378968824f 0x2c72093c12713f6 0x147c58e416d943e)))))) (q (q (q (q (q (w 0x251a0b6c3a302da 0x1740b6865b0e5e 0x1740b681a10562 0x3fc061405d8562) (w 0xab40e9830905b6 0x16144a340c39292 0x5b62d48207140e 0x252a16ac1931629)) (q (w 0xbec45d80c302da 0x38c2a1847a8187 0x252c0e980ce82db 0x5b437b89ad0a5e) (w 0x36c42f818f107a 0x61458a416d855a 0xb544a3816d10fe 0xeac1d288ef0186))) (q (q (w 0x17417d88bb05e2 0x36c2a182a08187 0x74c16d87550dfe 0xab407f852f12b6) (w 0x1ab417880e311e2 0x4bc11186ad163a 0x1ab43438517089e 0x174061866b0cb2)) (q (w 0x55c103895682db 0x150c41f42a192b6 0x21840c9818f12ae 0xa8216ac6f701b6) (w 0x321416d836103a6 0x3fc07182d5135a 0x174061812f055a 0x64c41542a186ee)))) (q (q (q (w 0xdfe2f5840485ab 0x23e416a88f50882 0xe4216ac3a511ee 0xdfe1d2844706fe) (w 0xdfc093c0e3024d 0x22121bfc51709f2 0x33c63683998ade 0xab41c883090bd6)) (q (w 0x5644b9430983a6 0x13e41bf81270612 0xfec16a85170756 0x19bc28b86870c76) (w 0x5b402e80c30542 0x30c0d082f1089e 0x81202ec2b105f6 0x12740b240c3855a))) (q (q (w 0x566174802e824f 0x5960178ae118e1 0x5420b6c3e71671 0x6ac44c895b08da) (w 0x64c07188bd12b2 0x2dac10885eb040b 0x13041778c7b0106 0x20e162808907ae)) (q (w 0x22f44408773107d 0x562108c3e702da 0x146465340838106 0x157c00640838106) (w 0x2182041c0830aaa 0x24d2150c86307ce 0x15542af847f07ce 0x339c17481ac85ab))))) (q (q (q (q (w 0xb5418a85550abe 0x146450d42d58ab6 0x25a41f3895a8613 0xe8e184815706ff) (w 0x220c45f87731081 0xa9c46142118422 0x138c00e81c88757 0x84437f88110d02)) (q (w 0xeac177801d8b56 0x130408980470082 0xba40b2411381da 0x32c177801d112e) (w 0xe8c0898459021a 0x812086c30901da 0x183c31185eb015a 0x31ec0c983ad1136))) (q (q (w 0x13041be82e9005e 0x2452089c88b0112 0x11d445f89670396 0x180c15f816d147a) (w 0x1cd4101801d038a 0x44c14082a7053e 0xbc1be867706fe 0x18d408682ef05d2)) (q (w 0x226c32380a4803b 0xa5c153820318f6 0x634174802f0226 0x115c177801d06f6) (w 0xb542ad8309021a 0x37c53b401d8106 0x17142ff85010107 0x22ec56e88070d66)))) (q (q (q (w 0xba401782ef01f2 0x11ac4a2894d1296 0x2f840ce410d90fe 0x294457c86231192) (w 0x115c1be8b070c0e 0x44e2b1810d0976 0x43600e85630219 0x1a640f485fd0475)) (q (w 0x2944464840f0c46 0x12ec596837d0c0e 0x7408985630cf6 0x157c6aa410d821a) (w 0x156c00e810d0aaa 0xf9c2ad8944821b 0x7600e810d1286 0x10ba086c8a7005d))) (q (q (w 0x14e419084f50dda 0x44e0a786390c96 0x61414b867d0405 0x31e01080c682cb) (w 0x620b6c02112c9 0x6644c8c1908e6 0x2642102c4731829 0xbdc474421181be)) (q (w 0x4dc4be42d58d7a 0xc86071890885d3 0x161a032c0651285 0x331417043a3897a) (w 0xeae252802e85c3 0x254c448817315d5 0x251c28b89fc87af 0xfee4be86570cfe)))))))) (q (q (q (q (q (q (w 0x127c07c81711501 0x22142eb806707da 0xe3c4a38b831526 0x232421b82e30b36) (w 0x16a454886070c92 0x101654b8b1c85c7 0xbc448682e312ca 0xb8e297897311ea)) (q (w 0x23d417182f31181 0x103e176802e85c7 0x2552171c8f505c6 0x1086071806580ca) (w 0x2a4430386491191 0x11060c38b26885f 0x1f9a223c2f703b9 0x84097445181c6))) (q (q (w 0x120617681dc88f7 0x19b44fb852f0841 0x108617182ed005e 0x108424ac51f0b51) (w 0x1086171855b05c6 0x23c224ac49505c5 0x19b417189f71616 0x21ec0a8449d8842)) (q (w 0x2b340408a95096f 0x20d426385570ac2 0x32343c344cf82fa 0xc2e083ef1572) (w 0x2ba271c4cd11f6 0x2c9403d81df04ca 0x1ee033828d094e 0x1ec257846b1789)))) (q (q (q (w 0x1e2c1438ab907de 0x1eac24f87270de2 0x138c55986cf0f5a 0x1b3438d87a50dd2) (w 0x133c3bd8a1319de 0x16ac61488770882 0x37442b84cd0bae 0x23dc07080d500ce)) (q (w 0x16467a407b8006 0x28243c58ab31572 0x38403d86f90dfa 0x175c266813701aa) (w 0x23a445988f313b2 0x197417b82f91916 0x12544778ac1093a 0x14bc47b88fb0006))) (q (q (w 0xb8c4fb842111e2 0x38c1d540598cda 0x1ec27c852080f7 0x1642ba88f10b52) (w 0x262057c4190a5e 0x2c0407c83ed17f2 0xbf40338bb902e6 0x14bc47b8607040e)) (q (w 0x77e02c82c503ee 0x2bc0ef8a9711e5 0x2bc16a802e815f 0x1645458a8f00b2) (w 0x23a435e8058815f 0xc3c057c0af00ba 0x77c2b288f283bf 0xb561098b1e84cb))))) (q (q (q (q (w 0x15ac28385c3159a 0x23c403d88b30c0e 0x169c0ef88f30a22 0x14bc02c80af1202) (w 0xb542e1407b84ca 0x77e179807a815f 0xc82132c6bd13c5 0xbc17882d58d7a)) (q (w 0x16432d807b05da 0xbc32d865711da 0x23b2171c07b05da 0xb8c4fd85110bbe) (w 0xc3e03d82ed005e 0x1ea05ac0b512a5 0x2c0444844218bbe 0x81c170838f07da))) (q (q (w 0x23344b880670c0e 0x16418780b50842 0x932187c07b03be 0xc3c35685170bbe) (w 0x1ec17189fb0cda 0x16435e8ad6861f 0x144416a4421861e 0xbc44fd80590842)) (q (w 0xbb4017830f05c6 0xe3c10342ed80f6 0x1af403d805910f2 0xc3c03d82f100b2) (w 0x16435e830e8843 0xfb41c98906861f 0x181c10382e1086e 0x77c02c830f116a)))) (q (q (q (w 0x1ec17182f113f6 0xba02cc42105da 0xbe40ee407b85f2 0xb8632e89fa83bf) (w 0x1802171c41900b9 0x3240a3425584aa 0x2d5453040c9855a 0x6ac06487b70fb2)) (q (w 0x32607f80670bae 0x338a0a3c51113f5 0x20dc30382a5163e 0xa9413c87c685db) (w 0x843098607040e 0x164168883705da 0x25e410342ed89f2 0xc3e02c82f9005e))) (q (q (w 0xbb45a786f7135a 0xbb602c80ff120e 0xbb420c81df13c5 0x32176c5a90cfe) (w 0x11dc2be439387c2 0x106c20e84550b26 0x1b5426983ef083e 0x289c27e85010846)) (q (w 0xd844cf8a750f9a 0x1d544a989850b12 0x2a4430382070e9e 0x934187821b0c26) (w 0x34c06f86bd1326 0x3fc27c82d10006 0x84176818100b2 0x28ca10dc2fb00f6)))))) (q (q (q (q (w 0x7fc16e42ed8cb6 0x7fe168800305b2 0x2a62170c2e1005d 0xc3e1688003066e) (w 0x2dba1f0c4b50c49 0x68c535441b96b6 0x2a4c5f183c8883b 0x3fc52643c9925e)) (q (w 0x108600683bc883f 0x259a21bc15b12c9 0x6441d1416182c2 0x110626285328747) (w 0x220222ac361085d 0xbe445e85630872 0x147c28a894312aa 0xbc02c890912ae))) (q (q (w 0x2b405c447785c2 0x281c30e8a930242 0x10542bf85810096 0x125c30385211952) (w 0x147c21883c88243 0xb740e585c30242 0x10bc4cd87b70eae 0x1a7422a852f0c0e)) (q (w 0xb8402c80ff09f2 0x48623b802f05f2 0xf2648685151215 0x3dc20ac1710e71) (w 0x2e0c44280670396 0x141c2b788c1128e 0x11de02c85150a2e 0x22fc28f81611289)))) (w 0x1154297847712ca 0xb8409083c908ef 0x90c02f05f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936846554941240811728777723265028),(1,1491011),(2,139103322087600),(3,66527433515093),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,59157217612753264864292968906874978313),(13,51177306242105847302383458256748167174),(14,1013416031312355400),(15,14362288214),(16,2072663),(18,9335079445721628975297),(19,6936718953624775114885),(23,1474612),(24,16979255381),(25,9298118385985264091260),(26,16711950549),(27,13893181616),(28,7895661374394757357609),(30,124809201172684),(43,4464580480333212991505),(44,16711999542),(45,2150190460839210870385625299820553),(46,16711688264),(50,75264044950195159594098772),(52,9335174020763913715912),(58,1071986467646464175),(59,9150490359409638965264),(61,16711491636),(65,262474421489161483201370562578),(66,7564034360067358957701),(67,936861435589664925),(68,139103321989303),(69,126458200121478),(71,138548935098453),(72,1135034115059949692),(73,139101174472756),(74,869283249305419806),(75,62870636594538024132509831),(76,30528070408617471045271574),(80,16980418773),(81,123155772080181),(82,40877939517238254298639882952757133456),(84,9335119974269716119636),(85,1026930677478531177),(86,138554371768461),(87,1071983718666125481),(88,6004316231099598000573751083728900),(90,117661166960712),(97,3800484172986658922518),(98,35737819144211),(99,139102583791737),(100,2720980855568690282488733612450292769195728937),(102,127008962437301),(103,1396146124410372127),(107,1787975785739886598),(108,983009019209995691255138590738),(116,15052921508301967499268),(117,25389877416327517323706372),(119,1787965338030366724),(121,1013428676904665284),(126,463918593126694919),(128,963876435814367318),(129,14647106643980540108804),(130,1950081180720349201),(132,257522661627167870578587910151),(133,3088743),(134,1139548157161881652),(135,31433842382079912250097672),(136,1130530513351966886),(137,41709335863392841551842233949206323340),(140,4990029900805916650421184577552518),(143,130302598029444),(144,75264155621641402446512180),(145,134154848739524),(147,7637807818416556556438),(148,37887338825617033654401516684835102886),(149,118761551708341),(150,22951944259),(151,117661971955765),(155,138555177050236),(156,8412584596805055152285),(157,136353871921272),(158,8412728713643338104989),(159,102265185853586),(161,139104932896936),(162,869298092913451057),(163,1121530463137751253),(165,36574064795469738422902806),(171,127008694149313),(172,12953509940),(173,8412679167448890220630),(174,1071953479948566685),(175,87421711736972),(176,8412679184485817327657),(177,139101979713693),(178,106114751651997),(181,1139547060535492693),(182,139103255052384),(186,4464580474287509905446),(203,1117002668415320073),(204,135805055565988),(205,139103322169557),(206,138005085593796),(207,139101979811997),(208,16711852233),(210,11363757328498919055401),(214,1474589),(216,107598382910851810972770309),(217,138552894808188),(218,107598382910852910686052425),(219,1134999473195065384),(228,117660697174102),(232,136904298897591),(237,8376892688969767052955846305038345),(238,1474645),(239,16711491669),(240,15973605552),(246,8523251546600273862791),(252,1040457423105212609),(253,69823915673432424395046976),(254,2072805),(255,767554863178799545422083964932),(256,138546787311701),(257,12953534641),(258,4021768550024430632966),(259,136904701362273),(260,1139547607808778304),(263,2150190453584585937943941804777476),(264,32039854985043497655377926),(267,3210102802482175664136),(268,1135037963283595461),(269,1121523312150454359),(270,32039670463549668084514822),(272,567040921078029975302104744073),(273,1121531562515243209),(274,15503851713),(275,1013428677374386333),(277,36574064795469738422878230),(278,6287809439765410196378456122703894),(281,15237573608719084118071),(283,391851654850535432),(284,10921017467326362361892),(285,12483674284),(288,207263780757542),(290,14905446623357811671084),(291,13960339632),(292,138546787295285),(293,12819341489),(294,138552828133500),(295,3210048756537197240351),(296,1135025311919300631),(298,1135037413527748797),(301,89464348029153588610981929),(302,32704555895081730669069113375939151433695290867716),(303,12101532542244949114885),(306,65591309826833867824857160),(308,1396146124410445839),(312,1099005318041018569),(315,108211478923908868997832777),(316,864796144030818462),(317,13960208573),(322,14610298719827592028177),(323,89464348029149190027550728),(324,1387177408666705956),(330,7121240437007643189388),(334,105015240130715),(336,8301998720048258031644),(343,4464580462741094055953),(344,16711688244),(347,262474118076966323544475885574),(358,12101532530700077023273),(361,1855597951952060448),(362,954868682508214325),(363,1135034114992636076),(367,1135043453593067585),(368,136904701575220),(369,16711753921),(372,138555176222816),(374,136904701649109),(378,12953395252),(383,4949472508331601155733217711751325),(384,1040457420219203752),(386,10330568534581466963999),(388,123709353992393),(389,12544348973408069525572),(390,402911604467305548626650698080924291088388),(391,2535563662182935433296210846433284),(392,12953509973),(393,227054990180407),(394,1013427027637182621),(396,846764701547470995),(397,1130534363857297580),(398,711654507393851420),(399,1008923972664475713),(400,116561117970485),(401,13134545706772720951337),(407,7261357684284088551168453196193858),(412,1008906928287907880),(413,15503728823),(414,127008962420909),(416,693321382779867170224564674591),(418,3837386685926659776550),(419,1697913690206576695),(422,12986944727638081798161),(424,16980123821),(427,224854557499398),(428,9187586551327100764232),(430,123709285892126),(431,8523220018653901873302),(433,14905446628856175190060),(434,9187586544173295763528),(438,3948067158065498464297),(439,32038895686787773401235486),(440,74053827750395782869803165),(441,106115691372716),(442,106115691282591),(443,116560446799925),(444,1130507972356915223),(447,8486515701484524347494),(452,3800358072196891148295),(453,92367298945064),(456,3984960646211910934569),(457,981903480318443653),(459,1013427027637182623),(460,123159731503134),(461,73752998410183410258919596),(462,1139528367697362984),(465,1013428677172764817),(468,105565331456053),(469,1026874047126208553),(471,80273342496835),(473,69218862422775455957721223),(474,108207678867607536974618697),(475,11363649248705133297709),(476,108311694327940),(477,109411205955716),(478,116008275722372),(479,124804368744580),(481,107599010100150317097787465),(483,13134536697924534214661),(485,3969998169230718453386984154138543687526268969),(486,11953868503918762827780),(487,30226134187202777844858884),(488,15052993570294320373764),(491,693322591705857941982692057110),(493,3837386685926659776553),(494,1031448572972146821),(496,130855776682129),(497,8707894651365021622478),(498,1031444175731146949),(499,123703179010133),(500,1026932878649892996),(501,1026937276964839556),(509,75263897380697784456052808),(511,125908377288905),(512,36573732677492677997305887),(513,99135754568063921825587208),(514,1121519466946756661),(515,106115557081140),(516,15237402456538739040278),(517,62871706577752443885592712),(519,16711606324),(520,15237483539475651289110),(522,19647332212721736380235784),(523,1035945575865442438),(525,74357461319994025059098759),(526,1387199398966386741),(527,117658347823127),(528,8043730788922128744582),(529,71939609054679745840807944),(530,206716306792489),(531,207263780880439),(534,8486529200182671515712),(535,16711999678),(537,12101951378110745747497),(538,4464580488031875031062),(539,8412724221587978780758),(540,3210062267336079253535),(541,6937277362911205783909408464011295),(544,623996137519415081203855335569),(547,16711688277),(548,7563957791726800871560),(549,7416460400330923974791),(550,62871706577752443885592718),(551,116559507267624),(552,954843394345041973),(553,15504023750),(554,16711999551),(556,112709740839044),(558,124825428261896389149515817),(559,113809252466820),(560,125909249466541),(561,137455665529022),(562,120406322233476),(563,4464575992130506776617),(564,12101528030948740333609),(566,9298199470020815724701),(567,31133566511758590756855849),(568,4464580466589988864008),(570,855784546461073558),(571,616563963037043905210970980417),(573,139102583947317),(575,981902380337037398),(576,16711606357),(578,8486511133003174191143),(580,13208337187768711651407),(581,71949455215093599784251209269962375176),(583,1013426478217003092),(584,1013427027636887697),(588,1139547059529613432),(589,16711983320),(593,1022440824767094985),(594,1026920227353051177),(603,815247200804380812),(609,1040457417802956932),(613,7084207323526202368121),(619,257519336601526065335468851208),(623,13208413748962578186278),(624,1117015861279785025),(626,767611684168060962188527058950),(628,2535558723118196651330077731618838),(629,841831266642862133021472489478),(631,14497259716),(635,138005085618389),(637,8301791526421677801502),(639,107598382910851810972803117),(641,972891882211803271),(642,117658213859381),(644,9150598488138068787264),(645,153933775552517),(660,1108016364176793745),(662,8486511172590022500448),(663,16711999717),(671,981897982156210240),(673,10330613578273650974737),(675,188023401275399),(691,13208413752811003355174),(694,9297978721614351212598),(697,136905573982409),(700,105563585945664),(711,15436906723),(717,12819292332),(720,3210116313280856645670),(721,129757741613220),(723,139104932913368),(724,16711999704),(731,67707225059972261620408361),(732,1396146124611698710),(736,119688268305299409180672066),(737,130857387475110),(738,188022595969055),(749,10920936402533539455012),(750,108211478896886720404004943),(753,10367534088020646502422),(756,2150190453584401461496005454520324),(760,1639378441399271468),(767,22951944211),(770,201218077605934),(772,127008962699471),(777,1121523316177944776),(784,8449559153044570308740),(794,15503827137),(798,906280311418238056168472035369),(801,8486529217774857560160),(803,9113547359708362563741),(809,74357719596934553090506952),(828,3467936037169352932579636176921313463501062175),(836,36573732677492677997305878),(837,139103657705574),(839,1121522216464916676),(845,1139548160047988917),(854,136905708183753),(856,16980476092),(857,3383639),(864,136901479456832),(867,1751936540138848260),(869,1769950938648330244),(870,1787965337157812228),(871,257522056942897136030431387656),(873,1823994134176776196),(874,1842008532686258180),(875,32644797613767974040477737),(876,1873550777474744352),(877,123709555343393),(878,62870636653085369849487502),(879,3547445),(880,9335079445719279796381),(881,1769972931565568044),(882,1035953272043544681),(883,16779108542),(885,15504023718),(887,3514641),(889,118210385412126),(890,4464580462741496823816),(893,118210385682465),(895,3514649),(896,3547417),(898,138551350992993),(899,138553767764175),(903,3547423),(905,3252517),(908,767549121592844646420557381636),(912,93393320049403090404974596),(913,3481897),(915,3547433),(916,65894058146376852752597022),(917,126035128849273411609174061),(918,1783483730447679532),(919,136905574064341),(921,8052884167513039545321917522477097),(922,135255903707313),(924,2287643984012358369288),(930,3416373),(933,10920940922624901677063),(934,936859236565573641),(939,3547447),(940,139102583947348),(943,869299194304913553),(944,138552894521374),(945,9298190405637694103591),(946,139101174407332),(948,9298194951023394496617),(952,3547457),(953,1261030437732663313),(955,139104932864213),(956,117659825045590),(957,1261055727171272711),(959,86871082803233),(960,11953868506667541897220),(961,118211727753246),(964,7932955736241568268423),(965,3481929),(966,3514697),(968,13208332683068297371689),(969,123709555335328),(971,1540287703248609299),(973,73752998423698609201070285),(974,886458763716739102561779728391),(980,906280312082334367367880622150),(983,105563720646689),(986,16980287661),(988,954875284611965093),(989,80273342496875),(990,981897982156013608),(991,1135017063770292289),(992,12953575596),(993,1026900988382969956),(995,1135037963283333292),(997,255046176679795866753950859272),(998,3514721),(999,900800198816596040),(1003,3481957),(1005,7674633752569565028488),(1006,1135023660840157249),(1007,3481959),(1011,954843394345042004),(1014,864771401797632064),(1017,1134987379439861884),(1018,963850593599782998),(1022,1860053722890649650),(1023,819735405523927094),(1024,1035908187637710950),(1025,1008886589873487968),(1029,9335034403677772824780),(1034,123709555220625),(1035,127008962519209),(1037,3121473),(1038,136904298914005),(1040,1032507282617047744532183425065),(1043,16980566252),(1047,1013427028107010208),(1052,1139529467276443844),(1060,1139534415213011140),(1064,123709353959584),(1069,139100905914525),(1070,468430991934283783),(1080,9298194966416557285481),(1085,103915996954781),(1086,711649014467035166),(1093,125907840344240),(1094,1787969188669833225),(1097,106115489849489),(1099,1013422626637562001),(1100,544994935452770340),(1101,106115557081245),(1102,824256599485046934),(1103,13909308950171068211231),(1105,1139548158973976733),(1108,13208364209366676987945),(1109,15385147564608570695757),(1110,1035953266741813289),(1116,1117012568181407864),(1124,137454927274174),(1130,11437373174605322534943),(1141,71637267500358471861739718),(1150,227054990057510),(1154,15504023687),(1166,130857253478605),(1168,15101165703),(1170,1139548158973821085),(1172,9335174023512558469308),(1175,1135037963283595468),(1176,15839584432),(1177,1860034478551121942),(1179,188022327271443),(1180,8412670170691841892436),(1182,1116972980930379896),(1184,7379517371482253041727),(1199,108211478896886720403791879),(1206,11363649245956354228265),(1226,105015844151461),(1228,1540287703248683081),(1231,3416421),(1232,227054990180374),(1233,391851652635869192),(1234,257517825333530544712203034632),(1235,180875501813782),(1236,4464575975085928947734),(1237,8449590689239293116622),(1238,3383607),(1239,2547993),(1240,3416445),(1241,923346238124040346),(1242,139102718173394),(1243,123709488275637),(1244,815247201609703581),(1245,154487222870038),(1246,9002970482452829618308),(1247,188022327238678),(1248,16980541645),(1249,1396149973036736534),(1250,11437373172956055117855),(1251,16980582636),(1253,6936696435076882391180),(1254,815248850004713617),(1255,26297272838398426908868639),(1256,7084207323526202335329),(1257,188022327394335),(1259,126037785180420023637155881),(1260,1139528367697477686),(1262,1121512867729408064),(1265,8006751685094735937600),(1266,16980541628),(1267,11437373174605322559519),(1268,1031448573777617060),(1269,7010555477762455625873),(1270,137455463809199),(1271,1108012515215138985),(1272,16980082869),(1273,16980123829),(1274,16980582616),(1275,136905708282069),(1279,1035951067986968641),(1280,222655534047238),(1281,13208364209366677250121),(1282,1035937876733272169),(1283,15503851696),(1284,3416405),(1285,3800421132486070943752),(1286,1261048032200409105),(1287,4464575992129231691817),(1288,4464575966839457521686),(1289,222656809418758),(1291,136903627808964),(1292,16980287693),(1293,118761551667401),(1294,1121526064957112516),(1296,7564011842069356322970),(1297,1134986279256858657),(1298,16980418748),(1299,47833655017479),(1300,139104663568468),(1302,1134993975838253089),(1304,968384434159108228),(1306,139104999874748),(1307,139104999710901),(1308,139101979730077),(1309,136347764326487),(1310,125907840344228),(1311,13134568225872583925796),(1312,1098995421161300169),(1313,1026943868732211265),(1316,100066162040855),(1317,16980222140),(1319,11437373169107428777991),(1320,15503728817),(1321,10330613560680525324305),(1322,3383655),(1323,216058464477190),(1324,16980287676),(1325,693322589639669468495813730345),(1327,89464237222577361335427080),(1330,3210102794234831880214),(1331,1139548161054335150),(1332,31433842382078812738469896),(1333,1387141674270367780),(1334,463918595274367017),(1335,1396149973036736550),(1336,3210116308882340233238),(1337,1026926830597570717),(1338,3514711),(1339,262474421489161483201370275844),(1340,72241804197143180798927044),(1342,11437445226701668032534),(1344,31435023117833409923301384),(1345,125908511531204),(1347,954868682508214356),(1348,8412616123095850721344),(1349,864791192402665526),(1352,16711999714),(1353,15973613741),(1354,7674633752569565028492),(1355,16711868629),(1357,1130526666135290014),(1358,11363649245956488470569),(1360,6937173413731375992851509940633687),(1361,391851654179627046),(1362,16845750444),(1363,130855776870576),(1364,76169410996188444139692172),(1365,959367336615452819),(1366,1099002018566676690),(1367,31434469602905265436540945),(1368,1022569606016082725675769102377),(1370,15237474523478155927574),(1373,125908578640077),(1374,89464347867006408832720904),(1377,137455463686303),(1378,16712106200),(1379,136349911810101),(1381,4501446954581060010003),(1384,135806062362837),(1386,9335174024613211054177),(1387,1121513960731312182),(1388,2924873),(1390,206716307038249),(1392,12080873557),(1393,846764701413154949),(1394,8449626716386238996613),(1397,1261048030589878294),(1398,105563586043937),(1400,1135026966690889852),(1404,134706147893431),(1405,108203325431501441642864647),(1407,1261038134985228295),(1408,436896997308620808),(1409,10921215611965601529864),(1410,139104731644094),(1411,1040457422366949576),(1412,89464237222577360865640456),(1414,136351657033781),(1415,10920927395334150496294),(1416,1013428677374091409),(1417,1099004218328064201),(1419,1261038134314115080),(1422,123159530176565),(1423,15973589168),(1424,2398324448454615752712),(1425,74357461157846294518423702),(1428,136905708314840),(1429,13208945174268498165830),(1430,117658348609669),(1431,846771848440160401),(1432,1008892084880941089),(1434,109960826789897),(1437,841862098273161452778913701970),(1439,1035947774888738918),(1440,136904567431383),(1442,267426484283635815526437519368),(1443,15237474523478155927583),(1444,1013428676904648840),(1445,137455463833775),(1446,123709555318944),(1447,1261061226876813329),(1448,7121298993149788815517),(1449,75564874335441879278280861),(1451,1035937873579024425),(1452,139105000005820),(1455,1071983718196297894),(1458,9150620954448621805607),(1459,1040457422433992870),(1465,8301827554674377588872),(1466,4464580474287509880863),(1467,13208332683068834390054),(1468,869283245211238428),(1470,6494006103054195196039),(1471,123708548448431),(1472,869299194304897169),(1473,15503769766),(1475,9298059818841827450941),(1476,9297978755151536250903),(1477,12618036865013211799574),(1478,11437373174605322436639),(1484,13691510880),(1485,13134568226422474448964),(1486,7563957791725995540620),(1487,1787965339640979460),(1490,139104932790485),(1491,1540278906820018231),(1492,136905573966025),(1493,1697904891965784086),(1497,125908578640073),(1498,1116998822607650870),(1500,106115690315806),(1505,7121262956101197553687),(1506,1135034114992898252),(1508,108202698242201285109932073),(1509,108202698242202934377373737),(1510,107599010100150317097787460),(1511,139105066664108),(1512,127007486189744),(1513,227054990114871),(1515,126454307012661),(1517,869298093987987615),(1518,14905446628856040955950),(1519,1396151622304153631),(1520,1067478469435760772),(1522,1396149973036736543),(1524,4464575984431777882153),(1525,906280311455140562511805857838),(1529,16980418724),(1530,421967749342159459622661963987299036446724),(1534,869298093987979421),(1535,215511728767022),(1536,12027736547755672788998),(1538,10920940921525859852293),(1540,981886983952621719),(1541,32038895664264827462058000),(1544,170979897286678),(1545,1639378441399271473),(1546,3099395317541934088198),(1547,16980590821),(1548,13134550211474074664996),(1549,71937838568131166416920721),(1551,15235457220),(1556,1261055728781877256),(1557,114852565098902885036040252),(1558,8412679160296561352741),(1559,178283314408939000453610389508),(1561,1008911878036856928),(1563,1008926177124515936),(1566,869298644079050780),(1569,18858582120),(1571,544992731664138248),(1573,1540278907021221919),(1575,62870636653085369849487496),(1581,9187455948035270967336),(1582,1540287703248609302),(1584,1121527164602982497),(1586,33249297426094277419122710),(1589,1035925232349929606),(1590,129757473218736),(1591,136354543009912),(1593,3800466176181677662239),(1597,14228357173),(1600,123151745458229),(1602,1396163717401862197),(1603,127008694149296),(1605,136905574064343),(1608,13208337187768711503919),(1613,16980582588),(1615,123709554950289),(1616,23019331688),(1617,8265123243004034785401),(1623,1108012517094449353),(1626,1108016365720846471),(1627,11437445230550093045801),(1628,11437445230550092947487),(1629,1012738319093439253098075930628),(1630,1261024939570503688),(1631,1135032462235525292),(1635,139104060186781),(1639,139102516682909),(1640,9335178535360133603501),(1641,1135013217291386932),(1642,136905574064329),(1647,1400686560898859058),(1649,112163072237632),(1654,8264965591174996852832),(1660,136349911810133),(1662,123155772080213),(1667,136353133355128),(1668,1139547610291699765),(1669,1116971880478941217),(1670,139104731275453),(1672,139104731693249),(1674,136354542321694),(1678,1139547607807819828),(1679,1261061224729329681),(1681,1121502421362065448),(1685,92369446412328),(1686,139100905988253),(1687,139104597369025),(1688,9187455929888497270838),(1693,1116979577060253719),(1697,139103590695076),(1700,1130507972356915350),(1702,16980041909),(1703,9150454358652784410640),(1706,981897982156275784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba401084770411 0xb8401782f90242 0x2e6425f85288243 0x5c40be88851086) (w 0x19c30384550846 0xbc33682f91182 0x14444b2851d128e 0xb84090851b121a)) (q (w 0x48601782f700b2 0x8261f789a70805 0xf5a1e4c2070241 0x2f4c37b445581ee) (w 0x24da23bc0ff15d6 0x1c64075875514ea 0x289c290805f09ce 0xb4400184f90846))) (q (q (w 0x1af4466405f8832 0x15ac3de8163092b 0x60402f84370aca 0x15d4170802f116a) (w 0x1ec1e483610282 0x181c29780590562 0x273458f405f8242 0x5fc43c8ce3106e)) (q (w 0x129423b818102e6 0xbc297860700be 0xac41e483610242 0x44210405f80b2) (w 0x164303842282c7 0xf241b082068793 0xac402f8aed00ce 0x1af41c543c98242)))) (q (q (q (w 0x48415883c9116a 0xe2c309815a8717 0xe2e20c8121005e 0xe2c27c852f0949) (w 0x22f21e4c121005e 0x14441e4885301ba 0x1ec02f82e10716 0x147428880b480bf)) (q (w 0x258c01084a48717 0x1af4297838b117a 0xbc33f89e300f6 0x17c02e812105c2) (w 0x56c2528c5a8793 0x17c09082e1005e 0x1a6c3058bce82b7 0x56c2c68c61067a))) (q (q (w 0x484017803105f2 0x145c4a9415b8792 0x56c35e82f9849a 0xf24170805f09ce) (w 0x110441b433d8242 0xd845e986f70a86 0x22d42978607040e 0x241c28b890b00f6)) (q (w 0x19b402e815b067a 0x4842ba82e100b2 0x14444a2405f80be 0x145c4aa41218a3a) (w 0x254a090c1211286 0x35520adc2f90a3a 0x15ac2838565015e 0x27ba170c6070a2e))))) (q (q (q (q (w 0x2794533827b0862 0xbf417080b50d22 0xb44336805d040e 0xb1432b869d00b2) (w 0x147c4b2427b80be 0x2d6010869d016a 0x9ec05a851507f5 0x242a05ac69d0b56)) (q (w 0x195c697427b80ba 0xb14010877885c3 0x125c09442f980be 0x9bc1398b8305fa) (w 0x24943da8615160a 0x164168866d05f2 0x17c16280b50832 0x8409782e10d22))) (q (q (w 0x11ec02f40b580be 0x146c56a89648253 0x2d601080b50252 0x2a2094c0e300bd) (w 0x15ac09489c70aca 0x2a62d380b50a22 0x2d64b286bd04f5 0x278a13dc5491855)) (q (w 0x17bc1b182e180ba 0x1dd413d83cd0b32 0xb6c36986c7061e 0x1f5c40f8c85149e) (w 0x1d0c3a386df135a 0xab416880030cfe 0x257428f89570356 0x135406f862b0a3a)))) (q (q (q (w 0x4a409080ff0c5e 0x10642d480a902b6 0xb8213dc05f00b2 0x19fc13d82c90662) (w 0x6ac054815b055a 0x10642d4812900be 0xab4532427b80b2 0x4a409080ff00be)) (q (w 0x9ec02c84190b52 0x1d0c35984fc85c3 0x37c069830f153a 0x257407f827b05c2) (w 0x147402c81290242 0x106405485a902b6 0x86c45e427b80be 0x147428f8b1d01c6))) (q (q (w 0x9ee13d805f0b52 0x56c28b851f0169 0x9ec20c80a90b52 0x4a42978958816b) (w 0x2d605a85a90a3a 0x17a0adc05d120d 0x196c0a3427b81b6 0x2a40948962828f)) (q (w 0x139c16a42e1828e 0x242216ac2e100be 0xb8435e82d5028e 0x264069830e85ab) (w 0x2a7217cc0f702e6 0xbe637c82f90e8a 0xc3e0a3812912b1 0x51c09482fb1179)))))) (q (q (q (q (q (w 0x37c17c8aea867b 0x1e0c17cc0f702e6 0xcf402e80e312ba 0xb8402c805f061e) (w 0xb5616a852f028e 0x4a6094814712ad 0xb5409485150b51 0x4a4097805e8253)) (q (w 0xbe445f414785da 0x81c1c182fb1106 0x17c02c86bd1216 0x25944b580a912e2) (w 0x259c05a8945028e 0x1cb2094c1290a5e 0x73416880030e66 0xab407f89ad05b6))) (q (q (w 0x23345168476828f 0x86c17e83610706 0x17c16282d1040e 0x254c174812900b2) (w 0x51a16ac0a9016a 0x219a0a3c2ad034a 0x534429886b0192 0x124c01e80ad0a6a)) (q (w 0xe543128b1f0c3e 0xbf439a83a1074a 0x181c103863b0a42 0x86c3098a910b52) (w 0xb44336857504f6 0x2a402c805f058a 0x4a416a84f9016a 0x1f1c5cc82788193)))) (q (q (q (w 0xb4417d8213015e 0x13e430980c90152 0xfb45c18607016a 0x32143aa8a750a02) (w 0x3fc02f842f06c2 0x2df2057c12900b2 0x15fc24984c9015a 0xe943128b1f0c3e)) (q (w 0x2bc17e81ef14a2 0x14041f68b8304e6 0xd84642875514ea 0x184c2d48607085e) (w 0x2a402f82c505a2 0x16407f84f9016a 0x38c1b240a98252 0x2a402e82fd0436))) (q (q (w 0x17c16280b50252 0x166336805905a2 0x17e2238a971179 0x1ef2054c34b005d) (w 0x27c54d40af8aca 0x183c13f84630136 0xd840e58b811136 0x3fc1568c8505b6)) (q (w 0x2d3c41882b1054e 0x14043db87570e02 0x17402c88c507e6 0x27e46088bf01fe) (w 0x27c42982f70359 0xbc4fb844e813f 0x348c335809f05ee 0x15843de405f80be))))) (q (q (q (q (w 0x21cc27d8557169a 0x343451a409f872a 0x1a4401088bf0cea 0x2d602f88cb036e) (w 0x32602f86b91195 0x27cc01780e71179 0x2d605a80c9119a 0x1ac42b585f9015d)) (q (w 0x326667839d06a6 0x4a60c782a70815 0x232c42980c9036d 0x149a05ac0b500be) (w 0x2ff2064c4f11482 0x3e402b41ad8406 0x81e2b18872836f 0x230428688bf036e))) (q (q (w 0x2d4418805f1196 0x28140fc80aa8437 0x67631c819c8157 0x22ec10d84c70449) (w 0x2d4460850d0156 0x21ca0fcc05f1196 0x23141f9856313a6 0x1a0440386b303f2)) (q (w 0x232c28688bf0156 0x22ec05a88c100be 0x2d440a88c083f3 0x89607b80568437) (w 0x27c45f80ab036d 0x23040fc821b1062 0x17c46588bb016a 0x27e05a88c10ab6)))) (q (q (q (w 0x2ae0eb81d90439 0xf9c0dbc55b117d 0x232c04f81f9917a 0x27e05a88c100be) (w 0x7e210dc3e71179 0x34aa0fcc4c1105e 0x232c04f81f90326 0x7e605a88c100be)) (q (w 0x157c2aa83090f79 0x230404f81f9117a 0x86c465409f816a 0xba05ac51f0a32) (w 0x19740ee41f9936e 0x22f20eec8bd158a 0x139c0ee421b903a 0x77210dc5150436))) (q (q (w 0x5520eec66b13ee 0x1aa404685410262 0xe7c1408243017e 0x223405587030666) (w 0x35431682b300a6 0x273c1b38217171a 0x1d5c3b880ff02e2 0x3744d887b70e1e)) (q (w 0x13341f98ba70f62 0x214c2638191040e 0x1c0450680dd1062 0x22dc07f8ba70f6e) (w 0xfcc02f88b5118e 0x22f42668059118a 0x1204459408d917e 0x146c45d88bd011a))))))) (q (q (q (q (q (q (w 0x8446681dd016a 0x22d2046c21b117e 0x2d635d809f813e 0x2d44668021036d) (w 0x27a046c08d1196 0x27e04688c10d7e 0x1d630780750d6d 0x27c46585f9138d)) (q (w 0x22fc2b580ae816b 0x22d424a80b50042 0x230404f88cb00be 0xaf4017405f811a) (w 0x27e332879a811b 0xba057c355005d 0xb1416140b5837e 0x5561a4802e8263))) (q (q (w 0xba0dbc2cf005d 0x198c01741bf8cba 0x81e334802e83bb 0xba10bc667005d) (w 0xae4017421b85d6 0x9ce15d802e843b 0xba13cc343005d 0x70401741bb8376)) (q (w 0x70e0e1802e8383 0xba0e2c2c50389 0x21ec017427b8596 0xae65da802e84ff) (w 0xba15dc9f1005d 0x30f401742bd93e6 0xb2e3b2802e8587 0xba167ca37005d)))) (q (q (q (w 0xb14310412b8256 0xb864e6802e85ab 0xba175c2c515c1 0x353401742ed9372) (w 0xbf6370802e85ef 0xba187c3dd005d 0xb1455442ff85fe 0x336066802e867b)) (q (w 0x8821a1c461005d 0xcc0174221858a 0xbe25b802e8067 0x256a162c01f12dd) (w 0x120a1a4c96100b2 0x1721a5c08107aa 0x34244b343558bb6 0x141466385eb0722))) (q (q (w 0x22fc1ca8ad70562 0xd9602c896905f6 0x22fc3a3872306a9 0x2b5c02c896905f6) (w 0x11e42d14355872a 0x17d4140839d8c4e 0x1744033847f041a 0x30b42b4805d0ae2)) (q (w 0x33c44183550346 0x1d0c3a389ad0e46 0x2b5c0e982b1055a 0x25a417d88bf072a) (w 0x2c7c23f435580b2 0x4042b485710c1e 0x218c0c28361075a 0x40614082b101b6))))) (q (q (q (q (w 0x25921cec5f50739 0x1aa44aa857713ee 0x18a41d6832501c6 0x17ac2fb85b306ea) (w 0x127c31286270c06 0x22fc02e85d103a6 0x61402c896905f6 0xd944b880db10c6)) (q (w 0x26c41ca8ad70562 0xdd63a987df0e9e 0x16242d982610c09 0xb341e083f10b4a) (w 0x1e2c3ef83750856 0x1fc40808cb70ea6 0x248c0d181a9173e 0x1644b485d103a6))) (q (q (w 0xbec45f805d00ce 0xe5456b82b1083e 0x972080c2810cb2 0x1c7406f89ad14aa) (w 0x25ac08082890bb6 0xab41aa81a51246 0x1744158836512e2 0x25a417d88bf00ba)) (q (w 0xe5456b80f100b2 0x9a425580b28203 0x1d7c5fa89651082 0xc9406f811d13ee) (w 0xa2407182c912aa 0xd540d2892312d6 0x107c1b28971055a 0xd8439286ef01e2)))) (q (q (q (w 0x83438e89ad14de 0x74c02e85d100ce 0xbec45f839515ae 0x2ce158805912d2) (w 0x17d429083e50b45 0x15a42b8847f0ac6 0x2ca408080b30346 0x2b5c20f805d0832)) (q (w 0x37c5fa40b3872a 0x38c27889548203 0x196405986450d06 0x2ac438e40b38562) (w 0x259c6168b0f0512 0x22fc15681a503a6 0x96444d8bfc823b 0x2d3c0b98c0b1106))) (q (q (w 0x25ac4fb8965024a 0xa0406d8863034a 0x19c3a98723041a 0x1bfc07189550ba2) (w 0x74c15682db0eaa 0x25c41aa811d0166 0x25a41ca8ad706ca 0x22fc02e82b100b2)) (q (w 0x1a0c278425985f6 0x38c4aa86590c8a 0xd944b88355023a 0x1644b4839515ae) (w 0x97617d805d0562 0xdd436583f70599 0x5cc14888830e6e 0x8a40928b4f01a6)))))) (q (q (q (q (q (w 0x9744fb825912ca 0x38c0d4828112aa 0x1e2c37f85db041a 0xb6c3a987550e46) (w 0x1744033811d0166 0x25a40e9892300ba 0xab41aa81a500b2 0xd944b8839515ae)) (q (w 0x2ce15882fb117e 0x476008800d0e51 0x6a61a4803112d1 0x83634c82730ca9) (w 0x8a61398279036d 0x96628684d91355 0x13fa12ec02105bd 0x30c15842438486))) (q (q (w 0x98602c895b01ee 0x5cc16d89af15d5 0xac44ab80f7055a 0x74c13089591682) (w 0x256c02e82fb117a 0xc4100426180b2 0x174c0fd890e8403 0x21b2134c059122e)) (q (w 0x2cc48542918542 0x2ce059896e8543 0xd56582824b0c3d 0x5d6133826b02e9) (w 0x165460c80d30409 0x8162c585c701c6 0x242c059c01f0165 0xd960e4896e84cf)))) (q (q (q (w 0xb541de84b10765 0xdd61ec84dd02c6 0x23ca1d0c6b91201 0x1c121d9ca49083e) (w 0x7a019c6b90066 0x136c0b143c98042 0x12c41ff83cd89ba 0x1cd448643d58972)) (q (w 0xf7630686bb006e 0x1464287816d12fa 0xdd40dd43fb9766 0x136c4f48b1315ca) (w 0x102e33283ff0c9e 0x2c4c0b18497087d 0x193c26e84db0442 0x102c1ea83d90cca))) (q (q (w 0x166c35b416387fe 0x1a5c5898c368443 0x56461944218c92 0x1464287816d12fa) (w 0x902215c1631766 0x23044ba8add03a6 0xeec04686548483 0x2414229830f079a)) (q (w 0x1084120858d04e2 0x199421588f507f6 0x2ecc28c850f12ca 0x168a046c1630816) (w 0x1bd2120c5f70382 0x3fc0e989a90e9a 0x68c47a89750a5a 0x2340cc86770ce6))))) (q (q (q (q (w 0x2304287896507aa 0xf645d985190816 0x2445f4898c811b 0x8402f86b90066) (w 0x2ecc287801f011a 0x2461ec8c1e8067 0x6661ff84db06e9 0xcc57289e90376)) (q (w 0xce33280911626 0x1c145d9850f0791 0x23cc01083a084e3 0xcc0468bb30a1e) (w 0xc3e045843e8067 0xcc0b1815904e1 0x10641324033811a 0x1474019897b09ce))) (q (q (w 0x27a2046cbb30a32 0xcc27040918122 0x58e5d985190a3a 0x58c138c159122d) (w 0xdd65d9851d0066 0x2ea132c7c104c9 0xdc20b804b023e 0xa9c21f8a070c4e)) (q (w 0x150c092884b00a6 0x262a025c96f01fe 0x2ee0e581d30dd6 0x5ec02586f711fa) (w 0x2d92025c96f0282 0x1bdc1f688fd08a6 0x5fc0308d1f1346 0x2a407f8b811096)))) (q (q (q (w 0x58c48b804b10da 0x6ec46582650386 0x9041ba88ff0122 0x25ec287896f07b2) (w 0x2ecc28e80330a32 0x28ec1ea841909ce 0x143c28e803312de 0x844b7404b9766)) (q (w 0x307c58983cc8123 0x47e1ec866507fe 0xcc4b7808d1475 0xce5d9850f0a3a) (w 0x6f4025888b0331 0xffa019c0330546 0xcc02583d905aa 0x12c4657830e8067))) (q (q (w 0xffc60f811f0c8a 0xf6401980090046 0x27a2011cbb30a1e 0x8e1ec8023183e) (w 0x10ea019c77b06ad 0x2d40db404b8b8a 0x2d60e081b6811b 0x30ba08fc23f14d5)) (q (w 0xc2445c41638516 0x12640ccc5550abe 0xc40e441bd85c6 0x156c06381bc8387) (w 0x2ce01080b2818f 0x25820deca6d1285 0xbec02f424181c6 0x22e402c8b3e84cb)))))))) (q (q (q (q (q (q (q (w 0x2cc0cd824085ab 0xb8c32b8c8a85c7 0x67c63d40b38166 0xb8c071848e85c7) (w 0x66c0e442e38abe 0x2ce05982e30042 0x17640e4c2f500bd 0x17cc17e42e39286)) (q (w 0x22040b488610d62 0x17c03381250126 0x310c17a855d1286 0x1d64158896105c6) (w 0x2202063c0c70166 0x1d6406380f70aba 0x146c0108364818f 0xb3c325819b136a))) (q (q (w 0xbd2063c0c70166 0x71c165419b8166 0x28941a885f9001a 0x24c35882cf0d26) (w 0x24e2ac819b0166 0x24c0e182b10931 0x24e05980c709ce 0x31e03d80210589)) (q (w 0x66e010803512dd 0x8400f80c708f6 0x16453681a8818f 0x17c0cd849902c2) (w 0x66e1e48161818e 0x2712074c6d501d1 0x86c02f41a986d2 0x6d62e481b48387)))) (q (q (q (w 0x23ca165c56d11e1 0xb3e47a88f107ce 0x22c00483eb0a05 0x16435585f911d6) (w 0x147c34386410982 0x50c0b089450cae 0x19144da81f70cfe 0x5844a2851f0d0e)) (q (w 0x7dc0a1867f0cae 0x584063805e82c3 0x103c4fb812e818f 0x31e06388f30ce2) (w 0x2c22097c72114d5 0x16543ec8727041e 0x25ac03386b10bd6 0x25a42e5858b1246))) (q (q (w 0x1ab20b0c1ab00b2 0x38c4aa812115a2 0xc9432b8161128a 0x259c06f832d064e) (w 0x23ca090c325144a 0x259c616812f1a5a 0x25a406f85051a12 0x326c09081f700b2)) (q (w 0x4be13d89288243 0x7dc09081430755 0x17a063c0c712ca 0x1a0c5d2412180f6) (w 0xf3430881e08287 0x17e414984f502c3 0x17c0a186ad17c2 0x78632b86ab018e))))) (q (q (q (q (w 0x17c03d885b0a09 0x83e32b86af018e 0x2c09881610ca9 0x83c11a829303c2) (w 0x1642c786ab0bf2 0x1ec17986570286 0x28434880c700be 0x31c0ef805e8143)) (q (w 0x28615080a112aa 0x17a063c2a300bd 0xc2c10041318376 0xb8462782ec8287) (w 0x1ae440141618fb6 0x2c1c5288aa68377 0x30da0efc4530c0e 0x18d461b41e1963e))) (q (q (w 0x10d2107c5650ad6 0xd8402c897b0ba6 0x25941c18885020e 0x8d61be88f5041e) (w 0xbd406d814f10c9 0x41c1b0868900be 0xdf447a8965110a 0x16440b68255015a)) (q (w 0x1644bd86070c3e 0x30dc29a820f0706 0x251c31a8a5117a2 0x205c1804235846a) (w 0xe041be823512e6 0x281c2498c36846b 0x1adc34b8a51163e 0x8d63038673046a)))) (q (q (q (w 0x28a083c1071265 0x1f041d6425586a6 0xa8e2fd8cd084f7 0x2e72171c05912d1) (w 0x9b6017809b04da 0x185c03985270725 0x15a403e8c1b016e 0x12f422640b78136)) (q (w 0xbee25e892085eb 0xbec05c80811241 0xbee2b1884e8173 0x47217ec17902e2) (w 0x9d42aa855f05ea 0x9d62b181f118d6 0x1fc1c68167005d 0x11d4017c77f0b36))) (q (q (w 0x158c3bf816704ea 0x9d60b8821d05fa 0x2bc03f813f0299 0x3c2b1859b070e) (w 0x10c02480b885eb 0x1dfc13a82f505ce 0x19dc0b3821d0ac6 0x9b2021c21b05fa)) (q (w 0x15a42b88c370102 0x21944218885113a 0x5f40b3821d0086 0x10e0bc81710302) (w 0x12620782e1016d 0x124176827f0119 0x14b40038957040e 0x874172840f12f6)))))) (q (q (q (q (q (w 0x86c08a896519da 0x1264328843110a 0x12201cc0391289 0x5c40bc80430ac6) (w 0x2360b3817d0302 0x225c2aa855f0239 0x2de596887d0196 0x2dc02380410171)) (q (w 0x124046877f0ab6 0x6040b881790086 0x12417d816702fa 0x6040b881790086) (w 0x2482020c16702fa 0xe1c0578c091442 0x1340278b5f0b36 0x59c30385550236))) (q (q (w 0x1eba021c5630082 0x15542af8013112e 0x158c1ca80430196 0x11e0bc831c8087) (w 0x10e2ad85630086 0x1260c081711109 0x210c676807d02bd 0x10c024817d0302)) (q (w 0x13e0c08b30809b 0x13a021c043009a 0x9fa023c0470ac6 0x124417f802f1646) (w 0x220c1f38881040e 0x5c43bf888f0ab6 0x33402c8677043a 0x10402185630436)))) (q (q (q (w 0x200a017c04702ce 0x210c03f89cb15c6 0xbb413f817d0302 0x1241c781ed06be) (w 0x59c10e8047005e 0x20fa017c0410086 0x106420884b07ce 0x223a021c1811085)) (q (w 0xd3c597404782e2 0x11cc0718c14809b 0x284450780f101f6 0x832027c3ab0722) (w 0x19d44f6823b01b6 0x543e080210fea 0xefc3488ccf0546 0x563f98661077a))) (q (q (w 0x1fca046c6bf1279 0x144441c40b78042 0x212440183bd011a 0x1fcc1dc80150fda) (w 0x114400ac0b70fea 0x200c28a8118811b 0x1ec02f840f0756 0x202c1de83bb0cde)) (q (w 0x117c22c87f308ca 0x23400a87e70402 0x2de01080a080f7 0x112a021c17d0085) (w 0x115c04f40b98312 0x32e25f8128813f 0x882078c5d704b5 0x174422e40fb8cee))))) (q (q (q (q (w 0x4260ec8108822b 0x1ea2052c3850149 0x6141b841198b8e 0x44e08981508237) (w 0xf1410085c909d1 0x4a614d805e823b 0x17a0afc2f300bd 0xa9402f417985de)) (q (w 0x86e149805e83db 0x17a109c21300bd 0x1c402f4215842a 0x1ae035805e80e3) (w 0x17a037c06f00bd 0x78c02f41e583ca 0x6e60dc805e83c7 0x7ca02fc21f00bd))) (q (q (w 0x7dc0f741f383ee 0x7c60fb81f083df 0x7120e3c1f7038d 0x7dc15441c583ee) (w 0x8860fb8302843f 0x2c3203cc1f700f1 0x7dc1d4425b83ee 0x4345a589d083ef)) (q (w 0xefc33a8691041a 0x202c1de808d03ba 0x116400a845f08ca 0x1ee03d893d0fe6) (w 0x1ec086c55b1005 0x116422f84651016 0x1fb200ac0150fe6 0x17cc2cf407b82b2)))) (q (q (q (w 0x1fcc0ee83bf0772 0x1ae400ac015011a 0x11642ad8c37011b 0x83649e845f08ca) (w 0x1f3c651851301e5 0x85c09885a484db 0x1734229880084eb 0xa6e35e87ec8527)) (q (w 0xa8e33785171651 0x52152c2650535 0x1aec49e42a98d7a 0x5415488031916) (w 0x5643ff42a9842e 0x72c5b388010bb6 0x16940d183bb0416 0x19c1dc83bf042e))) (q (q (w 0x24f2170c2a90fda 0x114c158880115ba 0x1fb41708723101e 0x712154c3bb0552) (w 0x196450e85a504a6 0xaa41df83b9041a 0x1ae4152893c841b 0xa4c106c20d002a)) (q (w 0xee4136810d0776 0x119422c83bb002a 0x1744152426d88be 0x30dc16a8015041a) (w 0x116422f84651682 0x9b449e82a30f9e 0x9b60468802841b 0x16f2106c20d0fe9))))))) (q (q (q (q (q (q (w 0xa4e1df86070776 0x38c3f383b9142d 0xa94046893c854b 0xee4277408d821a) (w 0x20040ef87c2854b 0x1f3c34085cd0ba6 0xf0c00042a9811a 0x13f44e9862f07de)) (q (w 0x1eec1d780f90b8a 0x174c04687f5002a 0xb542b1887c85ab 0x267c06f87cf0f86) (w 0xaa440386b31012 0xa9428c851b127a 0xaa433289bc8553 0x24f400a84cb0772))) (q (q (w 0x9b4152c2a50a36 0x29b417887fe84db 0x16402e880104ca 0x1fd43f6826d127a) (w 0x19cc149408d811a 0x5435e808c84db 0x6ea046c2a51006 0x234228429387ce)) (q (w 0x147c045843c811b 0xa9602c83b90982 0xaa6536840f0ffd 0x13e415287cf011a) (w 0x47216ac0591002 0x1f0c3ff82e181fe 0x1f3c16a8275081e 0x2341df83b9054a)))) (q (q (q (w 0xa9627c80591002 0xaa416ac08d0241 0xaa602c8801011a 0x200c154805d0535) (w 0x1f3a14dc015054a 0x6fc16a8a6d1752 0x1f9c02c8801011a 0x234207429b8536)) (q (w 0xa6e49e829b0ffe 0x832152c2d51279 0xeac086420d8536 0xa6c3fa820d054a) (w 0x1aec03d410d811a 0x434046801500f7 0xa6e03381c8841b 0x54086855b0375))) (q (q (w 0x54149810c854b 0x2002149c2a50fea 0xaa608685c704da 0x1fe216ac3f30625) (w 0xcbc08c84d31976 0x1acc3cb83f314aa 0x76c21484890233 0xfcc1e1825f05aa)) (q (w 0x2954404899f075e 0x20042c588110f1a 0xaa4340880704da 0x43415287f5002a) (w 0x6ec28c80f284db 0xa4c3f383b907da 0x43400a826d0f9e 0x1fd41548681084e))))) (q (q (q (q (w 0x1ffa079c10d054a 0x23400a80f300f6 0x200200ac7c3021a 0x8343ff8a6d0986) (w 0x5401182750f9e 0xa943fa82930fce 0x561dc83bf011a 0x1ee0f6819116e5)) (q (w 0x2614340810b0acd 0x24040e5810681e7 0x42e063817900be 0x42c23381ab19a5) (w 0x1df438280190346 0x5c2a385ff0daa 0x24fc0b98c4700a6 0x267c4c280f90402))) (q (q (w 0x1a0440386b31012 0x254c01185ab10e2 0x17a00bc4f9049a 0x6da00cc1290372) (w 0x1644c3410b840e 0x86c11d410d931e 0xfcc4e941b98252 0x8364a8896f0377)) (q (w 0x86e2fa83df0b45 0x115c2fa8c1f07c5 0x189a136c3df08b6 0x1acc0dd4275818e) (w 0x12ec2fa82748377 0x25e14a809684eb 0xa4e2b18d3b1345 0xa56060803f0179)))) (q (q (q (w 0x23cc47c8c5d11dd 0x8e460280e8854b 0x1aec19c40e98baa 0x1aec11a890c8473) (w 0xb5650c8c368553 0xb9620681e50b85 0x251a177c1a300bd 0x6bc2ca42f38046)) (q (w 0xb1c35442f58bde 0x18ac4cf89b10b2a 0x83c4ba42c78c5e 0x1734179420f921a) (w 0xb5217dc9750c86 0xd5435842d58aca 0x159461b82fd8bf2 0xbfe2b586730c0e))) (q (q (w 0xc06154897d02da 0x222c181c565186d 0x1aec1ee890d018e 0x190c33a81fd12fa) (w 0x25d42e689470b9e 0x32040e4430b8602 0x25f415482fb12ae 0x38c0e442a98042)) (q (w 0xaa4185801e85f7 0xc2c0b642a9921a 0xaa615486bb12fa 0xaa42e7830112e9) (w 0xab43ce8a568553 0x295440987570b16 0x25cc15e8681100e 0x1b14686882516b2)))))) (q (q (q (q (q (w 0x249c3488675041e 0x5b434e83950552 0x2c7412a8a58841f 0x83e10788f502b2) (w 0x78212ac6751a19 0x2d2c30786970ad6 0x36c432889b052e 0xaf60ac867503c3)) (q (w 0x13c4287829b128d 0x3dc6238cfd12ae 0x22140b486390c96 0x101c2b788651696) (w 0xaf447a86750152 0x17a0f0c67503c2 0x2fd414dc337083a 0x311c1b480d300a6))) (q (q (w 0x98c1d68167012a 0x37c1b080c70396 0x249c4e18a110b72 0x36c432875712ee) (w 0xab434088130dbe 0x98e07b8398812b 0xaf611a8975012a 0x59c2858aff0d95)) (q (w 0x1cd430283ad0fde 0x123413582b506c2 0x52c16d82dd0c06 0x204c38087571352) (w 0x98c0a5c1d30d02 0x25d449382bd0392 0x210a131c675046a 0x1dcc432826b9702)))) (q (q (q (w 0x1a04409870101b6 0x25cc1f28122857b 0x82c64081ab12ae 0x1c9c5c0884300c2) (w 0x28c180c6811026 0x2d2c31c86970ad6 0x8d433a81cb03e2 0x540428c368147)) (q (w 0xafc11d85650ad6 0x35241738b4b0582 0x2162b7837d0cea 0x21444280ed0ee5) (w 0x21942b78b811086 0x1a04409870101b6 0xdf40ac81790146 0x8ec1838284810b))) (q (q (w 0x28e0e581e708e2 0x352415f8b4b0475 0xdf433a80a30f12 0x26cc09140a3822e) (w 0x15942b5813f186e 0x3c1be87890c7e 0x25cc3328300822f 0x82c2b281ab0ad6)) (q (w 0x28c11881170396 0x36c4328c8112ae 0x3bc393897700c2 0xdf406f8885057a) (w 0x564340881302f2 0x15bc5c08843124e 0x56404280db10ca 0x78413188f506fa))))) (q (q (q (q (w 0x2940d6408592fa 0x3e44428b790ae2 0x2e044218061188e 0x5641be80db10ca) (w 0x2192051c67702f2 0x5bc0bb888516a6 0xa7c4218aa5057e 0xeb415382970406)) (q (w 0x9aa08bc37d02ce 0x36c623886500c2 0x5e408b80a301da 0x201a051c37d02b2) (w 0x25434081c9156a 0x25d405188f501fe 0x32fc2034095846a 0x29cc43280db02aa))) (q (q (w 0x8c4b98467018e 0x1a0421383f3128e 0x1c4ab823512ea 0x23d2051c97d012a) (w 0x2144b280a30472 0x45e10782a912fa 0x25b41f982f312e5 0x3220aac9bf0a02)) (q (w 0x183c5a58af90c96 0x36c5cc88651136 0x19fc0aa80f9110a 0x254192800712ae) (w 0x1acc40986df0cee 0x8d44ba8add100e 0x23d408b815912ca 0x25f404289650146)))) (q (q (q (w 0x2702003c2a9041e 0x28e4181408583ba 0x251a04ac8650ad6 0x1fa425c85f1036a) (w 0x255c42d807501ae 0x11ac50c85f91496 0x1e741db8565186e 0x219404a88f5055a)) (q (w 0x19d42b58691124e 0x267c40986df0eae 0x1a044038a551012 0xbfc4ba858b121a) (w 0xb5204ac97d02da 0x39c04a40a38ad6 0x5b4051895712e6 0x183c42d409592fa))) (q (q (w 0x2894073835510ca 0x255c33a80950be6 0x2564be816d0146 0x15ac04a80850605) (w 0x243435d897d02da 0x14fa003c2a9000e 0x15ac04280958aca 0xbf429f40a384aa)) (q (w 0x15ac33a86070aca 0x286419080848193 0x292a04ac56b012a 0x25604a811784aa) (w 0x5404a85650025 0x95435840958ad6 0x286408b832082ab 0x2542b58565001a))))))))) (q (q (q (q (q (q (q (q (w 0x1c35f8021003e 0x2142b2800c82db 0x7c04a856b02da 0x25600386bf0042) (w 0x442fc81550191 0x42064c56b0aca 0x15ac08b81558aca 0x45e010801f012a)) (q (w 0x5b64748d2d05d5 0x12e42f88a891735 0x216c008807508d6 0x35c42c87e90aca) (w 0x267c53580e7035e 0x1a0440988090dbe 0x1a44358832502da 0x10b4481802d0cea))) (q (q (w 0x15ac48780c91222 0x1d42fc815480eb 0x55203ac1fd0ad6 0xaea064c56b1432) (w 0x32448480750146 0x8400f8095022e 0x1d600386b90d7e 0x240204ac6b90491)) (q (w 0x1da404a8159044a 0x139c126856f1122 0x24c435c89530e0a 0x189c25c84bf109a) (w 0x15ac00840a38d72 0x139c12680a30aca 0x28e00386b900ea 0x10fc4c2804f00dd)))) (q (q (q (w 0x18640aa847d0bea 0x2451884190402 0x2600784e7049a 0x3e2b28b1f0021) (w 0x26273824d0012 0x24480809502b1 0x2635c8705131a 0x1c14004863502a9)) (q (w 0x2635c84e7049a 0x24040e480f70295 0x26343b4809502b2 0x15bc4488675127e) (w 0x1ae438284e7049a 0x1f0455288c8809f 0x181c2b280110bfa 0x9343828009009e))) (q (q (w 0x44204ac6b909ce 0x8bc5a581eb0826 0x15ac0048095009e 0x139c12686750146) (w 0x1c35c80750e0a 0x11c43b189008013 0x92403081590756 0xa9c4c6884d0b9e)) (q (w 0x2414080c714a2 0x1c35c87050402 0x38c161400980ea 0x1d438281410012) (w 0x1ae404780070d72 0x812004c00700ea 0x1fc2027c05f0346 0x3c30282670206))))) (q (q (q (q (w 0x137c3018175091a 0x13c0e580f30b72 0x1d5c4cf8a5501ca 0x1a044098809100e) (w 0x1bc20c802d127e 0x26142e380c7006e 0x22440e580ce801f 0x1d5c4cf8bfd009e)) (q (w 0x21bc409880914e6 0xb42e3800f0d02 0x26140378419018e 0x3e0bc8901055a) (w 0x722027c60705c9 0x8c027898d001e 0x72c12885b8801f 0x8943b0404f9202))) (q (q (w 0xd845c0406f909a 0x22441128be5109a 0x36c192886f17fa 0x204c36f875714d6) (w 0x1ba047c5cd0d02 0x23c0d1805f00d6 0x1d5c1a3801f009e 0x5e434089011026)) (q (w 0x254c2e680c70392 0x1afc3828963001e 0x11402f400f8d72 0xb5c30f8b8304a6) (w 0x2634303890503ca 0x1c1435c80c7001e 0x15942008266801f 0xe0c2498891007a)))) (q (q (q (w 0x192448086b706c2 0x281c65a833b163e 0x261452886730c0e 0x37c363403d920a) (w 0x34c0748c130fca 0x11ac4098727008b 0x283c0088add1132 0x24040ac85690356)) (q (w 0x13e016893f08ce 0x15ec01980df07a1 0xce1f982cd08d2 0x204423587010f1a) (w 0x15a421280111026 0x1be2b885cf02b2 0x24043408115100d 0x2614011895300de))) (q (q (w 0x1d842b88267009e 0x24fc38286bf1122 0x3c2e786b912c6 0x1be6398266809f) (w 0x15ac047c3e51505 0x26144b180958aca 0x2614011895300de 0x28e01e898d12c6)) (q (w 0x226439384730089 0x283c56e81ab1026 0xb449f84f90756 0x1bc00b402d8b22) (w 0x13c051802d04ce 0x24007803d131a 0x1d438286b90d7e 0x18e427b4009800e)))))) (q (q (q (q (q (w 0xf5a007c6071192 0x3c1be83831712 0x176434088130e02 0x3e33f84190a4e) (w 0x1e341e384030231 0x20244038811133e 0x24fc4c286810b16 0x562016c0670bb2)) (q (w 0x2044380878d0066 0xb42c884251026 0x15c42b48af108d6 0x29b463989011122) (w 0x24fc2ec800f131a 0x1c1435f826712c6 0x3e00386b900ea 0x11ac016c0d31829))) (q (q (w 0x15a40ac8af1141e 0x2bec44889010ae2 0x201c52a801708ce 0x8c4c285d50d02) (w 0x2402019c96312a6 0x24bc19d84c514b6 0xcc4c686070c6a 0x175434088130e02)) (q (w 0x3c4a98023130a 0x258c38286bf04ce 0x3e00386b900ea 0xce31a856515e1) (w 0x11cc393874b0059 0x2b7450788991026 0x175427c83ab0356 0x15ac019898d130a)))) (q (q (q (w 0xb64b189530046 0x1d84019c15308a9 0xf620c88130e02 0x224406789af0065) (w 0x263401e8adc8067 0xf7c5078984807b 0x7c417340458782 0x48c0ce863f1696)) (q (w 0x15ac2b28af1008a 0x19d41eb80ed02b2 0x1c040d9837d131a 0xf44808add1026) (w 0x26201ec419131a 0x5cc62340458396 0x1d8407b85d900ce 0xb401e833b1202))) (q (q (w 0x1c1435c800f12c6 0x3e004800700ea 0x173c0e982510455 0xb63018607131a) (w 0x15942b58b1f15e1 0x93433a802d0e6a 0xc44480402d89ce 0x1c1435c800f005a)) (q (w 0x1da2007c00700ea 0x7a016c8710046 0x1ae407f80f70ec2 0x7d400c8870807b) (w 0x494029815d0c0e 0x36c5ba86ff10de 0xe944e188910eaa 0xd843e083830702))))) (q (q (q (q (w 0x5e448082ad018e 0x8c10289848033 0x21340d1806312a6 0x267c44d8b8100be) (w 0x2024437805303b2 0x1a0406d8c470456 0x181c4c681f5005a 0x240406386030c1e)) (q (w 0xd1c340404f82f2 0x23244c6802d002e 0x159434b889104ce 0x2c7c2498af10ad2) (w 0x31c00c804f0c4a 0x2c7a00bc1791202 0x2bc444d80198c1e 0x22442b885691126))) (q (q (w 0x5ec511817310de 0x5e4480803d002e 0xbec4b180c70d7e 0x1d43828009001e) (w 0x3c0e480070d72 0x1e00380750e0a 0x1a004c0290225 0x8400f800f8ab6)) (q (w 0x350c00287b8802f 0xc5c32481b90b3e 0x197c2f98a25182e 0xa601581c4800b) (w 0xae2fb81290c4d 0x3c12686bb0a11 0xb600b80070cfe 0x224401ecca113a5)))) (q (q (q (w 0x254c3b483f30ac6 0x5c00386bb131a 0x462027c00f003e 0xf0c12f84290bba) (w 0x1acc52a81db0f1a 0x20244038811133e 0x1be2c585cd07e6 0x17342b1803d10f1)) (q (w 0x13c483891107e6 0xf6007801f000e 0x1554027c30915e1 0xf400386bb0abe) (w 0x14fa03ac017005a 0x1d42af85550612 0xf6003802d007a 0x5c003855b0499))) (q (q (w 0x86460f40758d76 0x2c1c33986070ca6 0x2bc425d80750ab6 0xf42aa86bb0abe) (w 0x93203ac017000e 0x1d42ad855f009e 0x5c00385550d76 0x281c549831a809f)) (q (w 0x3fc02b40758c0e 0x7b407d883711d2 0x181c58f8a9300ea 0x241c134856310f2) (w 0x12ec2ad801f005a 0x1554027855f0a7e 0xf2a02bc007007a 0x17144e984fd07de))))))) (q (q (q (q (q (q (w 0x201c4cf86b301f2 0x11ac02b86811012 0x21e4134853f121e 0x158c2af801f160e) (w 0x1554483802d0ab6 0x244c4818007007a 0x7bc10a402d809e 0x128c20d84450b7e)) (q (w 0x7ec29f85190432 0x9bc2ad855f0a12 0x2a4c03a86e701f6 0x13c01684c1190e) (w 0xf42aa86070ce6 0xb600b80070cfe 0xf64c68a6d1201 0x3400980110119))) (q (q (w 0x15e13a804f8aaa 0x23bc47c806f11ee 0x1a042af80031202 0x1c00b802d003e) (w 0x64c5a8406f801e 0x13a064cbd70147 0x20a067c0070abe 0x13f41f984d3129a)) (q (w 0x201c35989370a02 0x2f5a041c46b0d02 0x9d407f8083027a 0x7c063806f019e) (w 0x1be003802d001e 0x157c03780570dc9 0xa9202bc007005a 0x1d5c3598c851492)))) (q (q (q (w 0x7c3408813100e 0xb41c18361001e 0x211c0318cbc80df 0x13a041c94b1112) (w 0x1b9413a802b0966 0xb402b87c100de 0x13e01681c9000e 0xfcc2b18a491341)) (q (w 0x1a0440388ef11f2 0x1c0278b57003e 0x6a40a34057801e 0x26344c3888900df) (w 0x15c2b180ff14fa 0x204c40387570dbe 0x3c00f80170d02 0x5e0278b57000e))) (q (q (w 0x29b443f889f0d01 0x21a405483ac819f 0x211c0b38169054e 0x22240338225188e) (w 0x3fc2b180cf1296 0x13c5ab800700ae 0x3c00f802d002e 0x15c07f8434802f)) (q (w 0x13c5ab801706c2 0x5200bc00f003e 0x360098011001a 0x281c58f80118966) (w 0x4e3038555018e 0x13e25d85fd0c45 0x20540204057801a 0x24e44a18881044a))))) (q (q (q (q (w 0x2c1c167852507ce 0x157c2b1855b003e 0x1c00b85750cfe 0x157c02b40cf805a) (w 0x13d202bc7c1053e 0x80c25d862308fa 0x18e43258699001a 0x181c2aa86e70abe)) (q (w 0x181c067805701af 0xb400380170aaa 0x15e0168179002f 0x180c30782770191) (w 0x295458f802d000e 0x2d5c21288070d66 0x156c00f801d00ae 0x15542af800d02b2))) (q (q (w 0x1c016801706fa 0xb9c076808280af 0x1acc52a81cb04ee 0x204c40384710e02) (w 0x109459a82bf0c06 0xa9c101873516ae 0x7c02b8281018e 0x19dc00e855b0ac6)) (q (w 0x1c016801706fa 0x7a43598aa080af 0x13c340839b100e 0x192c326801f14a2) (w 0x2be42ec855b0c92 0x15c30380130dce 0xdf42aa855f001a 0xb40038017003a)))) (q (q (q (w 0x154c5a6800c802f 0x202bc50d0ab2 0x64cc84d301be 0x183c01686b50145) (w 0x5c00384c10c4a 0x32601680c718f6 0x741bf8be9059d 0x7c42880c902ae)) (q (w 0xb400385750ab6 0x31ea064c0170832 0x1c01680c90326 0x33e2aa800c8193) (w 0xdc3128a7907a6 0x14642608157018e 0xb400380c90ab6 0x7412d40c9802e))) (q (q (w 0x19fc06480170832 0xb40e4802d000e 0x74c5d58adc8193 0xf9c07f815712b6) (w 0x74007801f059e 0x106400385750192 0xaba007c02d002e 0x7c2ba88351786)) (q (w 0x6540b380c90ab6 0xb420c8007003a 0x41c403401d802e 0x74c2ad801f0d02) (w 0x5c0078851003a 0x211c41680c9000e 0x7407f8c4700c2 0x3242ad801f115a)))))) (q (q (q (q (q (w 0xb40ca818d02ce 0x3c00388510046 0xb40038157002e 0x61c4164007802e) (w 0x17e4006400f8322 0x762b4800c802f 0x91a00fc09d0019 0x4c41ce800d0966)) (q (w 0x2762b2800c805b 0x32064c6bd11e9 0x272072c5650ad6 0x392042c56b010a) (w 0x2760638607163e 0x155437582130059 0xda41b5872c81cf 0x2bc05a40e983fe))) (q (q (w 0x13443fe40af842e 0xacc1b740b5856a 0x692079c2dd05b6 0x17dc63640fb855a) (w 0x155448e800c8207 0x100c00041118c0e 0x4cc046400180ce 0x20403580710292)) (q (w 0x20f2035c1ed0892 0x78c5c14071957a 0x112400f80be811b 0xd4c5c0401f8306) (w 0x7c25a800c8227 0x7e0c181ed0892 0x5a08aca190275 0x5e2b589c70aca)))) (q (q (q (w 0x15ac2b28a1b1171 0x27c45c41178a1e 0x4544cb409f8c12 0x258a08cc2410d7a) (w 0x167a094ca97002e 0x305c3248d430052 0x1af409481188053 0x195c2f980288267)) (q (w 0x4ce07181328053 0x4cc54b855b12ad 0x2a5c63d413d81c6 0x4f42ad897a8297) (w 0x151448c41338266 0x556484813d921a 0x5764c6854512b5 0x4a634e80e30251))) (q (q (w 0x1e0a0aaca9702a9 0x1514019416984c2 0xab40e9856f02d2 0x17420c82f10596) (w 0x842019c05902ba 0xca0aec3f107ee 0x4a40aa8265152e 0x23fa019c4050266)) (q (w 0xcc08a412982f2 0x25a08ac0330482 0x25e0c284bf0102 0x1f419f813f0291) (w 0x2e005818f15c6 0x1f602980cb032d 0x8441f884a11501 0x5cc15680f70712))))) (q (q (q (q (w 0x263c09d807d0252 0x223c29e85491276 0x2544c185c90ade 0x1534436811712a2) (w 0x4544cb854512c2 0x245c04e898b12f6 0x258204ec0330266 0xc32047c545011e)) (q (w 0x1bf401d815d0e46 0x19c57580991502 0x26606980df0356 0x1b9c38f89d70339) (w 0x6ac49d898b061a 0x28fc56c82cc827f 0x26407a813f02ba 0x34c1be86a30d4e))) (q (q (w 0x6ac17c88ff01be 0x24ec4c7808f1306 0x2544033853d0a92 0x5cc2a28961022e) (w 0x4cc48b856f111e 0x2f401f8078811f 0xa9c00580cb0102 0x127c255884b031e)) (q (w 0x4ec2b2856b011e 0x254409989170ade 0x1534436809d022e 0x4544cb854512c2) (w 0x2c7a005c03312f6 0x262c30380e514a2 0x254400585d1007f 0x15144b0809d022e)))) (q (q (q (w 0x25ec48b8115132e 0x23fa005c1330066 0x962019c0930112 0x90203cc5530ab2) (w 0x245c563819300ae 0x52a02bc00b0266 0x3425d85870326 0x2c28a85590aa6)) (q (w 0x2a5c190400b80ae 0x4cc02b800b0113 0xcac19b872c8017 0x23e255857c80af) (w 0x1f44425817312a2 0x3dc4258b4f0e02 0x2c7c09d409392a2 0x31c5c0889b0c1e))) (q (q (w 0x26402687c08133 0x258408b8093031e 0x15bc447800b01c6 0x24e0948ac712f6) (w 0x24c4bd8119122d 0x228c00483e88127 0xd4c5128cc70246 0x4ea004c19f0cc2)) (q (w 0x2456340999116 0xec2144009922e 0x302c39684ab0d9a 0x3c452f8b0f0e56) (w 0x1d14391878b0512 0x6ac03386f90dfa 0x1f342be403b8bae 0x12ac52f8725013b)))))))) (q (q (q (q (q (w 0xa2404e8748817b 0x19c25580bd050a 0x37c07781ab02e6 0xa9c5398b80813b) (w 0xec575809d1096 0x260c17c88ff06fa 0x5cc06f80d3012a 0x244cb856f111e)) (q (w 0x24c49d898f0016 0x245c4bd8951158e 0x264bd81190482 0x156c00481170481) (w 0x2e13088808013 0x2a01dca970011 0xbc41bb856f01c6 0x136026827a8017))) (q (q (w 0x224004803b0015 0x1af44c6400b8012 0x5c07187dc8077 0x2e004800b152e) (w 0x2a5c005855b1639 0x28ec4b740098012 0x25ea00bc0090017 0x1ac68540898ac6)) (q (w 0x1f42b1897b1346 0x21b40c285691172 0x25bc1f98a6d01b6 0x24e2b889510012) (w 0x24f44d180971a15 0x21b4555807d0726 0x158c4bd852701b6 0x24c47f85691172)))) (q (q (q (w 0x25bc4c583f30ae2 0x24e0048951122e 0x294404bca7317f9 0x2406d886d03be) (w 0x24e1208093122e 0x22e40b28abb0271 0x21b40c285710ad2 0x15d4293837b01b6)) (q (w 0x24c07f88ff0012 0x24e004891712de 0x80c09a81270149 0x2760c2837b054e) (w 0x24e12080930111 0x8c06d809710d9 0x25e48b80c70126 0x8c04b80c31305))) (q (q (w 0x3fc04980e312c2 0x262c004896f11fe 0x6142368bda812f 0x38c4b08023018e) (w 0x25bc01080db10da 0x245c04b825b0012 0x5e448b40978126 0x29a205ec097014b)) (q (w 0x5fc030809d01da 0x80c1d3884b0c8e 0x2761bd8281054e 0x341c35b83d30339) (w 0xeb444d860f0cee 0x6ac2e5837b013a 0x21b40c280231306 0x25c049891701b6))))) (q (q (q (q (w 0xcec12080bd1316 0x90204bc097122e 0x24c04b897b072e 0xa6c4cb4093922e) (w 0x14c0698ccf17ea 0x2c0406f81cb03ae 0x24ec15681a91546 0xfcc049888f131e)) (q (w 0x245c063800912de 0x245c06d886d0252 0x1b7c0718c7312c2 0x262c10687b70eae) (w 0x25444b78093111e 0x152410840978012 0x274c2e2857d07de 0x13943aa8a750f9a))) (q (q (w 0x281c24f8a570e2e 0x24ec47f82ad144e 0x223c0b980f9131e 0x265c2d589510126) (w 0x31c004896f0042 0x245c0bc8097122e 0x1be4d6806e813b 0xdf45af80451305)) (q (w 0x1bc47f81df0c0e 0x1be437b83ed0e8a 0x2740338aeb1602 0x254404b8021132e) (w 0x5cc07c8917131e 0x244b78093111e 0x75c17a8100808b 0x41c20881a90bfe)))) (q (q (q (w 0x1bdc4cf89ad0d66 0x162c15680f90df2 0xb1c25486d8812f 0x13f42a485ed185e) (w 0x2954208804b12be 0x34c28581250d66 0x2760b980f9012e 0x151c2a4834d185d)) (q (w 0x3e428581250096 0x6bc535404b82e6 0x32141b58bf5066e 0x12c3db87570352) (w 0x34c04e87430f8a 0x260c00b80970a16 0xab407189610046 0x5cc07c898f1276))) (q (q (w 0x11420c8093111e 0x12e004896f1316 0x12e02580a511fd 0x187c12b8535029d) (w 0xdc16b8a731172 0x21b401186350c0e 0x11407180db12c2 0x12c0108917018e)) (w 0x1bc00912de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3813873897028517398260554615797128280716779561),(1,1491011),(2,9335083949320987803688),(3,121),(4,14429388853),(5,136353804157048),(6,14631420108),(7,1013398437380734992),(8,123709689569484),(9,127008694083624),(10,9798992004),(11,136347764326453),(12,13758759087),(13,51177306242105847302383458256748167174),(14,13826097311),(15,8043496574799511093288),(16,2072663),(17,15369674953),(18,9335079445721628975297),(19,6936718953624775114885),(20,9335174023509872910377),(21,125908041441320),(22,8449622215533712015400),(23,100609676443681),(24,16979255381),(25,1139547060267655288),(26,16711950549),(27,9150125545845831409704),(28,7896107239004271452201),(29,1135033556780458049),(30,76170812957718852141654057),(31,1117010918040862822),(32,9150598488138068394000),(33,123154966519841),(34,9150485846462619451445),(35,1116979577060073505),(36,123155906043937),(38,7121289985949594525841),(39,1071980420131061933),(43,14610384314609596538926),(44,2040039),(45,2150190460839210870385625299820553),(46,16711688264),(47,792724804889280552),(50,75264044950195159594098772),(52,9335174020763913715912),(53,61963351929511994406117416),(55,8377397775155182643883748484259871),(56,6004088462221775350787237956861960),(58,16846217424),(59,9150490359409638965264),(60,125909182636245),(61,8301741978034784763944),(62,74960964882003268631199753),(65,84633293776104745180381206),(66,16980303924),(67,936861435589664925),(68,136350113136736),(69,126458200121478),(70,127006882062376),(71,12986944727637813362705),(72,139104865665144),(73,1116980126815879221),(74,15369691349),(76,9150616503085595754616),(79,74961924243313238510051448),(80,139104932773974),(81,8301904132362797957277),(84,106115556941876),(85,262474421304599456975421800487),(86,138554371768461),(87,1031422182813835316),(88,6004316231099598000573751083728900),(89,139103321989173),(90,15237560097920403300371),(91,16980582614),(92,905329638645047431),(93,9150616450848994435111),(97,3800484172986658922518),(98,35737819144211),(100,1008906380478259254),(102,127008962437172),(103,15101182156),(107,1040455223276478654),(108,983009019209995691255138590738),(114,1761484),(115,1040457423103885352),(116,8032601757908981983470255819898884),(117,25389877416327517323706372),(120,10920927395334150545449),(121,6287809439765188794913876024213526),(125,11363757329598632009769),(126,463918593126694919),(129,1031448023216292013),(130,1950081180720349201),(131,1860034478551121951),(132,31435871780660140451487751),(133,959370086669647924),(134,8053940326),(135,31433842382079912250097672),(136,127008962781390),(137,1139516821348786321),(141,9039773895311985205405),(142,3800484190580992712726),(143,11363464595622852960301),(144,16710533160),(148,1116998818513469480),(149,118761551708212),(150,22951944259),(151,76473745600614878980382772),(152,125905154768936),(155,138555177050236),(157,136353871921272),(158,9298167925025503092800),(161,1531277205459083332),(162,869298092913451057),(163,8377397775155182643885397886017577),(171,127008694149313),(172,12953509940),(173,136902620020800),(175,16711606312),(176,62870046294222966287826996),(177,11964390762045099975159079520547422212),(178,106114751651997),(181,1139547060535492693),(203,1117002668415320073),(204,1117016416941842552),(205,9335079445721493610551),(208,16711852233),(210,11363757328498919055401),(212,11437373171306787676191),(216,107598382910851810972770309),(219,1098981675118133300),(220,12483698728),(221,1860043276791914527),(222,64080447601123426092638249),(223,16712114228),(224,125905692565556),(225,12281348136),(227,1026915284114505769),(228,12952436776),(232,136904298897591),(239,1040457422366900417),(246,11879456808),(249,1035927981061619753),(251,105565330513961),(252,123709488275508),(254,2072805),(256,8322211925),(257,12953534641),(259,16443416628),(260,31435650370187261385031688),(262,103372308125991633848950815),(267,16443547700),(268,1135037963283595461),(269,125908377247908),(270,12282388532),(271,7084346957107567919145),(272,136352328237097),(273,1121531562515243209),(275,1013428677374386333),(276,1098981124422737972),(278,6287809439765410196378456122703894),(281,15237573608719084118071),(283,391851654850535432),(285,12483674284),(288,136353669906485),(289,13134550210374361554989),(290,14905446623357811671084),(293,12819341489),(294,138552828133500),(295,3210048756537197240351),(301,136351656091689),(302,1116958684795822145),(306,16711688232),(307,14362001472),(310,15369674957),(312,1116993320955412532),(313,12550823988),(316,103916399468596),(317,869298093988085920),(319,103915527053364),(322,14610298719827592028177),(323,89464348029149190027550728),(324,1387177408666705956),(328,9150598488138068492316),(329,74961702391419966868160520),(330,7674638256168252833927),(334,105015240130715),(336,136903559659584),(337,136904567349449),(344,16711688244),(347,262474118076966323544475885574),(348,1116998818513469492),(354,16644751446),(357,9298113876332685008950),(361,1855597951952060448),(363,1135034114992636076),(367,1135043453593067585),(368,3800484190580992712759),(369,136903559790678),(372,138555176222816),(374,783720903834050612),(375,792724803009445925),(378,107599010100150317097590829),(379,16980041780),(386,10330568534581466963999),(388,123709353992393),(394,1013427027637182621),(396,846764701547470995),(399,1008923972664475713),(401,13134545706772720951337),(413,15503728823),(414,76169410960153049849495605),(416,693321382779867170224564674591),(417,125909249400884),(418,3837386685926659776550),(420,116556286443604),(421,71335072902910316207382673),(424,16980123821),(428,9187586551327100764232),(430,123709285892126),(433,14905446628856175190060),(438,3948067158065498464297),(441,106115691372716),(443,116560446799925),(444,1130507972356915223),(452,3800358072196891148295),(453,1121515618522071112),(461,73752998410183410258919596),(465,1013428677172764817),(469,1026874047126208553),(473,117659959279639),(474,108207678867607536974618697),(486,117112150016204),(487,30226134187202777844858884),(493,3837386685926659776553),(496,130855776682129),(498,1031444175731146949),(513,99135754568063921825587208),(515,106115557081140),(516,15237402456538739040278),(519,16711606324),(522,19647332212721736380235784),(527,117658347823127),(529,71939609054679745840807944),(537,12101951378110745747497),(540,3210062267336079253535),(548,7563957791726800871560),(553,15504023750),(561,137455665529022),(564,12101528030948740333609),(567,31133566511758590756855849),(578,8486511133003174191143),(581,71949455215093599784251209269962375176),(588,1139547059529613432),(589,16711983320),(619,257519336601526065335468851208),(624,1117015861279785025),(629,841831266642862133021472489478),(635,138005085618389),(644,9150598488138068787264),(645,153933775552517),(673,10330613578273650974737),(675,188023401275399),(697,136905573982409),(700,105563585945664),(717,12819292332),(720,3210116313280856645670),(731,67707225059972261620408361),(736,119688268305299409180672066),(749,10920936402533539455012),(753,10367534088020646502422),(756,2150190453584401461496005454520324),(770,201218077605934),(794,15503827137),(798,906280311418238056168472035369),(828,3467936037169352932579636176921313463501062175),(837,139103657705574),(839,1121522216464916676),(854,136905708183753),(856,16980476092),(857,3383639),(864,136901479456832),(870,1787965337157812228),(871,257522056942897136030431387656),(873,1823994134176776196),(874,1842008532686258180),(875,32644797613767974040477737),(877,123709555343393),(878,62870636653085369849487502),(879,3547445),(881,1769972931565568044),(883,16779108542),(889,118210385412126),(893,118210385682465),(895,3514649),(896,3547417),(899,138553767764175),(905,3252517),(913,3481897),(915,3547433),(919,136905574064341),(922,135255903707313),(924,2287643984012358369288),(930,3416373),(939,3547447),(944,138552894521374),(945,9298190405637694103591),(953,1261030437732663313),(955,139104932864213),(957,1261055727171272711),(960,11953868506667541897220),(966,3514697),(968,13208332683068297371689),(969,123709555335328),(983,105563720646689),(991,1135017063770292289),(992,12953575596),(997,255046176679795866753950859272),(998,3514721),(1005,7674633752569565028488),(1006,1135023660840157249),(1007,3481959),(1037,3121473),(1040,1032507282617047744532183425065),(1043,16980566252),(1070,468430991934283783),(1093,125907840344240),(1094,1787969188669833225),(1097,106115489849489),(1101,106115557081245),(1108,13208364209366676987945),(1109,15385147564608570695757),(1116,1117012568181407864),(1130,11437373174605322534943),(1150,227054990057510),(1166,130857253478605),(1177,1860034478551121942),(1184,7379517371482253041727),(1206,11363649245956354228265),(1226,105015844151461),(1231,3416421),(1233,391851652635869192),(1234,257517825333530544712203034632),(1238,3383607),(1245,154487222870038),(1247,188022327238678),(1257,188022327394335),(1260,1139528367697477686),(1262,1121512867729408064),(1266,16980541628),(1267,11437373174605322559519),(1269,7010555477762455625873),(1274,16980582616),(1275,136905708282069),(1279,1035951067986968641),(1280,222655534047238),(1281,13208364209366677250121),(1284,3416405),(1285,3800421132486070943752),(1286,1261048032200409105),(1289,222656809418758),(1292,16980287693),(1293,118761551667401),(1298,16980418748),(1300,139104663568468),(1310,125907840344228),(1311,13134568225872583925796),(1313,1026943868732211265),(1320,15503728817),(1321,10330613560680525324305),(1322,3383655),(1323,216058464477190),(1327,89464237222577361335427080),(1333,1387141674270367780),(1334,463918595274367017),(1336,3210116308882340233238),(1337,1026926830597570717),(1338,3514711),(1339,262474421489161483201370275844),(1347,954868682508214356),(1349,864791192402665526),(1353,15973613741),(1354,7674633752569565028492),(1355,16711868629),(1358,11363649245956488470569),(1360,6937173413731375992851509940633687),(1361,391851654179627046),(1366,1099002018566676690),(1367,31434469602905265436540945),(1377,137455463686303),(1378,16712106200),(1379,136349911810101),(1381,4501446954581060010003),(1397,1261048030589878294),(1408,436896997308620808),(1409,10921215611965601529864),(1411,1040457422366949576),(1412,89464237222577360865640456),(1416,1013428677374091409),(1417,1099004218328064201),(1419,1261038134314115080),(1423,15973589168),(1424,2398324448454615752712),(1429,13208945174268498165830),(1434,109960826789897),(1437,841862098273161452778913701970),(1440,136904567431383),(1442,267426484283635815526437519368),(1443,15237474523478155927583),(1444,1013428676904648840),(1446,123709555318944),(1455,1071983718196297894),(1467,13208332683068834390054),(1471,123708548448431),(1472,869299194304897169),(1473,15503769766),(1475,9298059818841827450941),(1477,12618036865013211799574),(1478,11437373174605322436639),(1484,13691510880),(1486,7563957791725995540620),(1492,136905573966025),(1500,106115690315806),(1506,1135034114992898252),(1508,108202698242201285109932073),(1509,108202698242202934377373737),(1510,107599010100150317097787460),(1513,227054990114871),(1517,869298093987987615),(1518,14905446628856040955950),(1519,1396151622304153631),(1525,906280311455140562511805857838),(1529,16980418724),(1530,421967749342159459622661963987299036446724),(1534,869298093987979421),(1535,215511728767022),(1536,12027736547755672788998),(1544,170979897286678),(1546,3099395317541934088198),(1551,15235457220),(1556,1261055728781877256),(1573,1540278907021221919),(1586,33249297426094277419122710),(1590,129757473218736),(1591,136354543009912),(1593,3800466176181677662239),(1597,14228357173),(1602,1396163717401862197),(1608,13208337187768711503919),(1615,123709554950289),(1628,11437445230550092947487),(1635,139104060186781),(1642,136905574064329),(1647,1400686560898859058),(1649,112163072237632),(1660,136349911810133),(1662,123155772080213),(1667,136353133355128),(1672,139104731693249),(1674,136354542321694),(1678,1139547607807819828),(1679,1261061224729329681),(1686,139100905988253),(1688,9187455929888497270838),(1700,1130507972356915350),(1703,9150454358652784410640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x44c3ec81051095 0xd442f58373147e 0x17b460a404b998e 0x1acc1918a3f0a8e) (w 0x6ac37c86f7133e 0x188c13e889a812f 0x2b41b982a71702 0x63c06080bf00fe)) (q (w 0x14c42584c5054e 0x265c04b81250ee6 0x34c06d886d0096 0x260c06181ab11fe) (w 0x262c07189610046 0x223c0b980f9122e 0x1064004896f0126 0xda022c037008a))) (q (q (w 0x245c022833b04b6 0x31bc03e8292806f 0x36c436895107e6 0xdc4bd800912de) (w 0x6a45fa4045922e 0x267c06f80d305ea 0x75c2c585c90eae 0x2a8c4c187b70f62)) (q (w 0x24ec637826d041a 0x25441f982ad131e 0xcc4cb800912de 0x25ec049888f122e) (w 0xe8c637404b806e 0x5bc425804b0a4a 0x223c06d886d008a 0x2401b897b0126)))) (q (q (q (w 0x4c48b898b0252 0x4e48b803712f6 0x6445c404584b6 0xdf42aa855f0146) (w 0x245c02280db10da 0x1dca00cc03712f6 0xa9c42581bb0dee 0x3e448b898b0032)) (q (w 0x244b78093111e 0xada009c01312a2 0x2c2407883f5034a 0x1c8c1448501137e) (w 0x1bdc37e87450d66 0x1160d580670df2 0x245c0098a510031 0x21b418a82408027))) (q (q (w 0x245c01b897b01b6 0x2404840138026 0x2a00cc01305be 0x24009897b0d7a) (w 0xde69689e48017 0x23fa025c5630015 0x26b44c589e7011a 0x268c37b83ed07e6)) (q (w 0x223c02380f91852 0x244a8896f0096 0x114c4c1407d8026 0xfb41f9898b008a) (w 0x3e418284391346 0x1f4025888f008e 0x2544009896f131e 0x31ba009c0170012))))) (q (q (q (q (w 0x7b456381910892 0x4c029819700ce 0xd2a005c9510016 0x6644bd40138bea) (w 0x38c4b08019002f 0x18d4683400b8016 0x1160b28bda8033 0xde2738a29006d)) (q (w 0x1fc36e8295014d 0x297c410871e8097 0x265c019891680fb 0x16407f88f88067) (w 0x236050897080ff 0x16448882f111f1 0x147c24d89588127 0x24132890a813b))) (q (q (w 0x27dc18f40a18016 0x255404680a10cd6 0xa82050c00b0012 0x1a3a051c00b0012) (w 0x15c400683e5183e 0x1af405140a58ad2 0x29e004800b011a 0x23ca05ec2d103ed)) (q (w 0x28c1ca80bd03a2 0x2c4aa80a712ca 0x28607180a10012 0x164004868b1319) (w 0x2dc48040a38016 0x2462053c00b0012 0x9940058009016e 0x99400540bd8016)))) (q (q (q (w 0x2c00480b6817f 0x18c00f88368183 0x3fc50540c380a6 0x1ac67140c78142) (w 0x31c0b3817f106e 0x36c42c85690186 0x30e00580591222 0x15c53581ed05dd)) (q (w 0x72c0eb86df106e 0x1edc0298063111a 0x21e44e98b011546 0x23a41f980d30186) (w 0x2fc48689111226 0x28402c815f0006 0x242202bc0bd0016 0x15c02e89070342))) (q (q (w 0xd448440578016 0x38c0058057017e 0x18c00f884c80af 0x3fc2b489a300a6) (w 0x93c44840bd87e6 0xba44378181017a 0x28c06d83f30182 0x28e02b80a10016)) (q (w 0x2b12034c06912c5 0x2f6005865b0716 0x28c05e80b712c5 0x15a051c00b0012) (w 0x75c14740bd8d7a 0xe7c506801b16ee 0x1dac37b87430fbe 0xd8c64284090ea6)))))) (q (q (q (q (q (w 0xab41c483f301fe 0x18c00f88428037 0x7e2b489a300a6 0x1dac164823f073d) (w 0xd9c3a789ad0e8a 0x6c00f888517be 0xe2452b86d30e6e 0x34c06f80ff055a)) (q (w 0xfcc06d886512ee 0x3430683e0803f 0x10c2b481ed00d6 0x219400f81670092) (w 0xc06d80bd12ea 0xcc400580590142 0x1af44a3401f80ae 0x2c00f866b0d5a))) (q (q (w 0x1f744ab401f80ae 0x15c051869d003e 0x23d435e80a7003f 0x27da00fc057003e) (w 0x66c2f98005104e 0x1620c800b0012 0xe7a021c0350015 0x10243b58743023e)) (q (w 0x18c1b3835c80c7 0x295c36987370036 0xab41c480df01a6 0xfcc4ae833101fe) (w 0x6c0b8835c8037 0x14174804312b6 0x2c02c800300ae 0x16050801f0aea)))) (q (q (q (w 0x2c00480b7026d 0x144045401b803e 0x14c140844300be 0x29ac614839f0346) (w 0x26b43a286ff0ed6 0x2f7c1b3874f0eaa 0x16400485631102 0x15c19880a1055a)) (q (w 0x250c260800b0a3e 0x7c002801b0086 0x250c28f84c10db6 0x7c00580050086) (w 0x1402188f0800b 0x38c005815f003e 0x6e1a88028800b 0x1644ba80b31221))) (q (q (w 0x6c012401f8016 0x23a447a89d90a36 0x2c004801f14da 0x20d200dc0050142) (w 0x158c43b816f193e 0x7da00fc1670a36 0xe540fb402580ba 0x14632d8d108087)) (q (w 0x68c4bf821b0019 0xa2454e85710ad2 0x1bc0a3822d1112 0x1bdc3a289ad01f6) (w 0x1fc4c380050df2 0x16447c82ad0142 0x2045ce40578016 0x15a444d800d0136))))) (q (q (q (q (w 0xa9c4448bfd0ae2 0x2bac423816702e6 0x36c43480570a86 0x38c4ad8051007a) (w 0x244433588f900fe 0x284002800b00b2 0x1140b28a7280a3 0x21dc06d8857030a)) (q (w 0x2840028a6d18e6 0x1e3453a800080bf 0x118a000c5d10fc2 0x18e3248589076a) (w 0x1ae00683e50d1d 0xc000806300be 0x3423588fb0ba2 0x21dc2b88bb90ad2))) (q (q (w 0x2840028a6d18e6 0x29b447483770016 0x14600280a100a2 0x64c2b18c9f0105) (w 0x256c43480570a36 0x1fc4ba80e301b6 0x6c01e84191222 0x2c02c80a100a2)) (q (w 0x158c1d9401b800a 0x23d400f80579416 0x14400d8a6d06ee 0x19c050800b0012) (w 0x1af401e401b800a 0x14021801a80a3 0x6e002800b004a 0x2c00d82d10125)))) (q (q (q (w 0x10e356894a804b 0x2c358835b0051 0xbc400540298be6 0x27dc493405f8036) (w 0x18e005801b0ce2 0x1be06980970249 0x243a03fc02306b1 0x20e1788879014a)) (q (w 0x181435b83790411 0x11ac0008a030c06 0x15a41c78571001a 0x295c3f782f110f2) (w 0x1f2c0e581cf03aa 0x277403386710106 0x31cc2e8800b0036 0x1b040508005004a))) (q (q (w 0x240a000c01b0016 0x96005801b05e2 0x282c0b38c9f0f5d 0x146c2b1887901f2) (w 0x4049805f121a 0x28403389dd004a 0x2c00d82d1000a 0x241c35689088003)) (q (w 0x6c338800100ba 0xea000c0e30016 0x256c06d8869006e 0x400d800b00b2) (w 0xee0fe886e804b 0xec01480a51121 0x219a014c00b000a 0x6c0148985006e))))))) (q (q (q (q (q (q (w 0x9435e8c7301b6 0x1a405080050002 0x400580090d7a 0x25b2014c5750832) (w 0x1c9c36f82870bd2 0x1f8c2018bea8077 0x1fe45ee803b0f1e 0x75406f86d50da6)) (q (w 0x1f2c1b680d3039e 0x403380290b16 0x941f980050ba2 0x1acc09640298142) (w 0xa41d884690f0e 0x9600280a1004a 0x1644ad89f712e9 0x94005801b0ce2))) (q (q (w 0x3b424587e28053 0x68c3018c650b62 0x19442c4821b0d6e 0x15c4035800d0c92) (w 0xd4442838f0ad2 0x158c443405f8ce2 0xfcc2e8805f12e6 0x1400d80670052)) (q (w 0x8dc00580250142 0xfcc00280670002 0x255a02fc0a10052 0x1a6012805f0ac6) (w 0x17c03482371101 0xfcc00280670002 0x1ada02fc0a10052 0xec6a487e31656)))) (q (q (q (w 0x174450580df01da 0x72c1f9836d0b16 0x1a619880670f96 0xec043878f0865) (w 0x17441ca80df067a 0xfcc1b680670f96 0x210c43284bf0102 0x1a40b3817d0ac6)) (q (w 0x3450c82e90662 0x19c41c785690ae2 0x6c004859100ca 0xa402f80db0832) (w 0x2840028001004a 0x3c64f403b8016 0xcc403e828d105a 0x213c28d803705d2))) (q (q (w 0x19c000801b110a 0xec11b800b000a 0x17c2c880db00ca 0x400d800b0012) (w 0x174401280670832 0x28401483f3000a 0x3c031891e801f 0x256a007c0e3004a)) (q (w 0x1efa012c0590086 0x1ab406d885f006e 0x400d8671001e 0x1af412640298016) (w 0x400480290182 0x3c35683588053 0xa4005801b0ce2 0x5c407c806e806f))))) (q (q (q (q (w 0x184588883e8077 0x158c4408c7b0076 0x130404e89f5049a 0xdc4a189570a3e) (w 0x28400480250052 0x2c00d8671000a 0x6071800f0002 0x165a68793019d)) (q (w 0x42000c0070001 0x157c58340098976 0x3e51e800c8017 0x14643838a1b0019) (w 0x442008c0230aaa 0x40e4401b8abe 0xde00081208053 0x2140038a97132d))) (q (q (w 0x265c048803b8002 0x29b44c54043800e 0x18e01b804280bf 0x8c4a9840f0079) (w 0xec021808d00b2 0x2da01ec00100c6 0xee01e80430076 0xf615581a30215)) (q (w 0x912005c00b1315 0x10e16e82d9039a 0x245a031c6bd0075 0x1c4bd80630392) (w 0x18c4bd40698002 0x1be014891680d7 0x1a4098821b18dd 0x262a034c001000e)))) (q (q (q (w 0x135427e401b8036 0x3fc16880030d9a 0x1c0fc806a80fb 0xf42ed406b8002) (w 0x1bf44d6872305b6 0x49400081d30dee 0x15bc44780f702e6 0x2a40fc897b00ce)) (q (w 0x245c01f800110da 0x8c4a8806900d6 0xfc45ff403d800e 0x8fc5e485b30dc6) (w 0x1c8c16d85db0c62 0xdac1b489ad14aa 0x1ce408786f70dfa 0x15bc44780f7162e))) (q (q (w 0xf40bd8067131e 0x8c4a885d103a6 0x27a01ec069000e 0x25bc01e898b0aca) (w 0x2ab44bd403d800e 0x85c4b784d9007a 0x88201ec001000e 0x262c27c82d103be)) (q (w 0x2544034803d14da 0x138201ec0070046 0xec003896f00f2 0xf400388ff04e2) (w 0x19c149403f8002 0x254401f83f300d2 0xbc066898b0046 0x18c4bd803d11fe)))))) (q (q (q (q (q (w 0x56201fc001000e 0xfc13840698002 0x4003803d11fe 0x259201fc49b007b) (w 0xf401f851b00c6 0x254133403f812a 0xac4486403f807e 0x48401e40638002)) (q (w 0x4095406b8002 0x29b435e807e80f3 0xfc035866b0076 0xec01a89ff007a) (w 0x32203fc03d00b2 0xf403f803b006a 0x29b41588910806b 0x164011815b00d6))) (q (q (w 0xd401f8001007a 0x8c15888e88047 0x8e000803d006a 0x4011840f0079) (w 0xd6000840e8047 0x41a18651015d 0x40c181608077 0x265c042896e807b)) (q (w 0x245c01fc6bd0402 0x401189610052 0x8c01f896080d7 0x265a01fc001000e) (w 0x8c4b08545144a 0x212c449888e80ff 0x2c0a041c17f02e6 0x4ec37e8a3d0e46)))) (q (q (q (w 0xa9c425806114a6 0x223c04c80bb0502 0x2e0442540878ade 0x1bdc01d8d1f0f82) (w 0x21c4b780ff1266 0x21e00080a90176 0x1f445c0808f1095 0x2bac39c870106c2)) (q (w 0x20c2b7888f01ee 0x44a880670152 0x25bc0ef805e8107 0x2ec04389510106) (w 0xfc48b80a900fe 0x400388ff00d6 0x1c011896119f2 0x762b8801c807f))) (q (q (w 0x17e00082171626 0x1ae01181fd12c5 0x1ac10082a30119 0x4bc5f9406b807e) (w 0x4011896300ff 0x404289528107 0x1d8c5908760810f 0xdc0438067010a)) (q (w 0x20c100808d0302 0x347448c40838002 0x20e00082b10106 0x1ac041807f1201) (w 0x1ae000803f0046 0x2b0a03fc023150d 0x402f82ed0c92 0x50c1e7857c80bf))))) (q (q (q (q (w 0x1e9c3e280e101aa 0x21e40b9810701fa 0x15e4335803b00be 0xdc0e982a31216) (w 0x1fc2a286bd1222 0x106402e80590b22 0xfc20c805d1516 0x4158403b80d6)) (q (w 0x4090803e80ff 0x8fc38980e88107 0x26b439185db0162 0x43c37b86fd01c2) (w 0x74c03380f715d6 0x1bec37980010ba2 0x24440418a6d1216 0x1af40ad89091226))) (q (q (w 0x1fc03580590b22 0x2a2c011803f0076 0xee01f806b00fe 0x5201fc2010119) (w 0x258200ac06d00e6 0x40db406b800e 0x1ce00081be80db 0x85a041c001040d)) (q (w 0x410e40878002 0x23600082728117 0x702047c00104f1 0x413f40918002) (w 0x25600084068127 0x3aa04bc0010571 0x41d540998002 0x27600082f68137)))) (q (q (q (w 0x2a204fc0010199 0x411440a18002 0x29600081308147 0x70a017c001005d) (w 0x401640a78002 0x2160008084805b 0x39a054c001015d 0x1c4bd40018002)) (q (w 0x22140248b20815f 0x251c033856f0163 0x243401b81d30ae6 0x1644ba808700fe) (w 0x2ce01d800712f6 0x15c42b48091001d 0x19ac1b3888500be 0x74c536894714e2))) (q (q (w 0x25d406e8865006e 0xec4ab80ff00b2 0x2cc4b280630046 0x3e01d800712f6) (w 0x28c0dc85650059 0x258467c80a5010e 0x3c5a08023000e 0x223c0238b2080bf)) (q (w 0x2d04110805e8123 0x255202fc395001e 0x58c1cf40b3837a 0x35437f876b024a) (w 0x2ac3aa89ad01c2 0x18b4350868d05b2 0x8ea05ec1d906ce 0x130401581b916fe)))))))) (q (q (q (q (q (q (q (w 0x258406e82910146 0x2940118087006e 0x7b42aa802c8057 0x1edc3808a0d1096) (w 0x1334000898b1716 0x25844b7895101fe 0x6011802b006e 0x29c4015c3671a29)) (q (w 0x25844b780ff0176 0x21c66a80010046 0x2544536800a805b 0x1054441400b92de) (w 0x158c4418367083e 0x25144b4806703a6 0x304465c408780b2 0x29b42b1887f1282))) (q (q (w 0x28e07f80230166 0x252c2b184391111 0x2c02c80870146 0x17c0038001005a) (w 0x1c0374001801e 0x17e2ad800e805b 0x1be4b78a6d12a1 0x21e48880590a11)) (q (w 0x19ac536822302b5 0x99c0118509006e 0x29614f81028147 0x1043b988fd0ded) (w 0x33e407f80a11702 0x2943e08d1512c2 0x74c536805d12a2 0x3c00380a30052)))) (q (q (q (w 0x8c02f800104ce 0x106402e801a8147 0xa403f800a8037 0x1c05180870036) (w 0x3c011800100be 0xecc2f183048003 0x13342b188f310ee 0x1fc4798d3111d2)) (q (w 0x2d0401b849b11f2 0x23d400388ff00b2 0xec011800111e2 0x242403f89608003) (w 0x93401f84988017 0x6e171896e801f 0x3a014c0a70001 0xd44b0403b800e))) (q (q (w 0x4011805f800e 0x1c0b58996810f 0x21e00384e1010e 0x404580a919f1) (w 0x2962ad80868147 0x29605280350001 0x2a6003888b18dd 0x2474009860f043d)) (q (w 0x1c260802918de 0x178c1a040138152 0x4a054c0f912a2 0x25ec67c80a90146) (w 0x1334003898b0d7a 0x8c035803b058a 0x2941ca8001013e 0x4e00080350052))))) (q (q (q (q (w 0x1c4478563010d 0x4e00080350026 0x1c011c069122d 0x401a80130002) (w 0x4e121828e8003 0x71a014c0010135 0x1c4c14027804e 0x282445584ea8077)) (q (w 0x4013806c810f 0x80c14f808d026a 0x2840c6811b075a 0x2364dd8124804f) (w 0x15604680551425 0x164536807f1221 0x28e3518b44813f 0x7201dc0010075))) (q (q (w 0x2144cb401d9432 0x265c010800712de 0x29635e8085800e 0x1e4184855f0799) (w 0x156c05740798a32 0x2a6003896f014a 0x1c04286bd002d 0x1684565805a802f)) (q (w 0xd9c0a9898f0122 0x16bc0d88a7680b7 0x1db420480b5133e 0x162c145839f0ed6) (w 0xacc66f88d4816b 0x16c05a80bb8156 0x150434f854f0d46 0x133407f858b0d4e)))) (q (q (q (w 0x16e4c7836702e2 0x14c1f68a091675 0x2e3404885a10e9e 0x2461b38153099a) (w 0x2ae19483330155 0xa2c354881b073d 0x2f405580bb0bde 0x3fc2c5805b0122)) (q (w 0xd9c0b884cd0832 0x1ac052897b0982 0x2144c788ff002e 0x2a400380030076) (w 0x1ec0568c6c80b7 0x16c425807703da 0x1ac06e886d0d3a 0x2944bd8085002e))) (q (q (w 0x25ec68a8001000e 0x26200bc007014a 0x4a02dc141018a 0xcd4500839f0e76) (w 0x142c506805b10da 0x10243b586f70fa6 0x162c001817106ce 0x3fc08e885d010a)) (q (w 0x2a41f9834503ae 0xec00b89510b92 0x222009c00711fe 0x1c009888f04ba) (w 0x2e0a009c0a70152 0x2c7c5e2401787da 0x430385550012 0x1de12e80a880b7)))))) (q (q (q (q (q (w 0x11c0cb83670845 0x181c2b181ed111e 0x23fc010801100b6 0x25ec05480131316) (w 0x532008c007014a 0x65c14e8b490b02 0x108c35b808f00a6 0x1d40dc81ed015a)) (q (w 0x2a4c30e8219008e 0x1554004805b0056 0x37443686070ac6 0x25ec00883490932) (w 0x19cc05484f9014a 0x4c00388ff1316 0xb401b80a70002 0x32440794011806e))) (q (q (w 0x4e00881d305ba 0xae05081850089 0x5626280150079 0xb6008828d155d) (w 0x224c0c487db0129 0xa60148010806f 0xf601481a104b9 0x212c0c782a70099)) (q (w 0x11600880a10a86 0x274c0e580171315 0x5e35988fd168e 0xac44780450dee) (w 0xb5a015c0110342 0x2d1c3e940458002 0x69c022898b147e 0x260c34e823d0bde)))) (q (q (q (w 0x2f32022c0010022 0x1e0424384ad0b96 0x13f42be862f1802 0x267c53a87cd13a6) (w 0x114074874f0eaa 0x212c15380ff131e 0x400889830f42 0x11401b888e808b)) (q (w 0x1df43c286c30a9a 0x131406c86d51052 0x212c0688a0100a6 0x150c3bd850b024a) (w 0xac436817b01fe 0xae00881a1122e 0x1b5a00bc0170021 0x162c00982430bde))) (q (q (w 0x223c00c898b0b96 0x29540108997002e 0x1be437b899f135a 0x3fc01e89170056) (w 0x260c4c780290006 0x23fc00080110342 0x25ea009c0070342 0x1c009802b9752)) (q (w 0x2744cb40138106 0x4c00386bd0342 0x8e0d08022806f 0x1c01180370055) (w 0x26a009c0830026 0x8600080110042 0x25444a3815b0f7e 0x1e4009c013000e))))) (q (q (q (q (w 0x4459a80708047 0x181450087f68057 0x217c5c3839f0506 0x1e441fe802b0322) (w 0x1f7c3b58bcb1152 0x2e343a989ad0e46 0x246c43f894102e2 0x252447781d30b96)) (q (w 0x20f2015c0010022 0x14015818b005a 0x74c2ad894501fe 0x146c3bb80250b96) (w 0x252400389510cd6 0x4401188ef0026 0x1c4a840058002 0x8c002815b0027))) (q (q (w 0x1401a8012800b 0x2dc3ee40058046 0x242428f895700d6 0x1cc02e8ac50ae6) (w 0x16002806b1286 0x26c03b805900a1 0x4400080050027 0x2c402c84848047)) (q (w 0x8c012c8f512f6 0x8e008800500ce 0x19c01180210049 0x860088005000e) (w 0x4e00880010025 0x2a5c4ba8a6d12c9 0x4c47a897b00b2 0x140038021003a)))) (q (q (q (w 0xd44bd40138022 0x7401a8076803b 0x2d7a009c013000e 0x41c5e981cb06c2) (w 0x181c09283ed0dee 0x223c4c581731602 0x13e41d988ff00de 0x27c008401d8022)) (q (w 0x21dc63988f88043 0x7400880590042 0x86008841900ce 0x262c1c184f70dcd) (w 0x23fc03789170a4e 0x4401484f90106 0x23a453689108047 0x16403f80258022))) (q (q (w 0x106401480210046 0x18c4bd4021800e 0x4c00280070042 0x1a401a89168043) (w 0x4c0108023800e 0x44536809a8027 0x8600383490002 0x194014c4f90135)) (q (w 0x1ac4ab802111e2 0x400284190026 0x5c459040138022 0x8600881d300ce) (w 0x6c01085631105 0x223a00dc55b11e6 0x20c39780110872 0x15c47c40218ac6))))))) (q (q (q (q (q (q (w 0x8447f8059003e 0x19c003855b0036 0x156c059401b8022 0x6c003834911e2) (w 0x4400980050832 0x7e140804e8037 0x19c4c583f30525 0xe6a010c011006a)) (q (w 0x72c0f4810f003e 0x34324864b1542 0x181c045855f0dce 0x1b2006c0110aaa) (w 0x31bc02789950496 0x1acc00683870b36 0x223c07c8c290dee 0x25bc01086070ac6))) (q (q (w 0x1c4c185d70ab6 0x140338083006a 0x6c017808b0026 0x6c02f80010022) (w 0x23fc037898a801b 0x4420c802500fe 0x1f042fe8c6e8037 0x1cd400480d70c46)) (q (w 0x19cc3038555122e 0x99c003801b00b2 0x1c00540098ab6 0x3400980050012) (w 0x2ba002c00d0046 0x2600880010136 0x24a005c4e70009 0x360408319152a)))) (q (q (q (w 0x25ec48b825d0011 0x60c0064013800e 0x156c009400d802a 0x54414c8092802b) (w 0x7e11080108037 0xf6c65c83f90cf1 0x8600880050b96 0x644040801b0891)) (q (w 0x23402980610082 0x158c44780f918de 0x2c162802f000e 0x4c67c80050022) (w 0x1c48b801f002a 0x26c4a34013800a 0x2c200ac0010022 0x19c4ba88f503a6))) (q (q (w 0x15bc00080110136 0x1cc2b9801500b2 0x56009803509f2 0x400a80291219) (w 0xfa00ac55b0022 0x1400980151486 0xd9c010401b8002 0x7e4bb8049110a)) (q (w 0x32011ccfd0009 0xb45cc88430972 0x259401180ff003e 0xfc2e581d30d7a) (w 0xd4001801b002a 0x27fc00280110026 0x4c00a803f00b2 0xfc01a80c9000a))))) (q (q (q (q (w 0x7e0028013002a 0x6c01c86bd0b6d 0x7c0098015007e 0x1644ff80050022) (w 0x140098015007e 0x23bc165846e8037 0xd447b88f511e6 0x4c00a803f0d3a)) (q (w 0x44002801b003e 0x1644ff80010016 0x140098015007e 0x1f7c3fb863c8037) (w 0x843d9805506d6 0xfe407f8c4b02e6 0x1400885cb07b6 0xa14070807c803f))) (q (q (w 0x1bdc08786b30466 0x13342a1806102fe 0x8e002801101fe 0x20dc262800d19c5) (w 0x15e400f88790046 0xd4474885d03a6 0x162c2e589131206 0x4f42378907121a)) (q (w 0x2444487803f0d3a 0x54485801300b2 0x400880050036 0x259c66a8038801b) (w 0x34009801500e6 0x6e00080050022 0x25fc5368cd51291 0x34009807300b2)))) (q (q (q (w 0x9600880010036 0x34009807319a9 0xae17080048053 0x21fc4a081710041) (w 0x34014894d0ac6 0x9401582d10006 0x4c00a803f0036 0xd8c021400d800a)) (q (w 0x21c3a7871f050e 0xfd436986cd0b82 0x269406a80e107de 0xfc1e285d700ce) (w 0xb440018015099a 0x3fc33f810d004a 0x4400d8013001a 0xa44a54021800a))) (q (q (w 0x4c02c800d0042 0x4c01a88f6801b 0x28a010c001001a 0x11bc1f983c500ce) (w 0x172c0098015007e 0x4400d80210b16 0xd4477401b800a 0x4c00680290036)) (q (w 0x6c01a88f88037 0x360098059001a 0x243c0158029120d 0x242c00980591222) (w 0x560008015001a 0x3400a803511d1 0x4e1ca800d8026 0x1c4b7855b0011)))))) (q (q (q (q (w 0x56006841900ba 0xa9c0f989eb0129 0x212c05c83831126 0xc00f8023111e) (w 0x263c0e985ab05a2 0x172c0848201000e 0x5401d858b099a 0x44006841900ba)) (q (w 0x89c006401b800a 0xe04383804a803f 0x13041538b8104f6 0x3400080a10326) (w 0x43c0a287388003 0x4020806102de 0xec2e581d3111e 0x5407f803109f2))) (q (q (w 0x6c4bd80a10326 0x3420c805d000e 0x6002800b0022 0x25ec0008383004d) (w 0x106402e80070036 0xa42000c011001a 0x6c4bd800101ba 0x174003801509f2)) (q (w 0x14005800d0832 0x3c2a282d28003 0x243128173002e 0x181c44780e512f6) (w 0x6431a815714a2 0x17400080071316 0x3400580050832 0x3e03f800c8003)))) (q (q (q (w 0x2842558d4f0039 0x1334436854509ae 0x175c03380dd0402 0x25444bd8009078a) (w 0x1c00082d10076 0x1fc0088005001a 0x562ad8009801a 0x1704367849f003d)) (q (w 0x3841f783f50d9a 0x13344d28cf901aa 0xf1400a82c50a4a 0x25444c785d700ce) (w 0xc01d80070066 0x2c004800105a2 0x3c0098011000a 0x3400380968003))) (w 0xf0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h111 h116 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,Z999,Z1788,Z2804⟩,⟨⟨Z288,Z3970,Z288,Z288⟩,Z1182,(R u101 Z1941 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z524,Z4063,Z524,Z524⟩,(R u92 (R Z1444 u76 76) 92),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3439⟩,⟨⟨(R u12 Z796 12),Z4143,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u127 Z1588 127),(R u111 Z2468 111),Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1044 21),Z1837,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z343,Z3995,Z343,Z343⟩,(R u120 Z1224 120),Z2016,(R u64 Z3162 64)⟩,⟨⟨(R u12 Z570 12),Z4082,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u85 Z1493 85),(R Z2271 u76 76),Z3510⟩,⟨(R u21 (R u1 Z849 1) 21),(R u92 Z1633 92),(R Z2589 u116 116),Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R Z1868 u116 116),(R u121 Z2935 121)⟩,⟨⟨Z405,Z4025,Z405,Z405⟩,(R u121 Z1277 121),(R u120 Z2054 120),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,Z1530,Z2335,Z3560⟩,⟨Z927,Z1712,(R Z2644 u116 116),Z3746⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3950,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1133 21),(R u101 Z1895 101),(R u121 Z2978 121)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z4043,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R u92 Z1369 92),(R u121 Z2106 121),Z3341⟩,⟨⟨(R u111 Z763 111),Z4121,(R u111 Z763 111),(R u111 Z763 111)⟩,Z1553,(R u111 Z2417 111),Z3606⟩,⟨Z969,Z1756,(R u37 (R u21 Z2720 21) 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1012,Z1799,(R u120 Z2838 120)⟩,⟨⟨(R Z296 u69 69),Z3974,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,(R u37 Z1961 37),Z3105⟩,⟨⟨Z532,Z4068,Z532,Z532⟩,(R u21 Z1449 21),(R u111 Z2203 111),Z3462⟩,⟨⟨Z811,Z4149,Z811,Z811⟩,(R u127 Z1595 127),Z2488,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3891,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),(R Z1843 u44 44),(R u57 Z2923 57)⟩,⟨⟨Z359,Z4003,Z359,Z359⟩,Z1229,Z2026,(R Z3183 u58 58)⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,Z1504,Z2276,Z3517⟩,⟨Z897,(R u92 Z1644 92),(R Z2593 u116 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3913,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u37 Z1874 37),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z417 1),Z4029,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1310 u28 28) u58 58),Z2059,Z3318⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4106,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z1537,Z2343,Z3569⟩,⟨(R Z934 u81 81),Z1729,Z2650,Z3760⟩⟩,⟨⟨⟨Z164,Z3954,Z164,Z164⟩,(R u21 Z1143 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2982 121)⟩,⟨⟨(R u10 Z479 10),Z4050,(R u10 Z479 10),(R u10 Z479 10)⟩,(R u92 Z1421 92),(R u10 Z2135 10),Z3375⟩,⟨⟨(R u12 Z778 12),Z4126,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1565,(R u127 (R u111 Z2424 111) 127),Z3613⟩,⟨Z980,Z1761,(R u101 (R u85 Z2746 85) 101),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1016,Z1810,(R u120 Z2842 120)⟩,⟨⟨Z318,Z3979,Z318,Z318⟩,(R Z1206 u56 56),(R u101 Z1985 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,(R u85 Z1475 85),Z2252,Z3488⟩,⟨⟨Z818,Z4157,Z818,Z818⟩,(R u127 Z1599 127),Z2541,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3900,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),Z1849,(R u57 Z2927 57)⟩,⟨⟨Z375,Z4017,Z375,Z375⟩,(R u57 Z1245 57),(R u120 Z2043 120),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4090,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1513,(R u111 (R u101 Z2313 101) 111),Z3524⟩,⟨Z902,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3941,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u37 Z1882 37),(R u121 Z2943 121)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4035,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,Z1341,(R u57 Z2074 57),Z3323⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4111,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z1541,Z2354,Z3575⟩,⟨Z944,Z1737,Z2657,Z3764⟩⟩,⟨⟨⟨Z179,Z3961,Z179,Z179⟩,(R u85 Z1159 85),(R u37 Z1910 37),(R u121 Z3029 121)⟩,⟨⟨(R u12 Z515 12),Z4054,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u92 Z1427 92),(R (R Z2166 u74 74) u110 110),Z3399⟩,⟨⟨(R u12 Z783 12),Z4131,(R u12 Z783 12),(R u12 Z783 12)⟩,(R Z1579 u63 63),(R u127 (R u111 Z2428 111) 127),Z3619⟩,⟨(R Z985 u81 81),Z1771,(R Z2777 u56 56),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1026 92),Z1818,(R u120 Z2888 120)⟩,⟨⟨Z332,Z3987,Z332,Z332⟩,(R u120 Z1218 120),(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z559 u76 76),Z4077,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u85 Z1484 85),Z2260,Z3501⟩,⟨(R Z828 u76 76),(R u64 Z1615 64),(R Z2566 u58 58),Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3904,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),Z1859,(R u121 Z2931 121)⟩,⟨⟨Z401,Z4021,Z401,Z401⟩,(R u121 Z1265 121),(R u120 Z2049 120),(R u64 Z3276 64)⟩,⟨⟨(R Z666 u69 69),Z4094,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1525,(R u101 Z2322 101),Z3547⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),Z2636,Z3733⟩⟩,⟨⟨⟨Z151,Z3946,Z151,Z151⟩,Z1129,(R u101 Z1890 101),(R u121 Z2974 121)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4039,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2093 121),Z3331⟩,⟨⟨(R Z747 u47 47),Z4116,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1545,(R u111 Z2413 111),Z3589⟩,⟨Z956,Z1752,Z2667,Z3783⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3966,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1169 85),(R u101 Z1932 101),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z519 12),Z4058,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 Z1435 92),Z2170,Z3433⟩,⟨⟨(R u12 Z789 12),Z4136,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1584,(R u64 Z2451 64),Z3635⟩,⟨Z990,Z1782,(R u120 Z2793 120),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1001,Z1791,Z2806⟩,⟨⟨Z291,Z3971,Z291,Z291⟩,Z1187,(R Z1957 u110 110),(R u92 Z3088 92)⟩,⟨⟨Z528,Z4065,Z528,Z528⟩,(R u92 (R Z1445 u76 76) 92),(R (R Z2196 u47 47) u59 59),Z3445⟩,⟨⟨Z805,Z4145,Z805,Z805⟩,(R u127 Z1589 127),(R u111 Z2470 111),Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3887,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1045 21),(R Z1839 u44 44),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z346,Z3997,Z346,Z346⟩,(R u120 Z1226 120),Z2020,(R u64 Z3172 64)⟩,⟨⟨(R u12 (R u10 Z576 10) 12),Z4083,(R u12 (R u10 Z576 10) 12),(R u12 (R u10 Z576 10) 12)⟩,Z1496,(R Z2272 u76 76),Z3512⟩,⟨Z883,(R u92 Z1637 92),(R Z2590 u116 116),Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R Z1869 u116 116),(R u121 Z2936 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4026,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R Z1282 u81 81),Z2055,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R u10 Z677 10),Z4103,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1532,Z2340,Z3563⟩,⟨Z929,Z1724,(R Z2645 u116 116),Z3756⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3951,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1140 21),(R u101 Z1896 101),(R u121 Z2979 121)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4044,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u92 Z1372 92),(R u121 Z2109 121),Z3347⟩,⟨⟨(R u111 Z765 111),Z4122,(R u111 Z765 111),(R u111 Z765 111)⟩,Z1554,(R u127 (R u111 Z2418 111) 127),Z3608⟩,⟨Z971,Z1757,(R u101 (R u85 Z2736 85) 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),Z1800,(R u120 Z2839 120)⟩,⟨⟨(R Z298 u69 69),Z3975,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1196,(R u37 Z1962 37),(R u57 Z3111 57)⟩,⟨⟨Z538,Z4069,Z538,Z538⟩,(R u21 Z1461 21),Z2220,Z3463⟩,⟨⟨Z812,Z4151,Z812,Z812⟩,Z1596,(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1057 21),(R Z1844 u44 44),(R u57 Z2924 57)⟩,⟨⟨Z360,Z4006,Z360,Z360⟩,Z1235,Z2029,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,Z1507,(R u37 Z2284 37),Z3519⟩,⟨Z898,(R u92 Z1649 92),Z2594,Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3915,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u37 Z1875 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1325 92),Z2064,Z3319⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4107,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z1538,Z2344,Z3570⟩,⟨Z936,Z1732,Z2651,Z3761⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,(R u21 Z1144 21),Z1905,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u10 Z484 10),Z4051,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u92 Z1422 92),(R (R Z2138 u44 44) u58 58),Z3384⟩,⟨⟨Z780,Z4127,Z780,Z780⟩,Z1570,(R u127 (R u111 Z2425 111) 127),Z3614⟩,⟨Z981,Z1763,Z2753,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1020 92),Z1811,(R u127 Z2849 127)⟩,⟨⟨(R Z323 u5 5),Z3981,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1215 120),(R u111 (R u101 Z1986 101) 111),(R u121 Z3137 121)⟩,⟨⟨Z555,Z4073,Z555,Z555⟩,(R u85 Z1478 85),Z2254,Z3491⟩,⟨⟨Z819,Z4158,Z819,Z819⟩,Z1600,(R Z2562 u58 58),Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),Z1853,(R u57 Z2928 57)⟩,⟨⟨Z378,Z4018,Z378,Z378⟩,(R u57 Z1248 57),(R u120 Z2045 120),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z645,Z4091,Z645,Z645⟩,Z1515,(R u111 (R u101 Z2316 101) 111),Z3525⟩,⟨Z904,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3721⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,(R u85 Z1109 85),(R u37 Z1885 37),(R u121 Z2944 121)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4036,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,Z1355,(R u57 Z2076 57),Z3325⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,Z1542,(R u111 Z2409 111),Z3577⟩,⟨Z945,Z1749,Z2661,Z3775⟩⟩,⟨⟨⟨Z180,Z3963,Z180,Z180⟩,(R u85 Z1166 85),(R u37 Z1911 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R u12 Z516 12),Z4055,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u92 Z1429 92),(R Z2167 u74 74),Z3417⟩,⟨⟨(R u12 Z784 12),Z4133,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1580,(R u111 Z2430 111),Z3620⟩,⟨(R Z986 u81 81),Z1773,(R u120 Z2790 120),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3874,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u92 Z1029 92),Z1822,(R u120 Z2889 120)⟩,⟨⟨Z334,Z3989,Z334,Z334⟩,(R u120 Z1221 120),(R u111 (R u101 Z1998 101) 111),(R u121 Z3150 121)⟩,⟨⟨(R Z560 u76 76),Z4079,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u85 Z1487 85),Z2261,Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),(R u64 Z1622 64),(R Z2567 u58 58),Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3905,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1862,(R u121 Z2932 121)⟩,⟨⟨Z402,Z4022,Z402,Z402⟩,(R u121 Z1268 121),(R u120 Z2051 120),(R u64 Z3277 64)⟩,⟨⟨(R Z668 u69 69),Z4097,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1526,Z2330,Z3550⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),Z2639,Z3735⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3947,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1130 21),(R u101 Z1891 101),(R u121 Z2975 121)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4040,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2096 121),Z3335⟩,⟨⟨(R Z748 u47 47),Z4117,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1546,(R u127 (R u111 Z2414 111) 127),Z3596⟩,⟨Z957,Z1753,(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3967,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1934 101),(R u121 Z3040 121)⟩,⟨⟨(R u12 Z520 12),Z4059,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 Z1438 92),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3434⟩,⟨⟨(R u12 Z790 12),Z4138,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1585,(R u64 Z2455 64),Z3639⟩,⟨Z992,Z1784,(R u120 Z2794 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1010 u28 28),Z1797,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z292,Z3972,Z292,Z292⟩,Z1188,Z1958,(R u92 Z3094 92)⟩,⟨⟨Z530,Z4066,Z530,Z530⟩,(R u92 (R Z1446 u76 76) 92),Z2198,Z3446⟩,⟨⟨Z806,Z4146,Z806,Z806⟩,Z1591,Z2479,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3888,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R Z1840 u44 44),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R Z349 u69 69),Z3999,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1227 120),Z2022,(R u64 Z3173 64)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4084,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,Z1500,(R Z2273 u76 76),Z3514⟩,⟨Z894,(R u92 Z1638 92),(R Z2591 u116 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R Z1870 u116 116),(R u121 Z2937 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4027,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1288,(R u120 Z2056 120),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R u10 Z678 10),Z4104,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1533,Z2341,Z3564⟩,⟨(R Z930 u81 81),Z1726,Z2646,Z3758⟩⟩,⟨⟨⟨Z160,Z3952,Z160,Z160⟩,(R u21 Z1141 21),(R u101 Z1898 101),(R u121 Z2980 121)⟩,⟨⟨(R u10 Z476 10),Z4047,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u92 Z1375 92),Z2112,Z3351⟩,⟨⟨Z771,Z4124,Z771,Z771⟩,Z1558,(R u127 (R u111 Z2420 111) 127),Z3609⟩,⟨Z972,Z1758,(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1014 u28 28),Z1801,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,Z1199,(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨⟨Z550,Z4070,Z550,Z550⟩,(R u21 Z1464 21),Z2250,Z3465⟩,⟨⟨Z813,Z4152,Z813,Z813⟩,(R u127 Z1597 127),(R u121 Z2516 121),Z3658⟩⟩,⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),Z1845,(R u57 Z2925 57)⟩,⟨⟨Z373,Z4011,Z373,Z373⟩,(R u57 Z1239 57),(R Z2034 u56 56),(R Z3206 u128 128)⟩,⟨⟨Z634,Z4088,Z634,Z634⟩,Z1511,(R u37 Z2285 37),Z3521⟩,⟨Z899,(R Z1656 u128 128),Z2597,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3916,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u37 Z1878 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1329 92),(R u57 Z2067 57),Z3321⟩,⟨⟨(R Z721 u110 110),Z4108,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1539,Z2345,Z3572⟩,⟨Z941,Z1734,Z2655,Z3762⟩⟩,⟨⟨⟨Z174,Z3958,Z174,Z174⟩,(R u85 Z1156 85),(R u37 Z1906 37),(R u121 Z3027 121)⟩,⟨⟨Z512,Z4052,Z512,Z512⟩,(R u92 Z1424 92),(R Z2164 u110 110),Z3388⟩,⟨⟨Z781,Z4128,Z781,Z781⟩,(R Z1575 u63 63),(R u111 Z2426 111),Z3615⟩,⟨Z982,Z1765,Z2770,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3866,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1021,Z1813,(R u127 Z2850 127)⟩,⟨⟨(R Z326 u5 5),Z3983,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1216,(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z557,Z4074,Z557,Z557⟩,(R u85 Z1481 85),Z2255,Z3495⟩,⟨⟨Z823,Z4159,Z823,Z823⟩,Z1606,(R Z2563 u58 58),Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3902,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1066 85),Z1855,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z379,Z4019,Z379,Z379⟩,(R u57 Z1251 57),(R u120 Z2047 120),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z647,Z4092,Z647,Z647⟩,Z1516,(R u111 (R u101 Z2317 101) 111),Z3545⟩,⟨Z906,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3722⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3944,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1111 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2945 121)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4037,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,Z1358,(R u57 Z2080 57),Z3327⟩,⟨⟨Z745,Z4114,Z745,Z745⟩,Z1543,(R u127 (R u111 Z2411 111) 127),Z3578⟩,⟨Z946,Z1750,Z2662,Z3776⟩⟩,⟨⟨⟨Z183,Z3964,Z183,Z183⟩,(R u85 Z1167 85),(R u37 Z1912 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R u12 Z517 12),Z4056,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u92 Z1431 92),(R (R Z2168 u74 74) u110 110),Z3427⟩,⟨⟨Z787,Z4134,Z787,Z787⟩,Z1582,Z2435,Z3632⟩,⟨(R Z988 u81 81),Z1774,(R u120 Z2791 120),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3875,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u92 Z1032 92),Z1825,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,Z1222,(R u111 (R u101 Z1999 101) 111),Z3158⟩,⟨⟨(R u12 (R u10 Z566 10) 12),Z4080,(R u12 (R u10 Z566 10) 12),(R u12 (R u10 Z566 10) 12)⟩,(R u85 Z1488 85),Z2263,Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),(R u64 Z1626 64),Z2586,Z3689⟩⟩,⟨⟨⟨Z113,Z3906,Z113,Z113⟩,Z1076,(R Z1865 u116 116),(R u121 Z2933 121)⟩,⟨⟨Z403,Z4023,Z403,Z403⟩,(R u121 Z1271 121),Z2052,(R u64 Z3280 64)⟩,⟨⟨(R Z669 u69 69),Z4098,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1527,Z2332,Z3551⟩,⟨Z925,(R u101 (R u65 Z1703 65) 101),(R Z2641 u116 116),Z3739⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3948,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1131 21),(R u101 Z1892 101),(R u121 Z2976 121)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4041,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2100 121),Z3337⟩,⟨⟨(R Z749 u47 47),Z4118,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1547,(R u111 Z2415 111),Z3601⟩,⟨Z959,Z1754,(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩,⟨⟨⟨Z284,Z3968,Z284,Z284⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨⟨(R u12 Z521 12),Z4060,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u92 (R Z1441 u76 76) 92),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3436⟩,⟨⟨(R u12 Z794 12),Z4139,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u127 Z1586 127),(R (R Z2457 u44 44) u47 47),Z3641⟩,⟨Z993,Z1785,(R u120 Z2795 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1011 u28 28),Z1798,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z293,Z3973,Z293,Z293⟩,Z1193,(R u37 Z1959 37),(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,Z1447,(R u111 Z2201 111),Z3460⟩,⟨⟨Z807,Z4148,Z807,Z807⟩,(R u127 Z1592 127),(R (R Z2487 u110 110) u128 128),Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3889,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1049 21),(R Z1842 u44 44),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4001,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1228 120),Z2024,(R u64 Z3174 64)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,Z1501,(R Z2274 u76 76),Z3515⟩,⟨Z896,(R u92 Z1643 92),Z2592,Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3911,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),(R u37 Z1873 37),(R u121 Z2938 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4028,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u10 Z1305 10),(R u120 Z2057 120),Z3317⟩,⟨⟨(R Z718 u74 74),Z4105,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1536,Z2342,Z3568⟩,⟨(R Z932 u81 81),Z1728,Z2649,Z3759⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3953,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1142 21),(R u101 Z1901 101),(R u121 Z2981 121)⟩,⟨⟨(R u10 Z478 10),Z4048,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1393,Z2117,Z3372⟩,⟨⟨Z777,Z4125,Z777,Z777⟩,Z1559,(R u111 Z2421 111),Z3610⟩,⟨Z979,Z1760,(R u101 (R u85 Z2745 85) 101),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1015 u28 28),Z1808,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z309,Z3978,Z309,Z309⟩,(R Z1205 u56 56),(R u37 Z1971 37),(R u57 Z3124 57)⟩,⟨⟨Z551,Z4071,Z551,Z551⟩,Z1470,Z2251,Z3467⟩,⟨⟨Z817,Z4156,Z817,Z817⟩,(R u127 Z1598 127),(R Z2537 u81 81),Z3660⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3898,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),Z1846,(R u57 Z2926 57)⟩,⟨⟨Z374,Z4013,Z374,Z374⟩,(R u57 Z1242 57),(R Z2035 u56 56),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4089,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1512,(R Z2299 u47 47),Z3522⟩,⟨Z901,Z1659,Z2604,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3940,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u37 Z1879 37),(R u121 Z2942 121)⟩,⟨⟨(R Z455 u74 74),Z4034,(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1339 u74 74),(R u57 Z2070 57),Z3322⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4109,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,Z1540,Z2346,Z3574⟩,⟨Z943,Z1735,Z2656,Z3763⟩⟩,⟨⟨⟨Z177,Z3959,Z177,Z177⟩,(R u85 Z1157 85),(R u37 Z1908 37),(R u121 Z3028 121)⟩,⟨⟨(R u12 Z513 12),Z4053,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 Z1425 92),(R (R Z2165 u74 74) u110 110),Z3397⟩,⟨⟨(R u12 Z782 12),Z4130,(R u12 Z782 12),(R u12 Z782 12)⟩,(R Z1577 u63 63),(R u127 (R u111 Z2427 111) 127),Z3616⟩,⟨(R Z983 u81 81),Z1770,Z2771,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3868,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u92 Z1023 92),Z1817,(R u127 Z2852 127)⟩,⟨⟨Z331,Z3985,Z331,Z331⟩,(R u120 Z1217 120),(R u111 (R u101 Z1995 101) 111),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z558,Z4076,Z558,Z558⟩,(R u85 Z1482 85),Z2257,Z3500⟩,⟨⟨(R Z826 u76 76),Z4165,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1614,(R Z2565 u58 58),Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3903,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),Z1857,(R u121 Z2930 121)⟩,⟨⟨Z400,Z4020,Z400,Z400⟩,Z1256,Z2048,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z648,Z4093,Z648,Z648⟩,Z1518,(R u101 Z2320 101),Z3546⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59),Z3724⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3945,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1112 85),(R u101 Z1889 101),(R u121 Z2973 121)⟩,⟨⟨(R u10 Z469 10),Z4038,(R u10 Z469 10),(R u10 Z469 10)⟩,(R (R Z1363 u28 28) u59 59),(R u57 Z2083 57),Z3328⟩,⟨⟨(R Z746 u47 47),Z4115,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1544,(R u111 Z2412 111),Z3579⟩,⟨Z954,Z1751,Z2663,Z3780⟩⟩,⟨⟨⟨Z186,Z3965,Z186,Z186⟩,(R u85 Z1168 85),(R u37 Z1913 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R u12 Z518 12),Z4057,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u92 Z1433 92),(R (R Z2169 u74 74) u110 110),Z3432⟩,⟨⟨(R u12 Z788 12),Z4135,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u127 Z1583 127),(R u64 Z2449 64),Z3633⟩,⟨Z989,Z1775,(R u120 Z2792 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1038 u116 116),Z1828,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z336,Z3993,Z336,Z336⟩,(R u120 Z1223 120),Z2011,(R u64 Z3161 64)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),Z4081,(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,(R u85 Z1490 85),Z2266,Z3509⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1627 u28 28),(R Z2588 u116 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3907,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R Z1867 u116 116),(R u121 Z2934 121)⟩,⟨⟨Z404,Z4024,Z404,Z404⟩,(R u121 Z1274 121),(R u120 Z2053 120),(R u64 Z3283 64)⟩,⟨⟨(R Z670 u69 69),Z4099,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1529,Z2333,Z3559⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),(R Z2642 u116 116),Z3745⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3949,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1132 21),(R u101 Z1894 101),(R u121 Z2977 121)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4042,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R Z1367 u59 59),(R u121 Z2102 121),Z3339⟩,⟨⟨(R u111 Z757 111),Z4119,(R u111 Z757 111),(R u111 Z757 111)⟩,Z1548,(R u127 (R u111 Z2416 111) 127),Z3602⟩,⟨Z962,Z1755,(R u37 (R u21 Z2719 21) 37),Z3789⟩⟩,⟨⟨⟨Z287,Z3969,Z287,Z287⟩,Z1180,(R u101 Z1938 101),Z3052⟩,⟨⟨(R u12 Z522 12),Z4062,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u92 (R Z1443 u76 76) 92),(R (R Z2194 u44 44) u59 59),Z3437⟩,⟨⟨(R u12 Z795 12),Z4141,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1587,(R u111 Z2466 111),Z3644⟩,⟨Z995,Z1787,Z2797,Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
