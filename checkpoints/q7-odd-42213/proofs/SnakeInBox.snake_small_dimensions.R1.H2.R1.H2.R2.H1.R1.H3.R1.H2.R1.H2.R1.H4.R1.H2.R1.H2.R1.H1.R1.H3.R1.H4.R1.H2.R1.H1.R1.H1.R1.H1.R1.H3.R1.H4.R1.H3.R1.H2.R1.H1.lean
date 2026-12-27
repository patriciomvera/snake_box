import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2695455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302418532) (lf 57349) (lf 57349)) (lf 11879686285) (lf 16846119067) (lf 141303956250817)) (node (lf 112710479093893) (lf 170427993702422) (lf 15504023779) (lf 3375425)) (node (lf 1319063) (lf 17248559293) (lf 68727060930605) (lf 3219847)) (node (lf 15100813457) (lf 14966989007) (lf 2056419) (lf 1335363))) (node (node (node (lf 1409359877) (lf 1925192) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 139103322218715) (lf 3449251)) (node (lf 6493974569610265067656) (lf 11585104750433446281242) (lf 13208364209916567371814) (lf 3244363)) (node (lf 981886983952621714) (lf 6778626117) (lf 8855504637150434525356) (lf 100065222246416)) (node (lf 6778298373) (lf 62127843385361) (lf 16577650871) (lf 16912449571))) (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (lf 4362477585) (lf 6376054815) (lf 3178789)) (node (lf 29139004465157) (lf 68723570810925) (lf 8121032807) (lf 3391845)) (node (lf 8117414157133615939724) (lf 5436416009) (lf 1974385) (lf 10469531676)) (node (lf 127005338427527) (lf 981902380672499858) (lf 16980599003) (lf 105565330604086))) (node (node (node (lf 1122313) (lf 16644923512) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 141302345490653) (lf 3391797)) (node (lf 47832446984199) (lf 9298023808194401697964) (lf 131957033582820) (lf 3441009)) (node (lf 35736342749213) (lf 14027432133) (lf 9445818463007429755056) (lf 13087522846)) (node (lf 483373) (lf 1108007568553853078) (lf 9445872513900345000124) (lf 117660629778496)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925187) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 68725987057755) (lf 1157563658807279808)) (node (lf 43432789811215) (lf 1499317) (lf 13134550210374361710628) (lf 3522881)) (node (lf 1319049) (lf 581699) (lf 110016382146554406048989228) (lf 3441021)) (node (lf 417827) (lf 16040714439) (lf 9224480056518695862450) (lf 14362001443))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 123709890863261) (lf 3178761)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 131407143297191) (lf 3391829)) (node (lf 51129237069845) (lf 125357547602052) (lf 7584211047) (lf 123154966773776)) (node (lf 125906229436549) (lf 132506252353741) (lf 16712130793) (lf 12080144436))) (node (node (node (lf 4764803079) (lf 15772450916) (lf 4764803079) (lf 4764803079)) (lf 132504104607919) (lf 123710025162959) (lf 3424553)) (node (lf 10537312403) (lf 139101174472891) (lf 7584161893) (lf 3359079)) (node (lf 52229017165847) (lf 1695949) (lf 111225344864161882050265136) (lf 123155772080156)) (node (lf 1035927981061849222) (lf 6241689621) (lf 2072701) (lf 117659958689846))) (node (node (node (lf 4899086345) (lf 138554572243056) (lf 4899086345) (lf 4899086345)) (lf 6863008549520194945170) (lf 141302345474257) (lf 3522869)) (node (lf 10671546503) (lf 864796144299327662) (lf 909419) (lf 3359091)) (node (lf 53330676293661) (lf 14832738501) (lf 811091) (lf 125354929586206)) (node (lf 1532077) (lf 991319) (lf 210014909087838) (lf 12885778496)))) (node (node (node (node (lf 1597573) (lf 16644595832) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 8389402717) (lf 3227907)) (node (lf 113811198713999) (lf 2039991) (lf 8707908163813707907236) (lf 3375433)) (node (lf 50029859676187) (lf 1630403) (lf 132507057823949) (lf 3359103)) (node (lf 1466531) (lf 16040714383) (lf 16980549861) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 15772336214) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 6510338139) (lf 3227927)) (node (lf 10403094675) (lf 68723839311931) (lf 9076870067985174806694) (lf 3490135)) (node (lf 85837127663781805736230924) (lf 127008023109831) (lf 7449927759) (lf 136349106503696)) (node (lf 3691372583) (lf 1080987069898670284) (lf 1153058410315284712) (lf 123157382692916))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 864788446912544912) (lf 122609976598687) (lf 3162411)) (node (lf 12147990677) (lf 139101174472885) (lf 66528037642313) (lf 3178861)) (node (lf 88521357615255) (lf 1794255) (lf 132507192107217) (lf 131951865233436)) (node (lf 3288653833) (lf 52232641372183) (lf 14020088513050138345532) (lf 12214689846))) (node (node (lf 79174032212100) (lf 1387137825643986964) (lf 1013431976714698912) (lf 3473719)) (node (lf 14429905047) (lf 35738221944865) (lf 1958123) (lf 3375481)) (node (lf 88521357631633) (lf 14832738445) (lf 2023669) (lf 138549069316126)) (node (lf 1925295) (lf 991329) (lf 210014909087838) (lf 138551351017536)))) (node (node (node (node (lf 1335443) (lf 15033172040) (lf 1335443) (lf 1335443)) (lf 11142328842871013425166) (lf 6241755165) (lf 3326211)) (node (lf 1187857) (lf 2040001) (lf 1892455) (lf 3490121)) (node (lf 837756402579759250) (lf 5167980613) (lf 132507057627309) (lf 3473791)) (node (lf 3020201989) (lf 62127843418185) (lf 16712130775) (lf 16107044899))) (node (node (node (lf 11074117765) (lf 125359358771296) (lf 11074117765) (lf 11074117765)) (lf 4362477613) (lf 6510338079) (lf 3359007)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 7047274597) (lf 3514795)) (node (lf 121506572181645) (lf 1035941177349128326) (lf 132507192058031) (lf 10940022812)) (node (lf 6912532487) (lf 745555) (lf 8389615675) (lf 15772057652))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 53332690051105) (lf 3309867)) (node (lf 30238650327059) (lf 139100905971885) (lf 132506789404901) (lf 3285391)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 9445818464107210014896) (lf 10940039198)) (node (lf 1333122666856742920) (lf 1108007568553951430) (lf 141304224653533) (lf 138550679928886))) (node (node (lf 24740957888517) (lf 9002857884217955877012) (lf 1153045214430625952) (lf 3391803)) (node (lf 118209782210711) (lf 1441187618913386528) (lf 68727060930661) (lf 3473785)) (node (lf 15100813471) (lf 6376005711) (lf 2056439) (lf 12215148598)) (node (lf 4094009381) (lf 14967087323) (lf 141304224686305) (lf 14362894422))))) (node (node (node (node (node (lf 548869) (lf 15435874371) (lf 548869) (lf 548869)) (lf 15906250925) (lf 9224371956933029675162) (lf 141303956119745)) (node (lf 774704907479523460) (lf 1396146124410372118) (lf 1876069) (lf 3408193)) (node (lf 1237129) (lf 9445602264933595480224) (lf 62129722466349) (lf 3375485)) (node (lf 15101075617) (lf 16040730831) (lf 2056403) (lf 1597603))) (node (node (node (lf 2483101701) (lf 16107044936) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 123709890977949) (lf 3514795)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 13208337187768711561254) (lf 3260747)) (node (lf 1286173) (lf 6778560517) (lf 9298240007368015970476) (lf 105562780467216)) (node (lf 88255274414894044026257412) (lf 132506252353743) (lf 2039929) (lf 16912769148))) (node (node (node (lf 7231862348606289805445) (lf 136354475212896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583834161) (lf 6375989279) (lf 3227941)) (node (lf 1946329093) (lf 68723570810909) (lf 7047274569) (lf 3424613)) (node (lf 8117414157133615890572) (lf 99135754491495030974873608) (lf 62129856946225) (lf 13087506460)) (node (lf 127005875298439) (lf 6241804309) (lf 16980598971) (lf 12214362166))) (node (node (node (lf 4899020807) (lf 16912449643) (lf 4899020807) (lf 4899020807)) (lf 12148170899) (lf 123710025212065) (lf 3424565)) (node (lf 10256777031044682629126) (lf 9298023808194401632412) (lf 136355080093924) (lf 3457393)) (node (lf 35736342749201) (lf 14832771277) (lf 1007715) (lf 10603790366)) (node (lf 10994736881380318609442) (lf 9076798001593970114710) (lf 9445872513899808129212) (lf 123158187999296)))) (node (node (node (node (lf 1106053) (lf 16107044931) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 8389369947) (lf 3162371)) (node (lf 9961593105863934074886) (lf 16711606453) (lf 13134568226422339960868) (lf 3547567)) (node (lf 87970997764232) (lf 680003) (lf 110016824881924623630434348) (lf 3473789)) (node (lf 811043) (lf 13893165199) (lf 16980582645) (lf 14362632278))) (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 139103322218653) (lf 3211535)) (node (lf 7674638256168252833928) (lf 1548349) (lf 9076870068535266394310) (lf 3473749)) (node (lf 51129505521685) (lf 1630279) (lf 62129856897071) (lf 125353990062096)) (node (lf 810742502000967812) (lf 123709085556881) (lf 17249018101) (lf 13087703092))) (node (node (node (lf 2617434119) (lf 131956697071716) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 123710025162911) (lf 3457321)) (node (lf 12147925139) (lf 103916399665309) (lf 66527500738633) (lf 3424615)) (node (lf 52228882882575) (lf 1679555) (lf 13577312605488242360368) (lf 125354795368476)) (node (lf 3288653861) (lf 1531274456344330260) (lf 1711436586065690716) (lf 123157516910646))) (node (node (node (lf 9740205138888510980100) (lf 138555109113976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1482805) (lf 123709890896033) (lf 3359031)) (node (lf 12282224791) (lf 864796144299327646) (lf 876643) (lf 3391859)) (node (lf 53330676293649) (lf 15906480325) (lf 811059) (lf 126454441230366)) (node (lf 1925293) (lf 6510272585) (lf 25636585582) (lf 15772155968)))) (node (node (node (node (lf 1204359) (lf 16912449603) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 6510321693) (lf 3252619)) (node (lf 783713206245908614) (lf 1581237) (lf 9003056068993060733092) (lf 3408201)) (node (lf 87421711769747) (lf 1728707) (lf 132507057823917) (lf 3383707)) (node (lf 1859747) (lf 8781650092566125265038) (lf 16980549813) (lf 15302156388))) (node (node (node (lf 11074084997) (lf 131955757547606) (lf 11074084997) (lf 11074084997)) (lf 4362477615) (lf 6510338135) (lf 3277079)) (node (lf 10403111059) (lf 68723570860085) (lf 1908841) (lf 3539287)) (node (lf 103914654638235) (lf 118211393151111) (lf 7449927727) (lf 138548129792016)) (node (lf 6912598055) (lf 1080978823360118928) (lf 2056315) (lf 125356405981236))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 1080969475564880044) (lf 1008928926708908190) (lf 3195179)) (node (lf 12147925125) (lf 139101174472877) (lf 8121098345) (lf 3309933)) (node (lf 122606218076311) (lf 1794243) (lf 132507057856721) (lf 136349911810076)) (node (lf 7046832167) (lf 12617996332616565440534) (lf 14020088513050138345532) (lf 15772074038))) (node (node (lf 1155085) (lf 11363464594523139899412) (lf 1153045214564941984) (lf 3506487)) (node (lf 118208171532435) (lf 1441187618913386528) (lf 1925347) (lf 3408249)) (node (lf 123705863954589) (lf 15906480269) (lf 2056437) (lf 12080021539)) (node (lf 1925307) (lf 991305) (lf 141304224751857) (lf 589891)))) (node (node (node (node (lf 1597587) (lf 15301640264) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 8389369885) (lf 3350935)) (node (lf 82209907429036952849072136) (lf 136352328237236) (lf 61029808365639) (lf 3539273)) (node (lf 981871590655615122) (lf 55530505183301) (lf 139104127590605) (lf 3539327)) (node (lf 6778363941) (lf 62128917192781) (lf 16712130743) (lf 16107462768))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (lf 3288702993) (lf 6376087639) (lf 3490079)) (node (lf 1220629) (lf 35738221912093) (lf 66528037642343) (lf 3228003)) (node (lf 6936696433977169445004) (lf 4899528773) (lf 131407143362735) (lf 98966515908636)) (node (lf 56628540203047) (lf 679955) (lf 1007707) (lf 131953475846196))) (node (node (node (lf 11208417415) (lf 16107044971) (lf 11208417415) (lf 11208417415)) (lf 3557187603) (lf 6510338081) (lf 3326251)) (node (lf 47832446984211) (lf 139100905971869) (lf 136904835916005) (lf 3342703)) (node (lf 8191210140627843072142) (lf 6241755205) (lf 8892402629997261095088) (lf 98966650126366)) (node (lf 1333122667527847944) (lf 999917328870719638) (lf 141304224653501) (lf 12885450816))) (node (node (lf 86321394720901) (lf 1499191) (lf 1859683) (lf 3522875)) (node (lf 118209782145159) (lf 175926222913568) (lf 62129722662989) (lf 3506553)) (node (lf 10805813393) (lf 7449731143) (lf 2023651) (lf 12885426211)) (node (lf 7315234853) (lf 14832853147) (lf 141304224686273) (lf 15033172035))))) (node (node (node (node (node (lf 548871) (lf 15436636262) (lf 548871) (lf 548871)) (lf 12684992677) (lf 1810525) (lf 141303419248833)) (node (lf 918828892453707908) (lf 170427993604118) (lf 13134568226422340206660) (lf 3440961)) (node (lf 1319061) (lf 1597507) (lf 68726792429645) (lf 3391869)) (node (lf 303139) (lf 14027448463) (lf 1859795) (lf 589859))) (node (node (node (lf 4630585349) (lf 16643981384) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 139103053766813) (lf 3547567)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 13208364209916567142438) (lf 3293515)) (node (lf 18143888236565) (lf 125907840311429) (lf 9298226494919463764140) (lf 9664225296)) (node (lf 125906229502117) (lf 123709085573265) (lf 25233924200) (lf 100067638165556))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 7583703057) (lf 123710025195735) (lf 3375401)) (node (lf 3557007381) (lf 95507501207548606221221916) (lf 66528037642341) (lf 3457381)) (node (lf 1302559) (lf 647235) (lf 13577312605488510992464) (lf 10469572636)) (node (lf 819750800901554310) (lf 761877) (lf 16846119099) (lf 13087719478))) (node (node (node (lf 1140924421) (lf 16913358972) (lf 1140924421) (lf 1140924421)) (lf 12550856883) (lf 141302345490641) (lf 3473717)) (node (lf 10671546515) (lf 105015911309471) (lf 136355549880550) (lf 3482023)) (node (lf 53330676293663) (lf 15906513101) (lf 1007699) (lf 117658348077086)) (node (lf 1433773) (lf 794711) (lf 9335178535360133824700) (lf 125357211287616)))) (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 6241869853) (lf 3187075)) (node (lf 96216999387271) (lf 1581239) (lf 9003074085041039229124) (lf 3293511)) (node (lf 1269787) (lf 811075) (lf 110016824868412175078228012) (lf 3506557)) (node (lf 1351843) (lf 16040845519) (lf 16712114405) (lf 15033172003))) (node (node (node (lf 78582687194285503361908741) (lf 126458199326806) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040452239) (lf 139103053652125) (lf 3457297)) (node (lf 1543675923) (lf 35738222026805) (lf 9076870068535266394278) (lf 3490133)) (node (lf 51131384569877) (lf 56630687899719) (lf 7584211023) (lf 126453501706256)) (node (lf 1026919682631049378) (lf 132505178579089) (lf 16712114409) (lf 12080185396))) (node (node (node (lf 4764917767) (lf 136354743648356) (lf 4764917767) (lf 4764917767)) (lf 132504104607917) (lf 123710025097375) (lf 3506473)) (node (lf 99516339626131) (lf 139100906021045) (lf 8121032805) (lf 3457383)) (node (lf 10551960966121102983190) (lf 1794253) (lf 13577312604388730732592) (lf 126454307012636)) (node (lf 2617548809) (lf 1761367) (lf 1711436586065690684) (lf 125356540198966))) (node (node (lf 9731907719) (lf 1387141674136125476) (lf 141302345375905) (lf 3408183)) (node (lf 14429708439) (lf 864796144030826654) (lf 1007723) (lf 3539315)) (node (lf 10625756950164884652048) (lf 13758931085) (lf 679987) (lf 131951999451166)) (node (lf 1433763) (lf 8120885321) (lf 25636585566) (lf 131954281152576)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 68725987057693) (lf 3260675)) (node (lf 927837190414786694) (lf 16711688373) (lf 9003074083391570215076) (lf 3424585)) (node (lf 120407194837147) (lf 1859779) (lf 139104396091597) (lf 3408255)) (node (lf 1351717) (lf 1712209) (lf 16443547829) (lf 15436374118))) (node (node (node (lf 13221568645) (lf 136353804124246) (lf 13221568645) (lf 13221568645)) (lf 3288719377) (lf 53332690001951) (lf 3440925)) (node (lf 12013756563) (lf 35738221977645) (lf 62129454243941) (lf 3277149)) (node (lf 103914386186389) (lf 127008023044231) (lf 110620845065368920025317422) (lf 86871887822876)) (node (lf 3691307015) (lf 1728595) (lf 1024123) (lf 126455917625396))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 1004422578034032798) (lf 3244331)) (node (lf 810733704834072708) (lf 139101174472861) (lf 7584161865) (lf 3342701)) (node (lf 7010483411371519295630) (lf 1053962173398220994) (lf 141303419347153) (lf 138548935098396)) (node (lf 1333091880531165192) (lf 122609976533143) (lf 1711436585126035516) (lf 131953610063926))) (node (node (lf 24740957921293) (lf 1387141674136010772) (lf 9445746397716005126304) (lf 3522871)) (node (lf 118209782145171) (lf 175926223011888) (lf 2056427) (lf 3424633)) (node (lf 10805829777) (lf 8707854109071898083468) (lf 2007267) (lf 12080930868)) (node (lf 1053944579064430754) (lf 6376104027) (lf 141304224751841) (lf 1597512)))) (node (node (node (node (lf 873787397950718084) (lf 15435874376) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 68725718491165) (lf 3391749)) (node (lf 82209907429036952849055752) (lf 1531963) (lf 61029808136231) (lf 3162443)) (node (lf 981886983952629915) (lf 6778593349) (lf 139104127590573) (lf 85771570872336)) (node (lf 3557072901) (lf 62127843418129) (lf 16577781975) (lf 16643981347))) (node (node (node (lf 11074183301) (lf 15033262176) (lf 11074183301) (lf 11074183301)) (lf 7583703085) (lf 6376087583) (lf 3522847)) (node (lf 29139004465171) (lf 68723839311917) (lf 62129454243913) (lf 3342691)) (node (lf 8117288054694580748428) (lf 44535120453641) (lf 1080995317913600174) (lf 100066027552796)) (node (lf 56628540137479) (lf 14698602707) (lf 1007675) (lf 136351522422836))) (node (node (node (lf 13355901063) (lf 16108052592) (lf 13355901063) (lf 13355901063)) (lf 3959873587) (lf 6510321697) (lf 3522863)) (node (lf 30238650327047) (lf 139100905906333) (lf 136905372803303) (lf 3375473)) (node (lf 1318945) (lf 7315497029) (lf 9445818464107209818288) (lf 100066161770526)) (node (lf 1333122667527831560) (lf 1108007568553951382) (lf 9445872513900345131228) (lf 13087801408))) (node (node (lf 95118293082253) (lf 30239992635415) (lf 6913040483) (lf 3178813)) (node (lf 7896026205551422750854) (lf 1441187618913386528) (lf 62129722662957) (lf 3539321)) (node (lf 15100813469) (lf 7449862223) (lf 2023635) (lf 12886237248)) (node (lf 7315365933) (lf 14967070875) (lf 141304224555201) (lf 15033983072))))) (node (node (node (node (node (lf 548883) (lf 876611) (lf 548883) (lf 548883)) (lf 11611185293) (lf 6510321755) (lf 1157563659344281792)) (node (lf 1171471) (lf 9076653868811560468630) (lf 13134568226422340206628) (lf 3473729)) (node (lf 1220745) (lf 565315) (lf 68726792429613) (lf 3416479)) (node (lf 319523) (lf 14966972615) (lf 1728691) (lf 1335368))) (node (node (node (lf 2483200005) (lf 16912449608) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 139103322218701) (lf 3383707)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 128108608413863) (lf 3342667)) (node (lf 51129505521691) (lf 112163408068740) (lf 1957999) (lf 9664266256)) (node (lf 125905692565637) (lf 132505178595473) (lf 17249018103) (lf 105565196386356))) (node (node (node (lf 1543577607) (lf 126459138850916) (lf 1543577607) (lf 1543577607)) (lf 62126769446929) (lf 123710025195679) (lf 3408169)) (node (lf 3556941829) (lf 95509714816837451367415836) (lf 62129454227529) (lf 3539301)) (node (lf 52229017165851) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 117658213859356)) (node (lf 1035923583015338118) (lf 565269) (lf 1135045110511911098) (lf 12214403126))) (node (node (node (lf 4899020805) (lf 136355548954736) (lf 4899020805) (lf 4899020805)) (lf 12282388627) (lf 123710025113761) (lf 3506485)) (node (lf 14429642899) (lf 105015642808479) (lf 893035) (lf 3539313)) (node (lf 35736342732817) (lf 14027432077) (lf 1007667) (lf 123155906297886)) (node (lf 1417379) (lf 712777) (lf 9445872510601273245884) (lf 126456722931776)))) (node (node (node (node (lf 1335429) (lf 16643981379) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 6510321741) (lf 3195139)) (node (lf 113810124972175) (lf 16711688375) (lf 9003074085041039229092) (lf 3342663)) (node (lf 32437673631771) (lf 1614019) (lf 139104396091621) (lf 3539325)) (node (lf 1368227) (lf 14966972559) (lf 16712114357) (lf 15033720928))) (node (node (node (lf 9463472261) (lf 14362173526) (lf 9463472261) (lf 9463472261)) (lf 8781505959783715618958) (lf 1826911) (lf 3211543)) (node (lf 10134659219) (lf 35738222026781) (lf 9076843046387410583718) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 98531217821735768159698950) (lf 7584210991) (lf 131951059927056)) (node (lf 1368103) (lf 132506252353681) (lf 17249018089) (lf 117659824472116))) (node (node (node (lf 9597689991) (lf 138553766936676) (lf 9597689991) (lf 9597689991)) (lf 132503030833297) (lf 122610245099679) (lf 3522857)) (node (lf 10537312389) (lf 139100906021021) (lf 7047258185) (lf 3539303)) (node (lf 10551960966121102983182) (lf 1695939) (lf 141303419363565) (lf 10469859356)) (node (lf 7046750245) (lf 6376054807) (lf 1711436586065559612) (lf 126456051843126))) (node (node (lf 9731907717) (lf 1387141674136125460) (lf 1153045214564942032) (lf 3424567)) (node (lf 14429642887) (lf 1581121) (lf 1941739) (lf 3252619)) (node (lf 10805829789) (lf 15906611405) (lf 1666398938913718322) (lf 136350046027806)) (node (lf 1532079) (lf 794697) (lf 25636487262) (lf 136352327729216)))) (node (node (node (node (lf 1597575) (lf 14362001480) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 8389369933) (lf 3293443)) (node (lf 927837191354310790) (lf 2039989) (lf 9003074085041038983332) (lf 3457353)) (node (lf 102814874558611) (lf 1613893) (lf 139104396091565) (lf 3441023)) (node (lf 3557138469) (lf 62127843434569) (lf 16712130791) (lf 1925283))) (node (node (node (lf 10000375941) (lf 138552827412566) (lf 10000375941) (lf 10000375941)) (lf 7583703087) (lf 6510338127) (lf 3490077)) (node (lf 14161240211) (lf 35738221977629) (lf 57731273498697) (lf 3318163)) (node (lf 121508719730843) (lf 963883583311200390) (lf 132507192058063) (lf 10469269532)) (node (lf 6912663591) (lf 712787) (lf 8389615707) (lf 12080472116))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 3691421747) (lf 1843297) (lf 3260715)) (node (lf 1237015) (lf 103915996946589) (lf 8121032777) (lf 3211631)) (node (lf 8191075032088930599054) (lf 1679437) (lf 9445818464107210014928) (lf 10603487262)) (node (lf 1333122667527847972) (lf 135804653068439) (lf 141304224768189) (lf 136351656640566))) (node (node (lf 42333143965709) (lf 12685058213) (lf 1153045214564843680) (lf 3359035)) (node (lf 118208171532423) (lf 175926223011872) (lf 1941613) (lf 3449251)) (node (lf 12953329823) (lf 1695823) (lf 2007251) (lf 12214255651)) (node (lf 7315267629) (lf 6376087635) (lf 141304224751809) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 876616) (lf 1089541) (lf 1089541)) (lf 11879702671) (lf 105181121531399715726917660) (lf 3416479)) (node (lf 79724190736521) (lf 4094124083) (lf 13208364209916567371846) (lf 3195211)) (node (lf 981886983818403986) (lf 4899512325) (lf 130307497500845) (lf 98965710602256)) (node (lf 6778429477) (lf 62128917192777) (lf 16577781943) (lf 16644333688))) (node (node (node (lf 13221666949) (lf 15772418144) (lf 13221666949) (lf 13221666949)) (lf 62126769446957) (lf 6376054863) (lf 3293473)) (node (lf 3556941843) (lf 68723839311901) (lf 7584161895) (lf 3375461)) (node (lf 8117414157133615939732) (lf 4899512329) (lf 1076488969238724782) (lf 105563585773596)) (node (lf 127005875364007) (lf 14430134419) (lf 8255135803) (lf 138550545711156))) (node (node (node (lf 13356032135) (lf 16643981419) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 123710025212113) (lf 3375413)) (node (lf 47832447049751) (lf 7084401006900703232156) (lf 136905372803301) (lf 3408241)) (node (lf 18144022470673) (lf 7315628109) (lf 9445818464106941382832) (lf 10603749406)) (node (lf 385069) (lf 1108003719927611542) (lf 9445872513900345131196) (lf 12885491776))) (node (node (lf 112710479126669) (lf 170427993702438) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 1237141) (lf 12953559201) (lf 68727060930637) (lf 3187075)) (node (lf 123705863938193) (lf 14027448519) (lf 2023603) (lf 548899)) (node (lf 12685025453) (lf 14698569883) (lf 141303956250849) (lf 15301640259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x72436c16105ed 0x17b2437c06d00de 0x81c09d48718b6a 0x1c1c3604873840a) (w 0x178a43ac6df0d83 0x19aa2f1c5e70ae6 0x10e443845e78e26 0x21e6383870490ef)) (q (w 0x12462488575092d 0x19540f181b104fd 0x125e00486110c26 0x48243dc5290bd5) (w 0x21f609e81430546 0x21fe2f685670501 0x188431187170ce6 0xd52357c6af0d62))) (q (q (w 0xa02440c44d088e 0x221606f888384ae 0x1c0c443c7130e21 0x222e2e785ed1113) (w 0x39607280e90039 0x3a61ed857d07c1 0x1f8a1edc8790dbd 0x1fc21f0c5f70bea)) (q (w 0xf861f088450c06 0x223638887130de1 0x18d633186f70c69 0x1a7a447c7070d05) (w 0x1ba42b7469f8e02 0x162c2d846e98c4e 0x189c38885ec9123 0x1bdc33148938d02)))) (q (q (q (w 0x22562f3865e8cc7 0x1c1c354489784fe 0x226e313865e9133 0xbe244ec88f0cc1) (w 0x16d42f4489f8d06 0x228e22583dc9143 0x1a02452c5b50bd5 0x1a0417d48a78e26)) (q (w 0x17ac454c7110c4e 0x22b62f386809157 0xbcc342866304e9 0x18be31780e2915f) (w 0x1b72458c66b04fd 0x22d636488b38e26 0x22de2c7858b0f7d 0x178a45cc5670bd5))) (q (q (w 0x188c31b48bb8a1e 0x196435b86a48c47 0x196a31bc1e3068e 0x122232dc1e30c36) (w 0x1bbc31848bd8ad6 0x22fe29485ee8c63 0x72460c7070cc1 0x178a408c79f1022)) (q (w 0x231621688c38a2a 0x231e35686b90ccd 0x17ba453c8a70e21 0x15b41e548c99152) (w 0x1ae4356427384e6 0x1ec40c187a68d5b 0x233627b85e29197 0x1a14467c6f70de9))))) (q (q (q (q (w 0xbec469c5a511a3 0x235e22580e891ab 0x1afc46cc7130d91 0x23762dd85ec91b7) (w 0x100a46fc5670bd9 0x109c23748e18b82 0x78a472c3a911c7 0x22cc38846598cb2)) (q (w 0x239e1fd84729167 0xd52474c8b30bd5 0x11e41c383f906d2 0x22a443d48eb88ee) (w 0x1d643b0801c91db 0x1d6607680ef01ce 0x1e2c3fc80e50ec9 0xcc440b40e58eb2))) (q (q (w 0x7140f782688eb3 0xbda3b0c18f052a 0x198c3844765915a 0x23be37b87088cc7) (w 0x9d4478c6630b9d 0x67c12188ae91e7 0x23de34182f691eb 0x9bc47cc6610c3e)) (q (w 0x9ba47ec25711f7 0x16d42e748ff913a 0x240e2da85cc9203 0x209a482c3ef102d) (w 0xfbc3d6490787de 0x554089886e9213 0x1d143b180a901da 0x179c38141558e4e)))) (q (q (q (w 0xbdc22e85ce90df 0x19ac38986810e06 0x117615c85b504fe 0x16d42e7886f04fd) (w 0x2424485c2b910df 0x24364838411052e 0x243412b82971211 0xa5c3d2490d835e)) (q (w 0xa443e3490f8522 0x2434489c3ef1223 0x24561f787c6921b 0x16cc21683650bc9) (w 0x1d140aa85ed0762 0x5a40b2845b0556 0xbec17a815d02d6 0x189c31086810e2e))) (q (q (w 0x90c13f866b0cde 0x6bc0c784571046 0x242448a825707de 0x71411282230436) (w 0x16ac0c78291052e 0x17c188890d0be6 0x5ae2da888a82ab 0xbda1d8c6271161)) (q (w 0xfbc3ef445b8d02 0xcc40aa86218532 0x1d9413f4155920a 0x1d9644787048c4f) (w 0xfbc208890b0fbd 0xa64148891504ae 0x162c2c789071212 0x6bc2cb81550b62)))))) (q (q (q (q (q (w 0x1c1c3234155894e 0x1bdc34244a78cc2 0xf940aa46618c92 0xf4c31286b282ab) (w 0x17142c446b38cea 0xd1c34f86d68b8b 0x1a5236bc5350d3f 0x1bdc33746958dee)) (q (w 0x17b413f866f8e2e 0x22c637786109117 0x148a485c0090caa 0x243624684930412) (w 0x192248bc2d903e9 0x246637086498dee 0x1a8248bc2cd122d 0x22c61a380091162))) (q (q (w 0x100a48dc25704d9 0x9fa48ec115084a 0x95c13f491f8ad6 0xb3c16e81f49243) (w 0x248e0cf8488859f 0x56c0ab82a505d1 0x186630d861885d3 0x75a30dc6b90d61)) (q (w 0x249626486b1833e 0x1622493c5b50b95 0x133c24449298b82 0x1c0c2e7492b833e) (w 0x1f9418e87de925b 0x1f3427c87d4925f 0x157c10185569263 0x24ce2ab85250407)))) (q (q (q (w 0x173249ac21b0389 0xae417e89378eca 0x24ee28085cc9273 0x193434cc6b90d31) (w 0x24f62a185cc8c9b 0x184630986110011 0xc0a309c58d0919 0x149210dc2230436)) (q (w 0xc0e2ac855f06ca 0x1712292c0d70509 0xc743d945c5877a 0xc743e3493f8f5a) (w 0xd742e549418f9a 0x193e312864e9287 0x9fc33ac6250ce9 0x18963128668928b))) (q (q (w 0x78a334c90b03c5 0x158c24246558caa 0x251e267884a9217 0x1752350c6a1068d) (w 0x1b9437145d58eca 0x162414787608dc7 0x9dc10281ac8ec3 0x2526121892484ef)) (q (w 0x1a5a2ebc5d70b11 0x2d413446978dca 0x252e28e848e816b 0x182e306860b0011) (w 0x2402306c6e50c95 0x1a0c30fc61f0e0a 0x24d2382c2f70c97 0x223c3544935831e))))) (q (q (q (q (w 0x223e2c6848e8d53 0x25360cf84cf03b1 0x29a4a7c42f07b9 0x159c2e7495180fa) (w 0x93c053495384de 0x17462da85d092ab 0x1c36386866712a5 0x19124abc2b70ea1)) (q (w 0x19ae33589598e26 0xa0a47fc0c511fd 0x23e4136495b81ae 0x257627c85ca91f3) (w 0x257e15482a70b11 0x2524b0c2a305c1 0x22cc2a34963844a 0x14bc11b89658bd2))) (q (q (w 0xbec456828492cf 0x25ae1bf847092d3 0x121a4b6c7130d7d 0x25c6138896f8ad6) (w 0x122c2b583c904e1 0x197c35f85cb090e 0x13e4264819f0e06 0x25ce11280968793)) (q (w 0x17a2474c8e90a8d 0x44431b49758a52 0x25b43884111821e 0x22ce459854a92db) (w 0x12ba4bbc6f70e2d 0x25e62cb84db0902 0xf624bdc8ef0d85 0x11141ec497d8892)))) (q (q (q (w 0xe2429e497f877a 0x260e10381429303 0x261629885330c6d 0x1b2c2a386f70dc1) (w 0x1bdc38b85ea8dc3 0x6dc25289878d96 0x12824c4c5290b6a 0x14a427c86e18dc2)) (q (w 0x1104438498b88fa 0x263e294849e931b 0x314161841b04e5 0x2646294854684e7) (w 0x1b0a4c9c563093d 0xcf42a546c38dee 0x1c4644d8710867b 0x11da44dc9770d95))) (q (q (w 0x22043ad4977885e 0x1b32440c7ab0f72 0xe8c23b46cd8dca 0x265e2258476932b) (w 0x26661d1844908ed 0x266e222842308e5 0x1732364c9590d91 0xf9c3d7495989f2)) (q (w 0x20dc2208770933b 0x122c4bd85d2933f 0x1aac33282729343 0x1aae46383ca84e7) (w 0x1bd2362c6e50d89 0x130440e46f591de 0x143c2ef48c789ae 0x268e2ef886491df))))))) (q (q (q (q (q (q (w 0x56a4d2c055095d 0xf6c2a649a7885e 0xd9423c49a98b96 0x186630c80089357) (w 0x4bc09880750221 0x16d44d4407582be 0x12ba4d6c3a10223 0x26be24084d90b3a)) (q (w 0x12824d8c39508ed 0x2c07e49b388fa 0x90439749b5801a 0x1a2c34449b78486) (w 0x26e61d0854c8d13 0xcb6196847d0945 0x21a24ddc2410e61 0x1caa4dec733048a))) (q (q (w 0x17ba4dfc84b048a 0x1bdc36549c19136 0x1bde21784728d97 0xb2616982c903e9) (w 0x12c24e1c4810955 0x175417c49c58a4e 0x1a2c31e42f989f2 0x209c15f87448c7b)) (q (w 0x2726454898c938f 0x272e26b84d31045 0x17744e6c5810929 0x209c18e884e939f) (w 0x25ce02b897293a3 0x7224b1c05712c5 0x64413441c9831e 0x171e27a85c684d3)))) (q (q (q (w 0xce229fc4f10a7d 0xc4419b43398622 0xf0618983c0866f 0xca2193c30f064d) (w 0x63c0e24329861e 0x71e0c781c6838b 0x148229ec4f10a79 0x13bc291452189de)) (q (w 0x6ae0c681aa8a47 0x9da0d6c18d0359 0xa9c05a4277831a 0xa9e2788980816b) (w 0x142a286c4e70a19 0x139c284450b89ce 0xcbe184832e8a13 0x11fa29ac4e90a69))) (q (q (w 0x6140d1447f89d6 0x252e2c8894a8347 0xa12196c4b70659 0x16444e7498181be) (w 0x23ae18788ea939f 0x26124c5c4b51315 0x12fc4c4498589d2 0x125e0c284969313)) (q (w 0x2230bc6170011 0x1854004460f8c1e 0xb630e802c8013 0x78a30ac65103c5) (w 0x195c0f1461d8ca6 0x86632e821883c7 0xa82328c6770541 0x19ec15046538cf2))))) (q (q (q (q (w 0x195e34e83468543 0xd1a32ec6a3068d 0x1a9c1a346778d4a 0x19e635d847e868f) (w 0x15ba23fc6bd08fd 0x1bb42b7467b8dd6 0x18e638986388adf 0xb2328c7130ca1)) (q (w 0x1c1c329402d8e0e 0x19ee383867a8ca7 0x18ea316c6e50c59 0x1a2c10c463b8d72) (w 0xa8634582a08433 0x195a30ac6ff0c29 0x1c0430746578dfe 0x1876380861c8c1f))) (q (q (w 0x19e2321c6ef0c85 0x1b6400446798dde 0x78e36c81e28013 0x18fa32ec6d90cb9) (w 0x1adc346463f8d6e 0x185e35b86168d17 0x7233bc6b70ced 0xc4c00e434f869e)) (q (w 0xc3e187801c8627 0x72182c3050039 0xc5400e43118622 0xd2e1a5801c862b) (w 0x721a9c3530039 0x1fd400e468d9002 0x1a8e3ee801c8d3b 0x72352c8150039)))) (q (q (q (w 0x1fe400e46a7901a 0x1ae63e2801c8d6f 0x7235dc8050039 0x1eac00e46bd8ffa) (w 0x763a1801c8db3 0xd5200dc01b06a9 0x441aa46e58f06 0x5e00b83548023)) (q (w 0x2d21aac7970dc9 0x1e0418240b58322 0xc560c98314860b 0x19e223fc18b08fd) (w 0x1e4c34646798316 0x1a763c3869c8d1b 0x1a92351c77d0d45 0x1e6c35346a58f46))) (q (q (w 0x1ade3c586b68d4f 0x1aea35cc7790d71 0x1e3c35e46bb8f2a 0x1b663ba86d88d7b) (w 0x25c200ec7390039 0x22b417946e5833e 0x67c24546eb910a 0x67c45e826c8ddb)) (q (w 0xadc15c87548ddf 0x135c266881a8dff 0x96c12c86688e03 0x1c1e13a826f033a) (w 0x1bbe46086c10ddd 0x4400b801b1021 0x25bc136471390c2 0x1c3c38486250d86)))))) (q (q (q (q (q (w 0x67c26484f90b9a 0x1d0e06f82808e73 0x1df6290820d0bc1 0x1e062d288d105ed) (w 0x1e0e12384f91371 0x139c0fb835d0c6d 0x1ed23c3c4870912 0x23523cbc7bb0a52)) (q (w 0x234c43647ab848e 0x1314268881a8f8b 0x1f3426587c68fbb 0xae415f873a8feb) (w 0x1df63be85dc8ff3 0x1baa3fec3a308dd 0x1b1424346eb856e 0x1ce413685630cca))) (q (q (w 0x159c27c819f0992 0x149c2f547398e72 0x16042d984b11003 0xeec1dc88b0900b) (w 0x6cc0dc8668901b 0x10c621888dc8373 0x26ca334c58307bd 0x90c17e4815836e)) (q (w 0x139c27485469163 0x61c0c281d6917b 0x113c1de891c91a7 0x3cc05c491d8b82) (w 0x3340898263077e 0x19dc369850c819b 0x25c612f828092df 0x26e626984c91099)))) (q (q (q (w 0x19fa4e9c5c30bc1 0x17b20f1c2c703c6 0xf742d982c7885e 0x27560db84a28cff) (w 0x1a8a4c7c47d131d 0x275e00880170036 0x21fa4ecc56704fd 0x13e4242487f910e)) (q (w 0xc1c18687ff1026 0x13b42e6886293b7 0x19f416249dd89ce 0x19f622880e8858b) (w 0x249a4efc5b90b9d 0x8542f549e189f2 0x195c368850a93c7 0x7dc285465789ce))) (q (q (w 0x279612e827e8a17 0x128a4f3c4eb090d 0x13425149e98ad6 0x85410989b293d7) (w 0x27ae02589ea8427 0x17b24f6c47d0909 0x139c4f349ef8b7a 0x27c648585cc93cf)) (q (w 0x7624f9c041061d 0x5c34649f5804e 0x27ca4fbc0110036 0x35c07449f3831a) (w 0x27ee07c828693f3 0x275a4fec42f01d1 0xcac4fe49d78fd6 0x18740d887c293fb))))) (q (q (q (q (w 0x16f42f5461d8c1e 0x280636686f893ff 0x280e33b86d30a11 0xbda36dc6db0a69) (w 0x5c35b4a058562 0x20c6418801b0022 0x281e17d866103b5 0x1792449c89305ed)) (q (w 0x179c43f4a098b86 0x282e17d868110ff 0x128a364c6c903b5 0x11f425c881506f6) (w 0xcac074437b836e 0x170c2ef4a0d81ae 0xaf428389a0941f 0x19d436749a18336))) (q (q (w 0x24de49b82f69423 0xbca1d8c3b10c89 0x1b242514a138cc2 0x285625c847d036e) (w 0x281a4a3c4d5128d 0x9240fa4a17835e 0x1614257424d849a 0x10443ec4a1987c6)) (q (w 0x6c00b86a69437 0x179c1404a1d90ba 0x1d9417e4a1f8d02 0x64449483549443) (w 0x7120c8c3150622 0x288e25784ab044e 0x282a512c4391191 0x6dc5034a0b8486)))) (q (q (q (w 0x28a629280e8944f 0x151a476c5b511d9 0x1b8c24389b30396 0x28b61df83129457) (w 0x9fa517c07f0285 0xbc0534a318376 0xae42e64a338152 0xe1c1ea8336946b)) (q (w 0x8a404a4a3780ba 0x1c520acc15902ae 0x16d44b242298cf6 0x7bc17649658a52) (w 0x4e404242eb85d6 0x2a4100803706e2 0x16d447440378146 0x17e42ee413989f2))) (q (q (w 0xbb628785dc8403 0xce21b8c6ad0795 0x3b445148e980aa 0x269602989a49473) (w 0x17ba248c5110921 0x3c41ee49c5938a 0x89c25481c69477 0xe1c19c44a980be)) (q (w 0x16641df83df07ba 0x25604a815a947b 0x144e28981a5091d 0x12b251fc4f90221) (w 0x123a0aac4ab02aa 0x12043094a418902 0x12040aa4a4389b6 0x121a522c59709b6)))))))) (q (q (q (q (q (q (q (w 0x9fa523c47d096a 0x1bc2524c1870312 0x12042c44a4b8bce 0xfbc3f94a4d8b1a) (w 0x18ec21c814c949f 0x35c0b282810ce6 0x3b43af414d8f86 0x16641ee810d029a)) (q (w 0x1f0c12b83fd07fe 0x18ee15c8738829b 0x204c33685b50cf5 0x1fec23985f50502) (w 0xf7406b8101029a 0xff41ff830d0616 0x1f0c12b859907f6 0x29463018472829b))) (q (q (w 0x534529c2990fb5 0x29562fa8472829b 0x53452bc2970f51 0x296615f8704829b) (w 0x2962528c18314a1 0xf4a52cc41b02c2 0x1fda357c4410d5e 0x1baa52dc14d07ca)) (q (w 0x1d7c3a087250482 0x5740bc817d0302 0xa5c23987db0f52 0xff452d87fb0532) (w 0x1f0c0a687f707f6 0xbd449e85ea8dd7 0x1a0c38a8703127b 0x95c15c867b0dd2)))) (q (q (q (w 0x296e2da830d0616 0x1f6c405881314ae 0x29442ff85f514bb 0x29861f287fa94bf) (w 0xfec1fe86eb14be 0x5363e1814d0fee 0x11ca375ca5f08e5 0x298e2fa8a5f82f2)) (q (w 0x1fca52aca550ff5 0x299e4078a6587e6 0x33c0a1414d829a 0x35c1404a6980f6) (w 0x16d4374845a94d7 0xc34185847102ba 0x1c1222dc2b904ae 0x1d04536c2bf0836))) (q (q (w 0x24b2537c15d02fa 0xc2c12b82b90dd2 0x11244b5492d861a 0x29c6040887c92d7) (w 0x37c18583090d5d 0x6c00883048d5f 0x9ba53ac3a314e7 0x134c2d246ab8d56)) (q (w 0x169430f86f294ef 0x29e61d284768c3f 0xf7a53dc0c504dd 0x8240d54a7d8b3a) (w 0x2a06089874094ff 0x2a0e186830913a9 0x1d7a53ac3a914e9 0x1aa417b4a819502))))) (q (q (q (q (w 0xc2c06282b70796 0x5a4354ca57060e 0xc341838922950b 0xc2c2d986e8950f) (w 0xbc0854a89861a 0x42545c0cf0286 0x2a3623c844d06ca 0x1ffa547c5f514c6)) (q (w 0x273c3f98343098e 0x18401986911016 0x42c54483a906c2 0x54c2ee83950022) (w 0x298c5478479089a 0xb6c09a87a904ae 0x48408f81730856 0xc1c40483090546))) (q (q (w 0x11ca0a9c5f50b16 0x170c0908173151a 0x202421585e30bc2 0x298e0a985f50b16) (w 0xe9439281670d51 0x5e4202844d08ee 0xaa42f084270022 0x298c3a0811f0236)) (q (w 0x293c3fd85f502a6 0x162c0a687c31012 0x1f6c1828a65101e 0x46e532880f0532) (w 0x9c40a9c6250d8d 0xf741c383de8553 0x2dc404801b060b 0x1fea531c5990166)))) (q (q (q (w 0x17842fa8a4f949e 0x2a143a04a8d8b16 0x1014213842d0ff6 0x298e3ed8a63151a) (w 0x2982542c15d0285 0x162c546c5e10bea 0x2a3c2138a60951f 0x5940b48a8094c3)) (q (w 0x1c942268a789503 0x5740b081670ebe 0x9bc31a812e951f 0x1ea412b82b7018a) (w 0x10ac3a08a8f052e 0x10141f287fb0bea 0x6c2c58a8d021a 0x1f6c53187f714c2))) (q (q (w 0x9ba097c8090532 0xadc06286e90cbe 0x2986186830b04ae 0x1abc3af4a6394ae) (w 0x298c3a08113151b 0x17b44b68484951f 0x178c27b851b0ffe 0x1124259801b084e)) (q (w 0x1fdc1ee85b1085e 0xc1c40485f5151e 0x2cc05b858b061a 0xf7c1c3845292db) (w 0x1d7c35787f707ba 0x44c53187408d5f 0x2cc05b896d0d5e 0x4bc2bc85b314a6)))))) (q (q (q (q (q (w 0x1abe2cb85b0825f 0x177435684050795 0x9bc2d985f50cce 0xf940628a610ff6) (w 0xaac2c583070616 0x25b614b87a904ae 0xc1c18580c50d55 0xb7c106896c8d57)) (q (w 0xa8c0898741052e 0x10d452a496d8fb6 0x19cc30d83d3085e 0x4dc3d482570e86) (w 0x47406f82db0266 0xc2c184896d0ebe 0x191c0ee43d38546 0x1bbc0cf8243086b))) (q (q (w 0x136c26e87ff1016 0x18418384b3147a 0x16c42fa84528c37 0x4cc3d4810b0c36) (w 0xaac2c5811305b6 0xe1c05882990fb6 0x2dc2cc83dd07be 0x104c35443878166)) (q (w 0x47445187fb1502 0x2cc05b85990e82 0x1f6c1e987f7070e 0x46c09782a30532) (w 0x2994407814d0f86 0x47638789008237 0xbda097c4c31505 0x1fe43824387943e)))) (q (q (q (w 0x104e12082fa87a7 0x1ea430dc1b71241 0x202453a4673852e 0x202c202845b0d53) (w 0xa5c3d48a5b125a 0x8a4438445b8b6a 0xc34185842f0b6a 0xa5c3d4845b04ae)) (q (w 0x21ec44d849e8453 0x116e18683090a52 0x46c4098229149d 0x1f0c0a68a65101e) (w 0x5361f387f28237 0x2994407811b14a5 0x165c26e85b08237 0x127e26d86ae8453))) (q (q (w 0x11c23a1c15d1361 0x172c0ae8395080a 0x1b7c38582fb0a9a 0x1b1c36086c50d12) (w 0x204c3ff84f913b6 0x2a1c0cf82a89137 0xf6402e83dc8553 0x25b61f787fa925b)) (q (w 0x22c085815d029d 0x6c4315806100d2 0x90c490861d03ba 0xd1414c87db056a) (w 0x1400188070efe 0x189413687c3000e 0x2ec33a864f0c7a 0x24ac0cf82a90d8e))))) (q (q (q (q (w 0x3bc14b87a904ae 0xc1c3af8121053a 0x4c08687c3061a 0x137440584b30236) (w 0xe26d87ff0fe6 0x10bc001844b12d9 0x3bc07440038fe6 0xe08d83350006)) (q (w 0xc1ff83fd1259 0x3a2001c5990236 0x19d433940058666 0x12cc54180078d9e) (w 0xe3e180031006 0x1f0c3f98007025d 0x7041c6853c800f 0x16c2045c4af0956))) (q (q (w 0xf7a0e0c5990bfe 0xcd42cc858501de 0x15dc0e0808a8553 0x12bc02d83df01d2) (w 0x123a199c599066a 0xccc4b643458a1e 0x1c40182a90fe6 0x1512001c11b0006)) (q (w 0x6aa003c48510ea 0x297208dc4930a3e 0xaa62fa85ff0c06 0x1fda28fc17308e5) (w 0xe001814d829a 0x202c2da84bd08b5 0x116e2fa85ff1026 0x1b3a25ec3e70fed)))) (q (q (q (w 0x6dc4454545928a 0x18ae12b826e8c3b 0x24b2176c59105d9 0x178a31ec5790b06) (w 0xc53346739356 0x1dfe12b867a8007 0x239a403c3a908e1 0x5c354487587fa)) (q (w 0x239e37885a48d53 0x32c13183bf0171 0x5c53940b981ce 0x26ae2878a0e8197) (w 0x1aa61d188090d51 0x12065c8090195 0x2026224800581de 0x148a4d8c0bb0215))) (q (q (w 0x11144704a0f841e 0x23be2c888ee91c3 0x293e22284490195 0x1d04529c2c30d55) (w 0x101421384291026 0x37c359888494ab 0x1ea412b8a548d67 0x95c5294a55852e)) (q (w 0x204c3a082970f52 0x29760bc845494a7 0x204c4058a5b0fb5 0x296e2fa85ff0c06) (w 0xadc12088ff05e5 0x5f43ed87250e82 0x11e40ae81830302 0xa5c3d4825714b6))))))) (q (q (q (q (q (q (w 0xaf449d48ff94aa 0x10a40b984709277 0x203c47f87c294ab 0x12d44c748ff94ca) (w 0x91c1d0854a931f 0x1ace359875e94b7 0x10bc1858309088e 0x32c22686b28ebf)) (q (w 0x10bc18583090ebe 0xc2e52b8a4f0fee 0x1f6c3a082b70d55 0x2994407829902fa) (w 0x1f0c3d48257080a 0xc2c2378477052e 0x1f0c532880f11fe 0x1aae10685228617))) (q (q (w 0x203c18582a90f85 0x108c52942a994ca 0x29bc375430b880a 0x203c52887db0f86) (w 0x203c3e1830b14ca 0x200a359c5c914ca 0x76c09781af0962 0x1a6c348864f11b2)) (q (w 0x135412280690686 0xdfc40587f30e4a 0x32c35483a50706 0x1f0c18383090d66) (w 0x276a359c2a9072a 0x4bc0d7880312f2 0x193c36088d903b6 0xd0c34d86930d22)))) (q (q (q (w 0x1c9426a824500d2 0xe941bf880b0fe6 0xc1c18480cb0d52 0x100a375c5c9072a) (w 0x1acc2c085850616 0xaa437585c90006 0xc2e3e18a65101e 0x299440785990299)) (q (w 0xf6425e414d8616 0x6bc40184b10b0a 0x193c46c81db025e 0x1a41a1869b0d22) (w 0x202c3f98725048a 0x1aa41d2838306fe 0xc1c18484210196 0x162c2d884b3072a))) (q (q (w 0x16043be430b8bea 0x6bc40189790962 0x193c46c81db025e 0x1a41a1869b0d22) (w 0x202c3f98725048a 0x1aa41d2838306fe 0xe5418383090196 0xeca25ec5f50b16)) (q (w 0x17042ee85530302 0xc2c23984bd06a2 0xaa43e185b10966 0x53440985f50b16) (w 0x1522185ca65101e 0x914294812f116a 0x202c3f9872509aa 0x13dc06586a9074a))))) (q (q (q (q (w 0xc3e185dd0806 0x203c2fa858b072a 0x1a4364400394ca 0x1c9426a8245025e) (w 0x1aa41d2880b0fe6 0x6dc00184210196 0x15e42be85971006 0x1f0c0a688130616)) (q (w 0xe1548a65101e 0x1fdc06584471519 0x1f0c0018a4f0702 0x9f443f40038552) (w 0xd8c2c585dd1512 0x200c52189db06ca 0x1b0446c81db025e 0x1a6c34986910c9e))) (q (q (w 0x135403482450686 0x1f0c1838309085e 0xd841ca8a65101e 0xea440587f306ca) (w 0xaa400183ab0e4a 0xd0c34a86848197 0x90c03482fd029b 0x16c417f84b30fb6)) (q (w 0x17742f185790556 0x57418383090b16 0x290c401427d88e6 0x1b0446c89db025e) (w 0x1a41a186930d22 0x9f426a83070612 0x299440787c30196 0xd941b08363072a)))) (q (q (q (w 0x1c941d4880b0fe6 0x32e15480030756 0x290c3ff84c71135 0x16d4123845b1006) (w 0x180c23288130fb6 0x202c39280cb0bea 0xea41b283ab0fe6 0x203c154800306c2)) (q (w 0x152a001c96d14ca 0xae413640cb8486 0xe00187f2825f 0x9f61d6807f0155) (w 0xf62154c2db1175 0x58c46a42ff8672 0xc2e1de83dc8613 0xeb62f284f70a99))) (q (q (w 0xa1a22dc5f91175 0xadc3c044bd8b42 0x114e1a684528a93 0xc5328291101d) (w 0x1a4610381aa8afb 0x1a4e41383e7106d 0x3a41ee83351459 0x1fc09e469b8b3a)) (q (w 0xfd41a346a98852 0x1040d546b386be 0x123c30982050d93 0x143c45d85dd0b02) (w 0xb3c50446eb8be6 0x31c30c472583ea 0xef44704741817e 0xa9408f475f8842)))))) (q (q (q (q (q (w 0x21740088a1c8f87 0x9c30c86b28fb7 0x9b42e7826f0b9a 0x1ffe3e181568fe7) (w 0xb82401c0f101d1 0x4ba170c1e503de 0x19ea097c1850312 0x1e242cc83dd076a)) (q (w 0x19b4445842f0866 0x61c148877704fe 0x226e2da818b0312 0xbec030815d0215) (w 0x179c306868103aa 0x1ddc121827f0ce2 0x6140c481870522 0x17cc3cc80bb03ab))) (q (q (w 0xa643bd889b0f42 0x17fc0ea87989137 0xa643bd889b0f1a 0x1a0417a41d58176) (w 0x22d614b87729137 0x1e342fa87a1025e 0xa0c33688c107ca 0x3ac07687770f12)) (q (w 0xa643bd8189030e 0x59450540eb81ae 0x17cc3c687990872 0x230409787a10bea) (w 0xa443bb82850cda 0x35c0758757030e 0x75445a82990ef6 0x75618e848881d7)))) (q (q (q (w 0x7523abc0f107bd 0x16920eac18b030a 0x128245ac60d0df2 0x1e72470c5a51402) (w 0x60405448ff87d2 0xfcc3c2496d875e 0x280612188d293b7 0x1282473c5e711cd)) (q (w 0x19bc2f549c19382 0x28761b583269413 0x62c0c483b70cf5 0x10cc2f44a2d8b6a) (w 0x276c3ce4a4f8b6a 0x12b2529c29713b7 0xa643bd4a578aea 0x2924516866c94c3))) (q (q (w 0xfa4148879c945b 0x9b23ceca2d0eee 0xaac4664a2d8c4a 0xdcc1078520919b) (w 0x19ec33689208a43 0x62c0c481870b66 0x24820c5ca530ee6 0x298e3228a498bce)) (q (w 0x3ac1384a019402 0x294c3b981850312 0x299621585e081d7 0x9b406282ab0e6e) (w 0x1dcc0c2818904e2 0x292432f418594a6 0xa443bb818b030a 0x61c1f2878d0bea))))) (q (q (q (q (w 0x162c5298773076e 0x6163ce87a111fe 0x7520c4c38108f1 0x1b143c2818b899e) (w 0x16343c8812f0cca 0x162c3d08a530ee6 0xe0633a892083ab 0x1e443c2818b0d8e)) (q (w 0x16c414884df0eee 0x6143c48599030e 0x62e529877303aa 0x189415c84110239) (w 0x17fc07587a10f1a 0x294c3b9818b0be6 0x13543c2418b94c2 0x62c3cc824311a6))) (q (q (w 0x75653086650c1a 0x28043bb40eb81d6 0x294c3b981870522 0x61e259818b0f32) (w 0x2982097c12f0f41 0x162c0974187830e 0xa643bd80eb0b62 0x1dcc2cc81d5030e)) (q (w 0x3ae0c2878914a6 0x4be2d28a4b1241 0x10419341858982 0x14541d48560830f) (w 0x75621386728317 0xede0c083af08ed 0x16222b0c4bb0b49 0x257c05a81150b8e)))) (q (q (q (w 0x3ae07589da8ce7 0x11fa33cc30d0cf1 0xdcc507430d861a 0x5562cb815488ff) (w 0x26aa39bc5991145 0x165c52647738b22 0x1aa60bf86a88eef 0x1e0a359c4e70d65)) (q (w 0x4c51e477b898e 0x1e16273896e8f07 0x1baa3c4c1651449 0x15e440246eb8b1a) (w 0x1e4625c88148f1b 0xd1a375c4df0dd5 0x248a3ccc407081e 0x10ac154479d88fa))) (q (q (w 0x178c29081428553 0xe060db83808a43 0x12e410983b103ad 0x2b430b4213836e) (w 0x1224141802913d6 0x230436085e704e2 0xc12b86470c8a 0x12e40cf847d04f6)) (q (w 0x15ba1d8c0eb036e 0x142c30b85b70776 0x1e1c012835d0a86 0xe043638489090e) (w 0xec40ec81d70092 0xc32c86150da2 0x12e4251837b04f6 0x95c109847d036e))))))))) (q (q (q (q (q (q (q (q (w 0x3ac3c884e9033e 0x16e4406856e8427 0xec6075835d0cae 0xec42df83b90add) (w 0x121c2a181f70426 0xc1c086c70912 0x1e44274837b04f6 0x128c0ec804903ae)) (q (w 0x12623e81b70972 0x22421bdc42b0e7d 0xdac2f143b18be6 0x142e1b481868773) (w 0x16fe13881530911 0x27da32bc91f0941 0xb642f147879092 0x2c06a42d98a2e))) (q (q (w 0x95c22e47a18026 0x6260c4847288bb 0x11d2402c42b0bc9 0x1b92406c3a90852) (w 0x287c17a46e58d82 0x12c071481584ae 0x3a2448c28104fe 0x1692028c05100aa)) (q (w 0x228e438888d911a 0x3422580f30d35 0x22cc2f748d38032 0xd7427e86369167) (w 0xd760758489090e 0x3ac21d843f0c6d 0x1c3c34482f48877 0xeac1d28010887f)))) (q (q (q (w 0xec62cc83b091ff 0x261203ac0eb00e9 0x3ac383491f81d6 0x6e607581b88e0f) (w 0x22305c0eb0c15 0x3ac307400981d6 0x186607586188c1f 0x185a308c0eb0c21)) (q (w 0x3ac32c461781d6 0x196e075865a8cb3 0x185232ac0eb0ca9 0x3ac31b461581d6) (w 0x78e07581e28c6f 0x1d023f9c0eb0fe5 0xc6c24240eb81d6 0x33c408431b8c6e))) (q (q (w 0xfbc41247418192 0x25be30b86589247 0x18a24c2c19f1055 0xe7c2a5460b8c16) (w 0x4400b86bc8c53 0xd1a4d5c83f0036 0x282449046198c32 0xf724edc1bb0a66)) (q (w 0x27ae1df85a101ea 0x9c21dcc3690771 0x280612b89f7833e 0x50a504c18308f1) (w 0x47a106c20f041a 0x42a107c0b707fe 0x3a2507c0ef00a2 0xb7a512c69b0672))))) (q (q (q (q (w 0x14d251ec1e503de 0x3144a94215842a 0x14d643c88c10836 0x254e1b7836508e1) (w 0x205a524c2b714f5 0x2082525c3e907e6 0xc6430c4a4d87e6 0x75c32487168c33)) (q (w 0x14a425f81b70bd6 0x24640ee4a538b6a 0x29860d784b09233 0x772533c3f11355) (w 0x17c2554a6f833e 0x13cc2788a73895a 0x19ae33581da94eb 0x21ea540c58b0bbd))) (q (q (w 0x233c2d24a838b6a 0x13bc27a8a80950f 0x2a2618e879c9503 0x17ac438843d123d) (w 0x22d645a81dc951b 0x18da547ca4d10c1 0x179c30d4a918a02 0x2a560eb8a938c8a)) (q (w 0x95c0ee84a704d9 0x1b2424644a7833e 0x13bc0f58a97891e 0x1a40ed4a9989e6) (w 0xfcc14c88609537 0x16c0e248219042 0x2a7e0b088d4953b 0x20fc2ff83af0aad)))) (q (q (q (w 0x94412984dd02aa 0x7c427881eb151e 0x2a8641084f309de 0x42c06780c90621) (w 0x237c13f4aa382f6 0x1bf43788675110e 0xf461e88284954b 0x2a9e0fc81fd090d)) (q (w 0x2aa615682b50cb5 0x1aca555c89d05e9 0x24040de853101d6 0x17ac2f6826f0b9a) (w 0x221c46088791242 0xbd434086830bce 0x1ace15c85b504ae 0x2ab62c682971531))) (q (q (w 0x12e40db819f1529 0x2a5414b87b8952b 0x2a844298aad1092 0xa443e94aad8462) (w 0xbfa556caad155f 0x27a413f4ab1925a 0x1bf433a81b713d3 0x2a3a559c6f111b2)) (q (w 0x183c3174aad955a 0x182c035460f84be 0x182e321865480d7 0x18be2db840b0b95) (w 0x2aba321ca2d0e35 0x8c414b87b9152a 0x137c4248aa110a6 0x2ab40f881eb04a6)))))) (q (q (q (q (q (w 0x2a942d248219042 0xae44d14a2d885e 0x268e27784f50556 0x23a61ef88e90215) (w 0x21821e8c67507a1 0x223a410ca4d1042 0x2192430c4f309de 0x21742d8858b0c76)) (q (w 0x13bc27888210ab2 0xa2c3dc828f0fd6 0x163454c459b8b36 0x166c526c849111f) (w 0x29d40e2428b8516 0x20fa2cdc597095a 0x186c215885302aa 0x7ac14b87b905be))) (q (q (w 0x7ae27981f309e2 0x7ac2f382431135 0x177414c87eb0556 0x13d4432858b1502) (w 0x13c4410855910ba 0x7ae14587d309de 0x67c52388db0425 0x7c4278859a83e7)) (q (w 0xacc0f941f189e6 0x212427c87390582 0x1ee40f88853111e 0x21820f9c7d3052a) (w 0x262c5298849032a 0x7c41218853036e 0x21740f581f30fd6 0x13bc27888210ab2)))) (q (q (q (w 0x7ca0f5c28b0fa6 0x2194300885d051e 0x21220f8c1eb0bee 0x2a643dc8243152a) (w 0x1fac14882970fa6 0x17cc42e858b03e2 0x17d441f815510a6 0x7ce27984f103d6)) (q (w 0x1ee4145c1b708b9 0x214c14882970fa6 0x1fac27984f102aa 0xb7e0f9886503e2) (w 0x13be54183810e35 0x7ac2ff873910b9 0x20fc14b87b90572 0x1fac0f9886505be))) (q (q (w 0x7ae14b8a4d03e2 0x1c2c46c86c31455 0x7c623e87030e12 0x16d4366871910f5) (w 0xb7e0ca81dc83e7 0x13c627e84fb0c6d 0x1532279c8a90bd9 0xaac17a44f58732)) (q (w 0x13f644a826c89f7 0x21242cdc19f04d9 0x230430d885309b6 0x17de34086830bce) (w 0x2562300c66103b9 0x229c17a4661887e 0xce241fca831043 0x67c27e486180b2))))) (q (q (q (q (w 0x137c42988490c36 0x16bc2d689a309ba 0x95c14c87eb03d6 0xa443e982970f72) (w 0x90c2fb82f489fb 0x268c12b84fd10ba 0xa5c3f587d30f72 0x16b42d782990522)) (q (w 0x65424a41eb83d6 0x17de12c826c89fb 0x17a621b85310bd1 0x128a368c6150da1) (w 0xc8c24441b98372 0x14b42a544898342 0x6d4308437986f2 0xbd23dcc6550947))) (q (q (w 0xacc2e647d38486 0x14bc32a47eb8b72 0x214e2da89749093 0x217615e823f05e9) (w 0x21ea432c3590a99 0x7ac547488f9326 0x226e12082f483d7 0x9b246dc5630941)) (q (w 0x189417a89210396 0x18ca4bac6890cea 0x185a004c8910012 0x31c3084633836a) (w 0x19dc0cd86589123 0x197435a841e9317 0x141e28385cc883f 0x1976211842913ad)))) (q (q (q (w 0x1732154c5f90551 0xaf428346b58b72 0x264e0e589b28a0f 0x1ad24d1c25d0cb1) (w 0x70c2574a2b8562 0x27d601089f4948f 0x86010802703b9 0x9d211ac2350ca9)) (q (w 0x17ba526c197056a 0x65c24b4a538a5e 0x8dc32a449784ae 0x102c3504237847a) (w 0x8ec11a4a75882e 0x20e4215874a846b 0x206421587448477 0xdee1bd87e29503))) (q (q (w 0x17da547c42b0e79 0x10ac39a45f78566 0x159c2e547358ee2 0x107c1af88649533) (w 0x1a4601c869090cb 0x21961bc83f510c9 0x1232550c2b505e9 0x36c4b84aad89b2)) (q (w 0x25c628e81aa81b7 0x4b6096812b05ed 0x7d2556c4811559 0x7ac47541f583d6) (w 0xc0e0f5830291d7 0x2432167c1eb059d 0x7ac499490d83d6 0xb260f582c89267))))))) (q (q (q (q (q (q (w 0x4248bc1eb122d 0x7ac00b401183d6 0x6e0f5801a802f 0x1c92126c1eb0499) (w 0x7ac47f472583d6 0x7444f2823483d7 0x1ae2be861100d6 0x15320e8c0110db1)) (q (w 0x185416242358486 0x4400d86b8858b 0x279629480ca91ff 0x1aea557c01b0d49) (w 0x2ad6008801b002e 0x6c0e8c01703a1 0x2ae623e8486956f 0xc3255dc56704d9))) (q (q (w 0x5c5574abd8cb6 0xad432c4aaf8022 0x2aec2e74abf855a 0x2b0627c848a9577) (w 0x2b0e06480cf0d79 0x2b160c1817d0e7d 0xb9617382e503e9 0x4400d80170039)) (q (w 0x2b2610285e2958f 0x186247fc01711fd 0x14bc2f5431f863e 0x111c2268ab68c33) (w 0x17ac10a82f4889b 0x17e41d18474842b 0x278e4f182f488eb 0x25be05f80c712dd)))) (q (q (q (w 0x12b2565c91f0bdd 0x17d45324acd854e 0xf6e1ed895894cb 0x1c4a567c5390959) (w 0x88c0ad4ad18846 0xeac3894223844a 0xebc23c4ad3874a 0xbb256bc5f915ab)) (q (w 0x91c17c4ad98bf2 0x242e485895c85f3 0x124c247836b0a45 0x11e452e846e95b7) (w 0x17741a4834d06ca 0x1a243734a5d8efa 0x2b7e29384ac95bb 0x124c247803f1439))) (q (q (w 0x22e645c8280807f 0x287629581bb0941 0x6a27fc4ff1521 0xbea548c4230852) (w 0x158c1ae4ae195ba 0x2b96193890c95c7 0x2b4228fc42b0a3d 0x2a440e84ad18852)) (q (w 0x109c55b41d18846 0x5f43a84ae78842 0x3ac186856e95d3 0x15be4c389b281d7) (w 0x26ce20b840b0c6d 0x1962368c6d10a11 0xb9c1434aeb8c7e 0x19b44608a4895db))))) (q (q (q (q (w 0x2bc6123881495df 0x2bce21084270e25 0x1f3a57ac2a71489 0x23640244af78522) (w 0x16fc32f832315f3 0x67c23e8a9304e2 0x67424b432384ae 0x124508806a892f)) (q (w 0x67c54a8a9303b2 0xba2035c1b704ae 0x14ee29d838d0722 0x1b1c35f864f15f1) (w 0x95c23e819f090e 0xc1e183831e9423 0xee218fc49704e1 0x104364832705a6))) (q (q (w 0x143c26c848d091e 0x2b8a364c4810b22 0x17bc2f6852f0a5a 0x25c42494ae393de) (w 0x219a4b8c591091a 0x12ba57cc84d098e 0x16441a2405b80b6 0x6340c984cd0f26)) (q (w 0x122402443458966 0x19c4360860d0d9a 0x95c0cf847d0cda 0x4c403b807495f7) (w 0x1de56684ae80eb 0x1e6a098c5911099 0x1a721a2c4d3068a 0x2bf600d8011002e)))) (q (q (q (w 0x15662ac85390591 0x186a126c7730499 0x2c0625c8aff95f6 0x2c0e40d881d0f8e) (w 0x292444ac8950c35 0x12e455c4b0584ae 0x2c1e45388de9573 0x23bc54b8205091d)) (q (w 0x143c2c885790af6 0x6e22bdc4df0be6 0x6e62b5825b04b2 0x290212dc2e502b5) (w 0xa443ea42e589b2 0xc8e25c83229483 0x10bc12b86430bd9 0x11cc3e385b30556))) (q (q (w 0x5f41488a5d0a42 0x2ec2c5881b033e 0x87c12946438856 0x252210fc0ab0146) (w 0xbd252ec1b114c6 0x2c263778a638d06 0x2c2e28d842d0bb9 0x2c3630d866f117d)) (q (w 0x124a24bc49704d9 0x1df2587c0350066 0x5f423c4b1186ca 0x2c4658885dc9627) (w 0x2bb2410c82110f5 0xc9c4b841bf837e 0x252a576c00d12e3 0x292228ec51d1592)))))) (q (q (q (q (q (w 0x1d3457b8ac984ae 0x2c5415b8aaa962b 0x5f437b4b158e9a 0x11dc213844c962f) (w 0x2c660bc85f508f2 0x23ea58dc19704d9 0x167c0df4b07960e 0xff61fe8120837f)) (q (w 0x2de05b83ff0781 0x221c46088df04dd 0xf0617a86810d06 0x9ba1ffc06303b5) (w 0x204258ec2571556 0x163424f4b1f80da 0x1e7625c879c893f 0x29920c5c5f90315))) (q (q (w 0x16445854a658b16 0x2a262678a889617 0x13fa50cc59d1431 0x139c27844ff89ce) (w 0x284625c8a1089e3 0x7c2024c19f0091 0x22f443241f1897e 0xd764f3835c90cb)) (q (w 0x2bea29ac2c30a69 0x57437b4afb8972 0x1c6c2b589448def 0x251629488bf1382) (w 0x270626a84c310a9 0x2062590c2910f95 0x2c52591c3e507ce 0x5b258ac8550486)))) (q (q (q (w 0x18fc070861700ca 0x36c0ee82fb056e 0x2c7455f8883110a 0x29742f3860d0d06) (w 0x197c33288c10486 0x95c13884b31046 0x1f1c0cf86af0452 0xa4440f87ad1606)) (q (w 0xf941f3858b0906 0x19659185f50afa 0x2bf206dc2b71639 0x62453281d50b82) (w 0x1d1454082ab02fa 0x19b44608a4904de 0x95c24f881d0c36 0xa443d687c71036))) (q (q (w 0xf9c59185f500ca 0x1834024406587ca 0xa643e0463f91b2 0x2c0e14c87a6910b) (w 0x194592c2990fbd 0xa643f2406587ce 0x19614b8064964f 0xee42ab8539122d)) (q (w 0x12340d483270752 0x164c26c848105ca 0x1a1a1dcc50f0bf2 0x209204ec09d0c5a) (w 0x1960328b2987ce 0x20e2583cb0705ed 0x18cc55f4b2b9602 0x42a319ca5d1292))))) (q (q (q (q (w 0x190c3d6494980de 0x190e2c585f50452 0x6dc03580e10505 0x2fc063825715f6) (w 0x206c3d6881d0972 0x190c3e383e7103e 0x1ae1f38291079a 0x1eb2321c0c50e79)) (q (w 0x1d32596c745018a 0x3143a54b2f818a 0xf9c5964b318f66 0xa5c591806500d6) (w 0x2074586882280d7 0x11cc21787c70f5a 0x10ac375829102fa 0xf9c59685f5093e))) (q (q (w 0xa5c591806b00ca 0x13c424240659652 0x1216371867080d7 0x8a2591c8db10f5) (w 0xd841934b338be6 0x2cde1f48064966b 0x164c48b89d303e9 0x16042ba85e0922f)) (q (w 0x2ce626787b293a7 0x1e1a372c8c10dc9 0x8740fa4b3b83aa 0xaac17883ac843b) (w 0x2cf612c826e875b 0x772566cacd12f1 0x132440d4b3f8482 0x1e324a3c9471046)))) (q (q (q (w 0x140c424478d8656 0x8dc1cc854d0a96 0x6c449045038d42 0x21261ca82348a97) (w 0x1b6a54dc2451535 0x164417246db8cb6 0x2aae555859a9683 0x1e9a5a1c2570b35)) (q (w 0x15725a2c299052e 0x1cf228bc51703fe 0x27da5a3c7c1056e 0x1b1c327862513ea) (w 0x12e40cf8a111572 0x1f6a508c1b704ae 0x54c13a4ab98b82 0xcb60db832c9693))) (q (q (w 0x227a3becab90ef9 0x12fc40e489f8482 0x245a4e0c9c11046 0xee436442d985b2) (w 0x1b2611982fa8773 0x2a5a48bc069167d 0x22ec2c082d305a2 0x7d2168c50f05da)) (q (w 0x2afc17b424b8496 0xbb60c0847085a7 0x21fa55cc2b710d9 0x1e0206fc44101be) (w 0x26940854abf8556 0x17cc2fd87ee967f 0x10d603484349697 0xadc17e889d0b35)))))))) (q (q (q (q (q (q (q (w 0xcfc3004b4d82d2 0x67c2678b0905ea 0x180646e8ae2867f 0x238237ac6f50b49) (w 0x13ae27584e90982 0xa4442f83f3103d 0x14dc4e148dd8fa2 0x270e2bb83d891c3)) (q (w 0x9fc12e84ff0b99 0x1ecc24084ad035e 0x110c21e87b50a4e 0x21ec2f5861912b2) (w 0x17fc3dd85b510e2 0x2b8c43b87b095c7 0x1a0c2f3888710f2 0x21b615f886d0d02))) (q (q (w 0xafc0b484150e09 0x105614b82990f4e 0xa140e280d70445 0x12ac25681af00be) (w 0x10bc29387b30902 0x21e443885eb12b2 0x1a0434185e7110e 0x90c41f82f50f6a)) (q (w 0x17fc0bc87bb0b6a 0x21b43ad84150f62 0x1e9c3df890f057e 0xa642d3857d0e76) (w 0x88e14b82910b5e 0x248420ac1b10f71 0x173c09486510f73 0x21e434085e70afa)))) (q (q (q (w 0x2f4136819d032e 0x1a0c460825704de 0x1ee2436c24305ea 0x15f405e886d0b72) (w 0x65c13786810bce 0x230412b826d033a 0x16e612182f50d06 0x123c2da84f71469)) (q (w 0x16e43a5874d0902 0x16ac13689dd032a 0x230412b8aab0b5e 0x179c30d868310f2) (w 0x1bfc12182f50d02 0x8ac11689a68b73 0x12b429382a70bde 0x248406b81af12f2))) (q (q (w 0x216424081791106 0x16e442788450ee2 0x2aac2a085af0b4e 0x179c30d888704ae) (w 0x1bfc12182f50d02 0x149c46445a78446 0x95c52487548b73 0x1bfc17a86831182)) (q (w 0x36422187f28f73 0x16d4441887101ba 0x184453a486d84ae 0x277443648778afa) (w 0x230443c85a70f72 0x1a0434185e7110e 0x1bfc2be824305ea 0x17fc3a845a78446))))) (q (q (q (q (w 0x17fc43447b98e92 0x65c20a486d908a 0x1a0447c86270ca2 0x95c094812d0256) (w 0x125a094c0c1017a 0x6d433a86250542 0x1c14437870f024a 0x95c05e81291202)) (q (w 0x194431b41258b6a 0xfd41be835f024e 0x21c42f58901146a 0x8cc11c88870e1e) (w 0x9bc58e865f0c4a 0x4962da812511f6 0x49e12b85ff10b6 0x21b4093883d0249))) (q (q (w 0x1bfc2be85a70f72 0x28d2092c22304ae 0x221c38785eb0a86 0x9bc58e865f0c4a) (w 0x298a093c5b504ae 0x1bfc121873d0a6a 0x1f2c2ff87d90faa 0x4961118291024a)) (q (w 0x12840ca847b091d 0x4a630686cd03ae 0x15ba095c0f1050d 0x17c0e2412d8376) (w 0x174a0ddc4ad0956 0x31420d826f0cc6 0x132424542878586 0xa8c09981188917)))) (q (q (q (w 0x297a099c1510166 0x4c19c41518842 0xa8c099811901d2 0x150e4968338892f) (w 0x125c2f085711561 0x154c2a881ba892f 0x4644e985e303de 0xc2c059813301e2)) (q (w 0xef43af84970b3a 0x6041d9817d02a2 0x17041a8846f08e6 0x466525834d0842) (w 0x13dc50882970f5d 0x2ccc2ee87c9105a 0x20d4415858b0522 0x2bbc441413395b2))) (q (q (w 0x154e3eb82570aa3 0x125c2ce81010615 0xecc09983bd0ebe 0x2cdc08c817d0302) (w 0x11cc2e0834d06a2 0x11140a8842108de 0x4ce59b87ae8233 0x27b2032c0651069)) (q (w 0xc744f641518d82 0x15be46d85ea892f 0xaac164821100e9 0x213426788248b4f) (w 0x219c26a88248ba7 0x17f42e9859105a2 0xee446342d18966 0xd162fe83451396)))))) (q (q (q (q (q (w 0x20c21dcc5a10ead 0x161425845d3966e 0x4ba328c59d07b2 0x1eb440e812f836e) (w 0x198e4e083f30f8e 0x5c19c47578f7a 0xfcc57e475f86fe 0x109c4accaf30f73)) (q (w 0x2a6c39849a78842 0x274e4e0866310ce 0x18344e986631049 0x95c0db82830ce2) (w 0x274c331885693a7 0x274c33187d693a7 0xa344d389990eae 0x1d7c07480d70532))) (q (q (w 0x10840c185fd08ee 0x11244d34663884e 0x269a3abc2990cc6 0xfcc59649d38532) (w 0xa0c33688c10c56 0x18d42d349ed84ae 0x1dbc062815f04de 0x27b442f87530e62)) (q (w 0x1f1a2d3c2ab04ae 0x27b63eb863587e6 0x1ef452fc3f30f59 0xc4f685a714c7) (w 0x19440d78a9d0436 0x3a41c180d701da 0xddc224833108ee 0x10ac14c875713a6)))) (q (q (q (w 0x60c14685fd080a 0xd844e78b308437 0x654563859b06ca 0x95c315826d018a) (w 0x1ee22d3c2ab05aa 0x1bf431285a703aa 0x169e2fe81890b4a 0xd162d383450e01)) (q (w 0xb7a168c29905a1 0x213433289cf0c1a 0x91406284a704de 0xaac16a88670ea6) (w 0xea41b2836100d2 0x1c4c398882503aa 0xa6412b834505a2 0x11cc22281891412))) (q (q (w 0xa344f685fd0306 0x86c53182d18532 0x2adc1d5821b8532 0x11140c48a090eea) (w 0xb7e2fe818308e6 0x6bc443859d1389 0x2c3455286f1156a 0xd5418883150b4a)) (q (w 0x272c00b801b11fe 0x2b4c1d581eb0fb6 0x111416f82d115ae 0x28242398189085e) (w 0x17f414c8183051a 0xb7e1d289a685a3 0x60c23b844912b1 0x108421385fd0532))))) (q (q (q (q (w 0xe0c3288662868b 0x86c0c7835506fe 0x109c14c845f05be 0xb441a282d10842) (w 0xb462248a788437 0x270a10dc2930435 0x29ac1ef42df8ae2 0x169e2bc8668868b)) (q (w 0x17f621b852d0bdd 0x10ee15e82b10875 0x121a331c8bd10b5 0x1c5c36086cb1326) (w 0x214c29489650e2a 0x1ef2334c4f908fa 0xb0458d4757968a 0x15e42c1867e8f73))) (q (q (w 0x4dc15182e28cff 0xd640fc8636826f 0xb12171c54d03ae 0x8f431b841d0486) (w 0x239457e423d85c6 0x161c1ec42c58232 0xc4418983d885c7 0x107638885ea86b3)) (q (w 0x1ae412b819f04da 0xa6435182b90522 0x1a3429385b50db2 0x127c25686a50b1e) (w 0x17fc26e83b10452 0xf7a136c59d062a 0x7542c180ff0322 0x5f453281890a42)))) (q (q (q (w 0xaac15b801d0856 0x1a942fa858b0b32 0x76353868d0c76 0x90c263831d1611) (w 0x7634686a7003a 0x1f820c8c5b50cc1 0x1b5428644c787d2 0x136c249450d8cb6)) (q (w 0x1a450981dc8a43 0xae417a458f8482 0x1b56121883e8cc3 0x8a227ec4fd04e9) (w 0x29fc30942298bfe 0x1c4626f858d0926 0x2b6a1aac42306a9 0x18ec3c9858d09b6))) (q (q (w 0x64c0c681e70b92 0x2c0434641e78f36 0x1a9c0e0858d10a7 0x5414b86d909de) (w 0x246a45ec019001e 0x1a2431282f50396 0x16d422e88010e36 0xa4435c41cb8572)) (q (w 0x117600a800f0032 0xa9c13681cb0f1d 0x643ca84af095a 0x64c0c78015001e) (w 0x1e3a0e5c59903da 0x11740e588bd0516 0x6435182970db2 0x246a0e5c015001e))))))) (q (q (q (q (q (q (w 0x20060cf826d912a 0x1a9c26f88bd8d1a 0x54007801909de 0x13740f344ef8572) (w 0x1dd2277c4ef0f2a 0x1a8c0e584ef052e 0x117400a800f0032 0x741f7878e8397)) (q (w 0x3c14b86d90906 0x25e2277c019002a 0x7b60f6818f15ea 0x14a430d84850195) (w 0x641cf81ed0d76 0x1e6c26a8015001e 0x76c19e84a483db 0x19c430686cd0dc6))) (q (q (w 0x1aec29481b70c36 0x7b43c785f5093e 0x135412184ef0f26 0x117414b86d90f36) (w 0x7b600c8015001e 0x2ccc26f88530d75 0xa5c36c81ed0762 0x11740e587a30b16)) (q (w 0x3c00c86a30d3a 0x1b3410941cb802a 0x9b43388239055a 0x11740cf861b152a) (w 0x5414b86d90d46 0x246a0f6c019001e 0x1e8c15c85b5083a 0x12b4293819f166e)))) (q (q (q (w 0x1e542cb84dd08ba 0x1a8c0c9818f03da 0xa5c36c81cb0f16 0x6400780150f3e) (w 0x12b429b833683db 0x63c00a859712f2 0x1c3a109c19309be 0x11742da85cd0702)) (q (w 0x1e8c15c82130d76 0x137c24784f70a1e 0x6340f687930b1a 0x1b640e586a30326) (w 0x3c00a879f052e 0x1c6c591418d8032 0x12fc33886750d9a 0x14a422e81b70c36))) (q (q (w 0x3c00a82970db2 0x1e7c0c6879b0032 0x7b626d8acc8327 0x1e540f38b370f45) (w 0xa5c36c818d0326 0x1a8c3cf81cb0f16 0x63600a800f0032 0x1a720c9c50f1681)) (q (w 0x6400781cb87e6 0x10a41aa41e7802a 0x16d444685ea8427 0x6360f3818c84db) (w 0x61219ec51b0929 0x31c0044185836e 0xa6a1aac257017e 0x22421c0c26b0b46))))) (q (q (q (q (w 0xe2c0ab439f817e 0xce220ec0e902b2 0xa640c6445d86fe 0x6160c2879f090b) (w 0x632252c4b90cd1 0x5400786b9051a 0x1dd20c2c1850032 0x6160c681850526)) (q (w 0x1b62277cae10c51 0xfc440846699106 0x1bcc43c89268f17 0x197c31f86648f1f) (w 0x165c0f6463f84ae 0x1e4e1b1847283db 0x14a42da83db0a8d 0x20421edc4f9096a))) (q (q (w 0x64007848507d2 0x16d449e479b802a 0x12140f388108f3f 0x5400c800f03cf) (w 0x562cc83d8801f 0x204200cc0ed11ad 0xc4c18880150396 0x134457e47a3801e)) (q (w 0x134643f86f10b4a 0x2c3400e84db0d75 0x16c414b86d90d3a 0x1344389858b0bea) (w 0x35c07883d70d72 0xd2c1a783530a82 0x22fa00ec42f001e 0x204435d84bb111a)))) (q (q (q (w 0xf7c1ebc5990b3a 0xc443d1842f003a 0x1aea00ec00f0626 0x14a413647a38b3a) (w 0x1aec43fc4bb10a7 0x5440883d90b3a 0x1a9400783130622 0x12ec5434891803a)) (q (w 0x21c440886bb0e2e 0x1c4a46bc5990b3a 0x220c36c84d1052e 0x1ae4438871b0cea) (w 0x235c1ef80d701e2 0x743528891085e 0xd2c1a7831106a6 0xf7a00ec00f0626))) (q (q (w 0x134600783130622 0x39426885990f15 0xd4c00e89ab02ca 0xf34007834b069e) (w 0x39650f82fa803b 0x1ae2268c42f06b1 0xf7c06b80f11416 0x3c00e83130622)) (q (w 0x7621783d7085e 0x19d41ebc9f90501 0x158443d86fd0ace 0x3c18884bb111a) (w 0x16643894561803a 0x167435c86bb0ac2 0xd2c00e83590b42 0x760078353069e)))))) (q (q (q (q (q (w 0x12bc25582270a79 0x7414789d6844f 0x3c1a7834b06a6 0x12c42c58760851f) (w 0x1aec29386a50b66 0x22fc2f788710bda 0x3c1898311062a 0x19d414a86688ac3)) (q (w 0xf7c06b85610e36 0x744eb83130622 0xd3c14786b90b32 0x134400783530696) (w 0x228a147c00f0b32 0xb7c346842f098a 0xa3c40883110b2a 0x24343c344d1801e))) (q (q (w 0x13162a084b3098a 0xf642ce88530d75 0x134426288a3085e 0xc4c188830f062a) (w 0x3c1a58353069e 0x1316352828f1022 0xd3c00e821b13ad 0x1314007834b06a6)) (q (w 0xd2c147881114ce 0x13160078353069e 0x12cc25d82270d75 0xd3c18883150a82) (w 0x204425d87a3001e 0x159c1eb44bb851e 0x221c45f85eb085e 0x169437e86f10cea)))) (q (q (q (w 0x167435c86bb0a52 0x204400783110b42 0xd121ebc4bb051e 0xa3435c434584ae) (w 0x275c1898311068a 0xd2c1a9834f003a 0x1bf433a83d7001e 0x12ec2d284c50db2)) (q (w 0x16921a2c28f1022 0xf9c41843d78f1e 0xd4c1a5834f068a 0x260a25dc69d001e) (w 0x13161068495040a 0x2722268c4451259 0x14b4450456182c6 0x294c32c466986f2))) (q (q (w 0x17443b288b08ec3 0x230443c8aba8f0f 0x9040b182fc8f1f 0x20c619888e08f47) (w 0xc2a050c3850141 0xae447c4385889e 0x90c26a84ee90a7 0x2236121866089df)) (q (w 0x3a2448c1e50a79 0x288a450c389071a 0xcc44be405b80b6 0x2cc09d48d78b3a) (w 0xfec09040af815e 0x2386159841487f7 0x239609e89610285 0x246e15f816705f9))))) (q (q (q (q (w 0x11ba493c4450615 0x1482496c3a30bfe 0x4c2290c58d0902 0xdf42f541318b16) (w 0x12c443887710e2 0xe1c3408027017a 0x1c1417b885311f6 0xafc2da82570c4e)) (q (w 0x214e43981aa804f 0x1d5437f80c50781 0x24f60b1841290e7 0xf7a3c3c7f90f0d) (w 0xea4440495981ce 0xf4a4b0c47308f2 0x108c39d8b4502ce 0x2b9c55b871f0f7e))) (q (q (w 0x10141d483a3075e 0xf4e0a2817912c2 0x5ae5a287f902d5 0x10bc44089658852) (w 0xf4c58c84770f7e 0x5e40a28961080a 0x22061f387ac87a7 0xdfc3d680191339)) (q (w 0x108c2268ab708ee 0x442226c1790852 0x11345898111872a 0x13e426481910ff2) (w 0xf4c3dd82430f66 0x182c0d1444d968a 0x8c0fc8a310562 0x76c0eb8a990ba2)))) (q (q (q (w 0x1b7c33a864f10f2 0x6dc12182350dce 0x15ac51841f9897e 0x68c3208615143a) (w 0x23640ed81d70046 0x1b9c36e86750c9e 0x68e25f81b70486 0x17461d583a5156d)) (q (w 0x1edc15881a313c9 0x20fc1ca84bf0906 0x1edc1ca81f90a02 0x127c3da82430906) (w 0x11dc21789448347 0x1ed40db84bf0346 0x5f414887a5093e 0x263433789808347))) (q (q (w 0x137c3ad81c10f5e 0xa443d281b707a6 0x7e624f87b50b1a 0x10bc23984050345) (w 0x20fc4a2815d0ff2 0x1e940db824311da 0x12cc24f87b50522 0x168c3ab84df0f76)) (q (w 0x140609987be8347 0x1174074460b8346 0x1856224800508ee 0x177415585b31041) (w 0x2b9c55b851b0bc6 0xdfc07446418f7e 0x11240c4846f0202 0x20860348a268cdf)))))))))) (q (q (w 0x18540ae81810e3e 0x1eec12187ad0f6a 0xa14034866a8c2b 0x35c08082d10e3e) (w 0x182c08c86410c2a 0x68c3df8b030486 0x12cc26f87bb0f5a 0x163414887a5036e)) (q (w 0x1c6a0d1c49f0f6a 0x2a0c4a2898907a2 0x6dc0fc87bb097e 0x16643d7849f0f6a) (w 0x163414887a50b62 0x16c42cc85010346 0xd1c58d0346 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,122060220784775),(3,279807698323500494243930701892),(4,6287759922768080307516895232311300),(7,163),(8,119860593524869),(10,1121518367436062918),(11,119860593524871),(12,123709488152735),(13,119860593524883),(14,7932757550916841644097),(16,1333122667527708677),(19,37782842865465004040388637),(22,126033025614159698469126149),(27,66800826099900788803485832),(31,9003056068993060470933),(36,886454532439467932373360197636),(40,122060220211335),(45,74357498236005667501949079),(50,139104865665144),(53,484580867950477526198262923973449409314862),(58,3166850113202627106908418604445470220431294481),(59,74357793388417197140197542),(69,609139043437913678975786860679),(74,4503205020737253030085446568378502),(78,97019248719316160239206408),(80,63174011819632395212128392),(87,6936696433976968110220),(90,100067639189659),(91,14363025563),(92,118209647952019),(101,13577312605488242360385),(102,968373436358566035),(109,2398324456702026686484),(111,227054990057503),(114,2398324455052759269398),(116,122060220711062),(117,71780786478927096825868539432771166214),(136,63170986269848940267143216),(140,1153060607929049303),(141,4949494796995776018053911488659588),(142,237502900961340),(146,9482761497892474323009),(147,37783101119884784887570452),(148,70620186768394771444939570350729330726),(149,9076766462650871070886),(150,36876296250373398803701807),(151,544992736429137973),(152,139104663568484),(153,139102583685172),(155,9298154414233064145051),(156,4612194985665400447024),(166,97020134307169429919137800),(168,15385071003415039746116),(169,2924853),(170,9187550532977523703905),(172,549707643026093256057979797638),(181,75262273801507469219561524),(194,1335399),(195,13691822245),(196,1153045214430617760),(197,9335137996365679403184),(198,1573027),(200,4612194980714980540464),(201,1139543212379906212),(209,9445854487955688030260),(213,98967590576260),(214,125356406571173),(220,59485103004315632983565915271672987652),(221,74357719601440902302056622),(223,8523220018653901873302),(224,9187577559523157352663),(226,100067236438150),(227,126455515504774),(228,126456052375686),(229,80273342496889),(232,68010231742057156204273716),(234,9445872500153832145056),(241,307041168527758110209454997532),(243,89619996655748),(245,1013429776952729733),(246,75264487748623469882228902),(248,14056927951404959326309),(249,197370726719591),(250,102266259734690),(256,76473782561672966145056988),(257,9445818464106941382829),(262,8744747577974843482260),(263,116010960257179),(265,1013431426018992285),(266,7748786737422262079492633850814524),(268,15975375790182915948558),(269,139103322169537),(270,860289795288826018),(271,594274090083926924079702048904),(273,1157563659410702388),(275,74357793388417197140459718),(276,1121530463808970977),(282,13577312604388730732609),(283,1783487581959700529),(285,9335079443514820132892),(286,18481602077245201230016834337777718414318681773814201830457382),(293,8892168410377017901201),(294,633901773564567400001813487778),(301,549700692145365843807275499662),(308,837769598330101906),(310,68727597809768),(313,15643401961846073491485),(315,15302369445),(318,72845344589573134576918664),(323,4612235516959112183837),(325,4612149942519683538997),(327,9187446902900583858289),(336,15975429839976319565850),(339,131957435981998),(340,9335137994716411764893),(354,633901773564549401548034785352),(355,25637412986),(356,1139516821281816738),(359,1139514621251829917),(360,9445746393866841620625),(361,122113314174702018944679968),(364,77380587593326032837787810),(367,134705074331846),(368,1135012671898681519),(369,1108007568553853107),(370,9003096605238333579428),(372,549703412597448901392638066830),(373,105565935550622),(374,1013431976714698897),(380,309519165702405851792168714257),(383,74357424408490929508958342),(385,633901471333153050184327233708),(386,1108003719927685270),(387,32039854985041848588976134),(388,4464580475936307404817),(389,1108007568822427798),(390,224307217989731),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(397,32519615815150316170870776291770212797987491790892),(399,422001312409900257559407809900409163759622),(401,463926290647785492),(403,13691822212),(404,15302434948),(406,13208332683068834390071),(407,12027736550504854511622),(409,75264192600716641195188359),(411,117661570228358),(412,126457663250566),(414,76473561133181838802059428),(415,3726571101400282341424),(418,968354193227153521),(419,15053020595190753755202),(421,923326993851793540),(423,932334193106534532),(425,986377388634980484),(426,767548818697275429812950966278),(428,74357129229031411410845828),(430,484580867950477526198262923972349360717860),(440,1932094823180304404),(444,13577312602189103489072),(445,9335047902374241239068),(448,105565331071029),(450,1108005919286091926),(451,2398346975799809409046),(463,1787965339506745350),(470,500937686014194698329746387982416809009185),(472,1139547611097530583),(475,1153054010859307153),(476,118211594469559),(480,3468280652822080782356),(484,15200680133767885266997),(489,77380440019376191873212468),(491,563016481123401820),(493,4612194981816908087344),(496,1157562001754161216),(509,995397782834733202),(510,1004404982089474194),(511,10920940906132697038855),(521,175926222782481),(522,262463237744594294381683556356),(526,549710363109187388973622886534),(527,2515281263158786803703400460992540),(536,25636380763),(538,15348159483822989410321),(541,2535563672459985595237813312790574),(543,209461327659056),(550,5192913421591465311509780840022068),(553,1008928925903593630),(557,9335137994716412084412),(558,126457864577158),(570,76473450434700800018735264),(575,138554573168781),(578,2039971),(580,1603338648727339013),(581,13134590746619500068900),(584,8892375604549394137252),(587,13134568226422474448969),(591,140754200355045),(593,14647012062339977592836),(594,563012082741321822),(595,31435797822529465640943624),(596,16040648871),(605,80273342496881),(606,7932955736241568268438),(610,4949474988141426546028659145416852),(611,117660630065216),(616,9076811514592211124359),(629,66527634972710),(631,4169459609948582846496),(632,279807395833728110513388732462),(633,549490835948175392),(634,111225344855152481960271920),(637,175934544551984),(638,6247586343998958740120056403238932),(639,309519165997544756919495245870),(640,117659824783412),(641,65804249997893968773498326056585150522),(643,14020088513049668362285),(644,13429734148748914294828),(645,14832672933),(646,307042076882518952194490089516),(649,73753367372096930460377261),(651,77380587593335930254500013),(654,77380587552798587014054061),(655,9445872500154972758173),(656,1121523316177797284),(657,1135039063399170220),(658,170434436194342),(666,229256563433501),(669,591805161882311353947127013526),(670,131957436039342),(671,131407076245678),(673,74357424408490929508958407),(674,197366028582950),(676,4464580475936642957341),(677,170427993727023),(680,2398324456702160904214),(681,74960115971417532077940758),(684,42540427911505465924779328036943560866),(688,4612077867332318519313),(695,14094924821460815765542),(701,9335174033410109513908),(702,67),(711,31434764827382083680993297),(717,1387164214594281522),(723,138003139313814),(732,1076411992350523424),(735,257522057164172478927826354196),(738,74357940935341591244529842),(739,138555311210682),(744,8302016732799110881332),(745,1139530566855147724),(746,1445724207111176252),(747,636377653827673173426536161458),(753,1153060608667254972),(755,3383607),(756,1720442134777831503),(763,1387177408666705956),(766,210014305001551),(768,7748761916058974874990371670605860),(774,3481897),(775,212945636062480596847296561156),(776,1787965337157812228),(777,9187541525778134745284),(779,1823994134176776196),(780,210014909112367),(781,170431214968885),(782,549495785696714802),(783,563016480854868028),(784,16710901824),(785,3514653),(786,3547445),(787,2398346975799809458208),(788,111225344864159682557190192),(789,1387141674270367764),(790,3481873),(791,208915598770267),(792,3252503),(793,402913099930017104502027388348659302285316),(794,12214804534),(795,262470492037476332793191841836),(796,3383583),(797,563012082606809141),(798,138003609215111),(799,11400551763843150684164),(801,819740897712709653),(804,3449129),(805,176480005619772),(806,2695465),(807,3547433),(808,8781690632659889864870),(809,15385134029617613914138),(810,1783483730447679532),(811,108210298332288151586267174),(812,1819512527466643500),(813,1842030525603495980),(814,8302030241949530955840),(816,1441220604597805104),(817,1657456611449176112),(820,115465993139847419222679600),(823,1153045214430683343),(825,41875671944170399535920279178701938843),(826,3547447),(827,14942340130748496445506),(828,218259904036963),(829,1878068121400131634),(830,968387732626989206),(831,210023566991510),(836,3547457),(837,3318087),(838,1026900988382969956),(840,12080947341),(841,16913186940),(842,3449161),(843,3481929),(844,3514697),(845,8523395679379461947524),(846,80273342496840),(847,13540387581146570522690),(848,14610298737421724516418),(849,864771401797632064),(850,1134987379439861884),(851,1080944183911415920),(852,8301958157414907936913),(853,1135039063399170237),(854,3514709),(855,1153058410180968679),(856,10920940921526195453990),(857,37782732189509659102978096),(858,1711436585125773371),(859,963850593599782998),(860,819735405523927094),(861,1035908187637710950),(862,1008886589873487968),(864,3416421),(865,3449189),(866,3481957),(868,175926222905376),(869,3449191),(870,3481959),(872,277331515939669825596911108140),(874,563012082741026876),(875,2271904730338006202848682145497134),(876,810728206269186100),(877,277332120402588641210264829996),(880,279807698323500495343442067494),(881,3481969),(882,15385071003414905135124),(884,1860053722890649650),(885,9335174030110769250484),(886,13134568226422339960885),(887,15385052987364913676341),(890,25569468520),(891,1153045214429700129),(895,1134992872366907445),(896,15301812329),(898,563000535318757408),(899,6247244621162532862840330510303238),(902,15790975927630359339028),(904,75264524633102766765932676),(905,1117012568181407864),(914,626471413061253001856599474333),(922,8302030215556687446044),(923,9187491976835109216406),(924,563012082606768181),(928,1116979029250982008),(929,1153045214563803169),(939,98964100087860),(940,1040445326731427912),(943,1035947775090065607),(944,122115601602514899060604972),(946,3121473),(953,9445872508951535780027),(955,9224493560170953719986),(957,111225787599526599590420497),(958,5192923329948036491539030673555568),(959,15385134050509878386741),(960,544992733879042080),(961,1121522765482082451),(962,307042076661112988414421516332),(963,445705566861896854066581479456),(964,495449289687171103),(965,1116972980930379873),(966,1720513061868322887),(967,15385147558008749203492),(968,1612349146651205687),(969,9445746397715266904224),(971,1080990366486618164),(972,15053020599040051101762),(973,1335383),(974,1603338098971279413),(975,115466436739913713262796860),(976,98966516703367),(977,1441187618913247249),(981,4464621029774571339793),(988,1387177408264028205),(993,981889732597473426),(994,4464580475937112711197),(1001,175929444278332),(1005,1080983771162443888),(1006,125352446664809),(1013,1711436585125765173),(1017,34714098371530974360876913147404806476809793323014),(1018,1026920778719633462),(1020,810733703222796349),(1022,9445818456959444811983),(1023,4503234731599910820776388678795406),(1024,463926290983346229),(1025,122060220711095),(1026,76473782561670216627486877),(1027,8892344075504718553248),(1028,123709488226439),(1030,77380144799411770892746909),(1032,1116972980930379896),(1034,2398346975800010866710),(1040,257522660704731572857431392273),(1048,74357830281905344760963279),(1055,4612194981814492168240),(1060,13577744952702006001729),(1065,54407750028864899391848580),(1070,1441220607819128877),(1072,126457663250575),(1074,61147003104702867452716371966354128924),(1078,9482761497890326970464),(1079,4612100382582146220070),(1080,25636610142),(1081,76168082578370670589550640),(1082,1153045214363123867),(1083,37782842991578435641458692),(1084,3416445),(1085,210014909112423),(1086,544759509646406076895413289100),(1087,68727597834343),(1088,12080308276),(1089,170427993726998),(1090,136901411995702),(1091,3383679),(1092,3137917),(1093,549490835277103142),(1094,1441220607819128885),(1095,115465624150921100235956294),(1096,131957436039341),(1097,549490835948273696),(1098,169881459154997),(1099,169878237888550),(1100,3416405),(1101,175926223011857),(1102,2629941),(1103,1873533183140823057),(1104,131406069620886),(1105,68727597760606),(1106,25636610158),(1107,3137857),(1108,210560839188512),(1109,549499632041197600),(1110,2629943),(1111,19647258416743740181053460),(1112,1441214007528095776),(1113,4169459613798282952752),(1114,544992732737994760),(1115,136905640345652),(1116,1720545489340260374),(1117,9445872508951536042172),(1118,564544788650871282852725973045),(1119,210014305050718),(1120,3416373),(1121,9445872508950931939516),(1122,9445872508949925167261),(1123,15436030057),(1124,495447640419729440),(1125,810736450055700532),(1126,1153060607592603709),(1127,3449209),(1128,3088705),(1129,1040455223410417811),(1130,544992733878943776),(1131,1040455223410835663),(1132,3383655),(1133,13208422760010325221414),(1134,876598),(1135,25636356147),(1136,20771337532983820924986806187289886724),(1137,9445872500154973159629),(1138,5111711971772587458231506138464396),(1139,20871848040),(1140,609136020496080757305206030484),(1141,9445746390018014355616),(1143,9445872513900143747260),(1144,1391681012522254396),(1145,37783433282875301464145940),(1146,34155880939183128199823380),(1147,228702781145120),(1148,2398346974700297814048),(1149,2398346974700297781268),(1150,2398346975800010735636),(1151,981897982156128310),(1152,208915598639164),(1153,208915598770236),(1154,14362091606),(1155,16912449633),(1156,12080390196),(1157,7708197100478707265419444872773700),(1158,623995533130310267332200071364),(1159,16710549556),(1160,16710697014),(1161,16710901814),(1162,12214607926),(1163,10920940906133837873169),(1164,1661885440325877768),(1165,11806479192864883712017),(1166,1139531116677685405),(1167,33551491928950896100589612),(1168,170427993727014),(1169,16643981409),(1170,10920981453922841788454),(1171,1108009218089869462),(1172,76473634987712128990462130),(1173,13134536697924534435893),(1174,9187564039927511089359),(1175,125357211033664),(1176,8855464076159572877366),(1177,633901471333153050184327495884),(1178,100067437764742),(1179,4612235516959917572128),(1180,37783433354935644281241632),(1181,14020088513050473668653),(1182,175926222774289),(1183,125356405727284),(1184,125356539945014),(1185,14020088513049064480837),(1186,4169432591650762711078),(1187,16107995241),(1188,720658413684662405),(1189,9335097462319832473764),(1190,10920927395334150471688),(1191,1108003719927218271),(1192,62870636653085369849487502),(1193,1067476821644779680),(1194,72845455256526777146785932),(1195,8855139778499468304437),(1196,1108003719927611539),(1197,1396198901304148006),(1198,14020088513050473963612),(1199,9076897086833086128283),(1201,113260906021007),(1202,5050877131127659866181711707209780),(1203,4501514520123631452207),(1204,2398324453952576552982),(1205,8302025743298712887456),(1206,8892344050210917433480),(1207,262463237744585288282276012038),(1208,76473118411324069705580676),(1209,113260906135695),(1210,15975173134797291036722),(1211,1153045213624926303),(1212,1121523316177813670),(1213,3121509),(1215,1108009218089869510),(1218,1026938368556441637),(1219,24093081710),(1221,2150185509078721687468452836917285),(1223,1612350795918647366),(1224,13577312604388730921008),(1226,9445818456959444705440),(1227,9445746393866908729503),(1228,9445818456958974943392),(1229,9445746396066401747101),(1230,117659824365620),(1231,1135024764445753439),(1232,309521885896220996390659563565),(1233,14905446623357811671084),(1234,9076843046387410083975),(1236,309521886228293921513503588400),(1237,1008926177124515936),(1238,309519165960714326863910404113),(1239,8892371100950437871782),(1240,87970997665813),(1241,309517049787010571166598676524),(1242,963870386419851397),(1243,131951059542065),(1244,136354743591017),(1245,1116971880478679089),(1246,1135039057157390385),(1247,1080989264558981169),(1248,16108011625),(1251,1134992872836702269),(1253,16107118697),(1254,9261364533069014925476),(1256,138553766936645),(1258,13208337187768711561271),(1259,981897982156210240),(1260,170432557146150),(1261,549495783079452719),(1262,208924121587772),(1263,1711436584052031547),(1264,1711436585461653596),(1265,14094753691269427855407),(1267,1603340298196131876),(1268,108210298305266001851637798),(1269,122060220588179),(1270,16644489270),(1271,25636356155),(1272,940942028867007175288410374204),(1273,108312969494662),(1274,1333122666856620037),(1275,1387164214124494868),(1277,74356870862035935812698271),(1278,118207567093831),(1279,25636487227),(1280,1387164214258737172),(1281,2271899778577775274351287710793772),(1282,1441220604597854240),(1283,3837215527698195283976),(1284,1153045214430625985),(1286,122060219670551),(1287,999917325514866823),(1288,486445391383289909),(1290,3800484181233130405896),(1291,6161680930717586161672),(1292,70126220933327874010955926),(1293,1135007168165814326),(1296,1715907196182986784),(1297,74357498236005667501949062),(1298,67103316016394208050987140),(1299,31435871632023758280327176),(1300,11437981243027986243622),(1301,1711436585125814331),(1302,1004369244336873510),(1303,66498484090639526938181777),(1304,1396172513025081391),(1305,7674638256168252850309),(1306,14020088513050138124341),(1307,14966907031),(1308,1108009217821393055),(1309,1108007568553951415),(1310,864795044384989340),(1311,37783101295547712826638384),(1312,136905304703030),(1313,1121526065091354820),(1314,1121527164602982497),(1315,74357498236005667501957255),(1316,1387144422915194909),(1317,1753209),(1318,1387144422915153940),(1319,1720443784515035223),(1320,1121520017173348545),(1322,8302034746649542385821),(1323,9076901597031260020902),(1324,68723839066141),(1325,111225344864159680946511889),(1326,4169419059958542409775),(1327,12080586804),(1328,9076870067985174806567),(1332,8117414157133615865989),(1334,68723839074333),(1335,10920940921526195453960),(1336,4462669916623847844076646281920645),(1337,9076870068535266394247),(1339,25233924209),(1341,1387141674136125469),(1342,1040449725517054102),(1344,1139532208202645532),(1345,210015110439015),(1346,8117414155483744403489),(1348,1603338098971320373),(1349,8117414157133615906949),(1350,7748189990480797316851808225034271),(1351,9335065932721440604188),(1352,1013431426018943123),(1353,163284389388341),(1355,73753182904656193364852908),(1359,4464580475936307404829),(1360,1441187618443624493),(1361,60150036978055297937506438),(1362,207264250519590),(1363,13134550210374361653293),(1364,15089914069593136472110),(1365,3726535069854014521392),(1366,9003096605238333579460),(1367,1135026966690889852),(1369,1697914241036107831),(1370,1035947774888738918),(1371,981897982156111924),(1372,1441187618443485213),(1374,32040297805993102333558828),(1375,851246857006358560),(1376,107599010140684363212816420),(1377,1008892638194090080),(1378,123705863176220),(1379,981897982155915292),(1380,1387144423049437213),(1381,945817323322278858333910155308),(1383,74357830281905344559308966),(1384,9150598491985956544632),(1385,9150598490336890331256),(1386,9445818456959310102673),(1387,9335137992517052792977),(1390,3023169),(1391,9076843046387410321519),(1394,623995533130310267332200071300),(1395,9335065932723052249140),(1396,1080987616432488476),(1397,1301598570319036460),(1398,76473118411324069705580691),(1400,34154552751089074196103185),(1401,9335169517714511872120),(1403,136904633532470),(1404,9150666049822886010953),(1405,1400676115739500597),(1407,468430992873807925),(1408,56631627276341),(1409,136901277777972),(1410,463906499438485533),(1411,3468280652822080651284),(1413,9445872513899338244253),(1415,9003056068993060249733),(1416,633901773896676373164203933905),(1417,1153045214430625949),(1418,75264487744079729758052405),(1419,1153045214430208095),(1422,2398346975800010866708),(1423,9150242665829321703544),(1424,136904230830134),(1425,115465624150921100235956262),(1426,16710697024),(1427,136904499298368),(1428,16643981399),(1429,8412724160559378260021),(1431,1035913683047718933),(1432,1026919681556774933),(1433,1139547611298930919),(1434,14027366532),(1435,2072663),(1436,1026919678134001716),(1437,5192923325111779765714608624762980),(1438,1387141674538803220),(1439,609136625549358407283098419335),(1441,1387164214594297909),(1442,16710631476),(1443,7084369465202650300469),(1444,1607818055877165076),(1445,1157564208629350464),(1446,30528955906382802507399197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695455,get4 s2695455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a40db84bf0cad 0x1c6c38b86750d96 0x1efc2ff87bb1506 0x7e648781a30bea) (w 0x1fc34484fb0285 0x42c43880710e36 0xd1434d80c9085e 0xc9426288e4868b)) (q (w 0xd1406783d18102 0x1dd44938ab70852 0x1e9c12184810f7e 0x10a4538434582fa) (w 0x1aac0a144fb869a 0x108c4f9803b091e 0xa3c27d8ab7121a 0xd1407680e701fe))) (q (q (w 0x180c1998a230662 0x12042cb85ff0f76 0x5f42c684db0522 0x17d40fc87b50446) (w 0x7940dd428f8346 0xcdc24783890a46 0x16c02e890d13e6 0xf421a2c00d0902)) (q (w 0xd1624083450852 0xdac23f86ab015d 0x2cc4298521091e 0x3fc02e83450db2) (w 0x165c30185ff00b6 0x163426d82910902 0x7e43da822302fa 0x2be14781a30bea)))) (q (q (q (w 0x136c24085ff15c9 0x17d40fc87b50b1a 0x7940f643458346 0xdac19b8a9700be) (w 0xd2424084db0b1a 0xf4408d8a4287a3 0x17fc1a28349044e 0x136c2c685970346)) (q (w 0xa3c0fc87b50902 0x33c587810a8237 0x88c0be80af0236 0x7e43da84db0902) (w 0x2be2c681a30bea 0x101438f89ad0f59 0x33c0858a8b00de 0x21c41fa823c8237))) (q (q (w 0x1834371871b12ba 0x19b4338867510f2 0xac427c85b5050a 0x4e4296852f0322) (w 0x19ea0d1c4c90486 0x11ec140866d0776 0x6bc20a84ad04be 0x149c08d80d70346)) (q (w 0x13e415582b1057a 0x5f40c881390b6a 0x88c12184c90f7e 0x1abc3d287bb0bea) (w 0x1edc3d482910452 0x1e9c00f80af0f66 0x2ada08dc5970532 0x2042d5818910ea))))) (q (q (q (q (w 0x33c0be8143027e 0x7e644087ae8347 0x10a42118ab711ae 0x15dc15587f90346) (w 0x1ecc1218191116e 0xa643d388b7015e 0x1a40a641a38236 0x2ce438f8395127a)) (q (w 0x1eb449f83b708ee 0x288c07e832b07aa 0xf4c3ad82910202 0x2bc0d187bb0bfe) (w 0xa643d3800b001a 0x3f608d85750b2e 0x37c438894f0f5d 0x10140b540df910e))) (q (q (w 0x1bc23c842f1546 0x1c7c1d78181076e 0x288c06f8681127a 0xf4c3ad8291121e) (w 0x1e9c00587750bfe 0x15dc2ba85970532 0x37e07e811b116e 0x37e06f81a30f75)) (q (w 0xe3c07ec22d012d 0xedc037896d0abe 0x8c4120871f075e 0x261c3c8411b8016) (w 0x10e0828042829b 0xdac1b7837308f2 0x24cc1018557035a 0x1eb40b18820820b)))) (q (q (q (w 0x11e20d1c3af0e3e 0x155c082836f0212 0x1d6c08d81a31266 0x149c25c85c907a6) (w 0xa643d3890f029a 0x1ecc06f87b50b6a 0x5343cb85ff015e 0x1ed405787b3121e)) (q (w 0x4ca06fc5b501be 0x22dc2fa85b10b32 0x10a06fc0df0f7e 0xdcc1b284790212) (w 0x17842ee827706d6 0x1c7c12084f28087 0x11bc0ae8181085e 0x2adc02185b308f2))) (q (q (w 0x2bc099866f0232 0x22dc3df85f51606 0x6bc3c68342820b 0x1a1450388870d2a) (w 0x24f40b180690d02 0x174427089b70e3e 0x24fc08283950752 0x28e43ad84b30f5a)) (q (w 0x2c0c06f85a90b06 0x19bc08c8ab70086 0x2bc45b85f50266 0x28543da40438f7e) (w 0x904034832b0662 0x604080871f01d2 0x1a450b41058892 0x26dc38f865102ce)))))) (q (q (q (q (q (w 0xb441bf838309c2 0x1eb408284771332 0x10ac099873b0892 0x2c0c3d2804315ce) (w 0x1ecc3df85f50522 0x10e06f84b3015e 0xe543dd89b7147d 0x41423b899905a2)) (q (w 0x1ecc02184b30892 0x16bc4878b45015e 0x15843ad410581be 0x2bc06f85af089a) (w 0x4143d78b450086 0xe3c01b4109880a 0x1bc0f5810b08ee 0x904084411b86a2))) (q (q (w 0x26d45a2811b0e3e 0x37c2d7844d020a 0xa4402180af080a 0x8a419687b48213) (w 0xbe434087bb11b2 0x1c7c3fc824105e6 0x4240ae818102fa 0x16b43d981050f5e)) (q (w 0x10c057840501be 0x1ed2082cb45121e 0x192411481db036e 0xbcc17c86850f76) (w 0x1c7c3fc824100d2 0x1ecc0ae818102fa 0x2bc06f85ad0966 0x4265a2890f0086)))) (q (q (q (w 0x24f208dca270f69 0x13743dd877b15ba 0x90403481630236 0x74208dc7ad0966) (w 0x68e00680cf09f6 0x1fe40d6c1610e09 0x41408481a30e76 0x2d142d7844d0eb6)) (q (w 0x1014057804301be 0x175448d41058f5a 0x21c4444895c8213 0x1e1c46541a38b6a) (w 0x5f439d841b02ba 0x2041d941d188ae 0x6241558a690286 0x16bc121819108f2))) (q (q (w 0x37c05787b3168a 0x5f42a081050086 0x21243d34081819e 0x37c2598a5108e2) (w 0x1b8c27c81d1020a 0x1ecc2da895d0e16 0x1cec021841b015e 0x10bc0b542038102)) (q (w 0x10c20d820302d7 0x232a040c0810e76 0x11e439d815d14da 0x111455b83a91626) (w 0x115c44087af0892 0x1eec2ff81050086 0x200c3d742038102 0x46c12087a50ac2))))) (q (q (q (q (w 0xedc3d383390e3e 0x1ecc1018a51125a 0x414021800b015e 0xf4c3ad80df09ba) (w 0x10e04087bb0bfe 0x2060c085d108f1 0x2b9c55b89650f7d 0xfe444087af0892)) (q (w 0x267206fc42f080a 0x1eb41d48ab7088a 0x37c2ff84790312 0x221c163410582fa) (w 0x4143dd895d0e06 0x2bc3d985b502d6 0xac415e89b2820b 0x4e40c8811b8a5a))) (q (q (w 0x2d14264824312ce 0x26ca0b5c4f90b6a 0x1ea40b542038a5a 0x10bc05787b30f6e) (w 0x60456a4105820a 0x1d5c120856082d7 0xea455b84450f5e 0x1d6c2d184790312)) (q (w 0x17fc0b5871f07a6 0x88e06f81050f76 0x232c43888a71279 0x1d6c21784570446) (w 0x17fc0b5871f07a6 0x41606f81050f76 0x2c4c2f1820b0105 0xca41d4851506ea)))) (q (q (q (w 0x4cc08c8449156e 0x17d40b58043015e 0x20e06f81050f7e 0x27bc30085bb1315) (w 0x14b444386c10bda 0x232434086830a5e 0xd5c38f8163127a 0x112c55b80810eb6)) (q (w 0x132409981190892 0x2c0c04187bb0486 0x37c08287bf0bea 0x1ecc3db87a9085e) (w 0x4041ee4081815e 0x4cc58885990b06 0x11bc23980af0b16 0x106c08440838102))) (q (q (w 0x20c3df84f90ff2 0x5f438f873b048e 0x294423987a70302 0x1eec04080af0f66) (w 0x90c08884768107 0x13e45a284c903a2 0x1ecc3dd80810f7e 0x37e0418405015e)) (q (w 0x138436c83bf11ad 0x4cc2cc80050b62 0x20c06f858b15ce 0x20e0408043015e) (w 0x140206fc0e70db1 0xf4c3ad83cd0ac2 0xedc38f8b450482 0x1492082c0830102))))))) (q (q (q (q (q (q (w 0xcac32280e90bce 0x6dc0348a1503b6 0xec43da84b30f5a 0x4263df88b71666) (w 0x1ed426e8a570451 0x1a45038a27035e 0x149c3d682411672 0xbec34088870bd6)) (q (w 0x166408482410b6a 0x58c12081050f5e 0x1d6c38f8b45121e 0x1ecc04183d3076e) (w 0x37a041c081015e 0x7cc4c740df81de 0x3a434d832b0f6a 0x2040fc877501be))) (q (q (w 0x1ecc2fa87bf0086 0x20c2ff87bb015e 0x6dc4ec814c8087 0x2063c886cf0cea) (w 0x2512021c0430f61 0xd62041c4bf036e 0x2be34d80f701e6 0x37e33a86cb0cad)) (q (w 0x1052021c9090085 0x13dc54b40f384ba 0x1c6c06f871681ef 0x17c49a40df8bd6) (w 0x19ca02fc4ab095a 0x10042e340b7816e 0x932082c95f0b12 0x20c2084c2490592)))) (q (q (q (w 0x144455641118b3a 0x3e42d083e28267 0x3f61c880fc829b 0xc2a0e8c5a11475) (w 0x1ef20fcc59901da 0x223a105ca5f0086 0x88e29488d9110e 0x114a084c5fb0211)) (q (w 0x1364088423d8692 0x68e22081a28223 0x1b7a124c33514f9 0xa9410e415182a2) (w 0x37c2b186e0843b 0x5ec042424d8a52 0x27c2042c0a50152 0x14f2054c6c110f2))) (q (q (w 0x5442a3422b8456 0x13ea0a8c529096a 0x9de0be800d019e 0xee01d836d064d) (w 0xa3e3d680d10e89 0x76c2a381af15bd 0x76c2938a60854b 0x144a164c2430196)) (q (w 0x12ec35342f98b2a 0x167c19a8a46865b 0xd661f98822868b 0xcf21c7c3bd1251) (w 0x16540d48011064a 0x8ae11584b0867b 0x1f7a1e8c2ab1161 0x142c0c943d387e6))))) (q (q (q (q (w 0x9fa1eac50f155a 0x127a1f1c56711ce 0xd7c34f44018bfe 0x16d430f85cd042a) (w 0x1a242da85cf07ea 0x221c37988790dfa 0x228c1be85a50de2 0x249c0f5421584da)) (q (w 0xbd40fb85cc83d7 0x111423b41f7857a 0xafc32582f48883 0x114e12b888a889b) (w 0x2cca23dc58b00c9 0x113c0fc44ab8b16 0x113e0bd8a6883f3 0x1342095c5a10255))) (q (q (w 0xefc4ac44b1877a 0x13462d089fa8977 0x13ea279c4e70a19 0x167405744fb801a) (w 0x140627486da815f 0x7b2024c2570091 0x17e416241ed8902 0x142e18288e8858b)) (q (w 0x140a03ac15f00e9 0x15f41aa415f89aa 0x140e4f3860086ab 0x1a4447282050285) (w 0x11fc10688e4840b 0x143602f855a841b 0xcb21c9c3a30725 0x45408985138022)))) (q (q (q (w 0x14961f888188227 0xc4418983b90d71 0x16dc1fa85ce8773 0x10ac16d81428abf) (w 0x131e26387ee8ac3 0x162607380ef0d79 0x1eb214fc29f0501 0x2cd4286459f852e)) (q (w 0xb94240859d0352 0x14362ca84d9155a 0x104a2d4c4df0381 0x1e4c4cb441382ce) (w 0x1acc42745ad8896 0x16de57f89bf0fca 0x20722e8c3ab1569 0x180642b85d587e6))) (q (q (w 0x20b44cd860b8bea 0x174230ac17f166e 0x182c23c45d1874a 0x5fc21586150ba2) (w 0xe9422484708ba3 0x185659b882c8c17 0x1f9c3da82470781 0xaac16a82db10aa)) (q (w 0x2ad421781d50752 0x5f423c818908e6 0x1744396842b0176 0xb5630a85f50232) (w 0x21f409e80b30f05 0x52059c44b08ce 0x160c059863d0672 0x10ac1b283670bba)))))) (q (q (q (q (q (w 0xd242fa81190b16 0x17d42158b12802b 0x543378ab48167 0x17d408c842b0166) (w 0xbfa00ac2d50c2a 0x160c2bc83490c7a 0x4f60b188928167 0x94a00ac0150c01)) (q (w 0x2bc216ac1e903de 0x115c1f0886d056e 0x10e14b804285ff 0x1746239836308ed) (w 0x177606286ff11f5 0x5743aa804304ae 0x1fc2300c7d908ee 0x180623b86010306))) (q (q (w 0x5f43f885dd0ea9 0x177612b815d0306 0x19060b086ff160d 0x1a0216fc54305bd) (w 0x133c53745438446 0x265c1bf8aae8c97 0x5e400c81f90b5a 0xa443ec466b8d26)) (q (w 0xdc62b483708ce7 0x18022b4c3e7104d 0x118e148817d08c6 0x10a43aa80c50c81) (w 0x11042178449155e 0xa643f8846308ee 0x1efc349866b0ee2 0x230444f4441852e)))) (q (q (q (w 0x5740c08a490e66 0x2c4c23c87550dfe 0x95c14c87f10882 0xa5c3df82910fb2) (w 0x118e325884e8883 0x2164342849f0c92 0x20c0b1806905f6 0xeac43489bd0e66)) (q (w 0x111455788270752 0x19bc2ee8473085e 0xa5c3df82990fe2 0x19ac3b882910fb2) (w 0x1d52300c4410d26 0xc2c4cd80d70aa2 0x35c072455184ae 0x26f439980e902c6))) (q (q (w 0x2abc1d183a506fe 0x117c1b1846b0aa2 0x1a4c2cc84410c02 0x1f643f887bf04ae) (w 0x1dc41488299052e 0x22b444140e58cd6 0x1dc406b87d9127a 0x1ccc00c80e91006)) (q (w 0x1cca1b1c3a506fe 0x1bfc2278681127a 0x205435285e70556 0x35c07780e71106) (w 0x1924521846286ff 0x24f4513868510b2 0x1354399806902c6 0x209c4a983ab06c2))))) (q (q (q (q (w 0x90c1bf8927155e 0x1664236846910da 0x115c1f0846506c6 0x19341a1444181ca) (w 0x1a442789d10c96 0x13542d78733091a 0x209c4a983ab06c2 0xcac55785770b0a)) (q (w 0x3b400c81f90e6e 0x115c1f0886d0486 0x3942368465072a 0x1dc4220867288bf) (w 0x115c1f0836308be 0x10c34980e508ca 0x21cc078899e86c7 0x1d5439982ff0fb2))) (q (q (w 0x90c0be81790302 0x115c07283e110da 0x48217fc04301ae 0x1ec10f813b03d2) (w 0x33c399842300de 0x1dc4352893d06fe 0x1a4c07680ef01ce 0x179c15586ff0d02)) (q (w 0xa443ec8883102a 0x17fc06b804305fe 0xf8443682430c06 0xbfe1b1845701ca) (w 0x2d419485c70eed 0x1aa40a183750546 0x324106807100fe 0x1184041887310b2)))) (q (q (q (w 0xc141ee8aaf085e 0x180c2ff86a5077e 0x9ec13583630486 0x39443683e10bba) (w 0x166417f892708ae 0x192437182c8816b 0x20c342868710b2 0x24f41d0858509aa)) (q (w 0x1ccc1ef8827085e 0x184036805500a2 0xa8e198885880a3 0x2abc2308a2701d2) (w 0x13ec43e816309aa 0xbc0928733104e 0x2d4006806f0062 0x1774121806100a2))) (q (q (w 0x115c072886d07c2 0x1dc42cc82ff124e 0xccc2c28248801b 0x93427b812880a3) (w 0x12fc29481b70486 0x2c04338884f0253 0x1a9402888590c36 0x4942d780c9019e)) (q (w 0x177417f810b0b56 0x115c072886d07c2 0x44c2db82a280a3 0x16bc20e849314aa) (w 0xd401984d5024a 0x161405a882700de 0x1cdc22580550aee 0x204c028800d0032)))))))) (q (q (q (q (q (q (q (w 0xbfc1b186030bfe 0x39443683e10bba 0x10c339869308ae 0x1462948080801b) (w 0x2d60db852901bd 0x100a072c4bf1321 0x209a089c1150846 0x2c572411587e6)) (q (w 0x12041138a230692 0x93619b8a22844f 0x281a151c41504fd 0xfac41342c98482) (w 0x3bc07386a485ff 0x45414b886a8667 0x1694468893c866f 0xac421f86b486c7))) (q (q (w 0x14ac0d984a086ff 0xac412e838687d7 0x92e127824a870f 0xb7a201c58d0b51) (w 0x106c22642df8aee 0x8e45108506887f 0x182424f4441857a 0x117e03e8954889b)) (q (w 0x118619884491005 0x22d2231c0cf1291 0xa12015c0250056 0x6dc2608ab3141a) (w 0x1eaa232c6fd0cea 0xe2c430446982c6 0x11b61f8883488d7 0x123606282c30c55)))) (q (q (q (w 0x37a1adc35b1285 0x18ca1f1c1b707c6 0x19241408021015a 0x1a0c34285e70dca) (w 0x95c26482430d02 0x120426c82f88043 0x16f412e865285f3 0x13ee2fc88e28943)) (q (w 0x249a295c2490659 0x3bc124455181ce 0x3ce12f80f28b53 0x44a14ac2950415) (w 0x106c4784113888e 0x16ae24684478586 0xcb2149c2930415 0x240a07ac0fb01ea))) (q (q (w 0x7ec13a40fb8dea 0x20a20fdc2c11206 0xfbc3e545b7966e 0xc9c1a4853d0382) (w 0x79410481bb0c26 0x1f1c01f803d0356 0x136c240858d0b2e 0x70614c844c807f)) (q (w 0x65438a84110f1d 0x7042a7848f149e 0x149c14c87c10572 0x12042c687cb02aa) (w 0x82c3e4849f09b6 0xa9c11341c18fb2 0x12042c685970376 0xc9e24f85ff09b6))))) (q (q (q (q (w 0x254c22a80b70281 0x148c1a4834d06de 0x7941708a9708fe 0x1f04092817d064e) (w 0x70422b85ff0c06 0x136c240858d0b2e 0x9ac48740b7893e 0x1f2a05bc0b70383)) (q (w 0x12042ff854f02aa 0x14f40dd444d89b6 0xdac226852303ca 0x127c2c68521091e) (w 0x136c0058a230662 0x115605b85970902 0x69c54b844d03d9 0x127c22a81a90b1a))) (q (q (w 0x136c0058a230952 0x151a0f6c5970902 0x1c8412280691232 0x7b4110822d014a) (w 0xe401981950a4e 0x1f1c3ea84d509ee 0x127c226852306ca 0x136c2c681a7152e)) (q (w 0x7b622a81a90902 0x90c49c8a850249 0x16d430187c105c2 0x7b40aa81bb0f96) (w 0x11343ea852306de 0xe41058a9709ee 0x11540d481a7007a 0x136c240858d0b2e)))) (q (q (q (w 0x28d20d3c7d9093e 0x3dc0f6c6610eca 0x1f04121890f04d6 0x16d42ff86030faa) (w 0x5540dd87cb03ca 0x136c240858d0b2e 0x83207bc7d9093e 0x49454b817d1522)) (q (w 0xa9c22b86b903ca 0x89c3048331066a 0x136c240858d0b2e 0xfc07b81a7093e) (w 0x15040e082ef016e 0x24543e5403f910a 0xfc3ea85ff016f 0x17d405b403f893e))) (q (q (w 0xfe01f849f01ef 0x49629e81e5152d 0x2a5a0aac6c905a5 0xa4401f41a78a46) (w 0x7062fa8118807f 0x2112106c3250021 0xeac23c4221801a 0xb4447f8427044f)) (q (w 0x10ac2f1422d8302 0xaac5a384f7054f 0x191c36086ef0dda 0x8b4390806903ba) (w 0x250405b819f0382 0x90c26485af0f8e 0xa643e0863b0fb2 0xfc3e6890f0faa)))))) (q (q (q (q (q (w 0x2dc07b86ae816f 0x1f0431d87d90b16 0x1f343ea8299121e 0x161402d40b7807e) (w 0xcc422488d701d2 0x2de05b87c881ef 0xa64487863b0f81 0x1f3405b8b370ad2)) (q (w 0x2de14887d5007e 0x11c2116c2bd0cb5 0x7ae22580f903d6 0x1d1a169c44b0a3d) (w 0x3d42954365966e 0x11361f7884081eb 0x2aaa22ac3ef0ec5 0x20da254c259055a))) (q (q (w 0x4228fc7e10c76 0x24aa291c4290846 0x9d4362866706e2 0x67c16180c504e6) (w 0xe8c29142738836 0x9cc23b84730e7a 0x4043e38941146e 0x82c11485751446)) (q (w 0xfc14887cd052e 0x165c05b84dd0bfe 0x162c11443718016 0xdc605b8371001a) (w 0x39c1268a371329 0x15d402d805d0622 0x165c3bc81010452 0xdc405b85ff09ba)))) (q (q (q (w 0x2c4a02ec2911642 0x249c47f83a90852 0xf9c39e87c901ee 0x343e3894104e6) (w 0x1f3414b84ab0416 0x2c842ff805d0522 0x2dc26e803f0b2e 0xfe14887c707de)) (q (w 0x1762c585f50d5d 0x42c231806d0625 0x27dc0a98ac0816f 0x21e448540f7833e) (w 0xd520a9c4f90d82 0x220c49082710096 0x1c6c12b86750c4a 0x35c0d78a1886ab))) (q (q (w 0xcb21b8c8831242 0xe7c11b452b81de 0x10544a686b100c6 0x193c31287b90bee) (w 0x122c05f80c70d8e 0x9ec00184f901ee 0x133c0cf831d04ae 0xa04079828480c7)) (q (w 0x1aa079c27b0006 0x158c2dd852f0a5a 0xc2f685ef13de 0x1b04340888704f6) (w 0xae4021406b8d06 0x8de14c87e301ef 0x8dc0c8849f1071 0x17242a082430c12))))) (q (q (q (q (w 0x25d211bc2990fc6 0x2aac284448b84ae 0x1b5c36981df0466 0xfd41af837d0cee) (w 0x77e2e688710bd6 0x122c387871b1202 0x126414b820b04ae 0xfc41e827b0006)) (q (w 0x8dc14c87e30b6a 0x3de14c87e301ee 0x120424784f70549 0x20e40ca81cf039a) (w 0x19541cf89f704e2 0x220c490854b0096 0x82c12b82ad056a 0x9ec0018597052e))) (q (q (w 0x193c33a858b107a 0x90c38c86e30c4a 0x26c2025c03f0e36 0x192c4fb80d700c2) (w 0x57402182571106 0x20e40e6c24305f6 0x189402584db1032 0x1c6c34486750c9e)) (q (w 0x28410f404b807e 0x26ac1fd81e905aa 0x1ec212842d0276 0x1d9c49e8729089e) (w 0x40c076858901ce 0x90c17d815d01fe 0x20e2050c7e31082 0x1a401a864b1486)))) (q (q (q (w 0x2064394810b0bb2 0xd623180cf1516 0x11407fc32f0685 0x206403884d50632) (w 0x210424c8729073a 0xcac1a1410380c2 0x135418c83990976 0x40c0368819003a)) (q (w 0x20a4420859700c2 0xcd42c2808a8207 0x42c561808b8492 0x14b434586370206) (w 0x17bc3b085bb0a5e 0xd434d842f0bda 0xab415a87490142 0xa5c357820b056e))) (q (q (w 0x20f413d80030b2e 0x20a402582ab0b16 0x19c434b860d166e 0x179c34082fb02ba) (w 0x1f8c25588410486 0x13c427a4103807e 0x14bc2968aa70c6e 0x17b42f785630b76)) (q (w 0x4ee13d800313de 0x26ac2f0836f0bbd 0xf7419885830b5e 0x162c2cb830b01d2) (w 0x5840508748839f 0x10bc0e780ed0ece 0x136c40c88390276 0x1a0417d81030966))))))) (q (q (q (q (q (q (w 0x19c42f386c10dc6 0xaac01f883d0cda 0x90c59b88290096 0x2863f184ab1082) (w 0x40e06b88830085 0x27dc09dc1b512dd 0xab415a892514ba 0x90c13d800304ae)) (q (w 0x73e15581ce843f 0x73211bcaa70635 0x1b1c344864f0c4a 0x14bc29684f1046e) (w 0x17b42f785630b76 0x20e40e7842f13de 0xc25984db1032 0xfc081883d04f6))) (q (q (w 0x2b0c045869a839b 0x1840ae810b006a 0x183434181dd05f6 0x67c4fb86651182) (w 0x12ac42082430992 0x82c12b858b0d5e 0xd601f8597052e 0x146c18580110d35)) (q (w 0x7942f78a97085e 0x12b403b83310a4e 0xd441c848112f2 0x19540d781b5073e) (w 0xad4490854b0e92 0xa5c10582b7055a 0x20a40508103039a 0x165c155804b166e)))) (q (q (q (w 0xfc41e827b0006 0x1f8c25588410b16 0x26ac28d8a42806b 0xcc4185869b041a) (w 0xa5c10583710206 0x12e26d803f0b2e 0x1de0d78adf0bdd 0x82c40a8921079e)) (q (w 0x120401f8597052e 0x1dc490408b89b6 0xa5c025820b085e 0x120426d808b1052) (w 0x1a0444385e70b2e 0x12ac420824305ea 0x12e01f87e3006a 0x12c41c8b430085))) (q (q (w 0xd417a86831182 0x12ac4208243007e 0x63407b82210fc6 0x2c4423740358532) (w 0xcc42c18011084e 0x12e34d80e907ba 0x10ac4608a490ea1 0x40444184730cda)) (q (w 0x1de12b804b01ae 0xaac15b8ae903a9 0x2aac1d589b68117 0x22e213808b08f2) (w 0x1da050c1890ef9 0x1f6c59b88330892 0x95c04580a10842 0x255c47c40779096))))) (q (q (q (q (w 0x67c03b815d02fa 0x2aaa03bc2571096 0x1d2a045c257043e 0x198c04580a19492) (w 0x1a1c46086490dc6 0x90c17d86830d0a 0x22e12b815d02fa 0x122c155821f1675)) (q (w 0x17b438d864f0c4a 0x22cc2d985c109d2 0x11e421783951622 0x3de121818908e6) (w 0x40e3a58b3101b5 0x177c49e84f70041 0x642c1871d0e6a 0xd9419888d705a2))) (q (q (w 0xaac15b874f158e 0x109c21581031556 0x9ec00180f70842 0x22c12182570b92) (w 0x12ac14b858b00ee 0x10c02e84b3093e 0x8601f85970bea 0x5c00d801d0ba5)) (q (w 0x77a00ec4270022 0x1c3c38d890113ba 0x9ec00185b50916 0x126402ec2b904ae) (w 0xd40108221007e 0x1a6a03bc299031a 0x1dc021408b8a56 0x14b40da87f280ef)))) (q (q (q (w 0x230443885eb1242 0x1c6c05684e70bce 0x7b434086830e1e 0x90c446848b102a) (w 0x95c2da827b0006 0x82c056c2b9024e 0x88403b803f052e 0xa640c680350042)) (q (w 0xfc03187de8043 0x1de14c80210fd2 0x17c0dd81e50605 0x1ee42fb813a80bf) (w 0x18942a5892113ee 0x95c13d80030cea 0x197423940f7833e 0x1f82081c73f158a))) (q (q (w 0xa0406b83dd079e 0xb0c2cd865f0bce 0x1c6c2f8842f0206 0x17c293853701ee) (w 0x17fc11485750aee 0x120c03b87ed09ba 0x17243f4827b0b2e 0xd4010803f04ae)) (q (w 0xf4102405f8532 0x148439f8ac50356 0x13dc1b5836f050e 0xc9c0f28a97034e) (w 0x95c13585c904f6 0x136c240858d007e 0x8402f87e50802 0x2d142da8299006a)))))) (q (q (q (q (q (w 0x91421a403d8042 0xeac15587230dde 0x17044eb892f03aa 0x2b1458981891622) (w 0x1f7c2c5837b0e7e 0x1f940cf87ed128e 0x35c163804a80bf 0x158c2f388870502)) (q (w 0x27dc2df81c10cbe 0x2cdc49780c50fc2 0x12ac4a3858b0b2e 0x127c3f2819f04ae) (w 0x127c021805f007e 0xf43f883e10956 0xa640c680350042 0xc16088e08043))) (q (q (w 0x39c34d403584f6 0xf94010403d8116 0x17e1f780208097 0xfbc40d40778fbe) (w 0x3de076867c8117 0x25c203bc29900ed 0x31c01a41038022 0x2b401f4035817e)) (q (w 0x2b614b820b00ee 0x2b414b805d0415 0x172403b803f0932 0x1762e4805c815b) (w 0x35c4bc853b0ed1 0x159c13f8281035e 0x57433a88870bd6 0x18a427786e70dba)))) (q (q (q (w 0xe24177827b09aa 0x1dc01082430f12 0x205a09dc527007e 0x5744648433015e) (w 0x16c511853b0016 0x206c3b1848109b6 0x165c12187890276 0xfc177818d04f6)) (q (w 0xe34293802100ee 0x81c4a5413b8712 0x8c44db80a5010a 0x10cc07b8832810b) (w 0x1db429d815d1192 0x14c00580850f12 0x136c4bc805b1446 0x4ec434884b0902))) (q (q (w 0x14dc1c883890706 0xbbc13d85970a4e 0x8403b803f015a 0x291404540538692) (w 0x206a029c02100a6 0x12ac092405b80be 0x136c240858d052e 0x2a5c3758890810b)) (q (w 0x290c1b482970b1a 0x2b434985d30a36 0x291426d848100a6 0x212052c02100b6) (w 0x5141aa40858a36 0x1a6c217823d0bde 0xc942478333032a 0x21430481330a9e))))) (q (q (q (q (w 0x2b4177818d08ae 0x12042c68077007e 0xf340108a450a4e 0x136c14b820b093e) (w 0x2140818aae810b 0x120426d80a5052e 0x14e056805300b6 0x136c240834d12e1)) (q (w 0x21417f8836810b 0x2c01080ad052e 0x16c24084db049a 0xfc13d805306a2) (w 0x2bb413440858b2e 0x12ac1c7853d03de 0x14c1a683510b2e 0x8452284810b1a))) (q (q (w 0x136c14b803f04f6 0x290a042c05b010a 0x18242a7848f030e 0x136c522849f010a) (w 0xd3402d858d0902 0xbbc010845700a6 0x241c010405380ee 0x10e4035405b815a)) (q (w 0x1dc010816505f6 0x21f2035c053007e 0x1ac22a4085885a 0x1ae03b82430042) (w 0xf1c14b8a010415 0x59417d86831182 0x14c121803f0042 0xc743b140a580ee)))) (q (q (q (w 0x251c029806b014a 0x16c25580530906 0x29602f882280d7 0x1ae02d84ab00d6) (w 0x29602d84ab0149 0x27dc05f80c70545 0x191c32288c10bce 0x129c0ee82b5055a)) (q (w 0x207c4a38243033e 0x18412b80a500be 0x5bc14b810b0416 0x9ec001806b01da) (w 0x14c241803f00ee 0x10a035c05b0956 0x2941218053169a 0x84035874500ee))) (q (q (w 0x95c021405f80be 0x262a02fc03f00be 0x158c2a684870736 0x10c42f689ef09e2) (w 0x14b444386c10dc6 0x1a0c34384e90a5e 0xc17d88c90d02 0x1d12035c24304f6)) (q (w 0x1ac0b480ad87de 0x14c24189470042 0xfc052805b0956 0x2d34056406b80ee) (w 0xf4069820b04ae 0xbbc0c6806b085e 0x14c010805f007e 0x1dc121805b0956))))))))) (q (q (q (q (q (q (q (q (w 0x158c1ae406b814a 0x1b1421885fd0bda 0x10bc32f8665110e 0x67c2548a5d13ee) (w 0x33c105803d04ae 0x9ec001806b01a2 0x2ec01f82ef031a 0x120c4a3802100be)) (q (w 0x90c02d84ab00a6 0x241201fc0a500ee 0x8601f80210096 0xfe2918a910621) (w 0x12e3f082bf0e8d 0x108c029c0170a25 0x14a02dc4291522 0x5fc11340538036))) (q (q (w 0x266c168805280bf 0x10ac029c17f00be 0x1de29684fe80d7 0x49a052c2ad11f5) (w 0x17d42d840ad8572 0x11f400341038b16 0x1f3449884b50a52 0x25fa003c7d50f9e)) (q (w 0x10a402f41258b32 0x19d444388b880bf 0x24b2093c6fd0de2 0xea427d413b8892) (w 0x346068820a82cb 0x82a0b4c1751291 0x15cc4e6416f84c6 0x5fe16b820a82eb)))) (q (q (q (w 0x3520c3c2790415 0x34c10540d584d6 0x69e2c9820a81a7 0x82a0ddc5950415) (w 0x98410541cd8512 0x776165820a839f 0x82a0efc2cd0415 0x6a410541a5834a)) (q (w 0x7b6135829a8353 0x82a0d5c26b0355 0x334105420585b6 0x2e605c820a819b) (w 0x82a10fc26b05c1 0x9ac3d042278552 0x8de1358a3c8453 0x82a11ec26b0af5))) (q (q (w 0x9ac388424585b2 0x93613588e48493 0x82a130c33d0415 0x158410542638a1a) (w 0x9ae19b820a84d3 0x20d2105c2f90415 0x95c53d42719652 0x1bc4443866884f3)) (q (w 0x54a143c6f90dc6 0x18bc4d986370642 0x61a0a9c4f910f2 0x8b2144c1cf03ba) (w 0xffc30b422d8562 0x16d45464297882a 0xa8e0b9880c8537 0xa9611e84df0205))))) (q (q (q (q (w 0x15a2154c8d913d1 0x840f642b5966e 0xb3608080e88597 0xb56195849d1451) (w 0xa0a16bc52d10ed 0x11e2141c1b501ba 0xd2a16cc99915e6 0x20ca16dc0cf0192)) (q (w 0xb862fa85ff0a3e 0xa2c17cc2910f91 0x17fc41b882905ff 0x16c4010882d0be6) (w 0x21c2181c2990fc2 0x17a433b815508b2 0xd7c2048689110e 0x3ec30f86fd0de2))) (q (q (w 0xbfc41a84c10b4a 0x16d415c87f7105e 0x20b4010846c82ab 0xa643f0415582aa) (w 0x1d1c153883685ff 0xa9e15582b70572 0x1b140ec80250f39 0x2d0c332863f0c1a)) (q (w 0x6dc50884f7054e 0x261417082f90972 0xbbc4158021105a 0xbfc41a8043106a) (w 0xa6441a4025906a 0x159c2a288da83b3 0x1b3446d42a781be 0x14a4170c67101be)))) (q (q (q (w 0x20cc25f831b9242 0x8441681b7054a 0xc8620286f6854b 0x16d443786271116) (w 0x95c15288370572 0xa443e481b70086 0xa963f08021105a 0xbe406fc1b701bd)) (q (w 0x20cc2da84bf0a52 0xa942fa85ff106e 0x94010882d03b2 0xa4441a4025906a) (w 0x1e74014804883b3 0xc0a014c25713ee 0xa441584df047a 0x2304360860d0d9a))) (q (q (w 0xc6c33686711066 0x7643e481b71242 0x11ec41a8021105a 0x5560aa883683b3) (w 0x766012882903b2 0x1634181823d02a9 0x12fc25c88331056 0x8441681d90966)) (q (w 0x10c0128829106a 0x55641a82ff106a 0x7660db82e10c35 0xa14026825f01c5) (w 0x6dc2608ab304fe 0x19d432a85010c62 0x1e142a640e38dfa 0xa962b882de847b)))))) (q (q (q (q (q (w 0xbd20d2c1a5030d 0x7f611f854703fa 0xce211fc15d1125 0x4962cc81250962) (w 0xf6423780b30ebd 0xdf44ff40b38b06 0xd1a16fca030da2 0x492170c43d0886)) (q (w 0x2922092c02106a2 0xf2c2b68565088e 0x7217cc70d0d5a 0xeac176401d8842) (w 0xc0e21388c285ff 0x9659b8a4b0049 0x8455a43258436 0x111438943278e26))) (q (q (w 0xc14b86588667 0x221c591429784f6 0xb2219bc52911b2 0x12dc24b42c980d2) (w 0xd261f487c8867b 0xd46008820d0921 0x20d21aac5a302a9 0x31417c435d87e6)) (q (w 0x110c044814e85f3 0xd5452588348113 0xd961f98818829f 0x6143ca436b9086) (w 0x39c0778810830b 0xdc627b837486df 0x6dc06583370db9 0xfa4138437b8a52)))) (q (q (q (w 0x23640244271879a 0xc8c54986bf018e 0xea450440499512 0x2aa417b43238852) (w 0x36418f43838d92 0xdf42804035806a 0x237c1bec5eb063f 0x17e418143898ace)) (q (w 0xe360ba85e48607 0x2121c7c17b08c5 0x2cd44754085869a 0x6143028183135e) (w 0xc3c0c7832d031a 0x1e6c35b418d8652 0xc3a0c6c30f031a 0x63435e878b090a))) (q (q (w 0x95c57d895a831b 0xee41ef81b70d1a 0xc440c683150492 0x166419683270626) (w 0xd4c2e981cb0e26 0x79c1a7834b0d4a 0x8457b418f8086 0xfe109803e83cf)) (q (w 0xfaa109c59107a9 0x3c01e4249897e 0xc3e27386d0807b 0x280a096c5330259) (w 0x5842a4431189ce 0x1de2978076864f 0x278a1a5c4c107c5 0x16840f5434d8b6a))))) (q (q (q (q (w 0x2de0bd80b683d7 0xbe2059c5790165 0x63c40842f98586 0x8240d5418f8396) (w 0x8262c686130926 0xae445e434f8086 0xa4402186b90412 0x1aec18a818d031e)) (q (w 0x204414c86a30042 0x10c408418d8396 0xf9c35b42098396 0x61435d88010772) (w 0x137c346869d0042 0x63c15c832d031a 0x204414c86a30412 0x85c1c441858396))) (q (q (w 0x141c140828504ba 0x21420c6c5b50bd6 0x1f9a0c7c85f0042 0x18aa0e5c0210532) (w 0x112419942098572 0x2ad42248614842f 0x115c0108221084e 0x13c053431587f2)) (q (w 0xe40d5404f8156 0x12541ba82070073 0xcb607d8836840f 0x16c2199c3f30e89) (w 0x22321a9c02109c2 0x9ca1bac921115a 0xa641b54273863a 0x27f4111436b8fc6)))) (q (q (q (w 0x34a111c887117e 0x2afa1c4c10b03da 0x10bc552439182ba 0x6321cdc1b708ca) (w 0x1bc433a8879110e 0x20ea0c6c6fd0de6 0x210c40c80210986 0xa44421439f86ca)) (q (w 0x10c26f8b2a8773 0xa443e585b70762 0x76a1e3c0211076 0xdec19b83410c8a) (w 0x21045908243036e 0xf1c1b5883b1032 0x210c010839f108a 0x2d24544434186ca))) (q (q (w 0xd941dc437b833e 0xd9402188428773 0x7dc1af82de878f 0x1c6c2af8681146a) (w 0x222c43785e70e1e 0x95c30d88010916 0x14cc29483c70572 0xee43e581b701be)) (q (w 0x1fec1cf83410b6a 0x8441d836b107a 0x1a0216fc3651086 0xe643c243418446) (w 0xdae3cf821486cb 0x5b21cfc2b31679 0x5b615f82b115d6 0x12fc18dc1b70635))))))) (q (q (q (q (q (q (w 0x156410988ba8773 0x42608484d90a1e 0x1bf433a81b70cad 0x612109c6f111b2) (w 0x4600880170036 0x1ff200dc4270842 0x89404943c78892 0xedc00280190ca2)) (q (w 0x24e22483310726 0x14fc28b82510ab9 0xf5614687c6879f 0x19d455982d50425) (w 0x1040d542138dfa 0x73413140418a3a 0x14642ae42d58a1e 0x186c3ec43d98752))) (q (q (w 0x266400843dd90b2 0x266c191801087c7 0x1d32191c1831332 0x59c47d43eb802a) (w 0x12bc19a80fc87eb 0x4207ec973095a 0x2a243e643f98752 0x71e11281c687f7)) (q (w 0x99c13780bb0109 0x5ec517426784aa 0x1f4c466854682f7 0x5fc0d2426f8486) (w 0x73c2e2417f8376 0x73e0768168834b 0xeee12f83bb0dd1 0x1f0202bc057038d)))) (q (q (q (w 0x105c18741c78526 0x932187c5cf0b9a 0x95c3dc43ff8176 0x102615989de8803) (w 0x122a20ac2930fc9 0xc443f544218572 0x13a42f541e183c2 0x114412d442389da)) (q (w 0x3e41d3808f08be 0x1e6207cc00f02e2 0x5c621b84590706 0xec26280390719) (w 0x16442f281430b02 0x11ac17184bc8073 0x1684173815b044a 0x964052425b81e2))) (q (q (w 0x1b8c526823c814b 0x90c34186871182 0xb8e16e81aa847b 0x84173c3ef1039) (w 0x8e455043839246 0x5c44f785ef123e 0x179c33a86810e36 0x244a1c6c1b71242)) (q (w 0x27bc56543a78772 0x1a0438d8a4d02e2 0x19b42f386751182 0xa443ea81b71242) (w 0x101c1d3880b10b6 0xe0c49183c5081e 0x22c580891482e3 0xe9e1d8829109be))))) (q (q (q (q (w 0x101c148838d1435 0xe9c431857d081e 0x1044491838302e2 0xe0e00a883a82e3) (w 0x17fc589812507f1 0xae41e0438d8276 0x441d48b12874f 0x17cc16f813b0382)) (q (w 0x101e1dc8b2087f3 0xf42207c17105bd 0x2cc37385e10d12 0x11bc0ae83950196) (w 0xb8c0ba40b388e6 0x146c585836103aa 0x19bc008835304ee 0x162c2cc817d1626))) (q (q (w 0x103c2fa82d30382 0x5d60b8840507f2 0xb8e1d283ab0021 0xd3c58e8941000d) (w 0xd844db85af0176 0xe54171800b141e 0x16144b583390ebe 0x640fc847308e2)) (q (w 0x1664010844b1472 0xe340be82910572 0x1f5412b861c800f 0x18dc58081e08017) (w 0x122c22182390e1e 0x1db400586b313b6 0xae436a885b0faa 0xf0c075400b8b6a)))) (q (q (q (w 0xdd42458b1d036a 0x1f3c31d824304ae 0x16d4003800b10aa 0x105c20582b90042) (w 0x10141c682910afa 0x103c0b881750442 0x14fc12583d8800f 0x8dc1e785c303ea)) (q (w 0x14541d483030402 0x162c010813b0022 0x2e00781c10bea 0x3ae3a883b90e79) (w 0x11bc23c842f047d 0x88437f83a90b6a 0x17fc092800b0022 0xb7c17784050276))) (q (q (w 0x5d621783c08277 0x1f5412185290166 0x3ac06282b7160a 0x70408182910966) (w 0x1664010858b0bea 0x106c14880ea8167 0xb7c20280b30442 0x8409d8b150276)) (q (w 0x42003c171000e 0x112c0b982a308ea 0x219445f40b38bf2 0x44a075c243097e) (w 0x40e1de89270af2 0x179416781bf04b5 0x160c2bb85870c0e 0x44e00780ed03a2)))))) (q (q (q (q (q (w 0x21ac104889d0cc1 0x55c05d8135100a 0x11ac1528a0f0c7a 0x44c16587d708ba) (w 0xea44a98867048e 0x40c56980110e62 0x3b4239847112d6 0x5f4177844b0032)) (q (w 0x4f609e87308277 0xb6423983a9042d 0x79412641e18bf2 0x13c0538107012e) (w 0xe9a100c07f04fa 0xbbc118824f07fe 0x21ac177807f0402 0x85c1d485b5027a))) (q (q (w 0x4ec3b7842f0892 0x5f40f0886b0572 0x179c30d805c827b 0x24f40e886810fae) (w 0xebc3898731077a 0x4f423883a30752 0x21ac2a0813b0ede 0x210c09ec17d03c2)) (q (w 0x806003840502e2 0x90c21783c50781 0x8e6003820110ce 0x7a40f78253009d) (w 0x50c05883fd0e82 0xbbc11c82ab0282 0x804202813b02fa 0x85c03f844515a6)))) (q (q (q (w 0x2c600381711086 0x17b42dd8871083d 0x2324340852d110e 0x1cc40b1824705f6) (w 0x10bc10b83570162 0x1dbc091880f10be 0x10140b888430276 0x2c6003820110ce)) (q (w 0x2b4c1de81d103d9 0xeca11fc2ef0473 0xf413b81ed08c2 0x221c37180eb10ae) (w 0x1cc449e86810d0e 0xbbc30385c9047e 0x4ec3b78123101e 0x11cc238820110ce))) (q (q (w 0x1c421817d0162 0x42058c40502e2 0x17e40b28119078e 0x80620d886a81d7) (w 0x6540cf81931099 0xbbc12083cf115e 0x3c42a9423f8e62 0x31411f424781ae)) (q (w 0x119c28a8303046e 0x112410b815d0302 0xbbc07581e10bf2 0x2c1a11fc753056e) (w 0x1dbc0b0842f056e 0x14b452d425b8896 0x1354343823d0dc6 0x209439888b111ea))))) (q (q (q (q (w 0x5e4238839515a6 0x65c32c423d901e 0x230433b861904ea 0x1a0c2b38443110e) (w 0x23ec58380a50d02 0x217c11e876f1572 0x168449382b7101e 0x219c15b88fd0fae)) (q (w 0x11c411c8730814b 0x91c052815d02ce 0x31412d840d0832 0xbbc20285c9047e) (w 0x1c42180b10ea6 0x2c43a9820102e2 0x10443f84007800e 0x233440040a58fc6))) (q (q (w 0xa343eb40b19422 0x80e297820282e3 0x80211cc9231085 0x8e400387ef0436) (w 0x8f630283228403 0xa343eb831b10ad 0x8f4433882509aa 0x1fbc11c82010ea6)) (q (w 0xe7c55e4247800e 0x18943bf81b10802 0x16d438d871508a6 0xf41da842f10e2) (w 0x217c12384990b52 0xa343eb821b10d6 0x1c3f78239047a 0x1d4c3a080cf0176)))) (q (q (q (w 0x18c41242758402 0x86c435885f04ea 0x8f4433828d0fae 0x1fbc11c82010ea6) (w 0xc045454275800e 0x112c076803d08e6 0x16a213ec23d0306 0xd9c03882070aee)) (q (w 0xec01e821702f6 0x10140a18a8b08fe 0x8f412384810436 0x60c08582010ea6) (w 0x8e413a80070fde 0x1c4009887c840f 0x6241d9827706ce 0x81c1808a0900a6))) (q (q (w 0x9d40c1810b124e 0x91c202827d0b3a 0x8e41008753047a 0xe7a0c1c0070fde) (w 0x10044528203078a 0x19b433a88c10e36 0x15f40c180d70502 0x21ac433825710be)) (q (w 0xa343eb823d0436 0x1fbc11c82010ea6 0x80c4524183800e 0x1ce444382b30582) (w 0x16d40c1884d0792 0x8043a9823d10ce 0x217c11c821b10d6 0x60e2be80070fde)))))))) (q (q (q (q (q (q (w 0x1f020c4c2910f81 0x12fc294829103b2 0xa640e582018fda 0x1f0405887e4840f) (w 0x2d2c1d8829109be 0xa6420280a5040e 0x29600381830396 0x178c155889504f1)) (q (w 0x4405887e50a36 0x704148866f0f82 0x72c20d822107c2 0x1cfc14c840508ae) (w 0xe3410040b18532 0xa640e580a50162 0x1e20280070306 0x29615982c10ca9))) (q (q (w 0x5342c380570979 0x3c0fa405788d6 0x53600783128163 0x1c920c1c00f0d35) (w 0x3c51241c1801e 0x806007824483eb 0x872057c00f015d 0x3c1254207801e)) (q (w 0x2de00780b6843b 0x422122c00f05b5 0x14d447b400f801e 0x56a084c86b056e) (w 0x12340b8405780ae 0x16d42e7870f0c4a 0x1fbc10d886b0586 0xbbc0f64171800e)))) (q (q (q (w 0x91e3a9823902e2 0x249c0bc87ff00ad 0x11ac4f585a101e2 0x150c17e40579006) (w 0xcac02b876f02c2 0x135412187531006 0x3140ba8857104a 0x8e40b88243056e)) (q (w 0x5d612388670ea6 0x230428d820d09f9 0xbf447a8683109a 0x15dc2c2873102ce) (w 0x2bcc0e8803d05fe 0x219c12182b704b6 0x3c449384610022 0x1dba0b3c0c50b42))) (q (q (w 0x4240ae81610b5a 0x4417781670c0e 0x1684078892708c2 0x1d4c0b8824702ea) (w 0x111c13c41098472 0x16d43a982c30fae 0x1fbc11c821b10d6 0x220b3c7ef051a)) (q (w 0x82412b80bd0182 0x1c3c0de86750c4a 0x9c480886f02c2 0x264358257056e) (w 0x5e439880750edd 0xddc2248999076e 0x1c2fc823f15e6 0xadc084880f10be))))) (q (q (q (q (w 0x188c51880090ea6 0x2b2432f86670bce 0x217c00383cd018a 0x59c12b8753101e) (w 0x2642b89231086 0x177c0ff823704a1 0xc141db855d0b06 0x2bcc10b88a10746)) (q (w 0x4c4287823f084e 0x8e417781090bf2 0xdec42685a101e2 0x1d4c0b382b7018a) (w 0x215c41280090fae 0xcec0dc8a488013 0x65c0ce862511b2 0x23cc387870305f2))) (q (q (w 0x130c15b85b51202 0x215c004886b018a 0x209442f880f000e 0x24a004c1670ea6) (w 0x8fc57980278a6e 0x8e40b381090bf2 0x136424840758012 0x23cc4268317032a)) (q (w 0x1c4c062827305f2 0x1f5c0788461124e 0x1504003805d0b6a 0x1d4c15b88250212) (w 0x167424c81670472 0x2603a886b0012 0x1d628583bf016d 0x36430840938b42)))) (q (q (q (w 0x9ec0f640bd81ba 0x10ac0f040c185de 0x1f5c18d8866818b 0x2411c828d047a) (w 0x37641288570986 0x10ac3af8607132d 0x5f409d80190852 0x3c42d089270012)) (q (w 0x219c42b83b90fae 0x42611c80dd0fde 0x1c6c0d980870431 0x1fc45f84f30146) (w 0x1c4c2178a89020e 0x10ac03a860b08e2 0xab439883950732 0x24f407280cb10d6))) (q (q (w 0x1b7444681fd0fa6 0x1dbc11186810d7e 0x3c42d089270212 0x5f429483b90fae) (w 0x215c26182390012 0x1fbc4338243104a 0x3e44dd407581ba 0x1a2456881ed05ea)) (q (w 0x1c15c89010e1e 0x21ac06e87ef027a 0x8e40be8075018a 0x3c404940878012) (w 0x24f430d87310fae 0x1a2433a80870ede 0xae43a089010e1e 0x2b444358449000a)))))) (w 0x1fbc03a813d018a 0x5f442b800701ba 0x3ac0090472 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,122060220784775),(3,118205553811509),(4,1117010915557834805),(5,5132066196709519394160259821174837),(6,138555177050236),(7,9445872508951670333633),(8,14631420108),(10,1139537164662710374),(11,119860593524871),(12,123709488152735),(13,139103322218702),(14,9335065932723051700289),(16,2040039),(18,16980386006),(19,9445818460258180980943),(20,886472673890805450350734532661),(21,544992734147379205),(22,126033025614159698469126149),(26,231997675177620396657571037665297038258146959998246918),(27,66800826099900788803485832),(28,5132034006641535903843060829814837),(29,1613965),(30,1080990919061856388),(31,8302030241950000717958),(32,5192923326320853195318321680261173),(33,2039860),(36,463926291855761461),(37,7896071240446439505981),(39,7674638256168252833927),(40,62129320009783),(41,77380107905922524633079953),(43,69521536662591673902293148),(45,1080987620459790493),(46,4612190477665108942901),(47,1153045213423575185),(49,37783101304554910806106165),(50,139104865665144),(53,77380587588825184271048849),(58,1117019165854466101),(59,37783101327077308130410554),(64,60480052568119),(65,62129319952439),(66,626459623230327427493937692812),(68,10551893412126692425745),(69,15301640289),(74,4503205020737253030085446568378502),(78,97019248719316160239206408),(80,93095700528240579821609010),(82,14610384314609596538926),(84,126035128867289459990233148),(86,4612194960923100094484),(87,1040453574142976132),(88,12483674284),(89,626470505961059945455249776797),(90,549501283926335543),(91,7785233146720233341073),(92,118207835955252),(94,14647012062339440762884),(96,136343804370997),(101,13577312605488242360385),(102,968361341596360756),(104,10537312308),(105,10000310324),(106,702643465285042229),(109,2398324456702026686484),(111,549499634658893879),(113,4203855185200055747319909835350217431114416158),(116,122060220711062),(117,9335137992517187502295),(121,11437458737499946008580),(122,72544072541029185182908548),(123,118211393142943),(125,563016481123401788),(126,609136625549358437523426361487),(127,446504633550722663928413208842008329781254),(129,8302021239695863947414),(130,76171403532808471092543643),(136,1085494519158989007),(137,2865983358000797716568909742732540226733072541),(138,16912449657),(140,1153060607929049303),(141,2535581008456939921856173227614254),(142,237502900961340),(146,136904298946775),(147,207265324261398),(148,1052322786427890362689132175415),(149,968378385771675814),(150,4501473984978004402223),(151,544992736429137973),(152,139104663568484),(153,9003096602489420095684),(155,9298154414233064145051),(156,4612194985665400447024),(157,5030594721222145581177583109152821),(158,5030634336814744707506982577774645),(166,116008275722372),(167,1753174),(168,4169450606049742061616),(169,567611759503734256304188129306130849841196),(170,14362280022),(172,549707643026093256057979797638),(175,8032745361071041046989190191398970),(178,1139543211977195725),(180,716154814057291909),(181,1153054010859290769),(182,20771337607261432429258640997132517392),(183,12013690932),(189,8117490733720443977873),(191,8449410521610939695156),(193,1040453574142902404),(194,9798992004),(195,9002857882567748780084),(196,136902083084342),(197,9335137996365679403184),(198,933444572685569779638280314902),(199,8053940326),(200,4612194980714980540464),(201,1139543212379906212),(209,4612194980716792700959),(210,74357940935341591244529716),(211,16980549684),(212,125905155432500),(213,94569074032693),(214,4612100385331260678173),(221,16443547700),(223,8523220018653901873302),(224,76473561164703735578198173),(226,100067236438150),(227,100059853537332),(228,126456052375686),(229,16710942784),(230,1499188),(231,968361340992364677),(232,122060220809399),(234,9445872500153832145056),(236,495453140528062517),(238,103916399468596),(239,139100906020916),(241,307041168527758110209454997532),(243,16710942774),(245,557139516531424126707732455557),(246,136352328237109),(248,14056927951404959326309),(249,197370726719591),(250,8191322755906690662532),(251,14020966716627682336813),(252,136903896260767),(253,14020912673427523215380),(254,111232981829720296198250541),(256,9445872508950931685428),(257,309519166071403799054708588588),(258,139100905775156),(259,105015240130715),(260,11363757335096324431892),(261,1085494519158644788),(262,1031444175261311109),(263,116010960257179),(265,13909844948898758320183),(266,2535600815799799992403616084795452),(267,9150598493086072537208),(269,139103322169537),(270,132503634845841),(271,1135012671898640437),(272,138555176222816),(275,9335137994716411568180),(276,85771907293237),(277,609139043400997661833436848294),(278,15089999660526313381934),(282,13577312604388730732609),(284,16644833400),(285,9335079443514820132892),(286,1085491219684401309),(290,112710479159430),(292,1612350795918622767),(294,5111711971772292256281481385705525),(304,76473007717344430653481012),(305,596759038729724023150615117876),(307,419269917040309993859663082857324203180085),(308,76472859846120726573711412),(309,16912449588),(310,68727597809768),(311,7464719093149544858080135938375745),(312,2031703),(315,1013422626704695429),(318,69823768108488132612317341),(321,1396146124410314759),(323,13909408043659810168880),(324,9002853371271070253108),(325,4612149942519683538997),(327,81918448533532),(329,1581108),(330,16711688244),(331,402911936814886646432914642711716600889348),(333,945823972746265076228264656927),(335,1396149423549374486),(336,15975429839976319565850),(338,1103508367442895054),(339,495453140528062502),(340,124833028324967153003847718),(346,1015895),(354,76473450434700799683182664),(355,25637412986),(356,3837251565841063084049),(358,122060220711073),(360,9445746393866841620625),(361,9445872500154502996125),(362,76473450493252543580921908),(363,309519166071403799051486937092),(364,5192923331156999191128259740041336),(367,1835104),(368,15053020597939398524959),(369,123709689569425),(370,9003096605238333579428),(371,15435874401),(372,549703412597448901392638066830),(373,105565935550622),(374,1013431976714698897),(385,1139543211977056444),(387,32039854985041848588976134),(388,4464580475936307404817),(389,1108007568822427798),(390,224307217989731),(391,7707625171273826125480333016416300),(392,277331515718263861816842534956),(394,9187491981233893638246),(397,508963939410174005),(399,33854018585813373099032620),(400,1153045206041075745),(402,16980385985),(403,4464580475936642949149),(404,15302434948),(406,76170222387180121214337084),(407,12027736550504854511622),(409,10469974044),(411,1860048775491149862),(414,1603340847884836937),(415,3726571101400282341424),(416,11843778051712373031015),(418,8560329705974398378119),(419,15053020595190753755202),(420,117659958976566),(421,66527836299319),(422,14094753692918695297071),(424,72846340952475784269037701),(426,16711860310),(428,16107118704),(429,1711436586065436741),(430,136353803845705),(433,544992733878804497),(434,20605326116852563699248948854506668076),(437,520014601475674350428272433239550065123388),(439,1117010915222388856),(440,8117504253867792105581),(444,13577312602189103489072),(446,945823066384058868116385808428),(447,563009331411771440),(448,105565331071029),(449,1139537160098857056),(450,1108005919286091926),(451,4611978784842451255318),(452,74960485185574416478699653),(454,9187564039927376830621),(455,86321730297989),(456,851268848380084289),(457,72846562295392469364818062),(461,1697975265139679287),(470,500937686014194698329746387982416809009185),(472,1139547611097530583),(475,1153054010859307153),(476,62129319632949),(477,1860053722890428435),(489,12885893184),(490,12952600630),(491,563016481123401820),(493,4612194981816908087344),(494,11438116359262071390261),(497,77380144799409572540940448),(501,1139537164662259740),(506,19647258416744839222820881),(509,107602810480711370034036789),(510,1004404982089474194),(513,1121528813736173783),(515,9187487417153207664693),(516,1711436584052023349),(521,175926222757905),(522,125351036977204),(526,549710363109187388973622886534),(528,1950127362490687541),(529,3129451),(541,2535563672459985595237813312790574),(543,68723839205405),(544,4612235513111626752032),(550,131956428636233),(551,990895282651799685),(557,9335137994716412084412),(558,126457864577158),(560,1040455223410811063),(562,13909844948899899170871),(564,4464621029774571331601),(565,15436669071),(580,1603338648727339013),(592,1878034033922203674),(593,14647012062339977592836),(594,563012082741321822),(606,7932955736241568268438),(611,136353804714048),(616,7932955736241568268447),(629,66527634972710),(640,33854018585804027250196524),(641,945893788581408822570730930212),(643,14020088513049668362285),(658,15033376840),(666,229256563433501),(680,1108009218089869459),(695,14094924821460815765542),(702,67),(711,31434764827382083680993297),(719,16710697012),(723,138003139313814),(725,563017027322028061),(726,9445746393866707402911),(732,1076411992350523424),(744,1153045214564819104),(746,15436030054),(747,636377653827673173426536161458),(755,3383607),(773,8302025743298712567953),(774,3481897),(775,212945636062480596847296561156),(776,1787965337157812228),(780,210014909112367),(781,170431214968885),(783,563016480854868028),(784,16710901824),(786,3547445),(790,3481873),(794,12214804534),(796,3383583),(798,138003609215111),(801,819740897712709653),(805,10920927395334150553608),(807,3547433),(808,8781690632659889864870),(810,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(826,3547447),(827,14942340130748496445506),(828,218259904036963),(831,210023566991510),(836,3547457),(837,3318087),(841,16913186940),(842,3449161),(844,3514697),(848,14610298737421724516418),(864,3416421),(865,3449189),(868,175926222905376),(870,3481959),(881,3481969),(884,1860053722890649650),(895,1134992872366907445),(896,15301812329),(898,563000535318757408),(899,6247244621162532862840330510303238),(905,1117012568181407864),(928,1116979029250982008),(929,1153045214563803169),(940,1040445326731427912),(943,1035947775090065607),(946,3121473),(953,9445872508951535780027),(959,15385134050509878386741),(960,544992733879042080),(977,1441187618913247249),(993,981889732597473426),(994,4464580475937112711197),(1001,175929444278332),(1006,125352446664809),(1018,1026920778719633462),(1026,76473782561670216627486877),(1027,8892344075504718553248),(1028,123709488226439),(1034,2398346975800010866710),(1055,4612194981814492168240),(1070,1441220607819128877),(1079,4612100382582146220070),(1080,25636610142),(1084,3416445),(1085,210014909112423),(1087,68727597834343),(1089,170427993726998),(1090,136901411995702),(1091,3383679),(1093,549490835277103142),(1094,1441220607819128885),(1097,549490835948273696),(1099,169878237888550),(1100,3416405),(1101,175926223011857),(1105,68727597760606),(1106,25636610158),(1107,3137857),(1108,210560839188512),(1109,549499632041197600),(1119,210014305050718),(1120,3416373),(1122,9445872508949925167261),(1123,15436030057),(1127,3449209),(1129,1040455223410417811),(1130,544992733878943776),(1131,1040455223410835663),(1132,3383655),(1134,876598),(1143,9445872513900143747260),(1152,208915598639164),(1155,16912449633),(1159,16710549556),(1160,16710697014),(1162,12214607926),(1163,10920940906133837873169),(1166,1139531116677685405),(1168,170427993727014),(1169,16643981409),(1171,1108009218089869462),(1176,8855464076159572877366),(1179,4612235516959917572128),(1181,14020088513050473668653),(1182,175926222774289),(1192,62870636653085369849487502),(1193,1067476821644779680),(1201,113260906021007),(1204,2398324453952576552982),(1205,8302025743298712887456),(1206,8892344050210917433480),(1209,113260906135695),(1211,1153045213624926303),(1213,3121509),(1227,9445746393866908729503),(1229,9445746396066401747101),(1232,309521885896220996390659563565),(1233,14905446623357811671084),(1234,9076843046387410083975),(1236,309521886228293921513503588400),(1241,309517049787010571166598676524),(1243,131951059542065),(1244,136354743591017),(1248,16108011625),(1251,1134992872836702269),(1253,16107118697),(1258,13208337187768711561271),(1260,170432557146150),(1264,1711436585461653596),(1269,122060220588179),(1270,16644489270),(1271,25636356155),(1274,1333122666856620037),(1279,25636487227),(1282,1441220604597854240),(1287,999917325514866823),(1290,3800484181233130405896),(1299,31435871632023758280327176),(1301,1711436585125814331),(1302,1004369244336873510),(1305,7674638256168252850309),(1306,14020088513050138124341),(1308,1108009217821393055),(1312,136905304703030),(1317,1753209),(1318,1387144422915153940),(1324,68723839066141),(1337,9076870068535266394247),(1339,25233924209),(1344,1139532208202645532),(1346,8117414155483744403489),(1348,1603338098971320373),(1349,8117414157133615906949),(1351,9335065932721440604188),(1352,1013431426018943123),(1359,4464580475936307404829),(1363,13134550210374361653293),(1366,9003096605238333579460),(1369,1697914241036107831),(1372,1441187618443485213),(1383,74357830281905344559308966),(1384,9150598491985956544632),(1387,9335137992517052792977),(1404,9150666049822886010953),(1410,463906499438485533),(1419,1153045214430208095),(1423,9150242665829321703544),(1426,16710697024),(1427,136904499298368),(1428,16643981399),(1431,1035913683047718933),(1435,2072663),(1439,609136625549358407283098419335),(1443,7084369465202650300469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9f4043c33115a1 0x21c00c40938032 0x21e03a80090276 0xae448087651119) (w 0x19e430c80a4818b 0x21e43bf871b0b9e 0x35c140866d0cea 0xcc422483b501d2)) (q (w 0x95c2da849911ae 0x102401a85ce814b 0x19d431288790502 0x222c38d8715036a) (w 0xd612b85b510e2 0x9dc1d98301089d 0x10bc01e847308e2 0x18c0528ad1006a))) (q (q (w 0x24c43587d70ede 0x1c3f7821b051a 0x209403a885f101e 0x219c004823902fa) (w 0x1d423081ec806b 0x24e060803480c7 0x161c2c2822b0255 0x1d0407a83350386)) (q (w 0x175a052c59d0192 0x99c0428479077e 0x1254460803b06c2 0xb743e981ab0d06) (w 0x120428d80390556 0x219c0be884d0262 0x249c3898277014a 0x24c3eb859d01e2)))) (q (q (q (w 0xbbc043842b00c6 0x2403a8239006a 0x1a1c49e87308073 0x192c155860d02f6) (w 0x42c0308039067e 0x249c3898277014a 0x18c04987d701e2 0x5f4412859d0856)) (q (w 0x1dbc03a82ef0012 0x219c1218239010e 0x3144354039806a 0x1c43380350072) (w 0x194411281c4806b 0x112400280398726 0x2b4423085370662 0xd411e87ef027a))) (q (q (w 0x1603a80090472 0x841f784071075 0x6240ec87e68013 0xa6401087e70a52) (w 0x265c2d6875e806b 0x270401a403b8032 0x108408e40358042 0x2cbc06d40638572)) (q (w 0x18c42c80150e9a 0xea00ac2430042 0xee400a403b82f2 0x560038005006a) (w 0x574080834105f5 0x2ae4547826e80eb 0xfd2042c6810dba 0x1c8439e8643168e))))) (q (q (q (q (w 0x11dc23982e30856 0x21ec45f8567085e 0x1d7403a8085110e 0x8414885f50076) (w 0x14a412181250532 0x3415c883e80eb 0x90c01089c100ea 0x2401a801503ce)) (q (w 0x1ac3974009800a 0x1db4582893d0ea2 0x1a0409285f50076 0x21540db827f0bce) (w 0xa643f682570042 0x54031800c802b 0x1400382990fda 0x14004844d1482))) (q (q (w 0x20741dc89108013 0x1400488230042 0x1b34014808a8013 0x19c446086c10c1a) (w 0x2454173861b0cda 0x2162006c4df0042 0xa2c483401580ba 0x341d88915002a)) (q (w 0xa4431085410042 0x842ff803a801b 0xd600682df03f2 0x100c3f280490311) (w 0x843ef87e70fc6 0xedc39640498532 0xadc0b083150b1e 0x211c3a6800b033e)))) (q (q (q (w 0x207441d83830ed6 0x17cc2e482990042 0x2e1d884df0966 0x20e4050842b0719) (w 0x1b0430686cd0052 0x186c33686711182 0xa61d884df04ae 0x1760c082d10035)) (q (w 0x193c48b872102d6 0x1f340cf8a890d8e 0x2c01487cb0f8e 0xec414884b309be) (w 0x100c1fd400b8be6 0x79c14887cb0f8e 0x240438480630d86 0x12400582210572))) (q (q (w 0x14004800d006a 0x1bc0a64005800e 0x1bc58f400780da 0x141f388348013) (w 0x13c04b400b904a 0x87c0ff807d12a2 0x2292006c143049a 0x1fba014c2f5114e)) (q (w 0x1264358035864a 0xb7c1f2800502a9 0x88459b835480d7 0x1be0058457000a) (w 0x1aa03ac3e71045 0xad41aa406b80de 0xa6418d87c080df 0x2c14881cb097e)))))) (q (q (q (q (q (w 0xa407082d680fb 0x2b440a80bf018e 0x214414887cf00c6 0x20fc12182b90042) (w 0x1f40aa82430572 0x1ae035800b000a 0x95c0db88970411 0x1403a883280fb)) (q (w 0xd34383406b80d6 0x2c010801480eb 0x2c9200ac06b0a82 0x2c002815507ce) (w 0x18c1e2807c80d7 0x55459b8015056a 0x244200ac06b000a 0x2c002815507ce))) (q (q (w 0x2e1f88005802a 0x9644f781470541 0x1bc444386fd0566 0xfcc00240158b6a) (w 0x1ae48e80b280c7 0x3203ec4450021 0x17ec007400d80fe 0x2ab400d8040801f)) (q (w 0x13640c9850f0b22 0x1062fc81110902 0x21642c83830e99 0x2062043c2b5102d) (w 0x15ba045c7df064a 0x24e26085330366 0x1204bc3d50fbd 0xae403a40a190fe)))) (q (q (q (w 0x21e40fd831080eb 0x102c1e284431182 0x1c14449868306be 0x2962da82f7126e) (w 0x2b640b84cb1055 0x155c11881630b71 0x14540c5842f0e4e 0x44162816b0752)) (q (w 0x2ce2fc81190036 0x1d8a031c0630f8d 0xfcc39340bf87e6 0x3161e980048183) (w 0x196a063c21b0229 0x1e04170801503ee 0xae400285b50afa 0x1bcc43c86fd0d12))) (q (q (w 0xae42e7835f1146 0x21e400285b5146a 0xc9c00240158de6 0x37600582de81b7) (w 0x58405980a5104d 0xbd2052c2b70afa 0x15f438380b38466 0xe0400240e1949a)) (q (w 0x182c0bd801081cb 0x15dc0e040f582fa 0xf7c0f481ef06e6 0x283c02a83fd002e) (w 0x3d403880131012 0x10ac5458143027e 0x1415582b9022a 0x3d60be810b124e))))) (q (q (q (q (w 0xfcc3938ad71045 0x543e981150856 0x3d405f80b30f46 0x1a2413d88dd02fa) (w 0x3c400285a50dfa 0x5606e80e50b42 0xae4545842b0229 0x2ce0be80050556)) (q (w 0x11c400883a90c0d 0x142d1896b08e6 0x1cca07ac44b0032 0x3d420289011136) (w 0x3c42d0892702fa 0x2a2c2ed811281f3 0x3e4215806b05a6 0x27ac0c280b70166))) (q (q (w 0x642258a3900aa 0x1bcc3448879002a 0x142d185a50dfa 0x394078810b0b42) (w 0x12f200ac0dd02fa 0x93c103812104ca 0x13c0a0860712e6 0xb8c03f805f0146)) (q (w 0x168c3b8893d0e66 0x5c214817d000a 0x202407785a1124e 0x26dc18480c080ab) (w 0x249c00b81d50bf2 0x5f440480ef0b42 0x221c21180e10556 0x61402280bb0de2)))) (q (q (q (w 0x189434480c9019e 0x2fc00285a50dfa 0x7a4129405f800a 0x13c0a0808d0242) (w 0x17c171807f0146 0x10a402a81d50bf2 0x16844938107002e 0x1d407082ab01ca)) (q (w 0x18944438a4d0846 0x169437e86f10d12 0x2ec0be80050afa 0x3bc06e8809008a) (w 0x5406480cf030a 0x4d440280f4808b 0x5c0ab842912a6 0xcd402c863d054a))) (q (q (w 0x11400c844b0206 0x33c0c2880901de 0x3740be80150192 0x36c1998004802b) (w 0x5e00280bf002a 0x3d420289010229 0x1bfc07285a1124e 0x5c0bc80ed002a)) (q (w 0x1694379887901ba 0x6fc04a4045800a 0x107402b87c308c2 0x5e40858a0f000e) (w 0x3b42d0892713d6 0x1e22581d10b0e 0x56c268838b12c5 0x13e4f5841d0f86))))))) (q (q (q (q (q (q (w 0xb8c01b808f0035 0x354018804f03d6 0x249c2c380070452 0x3942d089eb03a2) (w 0x3b400c8015008a 0x37400b844b02f2 0x3c4038810a800f 0x1e00380c4802b)) (q (w 0x10a4122800d0029 0x2943a2817d04ee 0x249c02080110752 0x134c3b1800b1032) (w 0x135c07885a1099a 0x12041a289cb0222 0x1446384b30e02 0x4ca006c0e5000e))) (q (q (w 0x28e40c18577041a 0x4400588190896 0x1c04088800d070a 0x1c26b89cb118e) (w 0x39407885a1000a 0x1400384d70fbe 0x20ec30d87ca800f 0x1c1ee821b0016)) (q (w 0x142d286fd0cea 0x17540978004801b 0x8f439e4015800a 0x1c00585350f96) (w 0x1f5400285a50de6 0x543e7800d0142 0x5619880f6801b 0x1c00280c705bd)))) (q (q (q (w 0xc602d827c802f 0x208a00bc00b002d 0x14d41f98333047a 0x16943798007000a) (w 0x14005801705be 0x9dc3ac8010806f 0x149c01e8651124e 0x229421781af01ae)) (q (w 0xfcc45189211106 0x1bf433a83cd0666 0x342ce86f1110e 0xdc2a0800b05be) (w 0x169437980170a6a 0x54008400b800a 0xde076859d070a 0x174430280310ea1))) (q (q (w 0x3742258015006e 0x142d286f30a6a 0x2c0bb8017001a 0xc41994037800e) (w 0x150429a80dd002a 0x1c00b800b006e 0x3400285a50de6 0x3603e803c8017)) (q (w 0x1c146800b00c5 0x1d1411e85248017 0x3c41385b50b56 0x1c4e588c70e02) (w 0x25c002800b09ae 0x1c177800b09ae 0x141f4814f000a 0x1e0368184800b))))) (q (q (q (q (w 0x10a005c42f08c9 0x140d2400f800a 0xc610e855a802f 0xde00281df0ee5) (w 0x268a020c5e70551 0x11614282810362 0x1b24502837d10e1 0x4a440e404f8b6a)) (q (w 0x275202ac0050376 0x2c45140578656 0x9fa005c4c10b4a 0x139402a405984aa) (w 0x17e25f80b480ab 0x1402183f11245 0x18e0db83368087 0x21a035c0050529))) (q (q (w 0x14e416a814f07da 0x9ac2fc80370162 0x61a036c0050416 0x140694075800a) (w 0x21e002816e80fb 0x6ea046c005034d 0x140ee408f800a 0x25e00281de812b)) (q (w 0x812050c0050351 0x1448740a3800a 0x2ce00280cc814b 0x2e205bc00503c5) (w 0x1411340b9800a 0x30600281cc8177 0xa3a062c0050401 0x1413040c7800a)))) (q (q (q (w 0x336002859e8193 0x9a2067c00504c5 0x1413540d3800a 0x36e002820a81ab) (w 0xa22068c00501a1 0x1414940dd800a 0x396002841481c3 0x5fa077c005038d)) (q (w 0x2ec16f4005800a 0x169205dc0d50086 0xb62078c4c10736 0x17e40078181075e) (w 0x23bc19585a681eb 0x35c2b582ab13aa 0x1a1c142827f05e6 0x191430685e711b2))) (q (q (w 0x1cc4120806903b6 0x1dbc261816101ea 0xec0788753104a 0x126416f85f90232) (w 0x53c00780bb036e 0x2ee06a8043056a 0x13042d28a2d0425 0x53c00780bb0fde)) (q (w 0x2ee0db82b501c2 0x3c407bc00f10cd 0x2ee15a80bb1066 0x1a07cc04305bd) (w 0x1e068810b071e 0xb2202bc0570031 0x874055410182c6 0xdbc050807b01ba)))))) (q (q (q (q (q (w 0x3440478009000e 0x21e40fb830e8013 0x1c6c38a825d0d12 0x50c438888b0556) (w 0x2440748a91085e 0x874117846b013e 0x1408b810b0162 0x21c05c80e70392)) (q (w 0x1cc41d780090026 0x120c0a282eb0202 0x3c3f785b5104a 0x16068817d01c2) (w 0x191403a85e700b1 0x90423881db026e 0x1cc422e81e50142 0xba40ab806100e2))) (q (q (w 0x11ac0858007141e 0x64076844b0166 0x5f406880050ede 0x3c3f785c9011e) (w 0x236402b400581c2 0x5842b587030ede 0xafc382886f1202 0x14cc00287530836)) (q (w 0x12642da80df0a4e 0x130c07087ef036e 0x1600780f1104a 0x18441ad89f50795) (w 0x38c4d986550536 0xeec2b6825d009a 0x126c13f828503ee 0x193c44c8879110e)))) (q (q (q (w 0x14cc29886890cea 0x1bf437986f11566 0x131c2d285b50696 0x168c26084eb07d2) (w 0x3c5944009836e 0x6dc020401382aa 0x38400480128083 0x2ec07c80050006)) (q (w 0x3840788008800b 0xc05d800501ee 0x1cb402e845a800b 0x1dac3e283630556) (w 0x1b404288c70076 0x13606a85f90232 0x36c06785390161 0x215c02687e680af))) (q (q (w 0x53c01b840300ae 0xad428783250bf2 0xc7a01bc04301aa 0x228c13682b1057a) (w 0xaac542404d842a 0xda41b68333018e 0x10fc01488ab0266 0x5c26b81d30022)) (q (w 0x2b3c29380b104da 0x16d404781af095a 0x44426c80db0902 0x8440e240298b3a) (w 0x13a42568a73009a 0x15e001826d0a4e 0x1fc0c285510021 0x25b40538a33134a))))) (q (q (q (q (w 0x1661d7817d0b3a 0x3f422581cf015d 0x8c4120872700b2 0x4202ec0d10b3a) (w 0x149c49380cf0a22 0x4444b488ab01ae 0xda40bd406d8b3a 0x5c04a80110266)) (q (w 0x58c3938059043a 0x120404780fd0ec6 0x3442ce811109b2 0x2bc0508350802f) (w 0x1364076844b070a 0x1b202cc59d0222 0x1364240805d002e 0x6b200bc0590222))) (q (q (w 0x5c4e387450836 0x15c26b80590ec6 0x120426c859d0052 0xdc2e485b50baa) (w 0x3841e9800501f2 0x75c0ca8074802f 0x8cc0d882ab0c9e 0x169402682150dfa)) (q (w 0x8542bf804b01a2 0x136440b84d700ae 0x20b4263882f0902 0x23c2d183e9002e) (w 0x1407c80370006 0xdbc59f401781c2 0x11c2014c59d030a 0xd4410b899b0aaa)))) (q (q (q (w 0x23c050827705ca 0x2b440be805909b2 0x41202bc4030222 0xa404380b9077e) (w 0x1d4c0be80d100ae 0x167402c876f14b2 0x215c3f7848109b2 0x3842e4808f0806)) (q (w 0x3e400280370026 0x5ec0064013802e 0xf2006c0d1089e 0x5f4076844b1516) (w 0x36305800c802f 0x5c3b6893d0e5e 0x1fb4215817d0146 0x2f4079401781c2))) (q (q (w 0xde01e801f0053 0x2154010835910cd 0x1d2002c0050026 0x100c4f640138142) (w 0x1402187cb0faa 0xd2400787d680af 0xd92002c00500ae 0x151c2dd81fd06f2)) (q (w 0x17c34086dd0196 0x90c03185290106 0x52414f405789aa 0xfcc02a405993de) (w 0x168c2a085a50df2 0xc941e9800509a6 0x209202ac0f901aa 0x3c42b405d819a)))))))) (q (q (q (q (q (q (q (w 0x120c02b805c80c7 0x1fba02bc0050006 0x18c02b806d801e 0x15407c80d5064a) (w 0x15e110886a80ab 0x5405783850191 0x167424080ed0896 0x2a04006872680e3)) (q (w 0x1d8c54f84690e8a 0xbec155815d00e2 0x169437e86890fa6 0x90c2a080f90086) (w 0x27203dc00509a6 0x1a41d0893d02c6 0x5242f740838486 0x21e3788887024e))) (q (q (w 0x15406a83f300f5 0x20c006873080f7 0x10ac05180d300e6 0x842a0817d01a2) (w 0x20e08784a080e7 0xe6418c80670685 0xa0c1a380bd065e 0x13542b385bb0502)) (q (w 0x17b421780368123 0x196c32a868b0122 0x12641e685410cb2 0x19c03c802c806f) (w 0x2f418380c30332 0xa04141815f01b2 0x179c34185670b76 0xbec34386e30d02)))) (q (q (q (w 0x128a016c24302c2 0x2f4140828504be 0x10f401e815f003e 0xdc01685ed085e) (w 0x1a0444385e70a82 0x1a1c37186850d2a 0xb6121816105f6 0x13541cb852d0195)) (q (w 0x6c44ec8618806f 0x20a03cc8870bce 0x1e40168091855e 0x1a0c34386e3006e) (w 0x1d4c0b082fb0d02 0x2094038876f00e6 0xc06a807b10be 0x90c07c80550042))) (q (q (w 0x22c4134071800a 0x1ee021807107e6 0x1c403d803500ad 0x3e402180550042) (w 0x31c009803c806b 0x142a0881d011e 0x3fa009c2ab085e 0xa5c00080670056)) (q (w 0x1ba412a825f0026 0xc3411a807707ee 0xac411687430d1e 0x1f4c42e82fb057e) (w 0x1a2432786990dc6 0xa1c274852f085e 0x1bf437886fb0df2 0x29dc13686071146))))) (q (q (q (q (w 0xc24185a309a6 0x172407c83cd0a82 0x16d402f824305de 0x18c000c005006a) (w 0x1401a85b500be 0x4c01088248027 0x10144d4402b8002 0x11dc2398077072a)) (q (w 0x2294438842f087a 0x2b4402940438b6a 0xe1a029c17d05a2 0x21c4021809b0296) (w 0x1a0434388870c5a 0x1a41d0893d02c6 0x13540be80530e62 0x17242a082ef0c0e))) (q (q (w 0x14e121843f0ea6 0x542398a0f007d 0x5cc22580d10032 0xfe3a980530ede) (w 0xac00980210c0e 0xbbc1218001087e 0x172407c85410006 0x1f7a000c005006a)) (q (w 0x4e1f9800101c2 0x215a015c0e100d9 0xaa01ac7e700d6 0x1fba000c0010026) (w 0x1bc032401381c2 0x452540538d26 0x2094010881c80ab 0x15402985b500be)))) (q (q (q (w 0xd72002c0050002 0x141f380050002 0x14c1f3835480a7 0x1f12000c001000a) (w 0x60400640058556 0x14e03e81ce801b 0x24c05b4055815e 0x2a7c43f87d303fa)) (q (w 0x27fc29484d30486 0x181c16840578a52 0x1f3c006805b0856 0x1b8c3e982ab00ae) (w 0x1c8434488d9110e 0x1bc437c815d0e7a 0x235454f83090dfa 0xbbc3e887d70b4a))) (q (q (w 0x2942a082430f96 0x14c01e405781de 0x3c00089ec80a7 0x6dc15340018182) (w 0x21341f9881a80b7 0xf8a02fc001001e 0x2314031c5f90232 0x1962fc80a302fa)) (q (w 0x60415581d500c5 0x17e41f5872d0f8a 0xc0c002871c80cf 0x9c00d801102d6) (w 0x17e408c893d00ce 0xec3b5400580ca 0xc0c1c884788077 0x9c00d80110752)))))) (q (q (q (q (q (w 0x17e408c80050076 0x162d286fd0d12 0x122401e8563058d 0x195201dc4cd003e) (w 0xabc119803d8052 0x19d43e28a9f0576 0x14a033c5a50dfa 0xec033876d0896)) (q (w 0x5c3a884130e5e 0x3e41cd800510aa 0x1bcc36086fd0d12 0x13342d286f1110e) (w 0x1bc4443842300be 0x17c2be84cd0b4a 0x18a002c14f01aa 0x1c8415581810606))) (q (q (w 0x1a2449e81610f02 0x30439e85a50dfa 0x18a00bc0f900ca 0xee225817902ca) (w 0x3e406080170eba 0x5c06087d4802f 0x53c002805f099a 0x11c307400581aa)) (q (w 0x76c0eb827f0046 0x8cc00bc1b10292 0x21c4026804f031a 0x19d4344857d0016) (w 0x21e428386fd0c9e 0x108c00285b50de6 0x13342d286f1110e 0x30431a400b80be)))) (q (q (q (w 0xbc400b400b8016 0xdac026804f031a 0xbbc2be800910e2 0x1bf432786750d12) (w 0x16d437988790a0e 0x1bc44438423000a 0x2c02f84cd0b4a 0x140608348800b)) (q (w 0xcac16640058016 0x18c0138857142a 0x17e407581650036 0x20c01e4009801e) (w 0x68434086830bce 0x8442c782f30336 0x6c18180c50556 0x1a40048449042e))) (q (q (w 0x1d4c0b18241104a 0x3d4032885f0e62 0x2607c85f9001e 0x24005c4cf00b9) (w 0xec060876f0fae 0x3e406a800f10ce 0xbb2004c57d00be 0x3c1d7817b042e)) (q (w 0x18e4044401781a2 0x1a0451381b10a02 0x24f403481011156 0x43400b87310482) (w 0x5f4068800f027e 0x25ec19e401b81f2 0x8c445440238b96 0x13dc282855b0536))))) (q (q (q (q (w 0x20427185270046 0x42da84410932 0x14dc1988038804f 0x202401388570073) (w 0x10a456882170746 0xaac158801b080a 0x17c2da844104f6 0x3c52c8753104a)) (q (w 0x7c0fa401b81f2 0x11401483a301ae 0x1a842f38a0f08e2 0x1a0421784430cee) (w 0x224c202840b082e 0x110400d870505ee 0x34442f805f0b6a 0x3c52c875302fa))) (q (q (w 0xdc4054401b81f2 0x9dc03f87150652 0xaac217821710e2 0xc741d7801705da) (w 0x3e40078145104a 0x122401440178002 0x1c6c38a86750d82 0x8c32a85050536)) (q (w 0x7e2da847d025a 0x149c27b829d0061 0x138c0408023003e 0x85c404803910ae) (w 0x10142148ad11342 0xebc412831d002e 0x17c00d81630e62 0x1d4c42f827b0b6a)))) (q (q (q (w 0x407c800f14b2 0x2b444038010802f 0x90450a8857002a 0x42c00380610e62) (w 0x3c06881030166 0xcac07681790896 0x15442b40118032 0x240439887030082)) (q (w 0xafc21f841b0482 0x6419580110ea6 0x2c00b876f0896 0x2407c857d001e) (w 0x1f5a004c0f700be 0x554004800f0182 0x3841e94005800a 0x1401580050013))) (q (q (w 0x2e1b78182800b 0x1600782710009 0x16a008c0570f91 0x1caa00bc0050a52) (w 0x1d2c1b180a3001a 0x115c415884d0476 0x144dc854101f2 0x524140400d8002)) (q (w 0x66c55385030ad6 0x13a43e98059016e 0x19d4360888700f2 0x1bcc37880870d12) (w 0x90c2d288d50dfa 0x1cc0aa401b800a 0x3400d875300ba 0x3e422b8017010a))))))) (q (q (q (q (q (w 0x144dc80d50afa 0x115c4dc80110002 0x36000800501f2 0x215c02e80370059) (w 0x1a14467857d0b4a 0x26e400b86870dc6 0x1a0c048868100f2 0x584002824305f6)) (q (w 0x4607c80250002 0x108c00885a50fad 0x1a043428887119e 0x5844dc824305f6) (w 0x406a8005001a 0x3405f876e801b 0x1d404b820e801b 0x161c017803301a6))) (q (q (w 0x1f40e7838902b2 0x167405783351472 0x26e400b8085002a 0x115c0bc80ed0032) (w 0x112c04682ef000a 0x3e4012800101f2 0xeca008c00d01aa 0x1c4b580d306ce)) (q (w 0x10ac06880b308e2 0x112c0bc80ed0032 0x3e400887c90e7a 0x3406a80050a82) (w 0x11c41ca83ac800f 0x19fc2ea8015003a 0x221c37187d305f6 0x1bf437886f90d12)))) (q (q (q (w 0x5e4225808d0b4a 0x5c002824301da 0x47a008c0f9004a 0x161c0ac8075012e) (w 0x28e418581690066 0x234c19a807d0712 0x215c00580150b3a 0x644dc80170022)) (q (w 0xbbc002817901da 0x942258123011a 0x3406a800101f2 0x1e02003c9ed000e) (w 0x3e4451861f0642 0x12c2028b168017 0x3619683d71146 0x1da442380150765))) (q (q (w 0x8d40b684f90132 0x1d0c23b85d10086 0x1b8c12182fb02ba 0xaf42178689110e) (w 0x1bf437886f90562 0x2c45184e90a5e 0x21fc3ee826d0b4a 0x15f4002854108ae)) (q (w 0xfa005c00101f2 0x5c0c88857057e 0x213402e8af90486 0x181c2be80f90016) (w 0xbbc00285410b92 0x13e4006400b8002 0x2c4158155015a 0x1c2e4860701f2))))) (q (q (q (q (w 0x417780050a82 0x3ec297811a8017 0x24c43fa83d704da 0x142a088dd0fae) (w 0x2c00080070afa 0x5c42340078182 0x1a005c0010f9a 0x28ac1014007801e)) (q (w 0x21e4452893b13c2 0x16d43408683110e 0xf4a006c00509f2 0x1c07c80d5064a) (w 0x4400780488023 0x22007c0f9000e 0x2c9c4264009800e 0x2d401a40118002))) (q (q (w 0x16d43f787c10042 0x4600280110992 0x24008806b0025 0x1e060800f000e) (w 0xfa40034009856a 0x1425f800a801f 0x3c4268021108e 0xd6c21d400b8002)) (q (w 0x12941ed81f10492 0x14a423e81f302a2 0x21c2008c7d10f9e 0x26a438a839512ee) (w 0x14b4101815d02a6 0x4e417d82bd0a5e 0x217c3038191001a 0x2cdc17780030a82)))) (q (q (q (w 0x90c07c837f0b6a 0x3c26482b509f2 0x560058005000e 0x16d412180030021) (w 0x1400382b509f2 0x4600a80210016 0x21c421d839d02d9 0x68c4d482fb0e2a)) (q (w 0x14b4101800d02a6 0x4e40c782bd0a5e 0xdfc00880510322 0x132415a85b509f2) (w 0x3e422b82430016 0xc0078007000a 0xc00780128007 0x72c26480b4800f))) (q (w 0x242da800301ca 0x60008007000a 0xc00088850fad 0xc1001e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h20 h28 h31 h42 h44 h58 h59 h63 h64 h76 h92 h100 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1105 85),(R u101 Z2322 101),Z3308⟩,⟨Z291,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u121 Z2516 121),Z3614⟩,⟨(R u92 (R u76 Z597 76) 92),(R u92 Z1645 92),Z2768,Z3868⟩,⟨(R u76 Z821 76),(R u101 Z1986 101),(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4109 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),Z2358,Z3333⟩,⟨Z400,(R Z1470 u31 31),(R Z2616 u59 59),Z3665⟩,⟨(R Z670 u69 69),(R u42 Z1729 42),Z2802,Z3902⟩,⟨(R u20 Z899 20),Z2030,(R u121 Z3041 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4137,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1199 20),(R u63 Z2401 63),Z3488⟩,⟨Z476,Z1518,(R u20 Z2656 20),Z3776⟩,⟨Z721,(R u44 Z1836 44),Z2859,Z3947⟩,⟨Z981,(R Z2112 u106 106),(R u121 Z3137 121),Z4050⟩⟩,⟨⟨⟨Z141,Z4157,Z141,Z141⟩,(R u121 Z1268 121),Z2464,Z3564⟩,⟨Z532,Z1548,(R (R Z2696 u84 84) u100 100),Z3828⟩,⟨Z780,(R u101 Z1932 101),Z2911,Z3968⟩,⟨(R u21 Z1046 21),(R Z2221 u108 108),Z3207,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),Z2332,(R Z3314 u127 127)⟩,⟨Z309,(R u92 (R u76 Z1423 76) 92),(R Z2565 u58 58),Z3619⟩,⟨(R u92 (R u76 Z608 76) 92),(R u37 (R u1 Z1672 1) 37),Z2776,Z3876⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1996 101),(R u121 Z2945 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),Z2370,Z3351⟩,⟨Z404,(R u85 Z1493 85),Z2639,Z3708⟩,⟨Z678,(R (R Z1762 u100 100) u106 106),(R u63 Z2811 63),Z3909⟩,⟨Z929,Z2051,(R u92 Z3087 92),Z4036⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1217,Z2413,Z3510⟩,⟨(R u76 Z486 76),Z1530,(R u20 Z2660 20),Z3784⟩,⟨Z731,(R u101 Z1889 101),Z2882,Z3952⟩,⟨(R Z986 u84 84),(R u42 Z2135 42),Z3158,Z4055⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4163,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1282,Z2475,Z3570⟩,⟨(R u76 Z543 76),(R Z1601 u127 127),(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨Z793,(R u101 Z1936 101),(R u57 Z2926 57),Z3973⟩,⟨(R u85 Z1062 85),(R u44 (R u42 Z2226 42) 44),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R u42 Z2341 42),Z3321⟩,⟨Z336,(R u92 (R u76 Z1430 76) 92),Z2590,Z3652⟩,⟨Z622,(R u101 (R u65 Z1698 65) 101),Z2791,Z3880⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2000 101),(R u121 Z2977 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4128,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,(R u63 Z2385 63),Z3425⟩,⟨(R u65 Z437 65),Z1504,Z2646,Z3722⟩,⟨Z697,Z1808,(R u63 Z2823 63),Z3915⟩,⟨(R u20 Z941 20),(R Z2058 u100 100),(R Z3099 u108 108),Z4041⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1229 u84 84),Z2426,Z3517⟩,⟨(R u76 Z497 76),Z1539,Z2664,Z3810⟩,⟨Z751,(R u101 Z1895 101),Z2888,Z3957⟩,⟨(R u20 Z995 20),Z2188,(R Z3182 u64 64),Z4059⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z1312 u28 28) u58 58),(R Z2483 u108 108),Z3577⟩,⟨(R u76 Z548 76),Z1620,(R u101 (R u85 Z2742 85) 101),Z3858⟩,⟨Z805,(R u101 Z1940 101),(R u121 Z2930 121),Z3979⟩,⟨(R u85 Z1068 85),(R u44 (R u42 Z2235 42) 44),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4105 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1154 u31 31),(R u42 Z2347 42),Z3327⟩,⟨Z353,(R u92 (R u76 Z1439 76) 92),Z2594,Z3658⟩,⟨(R Z665 u69 69),(R u42 Z1723 42),Z2795,Z3884⟩,⟨(R u20 Z895 20),Z2023,(R u121 Z3028 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4133,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1193 20),(R u63 Z2392 63),Z3460⟩,⟨Z455,Z1513,(R u20 Z2651 20),Z3763⟩,⟨Z715,(R Z1814 u100 100),Z2839,Z3942⟩,⟨(R u20 Z946 20),(R u57 (R u42 Z2070 42) 57),(R u57 Z3112 57),Z4045⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1242 57),Z2439,Z3524⟩,⟨Z524,Z1544,Z2674,Z3823⟩,⟨Z773,(R u37 Z1907 37),Z2907,Z3962⟩,⟨(R (R u20 Z1013 20) u28 28),(R Z2217 u108 108),Z3198,Z4063⟩⟩,⟨⟨Z264,Z1339,(R Z2487 u108 108),Z3591⟩,⟨Z557,(R (R Z1630 u31 31) u64 64),Z2764,Z3862⟩,⟨(R u76 Z810 76),(R u37 Z1960 37),(R u121 Z2935 121),Z3986⟩,⟨(R u21 Z1081 21),(R u101 Z2304 101),Z3304,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4089,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),Z2325,Z3309⟩,⟨(R Z294 u69 69),(R (R Z1365 u28 28) u59 59),Z2541,Z3615⟩,⟨(R u92 (R u76 Z599 76) 92),Z1656,Z2769,Z3873⟩,⟨(R u76 Z822 76),(R u101 Z1987 101),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4110 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),Z2359,Z3337⟩,⟨Z401,(R u85 Z1481 85),(R Z2618 u59 59),Z3666⟩,⟨Z671,(R u42 Z1732 42),Z2803,Z3903⟩,⟨Z908,Z2045,Z3052,Z4014⟩⟩,⟨⟨⟨Z87,Z4138,Z87,Z87⟩,(R u20 Z1200 20),(R u63 Z2402 63),Z3491⟩,⟨(R u42 Z477 42),Z1519,(R u20 Z2657 20),Z3778⟩,⟨Z723,Z1841,Z2863,Z3948⟩,⟨Z982,(R u42 Z2124 42),(R u121 Z3138 121),Z4051⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4158,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u121 Z1271 121),Z2465,Z3566⟩,⟨(R Z534 u12 12),Z1550,(R (R Z2697 u84 84) u100 100),Z3829⟩,⟨Z785,(R u101 Z1933 101),(R u57 Z2923 57),(R Z3969 u100 100)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2222,Z3208,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4095,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u42 Z2335 42),Z3317⟩,⟨(R Z323 u5 5),(R u92 Z1424 92),(R Z2567 u58 58),Z3620⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 (R u1 Z1677 1) 37),Z2777,Z3877⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1997 101),(R u121 Z2973 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),Z2371,Z3384⟩,⟨Z405,Z1500,Z2641,Z3712⟩,⟨Z684,Z1765,Z2813,Z3910⟩,⟨(R Z930 u84 84),Z2052,(R u92 Z3091 92),Z4037⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,Z2415,Z3512⟩,⟨(R u76 Z488 76),Z1532,Z2661,Z3787⟩,⟨Z742,(R u101 Z1890 101),(R Z2884 u64 64),Z3953⟩,⟨(R u20 Z990 20),(R (R u42 Z2142 42) u58 58),(R (R Z3179 u58 58) u64 64),Z4056⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4165,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1288,Z2476,Z3572⟩,⟨(R u76 Z544 76),(R Z1602 u127 127),(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨Z797,(R u101 Z1937 101),(R u57 Z2927 57),Z3974⟩,⟨(R u85 Z1064 85),(R u44 Z2228 44),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R u42 Z2342 42),Z3322⟩,⟨(R Z347 u69 69),(R u92 (R u76 Z1432 76) 92),Z2591,Z3653⟩,⟨Z645,(R u101 (R u65 Z1703 65) 101),Z2792,Z3881⟩,⟨(R u85 (R u65 Z875 65) 85),Z2009,(R u121 Z2979 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4129,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1187 20),(R u63 Z2388 63),Z3427⟩,⟨(R u65 Z443 65),Z1507,Z2647,Z3724⟩,⟨Z700,Z1809,(R u63 Z2824 63),Z3916⟩,⟨(R u20 Z943 20),(R Z2060 u100 100),Z3105,Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1230 u84 84),(R Z2432 u127 127),Z3519⟩,⟨(R u76 Z499 76),Z1541,(R u20 Z2665 20),Z3816⟩,⟨Z763,(R u101 Z1898 101),Z2897,Z3958⟩,⟨(R u20 Z996 20),(R Z2196 u59 59),(R Z3183 u58 58),Z4060⟩⟩,⟨⟨Z247,(R Z1313 u58 58),(R Z2484 u108 108),Z3578⟩,⟨Z551,(R (R Z1627 u28 28) u31 31),(R u101 (R u85 Z2745 85) 101),Z3859⟩,⟨Z807,(R u101 Z1941 101),(R u121 Z2931 121),Z3983⟩,⟨(R u85 Z1073 85),(R u44 (R u42 Z2237 42) 44),Z3301,(R Z4079 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4106 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1156 85),(R u42 Z2348 42),Z3328⟩,⟨Z378,(R u92 (R Z1442 u84 84) 92),Z2606,Z3660⟩,⟨(R Z666 u69 69),Z1724,Z2796,Z3886⟩,⟨(R u20 Z896 20),Z2025,(R u121 Z3029 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z1194 20),(R u63 Z2394 63),Z3465⟩,⟨Z459,Z1514,Z2652,Z3769⟩,⟨Z718,(R u44 Z1820 44),Z2851,Z3944⟩,⟨Z954,(R u57 (R u42 Z2074 42) 57),(R u63 (R u57 Z3117 57) 63),Z4046⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1245 57),(R u44 Z2442 44),Z3525⟩,⟨Z528,Z1545,Z2675,Z3825⟩,⟨Z775,(R u37 Z1910 37),Z2908,Z3964⟩,⟨(R (R u20 Z1014 20) u28 28),(R Z2218 u108 108),Z3199,Z4065⟩⟩,⟨⟨Z284,Z1341,Z2488,Z3596⟩,⟨Z558,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2765,Z3863⟩,⟨(R u76 Z814 76),(R u37 Z1970 37),(R u121 Z2936 121),Z3987⟩,⟨(R u21 Z1083 21),(R u101 Z2311 101),Z3305,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4090,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1107 85),Z2329,Z3310⟩,⟨(R Z298 u69 69),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2562 u58 58),Z3616⟩,⟨(R u92 (R u76 Z603 76) 92),Z1659,Z2770,Z3874⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1988 101),(R u121 Z2942 121),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4111 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),Z2365,Z3339⟩,⟨Z402,(R u85 Z1487 85),(R Z2619 u59 59),Z3668⟩,⟨Z672,Z1757,Z2804,Z3904⟩,⟨Z927,Z2046,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,(R u20 Z1201 20),Z2409,Z3508⟩,⟨(R u42 Z478 42),Z1521,Z2658,Z3780⟩,⟨Z724,(R u37 Z1878 37),(R Z2880 u64 64),(R Z3949 u100 100)⟩,⟨(R Z983 u84 84),(R u44 (R u42 Z2130 42) 44),(R u121 Z3150 121),Z4052⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4159,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u121 Z1274 121),Z2469,Z3568⟩,⟨(R u76 Z539 76),Z1591,(R (R Z2698 u84 84) u100 100),Z3830⟩,⟨Z787,(R u101 Z1934 101),(R u57 Z2924 57),Z3971⟩,⟨(R u85 Z1060 85),(R u44 (R u42 Z2224 42) 44),Z3209,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u42 Z2336 42),Z3318⟩,⟨Z332,(R u92 (R u76 Z1426 76) 92),Z2588,Z3649⟩,⟨Z618,(R u37 (R u1 Z1678 1) 37),Z2778,Z3878⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1998 101),(R u121 Z2974 121),Z3999⟩⟩,⟨⟨⟨Z61,Z4126,Z61,Z61⟩,(R u85 Z1171 85),Z2375,Z3395⟩,⟨(R u1 Z408 1),Z1501,Z2642,Z3713⟩,⟨Z690,Z1773,(R u63 Z2814 63),Z3911⟩,⟨(R Z931 u84 84),Z2053,(R u92 Z3093 92),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1223,Z2417,Z3514⟩,⟨Z491,Z1533,(R u20 Z2662 20),Z3789⟩,⟨(R Z747 u31 31),(R u101 Z1891 101),(R Z2885 u64 64),Z3954⟩,⟨(R u20 Z992 20),Z2170,(R (R Z3180 u58 58) u64 64),Z4057⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1310 u28 28) u58 58),Z2481,Z3574⟩,⟨(R u76 Z545 76),(R Z1604 u127 127),(R u37 (R u21 Z2720 21) 37),Z3841⟩,⟨(R Z799 u12 12),(R u101 Z1938 101),(R u57 Z2928 57),Z3977⟩,⟨(R u85 Z1065 85),(R u44 Z2231 44),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),Z2345,Z3323⟩,⟨(R Z349 u69 69),(R u92 Z1433 92),Z2592,Z3654⟩,⟨Z648,(R u101 (R u65 Z1704 65) 101),Z2793,Z3882⟩,⟨Z883,Z2011,(R u121 Z2981 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1188 20),Z2389,Z3454⟩,⟨(R u65 Z449 65),Z1511,Z2648,Z3746⟩,⟨Z703,Z1811,Z2829,Z3940⟩,⟨(R u20 Z944 20),Z2064,(R u63 (R u57 Z3106 57) 63),Z4043⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4150,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R Z2434 u127 127),Z3521⟩,⟨(R Z510 u106 106),Z1542,(R u20 Z2666 20),Z3817⟩,⟨Z771,(R u101 (R Z1904 u69 69) 101),Z2899,Z3959⟩,⟨(R (R u20 Z1010 20) u28 28),Z2214,(R (R Z3184 u58 58) u64 64),Z4061⟩⟩,⟨⟨Z261,(R (R Z1314 u28 28) u58 58),Z2485,Z3579⟩,⟨Z554,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u101 (R u85 Z2746 85) 101),Z3860⟩,⟨(R u76 Z808 76),Z1957,(R u121 Z2932 121),Z3984⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2278 37),Z3302,(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4107 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1157 85),Z2349,Z3330⟩,⟨Z379,Z1447,Z2613,Z3661⟩,⟨(R Z668 u69 69),(R u42 Z1726 42),Z2797,Z3896⟩,⟨(R u20 Z897 20),Z2027,(R u121 Z3039 121),Z4011⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1195 20),(R u63 Z2398 63),Z3467⟩,⟨Z465,Z1515,Z2653,Z3774⟩,⟨Z719,Z1825,(R Z2856 u127 127),Z3945⟩,⟨Z956,(R u121 Z2102 121),(R u63 (R u57 Z3118 57) 63),Z4047⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1248 57),(R u44 Z2448 44),Z3543⟩,⟨Z529,Z1546,Z2678,Z3826⟩,⟨Z777,(R u37 Z1911 37),Z2909,Z3965⟩,⟨(R (R u20 Z1015 20) u28 28),(R Z2219 u108 108),Z3205,Z4066⟩⟩,⟨⟨Z287,Z1355,(R u57 Z2490 57),Z3598⟩,⟨Z564,(R (R Z1632 u28 28) u64 64),Z2766,Z3864⟩,⟨(R u76 Z816 76),(R u37 Z1972 37),(R u121 Z2937 121),Z3988⟩,⟨(R u21 Z1085 21),(R u101 Z2317 101),Z3306,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4091,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1108 85),(R u42 Z2330 42),(R Z3312 u127 127)⟩,⟨Z300,Z1393,(R Z2563 u58 58),Z3617⟩,⟨(R u92 (R u76 Z605 76) 92),(R u37 (R u1 Z1666 1) 37),Z2771,Z3875⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),(R u121 Z2944 121),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4112 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),Z2369,Z3341⟩,⟨Z403,(R u85 Z1490 85),Z2630,Z3670⟩,⟨Z675,(R (R Z1760 u100 100) u106 106),Z2806,(R Z3906 u100 100)⟩,⟨Z928,Z2047,(R u92 Z3085 92),Z4035⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4141,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1202,Z2412,Z3509⟩,⟨(R u42 Z479 42),Z1525,Z2659,Z3783⟩,⟨Z728,(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3951⟩,⟨(R Z985 u84 84),(R u44 (R u42 Z2132 42) 44),(R Z3155 u127 127),(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4162,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u121 Z1277 121),Z2470,Z3569⟩,⟨(R u76 Z542 76),Z1596,(R u37 (R u21 Z2710 21) 37),Z3832⟩,⟨Z791,(R u101 Z1935 101),(R u57 Z2925 57),Z3972⟩,⟨(R u85 Z1061 85),(R u44 (R u42 Z2225 42) 44),Z3210,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4097,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R u42 Z2340 42),Z3319⟩,⟨Z335,(R u92 Z1427 92),Z2589,Z3651⟩,⟨Z621,(R u101 (R u65 Z1692 65) 101),Z2790,Z3879⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1999 101),(R u121 Z2976 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4127,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1180,Z2382,Z3424⟩,⟨(R u65 Z434 65),Z1503,Z2644,Z3719⟩,⟨Z694,Z1791,(R u63 Z2815 63),Z3914⟩,⟨Z936,Z2057,(R u92 Z3096 92),Z4040⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1224,Z2421,Z3515⟩,⟨(R u76 Z496 76),Z1536,(R u20 Z2663 20),Z3792⟩,⟨(R Z748 u31 31),(R u101 Z1894 101),Z2887,Z3955⟩,⟨(R u20 Z993 20),(R u44 Z2177 44),(R (R Z3181 u58 58) u64 64),Z4058⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1311 u28 28) u58 58),(R Z2482 u108 108),Z3575⟩,⟨(R u76 Z547 76),Z1606,(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨(R u76 Z804 76),(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3978⟩,⟨(R u85 Z1066 85),(R u44 (R u42 Z2234 42) 44),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4104 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R u42 Z2346 42),Z3325⟩,⟨(R Z352 u69 69),(R u92 (R u76 Z1436 76) 92),Z2593,Z3656⟩,⟨Z650,Z1712,Z2794,Z3883⟩,⟨(R u20 Z894 20),Z2017,(R u121 Z3027 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4131,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1189 20),(R u63 Z2390 63),Z3456⟩,⟨(R u65 Z450 65),Z1512,Z2650,Z3756⟩,⟨Z707,(R Z1813 u100 100),Z2838,Z3941⟩,⟨(R u20 Z945 20),(R u57 (R u42 Z2067 42) 57),(R u57 Z3111 57),Z4044⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4151,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1239 57),Z2435,Z3522⟩,⟨Z512,Z1543,(R u20 Z2667 20),Z3820⟩,⟨Z772,Z1905,Z2906,Z3961⟩,⟨(R (R u20 Z1011 20) u28 28),Z2215,Z3188,Z4062⟩⟩,⟨⟨Z262,(R u92 Z1325 92),(R Z2486 u108 108),Z3589⟩,⟨Z556,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2753,Z3861⟩,⟨(R u76 Z809 76),Z1958,(R u121 Z2933 121),Z3985⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3303,Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4108 u100 100),Z35,Z35⟩,(R u85 Z1158 85),Z2353,Z3331⟩,⟨Z380,(R u21 Z1452 21),(R Z2615 u59 59),Z3663⟩,⟨(R Z669 u69 69),(R u42 Z1727 42),Z2798,Z3901⟩,⟨(R u20 Z898 20),Z2028,(R u121 Z3040 121),Z4012⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1197,(R u63 Z2399 63),Z3473⟩,⟨(R u42 Z469 42),Z1516,(R u20 Z2654 20),Z3775⟩,⟨Z720,(R u44 Z1833 44),(R Z2858 u127 127),Z3946⟩,⟨Z980,(R u121 Z2106 121),(R u57 Z3124 57),Z4048⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),Z2463,Z3563⟩,⟨Z531,Z1547,Z2684,Z3827⟩,⟨Z779,(R u37 Z1913 37),Z2910,Z3967⟩,⟨(R u21 Z1044 21),(R Z2220 u108 108),Z3206,(R Z4067 u100 100)⟩⟩,⟨⟨Z288,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2511,Z3602⟩,⟨(R u92 (R u76 Z594 76) 92),(R u92 Z1644 92),Z2767,Z3866⟩,⟨Z818,(R u101 Z1985 101),(R u121 Z2938 121),Z3989⟩,⟨(R u85 Z1104 85),(R u101 Z2320 101),Z3307,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
