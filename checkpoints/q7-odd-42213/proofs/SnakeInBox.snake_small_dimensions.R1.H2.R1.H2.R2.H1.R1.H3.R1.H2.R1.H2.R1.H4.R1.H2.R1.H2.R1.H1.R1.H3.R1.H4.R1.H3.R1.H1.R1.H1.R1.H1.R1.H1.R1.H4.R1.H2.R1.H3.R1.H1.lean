import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (lf 10805780625) (lf 14027366537) (lf 8523735143)) (node (node (lf 10268778631) (lf 14228414548) (lf 10268778631) (lf 10268778631)) (lf 128105521225897) (lf 14027432081) (lf 1153060608667254972)) (node (node (lf 46730922074117) (lf 125358553464916) (lf 46730922074117) (lf 46730922074117)) (lf 3288670225) (lf 123709890977949) (lf 3178789)) (node (lf 101715094462613) (lf 1564735) (lf 57731139264549) (lf 3391829))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 29139809902597) (lf 1794253) (lf 7449976881)) (node (node (lf 9887652997286160605188) (lf 117659019165736) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1053944579064430754) (lf 121510330671253) (lf 140203706269886)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 169328347856932) (lf 53332690034775) (lf 3309867)) (node (lf 120407060603027) (lf 1144019321196298414) (lf 13208364209916567371814) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 15906480269) (lf 2040021)) (node (node (lf 13892706439) (lf 126455917625396) (lf 13892706439) (lf 13892706439)) (lf 15906349229) (lf 122060220711062) (lf 3318163)) (node (node (lf 47830433718279) (lf 16912449643) (lf 47830433718279) (lf 47830433718279)) (lf 105015777091751) (lf 15101321423) (lf 3522871)) (node (lf 8117414157133615939732) (lf 55531042021381) (lf 136904835916005) (lf 3424615))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 100617059360903) (lf 13893165199) (lf 8523849851)) (node (node (lf 82814444134824463330082835) (lf 14227767363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 16711950553) (lf 3522835)) (node (lf 12282159251) (lf 136901614182553) (lf 193520556703776) (lf 3211591)) (node (lf 999903581619568782) (lf 12027736546106338197510) (lf 1958123) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 1044953874766020804) (lf 8523735087)) (node (node (lf 9731907717) (lf 15302156388) (lf 9731907717) (lf 9731907717)) (lf 8560118005452542083208) (lf 5839167571) (lf 1720444884832075870)) (node (node (lf 46732801187861) (lf 16644735060) (lf 46732801187861) (lf 46732801187861)) (lf 97318524493969) (lf 139103322218709) (lf 3211559)) (node (lf 119309428007061) (lf 8523341879) (lf 57731139018789) (lf 3539285))) (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 1053962173398220994) (lf 1657385143260282928)) (node (node (lf 95117487743109) (lf 11275165736) (lf 95117487743109) (lf 95117487743109)) (lf 7315267629) (lf 1540282755446358086) (lf 141304224751841)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 169328347742228) (lf 69825498701903) (lf 3522863)) (node (lf 1279039888305635348) (lf 21475344416) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 30239724199943) (lf 6376005711) (lf 2072757)) (node (node (lf 114908697059465) (lf 138550545711156) (lf 114908697059465) (lf 114908697059465)) (lf 3288719399) (lf 119311441764505) (lf 3449251)) (node (node (lf 10256632912558071889926) (lf 16913465468) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 104465954168982) (lf 17114587355) (lf 3375425)) (node (lf 12819112087) (lf 15369609413) (lf 136904835915945) (lf 3211625))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 1712209) (lf 8523833403)) (node (node (lf 84672462880915) (lf 15033983072) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 9150593986187843240088) (lf 3293463)) (node (lf 14429642887) (lf 1531963) (lf 141302345474265) (lf 3162443)) (node (lf 2214830105) (lf 15503909063) (lf 7315693613) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 319523) (lf 1044953874766020744) (lf 110621361574202983892762670)) (node (node (lf 92919001391241) (lf 16912449571) (lf 92919001391241) (lf 92919001391241)) (lf 483373) (lf 5839151123) (lf 14093884496544365527102)) (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 139103322218653) (lf 3408169)) (node (lf 7969822186296669536392) (lf 11732696719070832541742) (lf 13134550210374361710628) (lf 3473751))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 5436448781) (lf 1007699)) (node (node (lf 112710479093893) (lf 139649252048936) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 12617996332616565440534) (lf 141304157634784)) (node (node (lf 6641530511650192507012) (lf 16644866148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163456660) (lf 12913288357382577635406) (lf 3473717)) (node (lf 121506572230805) (lf 565315) (lf 127558852591782) (lf 3375461))) (node (node (node (lf 4765048839) (lf 15771828248) (lf 4765048839) (lf 4765048839)) (lf 88859811084653856798556166) (lf 5302181903) (lf 1135043460841767092)) (node (node (lf 7674566190327676371080) (lf 117659958689846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 16711885015) (lf 3383707)) (node (lf 100615582834835) (lf 101717107974297) (lf 17114587343) (lf 3506497)) (node (lf 14966546575) (lf 15369543813) (lf 15638241449) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 15771861020) (lf 22541666164741) (lf 22541666164741)) (lf 22542605918217) (lf 6510223437) (lf 208915598884972)) (node (node (lf 46730922074131) (lf 2031683) (lf 46730922074131) (lf 46730922074131)) (lf 3288719401) (lf 8255135771) (lf 3473689)) (node (lf 1253401) (lf 12819325083) (lf 9445746397716005191840) (lf 3293515)) (node (lf 6509830173) (lf 118211393151111) (lf 68726792429645) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 10939924496) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368227) (lf 745551) (lf 1144045712696983726)) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 1532077) (lf 186922681647124) (lf 140754603065566)) (node (node (lf 117108525670547) (lf 16644751446) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 9298167940976811344028) (lf 3162411)) (node (lf 1270046982634954770) (lf 12819292335) (lf 1892455) (lf 3211615))) (node (node (node (lf 11074117765) (lf 10939990040) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 14027432133) (lf 679987)) (node (node (lf 9731956871) (lf 116560312827956) (lf 9731956871) (lf 9731956871)) (lf 12684992677) (lf 999917878962077846) (lf 3227907)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 1396149973036711958) (lf 123710025162959) (lf 3408183)) (node (lf 121508719730837) (lf 1614019) (lf 57731273498665) (lf 3506533))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 14966989007) (lf 141303956185305)) (node (node (lf 1204243) (lf 12214689846) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 123709622493337) (lf 3326217)) (node (lf 14429659287) (lf 136901614297241) (lf 193520556818512) (lf 3227973)) (node (lf 14966841487) (lf 56630687948871) (lf 909419) (lf 3408241))) (node (node (node (lf 84122371432583) (lf 11275624488) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 15101206735) (lf 25502392428)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 3288703017) (lf 14967070875) (lf 3391773)) (node (lf 1261025489527685140) (lf 103915996946589) (lf 6913040483) (lf 3178833)) (node (lf 6509830161) (lf 14027382921) (lf 1135037413930598572) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (lf 15100813465) (lf 15638143173) (lf 7449927759)) (node (node (lf 11342520455) (lf 14362632278) (lf 11342520455) (lf 11342520455)) (lf 6789194545579406164104) (lf 123709085556881) (lf 2089087)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 401449) (lf 121510733455517) (lf 3227941)) (node (lf 101715631349911) (lf 4228341815) (lf 59930162520101) (lf 3424597))) (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (lf 55528894308389) (lf 1695939) (lf 7315529777)) (node (node (lf 9887797112474236461060) (lf 123156577386536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 990910679573102740) (lf 141304359002361)) (node (node (lf 99516071190661) (lf 15772418144) (lf 99516071190661) (lf 99516071190661)) (lf 169328347856916) (lf 69825498701915) (lf 3326251)) (node (lf 14698111123) (lf 4228259873) (lf 13208337187768711561254) (lf 3440993))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 30239321546759) (lf 8707854109071898083468) (lf 2039989)) (node (node (lf 13892968591) (lf 12080472116) (lf 13892968591) (lf 13892968591)) (lf 15906218125) (lf 123709622509781) (lf 3326211)) (node (node (lf 47832447000599) (lf 16913358972) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 17114603743) (lf 3211583)) (node (lf 8117414157133615939724) (lf 11953868503918561476612) (lf 15638257893) (lf 3457383))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (lf 127005875364007) (lf 16040845519) (lf 8389615707)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 15101272217) (lf 3178773)) (node (lf 14429642899) (lf 1116994424628740264) (lf 141302345490641) (lf 3227975)) (node (lf 999903581619536014) (lf 14430101703) (lf 1941613) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 123705863938193) (lf 972891882010476680) (lf 7449731119)) (node (node (lf 92919001325701) (lf 15436374118) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 6107603027) (lf 1720444884832075838)) (node (node (lf 46732801122309) (lf 138552693194836) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 123709890928797) (lf 3227943)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 59930162274341) (lf 3359063))) (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 88253503491431971867082756) (lf 1679437) (lf 1657385142991847472)) (node (node (lf 95118293082253) (lf 15771959336) (lf 95118293082253) (lf 95118293082253)) (lf 3020201997) (lf 1540282755446358038) (lf 141304291885304)) (node (node (lf 117108525670533) (lf 126459138850916) (lf 117108525670533) (lf 117108525670533)) (lf 103916265447589) (lf 69825364451415) (lf 3375413)) (node (lf 1279039888305635340) (lf 175926021586976) (lf 130857454854342) (lf 3539297))) (node (node (node (lf 2617368583) (lf 125354526933016) (lf 2617368583) (lf 2617368583)) (lf 56628540203047) (lf 7449747535) (lf 1876181)) (node (node (lf 114908697043081) (lf 139650057355316) (lf 114908697043081) (lf 114908697043081)) (lf 4228259887) (lf 15101272279) (lf 3514795)) (node (node (lf 10256777027746147745798) (lf 17047683198) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101167352037526) (lf 140202699579599) (lf 3408193)) (node (lf 10403111055) (lf 13758931077) (lf 15638257833) (lf 3228009))) (node (node (node (lf 13745036271623) (lf 125354795368476) (lf 13745036271623) (lf 13745036271623)) (lf 8486322024707295297670) (lf 6510223439) (lf 8255135803)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 16040452239) (lf 1794139) (lf 3375385)) (node (lf 14429905047) (lf 4228341787) (lf 141302345474257) (lf 3195211)) (node (lf 53328528777241) (lf 14430036103) (lf 8389501005) (lf 3473779)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (lf 417827) (lf 1044953874766004360) (lf 140203773452495)) (node (node (lf 10268844169) (lf 16912769148) (lf 10268844169) (lf 10268844169)) (lf 10994736881380318609442) (lf 1744981) (lf 141304358887647)) (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 121510330736797) (lf 3424553)) (node (lf 7969822190145161576584) (lf 12819325111) (lf 13134568224772871192612) (lf 3490135))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 7315497029) (lf 1007667)) (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 122610110881991) (lf 3162371)) (node (node (lf 7822230220957885309074) (lf 138553766936676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1499191) (lf 123710025195735) (lf 3506485)) (node (lf 121506572230797) (lf 581699) (lf 130857387475110) (lf 3391845))) (node (node (node (lf 79187223900077411688054791) (lf 16644243480) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88859811120682653817520134) (lf 7449862223) (lf 17249018089)) (node (node (lf 7674638256168252850316) (lf 123157516910646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243471) (lf 14564384921) (lf 3178761)) (node (lf 118207768879251) (lf 136901614297269) (lf 9371954918371161194702) (lf 3522881)) (node (lf 14966841499) (lf 117111747289221) (lf 16712016041) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 16644276252) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241161) (lf 53331750395921) (lf 208915598884972)) (node (node (lf 29139004465171) (lf 2031811) (lf 29139004465171) (lf 29139004465171)) (lf 3288719401) (lf 12765696389844703002650) (lf 3490073)) (node (lf 18143619768329) (lf 104466222637210) (lf 9445746397716005126304) (lf 3342667)) (node (lf 2214797329) (lf 127008023044231) (lf 68726792429613) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 12175328519692063703106) (lf 1076488969238724782)) (node (node (lf 15944059559941) (lf 11274838056) (lf 15944059559941) (lf 15944059559941)) (lf 1433763) (lf 1531270608053633044) (lf 140754603065534)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 9298154428528259072156) (lf 3195179)) (node (lf 10537361555) (lf 140200551833775) (lf 56631493189671) (lf 3293535))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 14832771277) (lf 1666398938913718322)) (node (node (lf 11745239183) (lf 117659824472116) (lf 11745239183) (lf 11745239183)) (lf 11611185293) (lf 122060287959190) (lf 3252619)) (node (node (lf 30238247673875) (lf 139653412798566) (lf 30238247673875) (lf 30238247673875)) (lf 1396146124410372118) (lf 140202833862871) (lf 3424567)) (node (lf 121508719730829) (lf 1630403) (lf 7047274537) (lf 3539301))) (node (node (node (lf 10134610055) (lf 92369446043676) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 16040730831) (lf 141303956185273)) (node (node (lf 1543675923) (lf 16644489270) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 16711885013) (lf 3178765)) (node (lf 100615582834823) (lf 101716973658265) (lf 193520556818464) (lf 3293509)) (node (lf 855771900466610318) (lf 56630151012359) (lf 876643) (lf 3441009))) (node (node (node (lf 92918464454791) (lf 12080021539) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 14027448465) (lf 17249050845)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 122060556427418) (lf 3440925)) (node (lf 1261021641035644936) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3211601)) (node (lf 10805813401) (lf 14564253833) (lf 1067481769849749676) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15100813457) (lf 15638143185) (lf 7449927727)) (node (node (lf 84122371432581) (lf 15033720928) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 15101206673) (lf 69827243532351)) (node (node (lf 29139004465157) (lf 14227955796) (lf 29139004465157) (lf 29139004465157)) (lf 3288670225) (lf 139103053766813) (lf 3309861)) (node (lf 119309428007063) (lf 8523341883) (lf 55531981545509) (lf 3473749))) (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (lf 55528088969221) (lf 1794255) (lf 1657385143260479568)) (node (node (lf 9887797121270329483268) (lf 125355600674856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703013) (lf 1761367) (lf 141304359002337)) (node (node (lf 117108257235077) (lf 16644833376) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 53332690001999) (lf 3457325)) (node (lf 981886983818403986) (lf 175926021586976) (lf 13208364209916567142438) (lf 3473761))) (node (node (node (lf 1543577607) (lf 116558433779736) (lf 1543577607) (lf 1543577607)) (lf 56628540153895) (lf 1695823) (lf 2072805)) (node (node (lf 927837190414786694) (lf 15772057652) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 14564384981) (lf 3350935)) (node (node (lf 47832446984211) (lf 17046683755) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 140202699612375) (lf 3277119)) (node (lf 8117414157133615890572) (lf 11953940561512599404548) (lf 128108608659625) (lf 3506535))) (node (node (node (lf 13356032135) (lf 116558702215196) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 16040714383) (lf 8389615675)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 136904298930329) (lf 3211543)) (node (lf 118209782145171) (lf 1116994424628740248) (lf 141302345490593) (lf 3293511)) (node (lf 999903581216882830) (lf 15503843527) (lf 8389501029) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 123705863905425) (lf 1044949476048404616) (lf 69826438291535)) (node (node (lf 10268778629) (lf 2031651) (lf 10268778629) (lf 10268778629)) (lf 8560118009301034107016) (lf 5704933395) (lf 1720444884831944766)) (node (node (lf 83417800140907063963435012) (lf 139652204838996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318457409704) (lf 139103322218701) (lf 3309863)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 13134568226422340206660) (lf 3408215))) (node (node (node (lf 4630814725) (lf 15771762704) (lf 4630814725) (lf 4630814725)) (lf 88255274378863047984037892) (lf 5436448837) (lf 1657384043480219696)) (node (node (lf 112710479126669) (lf 16644374568) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 1540278906820018198) (lf 141304291885280)) (node (node (lf 117110136348821) (lf 15301697636) (lf 117110136348821) (lf 117110136348821)) (lf 12685058213) (lf 69825364418639) (lf 3391797)) (node (lf 1279039888305586188) (lf 175926021586976) (lf 130857454854310) (lf 3309923))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 6375989319) (lf 1876149)) (node (node (lf 114910844559501) (lf 13087719478) (lf 114910844559501) (lf 114910844559501)) (lf 7449485359) (lf 136904298930391) (lf 3547567)) (node (node (lf 10256777044238822162438) (lf 139654889193596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 104465886920854) (lf 14967038159) (lf 3440961)) (node (lf 12819062935) (lf 15369674949) (lf 16712016101) (lf 3342697))) (node (node (node (lf 22541666164743) (lf 126454307012636) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 53331750412305) (lf 114248139091603012690067514)) (node (node (lf 15944596496403) (lf 15302418532) (lf 15944596496403) (lf 15944596496403)) (lf 8781505959783715618958) (lf 6376087635) (lf 3408153)) (node (lf 118209782145159) (lf 8254906427) (lf 9445746397716005191888) (lf 3244363)) (node (lf 2214830097) (lf 15503777927) (lf 8389500973) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 83572547584016) (lf 1335443) (lf 1335443)) (lf 811043) (lf 647245) (lf 140203773452463)) (node (node (lf 11342585993) (lf 17046986878) (lf 11342585993) (lf 11342585993)) (lf 1433773) (lf 46734814781461) (lf 141304358887615)) (node (node (lf 117108257235091) (lf 14362173526) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 139103053652125) (lf 3457321)) (node (lf 7969822190145161560200) (lf 140200551866551) (lf 13134568226422339960868) (lf 3539287))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 5167947789) (lf 811091)) (node (node (lf 918828891648401540) (lf 12080144436) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 122609976533143) (lf 3187075)) (node (node (lf 7822230220957683957892) (lf 139653278580836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 140202833862875) (lf 3522869)) (node (lf 121506840682645) (lf 680003) (lf 1908841) (lf 3424613))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 100949364644900102929432590) (lf 17249018073)) (node (node (lf 7674638256168252850312) (lf 125356540198966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 136903762043033) (lf 3211529)) (node (lf 10268893319) (lf 101717107875993) (lf 1843297) (lf 3547567)) (node (lf 12819030159) (lf 8412670172895966150788) (lf 1117020816129425576) (lf 3342703))) (node (node (node (lf 9739988966106397196292) (lf 138548935098396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10920940892388331929636) (lf 6510223377) (lf 25502392442)) (node (node (lf 46731190509587) (lf 16912449603) (lf 46731190509587) (lf 46731190509587)) (lf 3288719377) (lf 14967087323) (lf 3522841)) (node (lf 18143619751945) (lf 103916399665309) (lf 9445746397715736690848) (lf 3457357)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 110016824868412175078228012) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 98965710602256) (lf 872488965) (lf 872488965)) (lf 29140078370853) (lf 1695949) (lf 1144045712696787118)) (node (node (lf 24740957921293) (lf 13087604776) (lf 24740957921293) (lf 24740957921293)) (lf 1532079) (lf 1531270608053633044) (lf 140754602934462)) (node (node (lf 86321931657349) (lf 139652339056726) (lf 86321931657349) (lf 86321931657349)) (lf 29140480991253) (lf 9298167940976408625308) (lf 3244331)) (node (lf 12550643867) (lf 17114325175) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 14832738501) (lf 2072825)) (node (node (lf 13892722831) (lf 123157382692916) (lf 13892722831) (lf 13892722831)) (lf 15906218149) (lf 118761685827734) (lf 3260675)) (node (node (lf 47830433718291) (lf 2031723) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 15101321431) (lf 3473719)) (node (lf 6936696433977169445004) (lf 1613893) (lf 7047258153) (lf 3359079))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 14966972615) (lf 141303956054201)) (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (lf 11879702671) (lf 14564368537) (lf 3293453)) (node (lf 118207768879239) (lf 136901614280873) (lf 1585320401457250336) (lf 3342661)) (node (lf 999887088542466190) (lf 56630687883271) (lf 1007723) (lf 3457393))) (node (node (node (lf 9731907719) (lf 12080930868) (lf 9731907719) (lf 9731907719)) (lf 101716705222823) (lf 123709085573265) (lf 17249050813)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 3288702993) (lf 123709890978005) (lf 3490077)) (node (lf 1261025489527685128) (lf 1135011022429913260) (lf 1876069) (lf 3342673)) (node (lf 10805813393) (lf 14564335813) (lf 1135037413930401964) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 14564335753) (lf 8523735119)) (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 1008921229322190992) (lf 69826438225983)) (node (node (lf 46731190509573) (lf 15772319828) (lf 46731190509573) (lf 46731190509573)) (lf 401425) (lf 123709890928845) (lf 3326245)) (node (lf 101715094446217) (lf 4228309039) (lf 59930430971973) (lf 3490133))) (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (lf 55528894341157) (lf 1794243) (lf 1657385143260479536)) (node (node (lf 86321394720901) (lf 126455112319016) (lf 86321394720901) (lf 86321394720901)) (lf 3288702989) (lf 52232641372183) (lf 141304358969569)) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (lf 1387137825643986964) (lf 69825498701911) (lf 3522861)) (node (lf 1286173) (lf 21475344432) (lf 128108608413863) (lf 3490145))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 56627600613383) (lf 5436465223) (lf 2072789)) (node (node (lf 1187857) (lf 16644472884) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 136903762043093) (lf 3416479)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 104465954168998) (lf 14967070935) (lf 3350935)) (node (lf 10805797015) (lf 14295867589) (lf 16712016103) (lf 3539303))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 8523833435)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 12819226767) (lf 16711884953) (lf 3277079)) (node (lf 12282159239) (lf 1116994424628641944) (lf 123709890961617) (lf 3342663)) (node (lf 1318945) (lf 13893165191) (lf 7315693645) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 303139) (lf 1044953874094915720) (lf 69826438291503)) (node (node (lf 11342520453) (lf 2031779) (lf 11342520453) (lf 11342520453)) (lf 385069) (lf 6107619411) (lf 1720444884026638398)) (node (node (lf 83418980732527781374738436) (lf 123159664394326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318457409680) (lf 123709890863261) (lf 3375401)) (node (lf 7969822190145161576596) (lf 69823216672815) (lf 13134568226422340206628) (lf 3424599))) (node (node (node (lf 9463472261) (lf 16644177936) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 7315529805) (lf 1007715)) (node (node (lf 95118293049477) (lf 138549740404776) (lf 95118293049477) (lf 95118293049477)) (lf 11068532859376786243596) (lf 1540282755446259734) (lf 141304291852512)) (node (node (lf 117110136283269) (lf 15772450916) (lf 117110136283269) (lf 117110136283269)) (lf 12148056213) (lf 12913288357932669026382) (lf 3424565)) (node (lf 88521223397525) (lf 21475229728) (lf 1071984270166769830) (lf 3342691))) (node (node (node (lf 4764917767) (lf 10201423896) (lf 4764917767) (lf 4764917767)) (lf 88858040197222780681601030) (lf 7449731143) (lf 1745077)) (node (node (lf 6493974569610265067656) (lf 116560447045686) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 123709622509721) (lf 3358983)) (node (lf 10268893331) (lf 101717107974313) (lf 17114587351) (lf 3473729)) (node (lf 12819062927) (lf 14295801989) (lf 136904835899561) (lf 3342701))) (node (node (node (lf 13745036271621) (lf 10469859356) (lf 13745036271621) (lf 13745036271621)) (lf 26940786663461) (lf 5436465169) (lf 2072701)) (node (node (lf 29138736029715) (lf 15436636262) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 8255168603) (lf 3424537)) (node (lf 7896026202252887867526) (lf 12819341499) (lf 8302034753247350751392) (lf 3260747)) (node (lf 53328528777233) (lf 127008023109831) (lf 7315497005) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 85771570872336) (lf 1597587) (lf 1597587)) (lf 1351843) (lf 745549) (lf 140203773255855)) (node (node (lf 11342651529) (lf 98967321215016) (lf 11342651529) (lf 11342651529)) (lf 1417379) (lf 186922681647172) (lf 141304358756543)) (node (node (lf 99516339626131) (lf 15772336214) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 9298167940976811344076) (lf 3522857)) (node (lf 1269787) (lf 17114325179) (lf 1062977070777794724) (lf 3359067))) (node (node (node (lf 10000375941) (lf 10200834072) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 12249124497688531337228) (lf 811059)) (node (node (lf 918828892453707908) (lf 13087703092) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 122060287959238) (lf 3195139)) (node (node (lf 7822230220957885309060) (lf 16644882534) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1396149973036711974) (lf 15101321435) (lf 3359031)) (node (lf 121506572181645) (lf 811075) (lf 7047274597) (lf 3457381))) (node (node (node (lf 11208302727) (lf 139648178307096) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 14027448519) (lf 17249018041)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91277957943850287122137102) (lf 15101272277) (lf 3293449)) (node (lf 12282175639) (lf 136901614297257) (lf 53332689952801) (lf 3178821)) (node (lf 14966841495) (lf 1630279) (lf 893035) (lf 3375473))) (node (node (node (lf 9740061023700435124228) (lf 139648446742556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 10920940888539839889416) (lf 12396644407632502292496) (lf 208915598884972)) (node (node (lf 46732801122323) (lf 16913031292) (lf 46732801122323) (lf 46732801122323)) (lf 401455) (lf 14832853147) (lf 3244315)) (node (lf 10330320810210796666888) (lf 139100906021021) (lf 9445746396616225063072) (lf 3457359)) (node (lf 6509830169) (lf 14027382981) (lf 139104127590605) (lf 3277179)))) (node (node (node (node (lf 1409359877) (lf 100065222246416) (lf 1409359877) (lf 1409359877)) (lf 55528357437477) (lf 1679555) (lf 7449976913)) (node (node (lf 42333143965709) (lf 116559507521576) (lf 42333143965709) (lf 42333143965709)) (lf 1925295) (lf 186922681532436) (lf 1153061708313116862)) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 1826911) (lf 3260715)) (node (lf 14698127515) (lf 17114325167) (lf 13208364209916567371846) (lf 3375457))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 14832738445) (lf 2040037)) (node (node (lf 11745222791) (lf 125356405981236) (lf 11745222791) (lf 11745222791)) (lf 12684992653) (lf 999917878962077846) (lf 3293443)) (node (node (lf 30238247673863) (lf 2031851) (lf 30238247673863) (lf 30238247673863)) (lf 11437260579116744491030) (lf 140202833862863) (lf 3506487)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 1621353597059760168) (lf 3408231))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 16040714439) (lf 1153058409375531192)) (node (node (lf 5570224147) (lf 139650191573046) (lf 5570224147) (lf 5570224147)) (lf 16040468655) (lf 136903762026649) (lf 3326221)) (node (lf 118209782161559) (lf 136901614280857) (lf 1585320401457250336) (lf 3162439)) (node (lf 999903581619568790) (lf 12027664488512300269574) (lf 1941739) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 12215148598) (lf 92919001325703) (lf 92919001325703)) (lf 101716168335497) (lf 15101206733) (lf 141304224653533)) (node (node (lf 29138736029701) (lf 123159530176596) (lf 29138736029701) (lf 29138736029701)) (lf 401453) (lf 139103322218715) (lf 3522845)) (node (lf 1261025489527668744) (lf 1135011022429847708) (lf 59930430972003) (lf 3375445)) (node (lf 15100813469) (lf 15638077637) (lf 1957999) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2336c5dd0cd9 0x124a7c3d90a4a 0x1e8a4a8c145028e 0x255637789538fe2) (w 0x4a411c83790661 0x4a411a833092af 0x256e330868c92b3 0x6f24aec4890955)) (q (w 0x125a4afc2b90576 0x1a324b0c6710c62 0x18c23349638c62 0xb6c16f854103c6) (w 0x259e2e5840c92cb 0x25a6040808d0031 0x1f644b5c7fd0f65 0x25be081832292db))) (q (q (w 0x152c25b49718622 0x25d6404878a92e7 0x1bac4bbc8090e6d 0xc440bc833912f3) (w 0x1ff43fd497b8206 0x19c44bfc7a112fb 0x3124c1c55b1303 0x13d4214498585d6)) (q (w 0x261e0de81c1087e 0x1a2a4c4c14302f1 0x25d4375498b8c02 0x263e3198338931b) (w 0x1b2c406873f0d1a 0x26463c787930d92 0x12624c9c6390955 0x56425d49958912)))) (q (q (q (w 0x26664048806932f 0x45c0de499b8ff2 0x55400c499d8336 0xf8c25c499f829e) (w 0x3f40bb49a18a72 0x25f43ec49a383d2 0x269e3128671134b 0x18e44d4c0fb0645)) (q (w 0x26b631e88c89357 0x19244a449af918e 0x64a4d9c6431363 0x15e42cf49b58406) (w 0x231c26d88b8936f 0x139c26e89089373 0x214c26d88449377 0x138c49249bd9376))) (q (q (w 0x138442449bf89ce 0x1be24e0c9bf10a6 0x20243bf46f98ffa 0x1fc437d49c38f16) (w 0xc7e18f81ad0e5e 0x1daa4e2c7fd0e95 0x20243cf49c78fea 0x18ea4e5c8071393)) (q (w 0x22b23f2c6d10fca 0x1cba4e6c35b06be 0x134c48749cf8fe2 0x1f7c3c849d189c6) (w 0x25dc39549d38f86 0x275e1ce834493ab 0xd224ecc5d30cbd 0x1ff43c049db873a))))) (q (q (q (q (w 0x215a4efc7a113bb 0x27243c549e193b6 0x16c24f1c4a91393 0x279e1f489e584ba) (w 0x20fc42688471076 0x27ae3d487a693d3 0x27be2af89ed8ea2 0x20fa4f8c9c50e59)) (q (w 0x172c4f449e193c2 0x12f24f4c84d1076 0x1fc43c149f387d2 0x6b424e86fb13eb) (w 0x27de29e84ba8df7 0x24a24fcc8030ce9 0xd8446349fb89c6 0x12fa4fec9cd112e))) (q (q (w 0x27fe2a784bf87d6 0x1d22500c3890d19 0x20243fc4a039012 0x281e3728148940b) (w 0x76a504c9770e91 0x273c1944a0b83f6 0x231a1d2c3a50e9a 0xf1c2514a0d89ce)) (q (w 0x28460fd81dc941f 0xc92509c737066d 0x1a241c84a158622 0x225a50bc6330626) (w 0x1f5a50cc89f024e 0x190c4d64a1b9012 0x231c0938908943b 0x1b0636086e8943f)))) (q (q (q (w 0x2422374c6cb0df9 0x1dc237ec63d0c8e 0xa4c20d87210f3a 0x288e1f580189443) (w 0xd22512c22f0661 0x1b143914a278702 0x258c25447238526 0x28ae12d83449453)) (q (w 0x265a516c6370b21 0x7ec0c64a2f8a9e 0x103c21c84109463 0x28d615882a09467) (w 0x6251bc7fd0e59 0x236a479c88f11e6 0x226251cc35506c2 0x1ea43994a3b86b2))) (q (q (w 0xc9451fc787147b 0xc44521c49b1483 0x134c2738918948b 0x1edc3ef8784948f) (w 0x292e2c8849b1493 0xa82526c9df0ac1 0x17944254395872a 0x280e5018806949f)) (q (w 0x127a528c9f1075d 0x1ea43c34a53949a 0x288e1dd8a2294ab 0x295e10b82190511) (w 0x12e252cc2090319 0x20243de4a5b8a7a 0x297e333868c94bb 0xa4a530c6390935)))))) (q (q (q (q (q (w 0x150c2ba47218e42 0x286c4034a638406 0x299627b85709437 0xa2a533ca1b0d15) (w 0xd2a534c5cb04be 0x68427d4a6b84ba 0x5740a980188343 0x220c473899e94db)) (q (w 0x22044cf4a6f82b2 0xd2c43f499f91c6 0x54400c4a718432 0x23ec46f8a7382b6) (w 0x29de50483a894eb 0xc8c4e7c9cf0ffd 0x29ee3f887fe94f3 0xca253ec9cf0ce9))) (q (q (w 0x29fe111830314a2 0x283a540c5e50cf1 0x27c41914a838a26 0x2a1e049818c950b) (w 0x79c0fc882514de 0x2a2e18183ae9513 0x1b2433087ff0ce9 0xc8434d872f123a)) (q (w 0x99c111831105c2 0xd6432b88a111a2 0x190c45d821906c2 0x18f448d863f1222) (w 0x19844cd8a00951b 0x2a464bb87f8951f 0x19841c48675066e 0x21141af88b89527)))) (q (q (q (w 0x20f41a9883e952b 0xd641af88b2952f 0xe2419b4a97952e 0x47408880189533) (w 0xe2453b83369537 0x27164e287fa953b 0x1ff43884a9f8752 0xc8413a8aa18e5a)) (q (w 0x2a8e11183030b7a 0x25a4552c11d0329 0x25a2539c15114e6 0x29cc0c9818f0222) (w 0x154e27c855294e7 0x2a9e0f181db08ba 0x28a2554c6390645 0x1b24365880d0f26))) (q (q (w 0x149c19b873b0e7e 0x1fc43c74a298712 0x2ab6254880d1557 0x28a431986391402) (w 0x1fc439d4a298a4e 0xcdc557c80d0e77 0x1fbc35c4ab18d1a 0x2ad6002871d1567)) (q (w 0x17f415b82bd0519 0x2ae63f88712956f 0x14559cab30ed9 0x26042ac4abb8836) (w 0x20dc4a889e09303 0x19d241bc1391082 0x19d24a8c6c70ff6 0x1fe433949e192fe))))) (q (q (q (q (w 0xc441904abd8da2 0x2b063f7876c957f 0x148441b8ab30835 0x210442784a9095a) (w 0x210629384a8906f 0x13ea509c6d11425 0xeb2559c19f0a0a 0x18dc19b4ac38712)) (q (w 0x2b1e1888336958b 0xa82564c0ad01a1 0x16421bbc37706f6 0x272c346437b8446) (w 0x7741b883a09597 0x1b143614acd83c6 0x125c31a858c8d87 0x1b1636387810f66))) (q (q (w 0x20443d9c9eb0ab1 0x2b464ba87f8959f 0xf042548525106d 0x1e2c3c18497077e) (w 0x1fe43ff86d10d92 0x155435686831502 0x215431f884b0cae 0x1e4a41bc4890c7a)) (q (w 0x2b5639f8ad38f52 0x16f456bc22304e9 0xfa441b884695b3 0x20de1eb8641108a) (w 0x1e2c36887f90ce9 0x2b6e33084890952 0x2b1a56ec3e9108d 0x18f442a4adf8712)))) (q (q (q (w 0x2b8e084849895c3 0x2154572c6610ce9 0x1e2c36887f90c7a 0x12241eb85270952) (w 0x1582573c641108a 0x2b9c56e497f92fe 0x153c34c4add90ae 0x1224574c84715cf)) (q (w 0x1b2c39f8ac695d7 0x2ba41c084a90f26 0x8f41eb825d107e 0x20f4320884515d6) (w 0x1a6434d851f0c86 0x2ba62d4883715ba 0x2bae2ad89ed0751 0xb84574839d04cd))) (q (q (w 0x16a403282190d36 0x156a41bcadd106e 0x1cfc19e49e393c6 0x50c25487930d96) (w 0x147c1eb88bb0912 0x190c459854f0702 0x1cac4b84add847a 0xcdc574c7370da2)) (q (w 0x2bbe4ef855a95db 0x1b1c3d081f70ab5 0x2bb44684af18f02 0x2bc424c86390912) (w 0x153c08183810a3e 0x12a256ec23d15ba 0x2b7434d4aed8912 0x19d256ec8370b52))))))) (q (q (q (q (q (q (w 0x27c41d44af1953e 0x2b1a57ac32315e7 0x2bde3fc86d10e6e 0x2bde57b83e91175) (w 0x2b762d48add0d31 0x1a6a4f0c9e10ab5 0x27242ad4af98682 0x2b741ce869a95f7)) (q (w 0x12cc34c4add8b52 0x190447e44b38cbe 0x12ba57fcae715fb 0x233c0a18ac715aa) (w 0x22e428f8381073a 0x190c32086990d36 0x16a457f823d07ae 0xb6413e826695ff))) (q (q (w 0x20dc56e8afe84fb 0x2bfe4e2867295bb 0x2b5419d4b01875e 0x50c18884af1607) (w 0x2c1e2f68672960b 0x1bd2584c6210ce5 0x151c25d46f58d9a 0xc0c2f28b009617)) (q (w 0x233c1888a9c961b 0x7dc586889f04ba 0x157a54ec661047a 0x2a744804b0d88ea) (w 0x190432188b90c7e 0x2b7441b8641121a 0x12241f488d0953b 0x17943384b0f8932)))) (q (q (q (w 0x28a41c48af69623 0x8f41eb85e50ce2 0x1984321825d1166 0x2c4e07e885c95ef) (w 0x2bde3218af71195 0x2bdc58ac63f117d 0x2c5e4fa87fe95ef 0x2c6633a86310931)) (q (w 0x1b2436587ff0f0e 0x25c458dc72f0e66 0x2c763218af70206 0x19d44018a55161d) (w 0x97458e88df0cc2 0x2bde3218af70206 0x1ae635d86b90009 0x88c35dc63f1269))) (q (q (w 0x1262587cb1b0652 0x18e458ec6c90f06 0x2c6c33a83230ffe 0x2bdc58788b0963f) (w 0x2a7441b810315ba 0x12644e18840961f 0x18e424c4b218912 0x1cb43c083251647)) (q (w 0x2c9e0818b1e964b 0x2c3c3308a9d106e 0x2ca60ce81de961f 0x5d42c3858b04ed) (w 0x1fe424b855b0ce2 0x1b44387877f0f3e 0x149c59088410f16 0xfa433088bb0912))))) (q (q (q (q (w 0x18fc44b88cb117e 0x5d611e83d70c86 0xcea56dc52715b5 0x1fe439f86710c66) (w 0x1e4c2f286d10d96 0x2c860a184ad0f16 0x2a7457b8b0f02e9 0x19c20bac83715ba)) (q (w 0x254c3894a9d8866 0x1b3438b47138ac2 0x1d0636687408e2f 0x28524a9c2590541) (w 0x1b3439a4a158206 0x2ad655a82928e6b 0x18cc56ecb1b0645 0x2c3e593810315ef))) (q (q (w 0x1c741494b27912e 0x2cae58b84988e3b 0x18c43384b2d8ce2 0x2cbe3bf87f90932) (w 0x2cc631986391659 0x106a599c62f0b19 0xdd4150476d8eda 0x271433c4b3586f2)) (q (w 0x125c3188674966f 0x2ce636387810ff6 0x1e943eec7df0fb9 0x2cf62b0862d1677) (w 0x13ea59fc51f0d41 0x1bb25a0c549033e 0x2b625a1c72d0ffa 0x1b343f14b458606)))) (q (q (q (w 0xc92366c7530c5a 0x40c5894b478206 0x2a643198a009627 0x2d263688737100e) (w 0xd225a5c19d06e5 0x25e40be4b4d86a6 0x27743764979867a 0x1ad43598004969f)) (q (w 0x287411189328d67 0x1e0424c46b58c7e 0x1d2c1d74b518d8e 0x1e063c086c716a7) (w 0x1caa5aac5bd1265 0x28542568b5792ea 0x1c525acc4890286 0x1bc63788b5b8fbe))) (q (q (w 0x210428f86a11299 0x2d762d483d70952 0x2d743c686c71649 0xf5c5ac88dd0682) (w 0x12b2592c1030912 0x12240a18989131a 0x25341ce8b5c96b3 0x2d6446e84891082)) (q (w 0x2d761eb810303ee 0x12b25afc1eb0ab5 0x50c1888b619606 0x2534293868c96c7) (w 0x4e41a48381073a 0x2d1c31981f702f2 0x1b24375872b101a 0x40c3c5878f0da2)))))) (q (q (q (q (q (w 0x22bc35a8b2516ba 0x28745b188dd04ba 0x8f41eb891b0912 0x12ba364c3e9106e) (w 0x276c3c5878f8272 0x2c962ad879f0da2 0x147c5aec39d0d41 0x2b6c4658b2516cb)) (q (w 0x16a41eb8b0f03ee 0x22ea592c6570c86 0x190c5928b67961e 0x2d9e3218b66964b) (w 0x2c3c4598b21117d 0x18fc5928b670912 0x2c8611e83d70c86 0x2c96350851f13c5))) (q (q (w 0x156a5b3c35313b5 0x1d4436587a7167e 0x12244f14b3f875e 0x12645a7817896d3) (w 0x2db62a486a096d7 0x24425b7c5550d59 0x1fec5408b718c7e 0xfa4590883696e7)) (q (w 0x1bba0bac6c902ea 0x1bbe3a686c98fe2 0x2bec4204b2182f2 0x86413e4afb8a4e) (w 0x2dd6244884084fb 0xcea0bac63d02e9 0xfa447e4b778622 0x2dee4c6817c96f3)))) (q (q (q (w 0xc8a5bec4690825 0xcea5bfc6c70e5a 0x2e0e2568b818c72 0x2e0a5c2c6390959) (w 0x5f25c1c7370f16 0x2e261d78b878dde 0x2e2e330838915e1 0x2402365c6cb1005)) (q (w 0x2e3e2f28b8d8c7e 0x2e0c36887f90ce6 0x2e465b181430c62 0x5d431e8b8f1215) (w 0x7dc1818b00971f 0x2e44467825d113e 0xf5c11e863d1216 0x20dc0ba86431172))) (q (q (w 0x2d942544b8f971e 0xebc3a486d10f16 0x198448681f70606 0x227c2d48b8f0c62) (w 0x242c5c888cf04ba 0x22e41eb823d0c7a 0x1b4641b81750c86 0x5fa41bc6570691)) (q (w 0x1b445bc4b6581fe 0x147c25d417582ea 0xc8c31986748da3 0x1b1c39687fb16f3) (w 0x5d632081748d8f 0x1fee3798a3d0645 0x27242af4a3d82f2 0x2d743564b8f895e))))) (q (q (q (q (w 0x149c4584b918aaa 0x66c0744b939142 0x1a825cbc119172b 0x1ccc5bc4b99872e) (w 0x27b42b04b9b9006 0x62a5cfc3ad173b 0x2140684ba182ae 0x246c2448afa9747)) (q (w 0x1e442574ba583ce 0xd2438a81390fbe 0x147c4a68697168a 0x21d43bf8ae2974f) (w 0x2e943c58a731012 0x12245c88ba716ea 0x242c48d88af1266 0x139c32f863d0c7e))) (q (q (w 0xf5c10c823d07d2 0x97450e85a90776 0x169c0ba83590c82 0x2e96404870e9723) (w 0x2b8a5d3c3011061 0x2b7a526c489149a 0x2dd43c987a90e7e 0x197a5d5c94d1753)) (q (w 0x2eb613384e706c2 0x2ea44a6869b05c2 0xf5c10c823d1236 0x5d42d485a700ca) (w 0x242c5c888dd143a 0x2ea61f4863d0c82 0x79c04b8a9b0329 0x2b8c2af88af10ea)))) (q (q (q (w 0x1c3c3bf879f168a 0x8f4576878b1012 0x1941dd83d70432 0x2b8c43a4baf8912) (w 0x20240c8877f1536 0xcdc1338737012e 0x86411e838105c2 0x237418880650776)) (q (w 0x24c10081929763 0x147c5d784751062 0x2d8409c8bb10d42 0x237418883d7047a) (w 0x246c5d5891b0912 0x2ea432b865507d2 0x190446e89331216 0x28745c8863d0c7e))) (q (q (w 0x5d42d483d7047a 0x2b760848adc9723 0x28a61eb823d1451 0xc825d4c0e503b9) (w 0x19bc5b74af395e6 0x1ea45cd4b6f9722 0x188c1d74bab8f0e 0xd6453946238cf2)) (q (w 0x106c4e3879894e7 0x125c24589c78a62 0x104c3f883bd0f06 0x209431180930ffe) (w 0x11242388475148e 0x23942ad856108d2 0xb8c0674623922a 0xd641b0827d04ce)))))))) (q (q (q (q (q (q (q (w 0x2a2404980a7032a 0x219c0f38219148e 0x9f60fc882503e2 0x9f23c1c0a71745) (w 0x188c0f888671536 0x2dcc3fe874b0f42 0x9f603283bb0432 0x62c0cd808b0031)) (q (w 0xc445b0813903ba 0xe74133881f06c2 0x2a6c1eb823d05c2 0x31410c83bb00ca) (w 0x188e03286a105c2 0x652544c2e30189 0x139c1b08b73812e 0x29ce2738a729747))) (q (q (w 0x261c0c6819b12d1 0xa745b0837d0272 0x207c1338311052a 0x139c3118ba314e6) (w 0x20b440b8a9b07ca 0xeec1eb8219047a 0x19bc0ba85a900ca 0x7c40f3831b1722)) (q (w 0x2db4214482d83f2 0xb8c17080d50902 0xa7e049829f05b2 0x2a6c5398ba304cd) (w 0x25a603283bb0432 0x2e8c0ca835904cd 0x12624c3c4e70432 0xa7c4c380eb1756)))) (q (q (q (w 0x1941dd83e50126 0x261e5c881750b52 0x1a0c13e8489105a 0x2e442d3817516de) (w 0x12244c3482d83ce 0x1a0c13e81750402 0x2e442d3817516de 0x29ce18383aa930f)) (q (w 0x1e9c3d48751075d 0xc041d74a9b8ac2 0x205c0fd86229757 0x156c2b0851f08ea) (w 0x12243c387a715c6 0x2b1c183881e8c47 0x1a841c0839d0756 0x1d4439f89e30a3e))) (q (q (w 0x261c1f286230f52 0x16a41eb823d105a 0x2dbc341827d0912 0x9f62d381751722) (w 0xcfc311cad50959 0x64c0ea86a0867f 0x804049836109ce 0xb8c23080c504ce)) (q (w 0x19e23d3c0650432 0x1cdc404882d8ff2 0x24041c085e5066e 0x2cfa4c3c63f0d42) (w 0x2cfe1008823060e 0xc4411e8641130d 0x2e4413e8b6f0b52 0x2ebe0ab89da930f))))) (q (q (q (q (w 0x195c0ba8641119e 0x261e13e8b6f130e 0x1c5433987df1001 0x17945518b450c66) (w 0x64c0f38b3e8e2b 0x18c455e4b3f8272 0xc4459f8b611706 0x227c12e8097119e)) (q (w 0x16a41eb823d0e2a 0x23f431f89010bca 0x1a5c27386570c82 0x2e440ba827d130e) (w 0x1354517427d96de 0x5d45b7827d130f 0x7e414f881c84fb 0x1a8428f89e303ce))) (q (q (w 0x16a41dd82e107ca 0x22e456d88cb0912 0x22ec5c881750c82 0xa7e13e83d707d2) (w 0x79c0f8896910b9 0x12241eb8b2492d3 0x2af645d86411172 0x232a592c8031621)) (q (w 0x22e44b48adb157a 0x2af645d83d70c82 0x2cfe1838475173d 0x24414682bb019d) (w 0x2cfc40e82010616 0xe7415082670f4e 0x147c55e8b990702 0x232c14f896916d2)))) (q (q (q (w 0x1941eb821915b6 0x22e45c888c50b52 0x169c0ba86570c82 0x190c13e83e91176) (w 0xa7e273865e84fb 0x169c03282191759 0x189a15dc27d02ea 0xd223d3c6891436)) (q (w 0xd6414f496982ae 0x9f40ba85a7157b 0x2dbe3308a0096d3 0x28a44674b838a4e) (w 0x1c544804a298c82 0x135432f8a950c7e 0x5c411e8a2911fa 0x190444f890d0c82))) (q (q (w 0x2b6c1f48a8c9453 0x28a41eb84e70cbe 0x96403282e10d36 0x5d413e8b690576) (w 0x5d65c885a70b52 0x18fc46587151269 0x1a6c0ba88b10c86 0x2da415d82e104b2)) (q (w 0x16a411e8b9104fa 0x24d41888aa282eb 0x18fc46588df1162 0x197c321835906c2) (w 0x9f611e892909ca 0xa7c1ac836104cd 0x86413e869b05c2 0x2754191427d80ca)))))) (q (q (q (q (q (w 0xeb4504833c8577 0x28a62a1869893ab 0x2c1445e4a8d8b52 0x2a3442488d3121e) (w 0xf5c11e86990a3e 0x2a362d481750c86 0x2a3253cca790ce5 0x16a457c85a915ce)) (q (w 0xe7458288d2951b 0x13844e0890f117a 0x190c34d86990a3e 0x8f4546865f0966) (w 0x5d42d485a707ae 0x12245b188ca8967 0x2474320890d0c86 0x215c46f83d707d2))) (q (q (w 0x5d413e84b3047a 0x2d12546c5a70b52 0x1cb43fe8a958e22 0x243411181030652) (w 0x232c31f8641126a 0x2a3412e88b10c86 0x8f413e84b310ae 0x9f60ba85a90b4e)) (q (w 0x1aea259c53d0add 0x253411e88b10e2a 0x9f40ba89290d52 0x2a36320890c8b4f) (w 0x1cdc404872b12e2 0xfa448e81430676 0x97446f8311047a 0x1ffc33c45a78b4e)))) (q (q (q (w 0x2d82397c72f0fe2 0x4e4536891d0912 0x8240ca818f0116 0xc8c075810910ee) (w 0x97446f83110e5e 0x243438a85e51162 0x18fc3208657126a 0x8f42d3885709ca)) (q (w 0x25341dd83d70432 0x9f40ba89290d52 0x169c32188ca8b4f 0x29b658b84968b4f) (w 0xeba573c71704e9 0x1c5445e4af99642 0x249c31f8643123e 0x9f42d386a70d46))) (q (q (w 0xeba38ac23d02ea 0x20243d84b0583d2 0x2d8e0fd8ba29643 0x644075872f0645) (w 0x202439b833b0272 0xc4411e8097105a 0x1c54451825d11a6 0x247c2f286550cae)) (q (w 0x249c32188bd0c7e 0x9f42d386a30d4e 0x153c487465582ea 0xcec1c081430d42) (w 0x1cb43fe8739158e 0xc4432a884912e2 0x190432188ff117a 0x1c54451825d11a6))))) (q (q (q (q (w 0x8f413e85a70d4e 0x25a213ec1750b52 0x18dc2c745a786b2 0x19d238ac3250cab) (w 0x1cde4ca872d962e 0x1a424b4ca670c4d 0x2652348c59f0c5e 0x2ec06a4a6781fa)) (q (w 0x2e46300868896d3 0x18aa403cb21100d 0x1fc44064b219436 0x2e7e05581c49733) (w 0x2eb632183471165 0x2ec6321834b1165 0x12da53dca7b0f69 0x2e943c54bb38a66))) (q (q (w 0x270e4e184988f17 0x150c34e4bb592ba 0x19cc50287bc976f 0x28162bc85e50b42) (w 0x1984595cb2b0ce9 0x2eee4e984ac9773 0xd2a5dec0fd1771 0x15b25dfc06300ca)) (q (w 0x117c30e4bc18a36 0x18343078a209787 0x2f1631a85a28c1f 0x1f0431387f10fb5) (w 0x2f1e17082688fb7 0x2f1a3edc7db0b41 0x12f41a58349177e 0x18045024bc782be)))) (q (q (q (w 0x25b43134bc98cc2 0x1ea43e285a29797 0x167a3c9c7930c6e 0x1e4c19f4bcd8c5e) (w 0x11fc2bb433f895a 0x1ed25e7c50d0f27 0x29242c647b58fe2 0x2e665cc87c09493)) (q (w 0x15d23e1c7df0f85 0x57c5384bd18a7a 0x14042b84a71978e 0x2e943de4bc78a66) (w 0x2e960468aa48f7b 0x1eda5e9ca3f0939 0xc40c747b78fbe 0xf5c2d84bd58326))) (q (q (w 0xd1a5ecc23d17af 0x2f142564bdb84c6 0x130e26184ba978b 0x2f7601880330661) (w 0x28d25efc6011205 0x3ac24c4a3585b6 0x2f8e02c85b097c3 0x2f9633889a50c59)) (q (w 0xd2a361c6c30009 0x9941a54be780ae 0x2fae3ec862497d3 0x3525f6c0bb03c5) (w 0xe6c1ca4bef8172 0xdfe14e837e872b 0xd2a5f8c2e5068d 0x1a3a5f9c34905c2))))))) (q (q (q (q (q (q (w 0x15e42d04bf59406 0x2fe629d84ba97ef 0x2fee11e83810689 0x1d4a5fec6010c4d) (w 0xe041a347538eaa 0xd1417181e297ff 0xe541a44c018732 0x3016158830c9807)) (q (w 0x2ef2603c0bd08cd 0x1841a34bbd8912 0x302e5cc868e9813 0x2ed23e0c7f10f81) (w 0x2cdc1d54bb58912 0x1b2c33c4c0d8bca 0x55c0c746cb8f0e 0x303e330868a8f0f))) (q (q (w 0x304625683d70815 0x18cc19c83810d39 0x106c56087589827 0x17942f58759878a) (w 0xa841cb869c9583 0x26162328984982b 0xfd2544c05d1511 0x178430d43f58776)) (q (w 0x18662f086188c37 0x26821eac3b907a9 0x86413349a18996 0x9ae10c826a84cf) (w 0x1872134c21904d1 0x177c2fd461d8bc2 0x17f62ef85fc8bf7 0x8ea2fcc5df0bf1)))) (q (q (q (w 0x18f435a423b842e 0x305e1a88bae8d6b 0x2f0a51ac2171469 0x175c2fa45e18bc2) (w 0x94e10882528beb 0x942127c211049d 0xec41e242118422 0xf161d983de84a3)) (q (w 0x8aa1efc3b307c1 0xec41e1422b841e 0xf862ec86108787 0x8b22bdc5db0af5) (w 0x5a44ff422d841e 0x27fe0418a688c23 0x1e0a534c89514e9 0x177c55b4783840e))) (q (q (w 0x29d60848b1e8bbf 0x2b0255bc5b71791 0x17643074ac18bae 0x259616e89648c1f) (w 0x29c2502c5b71409 0xc4450b4a718666 0x1afe35f8004942f 0x1235bc6b70009)) (q (w 0x1b3c02940058d7a 0x38637080e080a7 0xa4a35ec7190525 0x1c7c14946cf8e36) (w 0x1b8639282ae8527 0xb5a157c727055d 0x1da420d42d78e52 0x1c6e3b5841a8e33))))) (q (q (q (q (w 0x106a38fc76f0835 0x1dcc20d47258ee2 0x10de3ba84368837 0x13ca22ac77708a9) (w 0x1ebc2bd44f38f2e 0x15ee3d6857a8e4f 0x18ea394c7e70c75 0x1fb431d47698fd2)) (q (w 0x18ee3f5863a8ed7 0x14a336c7f70cd9 0x202427940539012 0x1ca63fe872889e7) (w 0x10da370c7df0dc1 0x1f7c22a44378fbe 0x1da63f8876888ab 0x1bfa379c7a90de5))) (q (q (w 0x1d5407046ff8eaa 0xabe3aa82ae81c3 0x1d7a16bc75505ad 0x1fcc35e47558fe6) (w 0x1c663f987188d7b 0x1b3a35bc7f50d6d 0x1fd438d46cf8fea 0x1c0e3f787028e37)) (q (w 0x1d8a385c7ef0e15 0x1fbc3e5475f8fde 0x163e980048ec7 0x1c7a149c7d30525) (w 0x1e7436b471f8fa6 0x1b763ce86dc8daf 0x1d923adc79d0eb5 0x1e743cd47658f3a)))) (q (q (q (w 0x1afe3ce86be8edf 0x1c1a392c79d0e49 0x1d1c36c47078e8e 0x1b7e3a386de8db3) (w 0x62211c4230031 0xeec00c43b98772 0x107e20f80188777 0x62213c4270031)) (q (w 0x23b400c4747913a 0x1dce47180188ee3 0x623bac8f70031 0x239c00c477791f6) (w 0x1e6e46680188f2f 0x623cec8ef0031 0x23a400c47a99086 0x1ebe45b80188f5b))) (q (q (w 0x623e5c8210031 0x5c214401990c6 0x360068428802f 0x1c9a009c0130851) (w 0x8542bd4429842a 0x15ee43c8746842b 0x1dca393c8890ee1 0x224c3ba47479102)) (q (w 0x1dce44a87768ee3 0x1e6a3bac8830f2d 0x222c3ce477790fe 0x1e6e41c87a88f2f) (w 0x1eba3cec8850f59 0x20643e547a990fa 0x6642c80188f5b 0x1c523d7c3b11581)))))) (q (q (q (q (q (w 0x88c2ca47158446 0x88c51683208f97 0xc541898ab48fa7 0xca419182210fbf) (w 0x28dc4b587d28fcf 0x4c00b88f28fa7 0x1d2a3f4c93f001a 0x4241d787eb8d8e)) (q (w 0x56c0a888f28fdb 0x1ed432a83208fdf 0x19cc40287ff0e6a 0x1fc611185bd0bca) (w 0x204c3f9c7410671 0xa24158823a8feb 0x97c2e589ff0fef 0x454092857a8ffb))) (q (q (w 0x206630088c09013 0x26e1e0809b0df5 0x1ea2410c99112b9 0x16b2421c15b02a2) (w 0x1edc2c7485984ba 0xc8431788638e62 0x179411185bd0fe2 0x220e528832090ff)) (q (w 0x1fc63f8863310fd 0xf0a43fc6691401 0x25f433c48858eae 0x227659b83ae912b) (w 0x19c245bc3030bca 0x25f4466c58f0c5e 0x153c34e48e392d6 0x12342458aba91cf)))) (q (q (q (w 0x23b65a7849e91d3 0xc8a477c4711679 0x23de51b89dd14c2 0x2ad247dcaf7163d) (w 0x189a4ffc241048e 0x8f413a4a2d8bfe 0x2b0609d86b894c3 0x168257bc5150385)) (q (w 0x2c7e2bc8601048a 0x106a52fc52314bd 0x18925e1c46b08e2 0x3e40bf4bc98bce) (w 0x306e1228bf69833 0x307600286e70299 0x2ad260fc43d07a9 0x17643134c21862e))) (q (q (w 0x151c5594c238bae 0x30960b180e89567 0xce2613c1170336 0x30ae09d8c298632) (w 0x156a616c5bd1261 0x17fc3154c2f8a46 0x30ce2a784b69863 0x15e461ac2450b45)) (q (w 0x30e61f18972986f 0x30ee2a685470fd1 0x167a076c0ed0d7d 0xcda61ec5790c02) (w 0x90c19d4c3f8c66 0x3400987729883 0x22406b4c43928e 0x1f45f74c45814e))))) (q (q (q (q (w 0x3423d80d697df 0x33a623c0a70112 0x1582624c0b90156 0x4fc5604c4b88e2) (w 0x31360b484be9583 0x175c2ee86731281 0x31463308b10989f 0x238a629c90b1202)) (q (w 0x17743384c558bca 0x31662a684b898af 0x23ca62dc6650ce9 0x25225f7cc4517de) (w 0x1a7c4a54c5d9502 0x1ac41d683810d0e 0x189c2ad85ff0a3e 0x200c3a987dd13d6))) (q (q (w 0x7dc62e88051002 0x31764a485e50aaa 0x317e0b1816911e5 0x19244988c2d18b9) (w 0xb343454c5d8606 0xec424b4c618596 0xfa425b4c63876a 0x319e26284ba98cb)) (q (w 0x163a634c39d0d39 0x175c62b4c6b8bb6 0x17c41df86c498af 0x2cce599867098db) (w 0x168a637c5f1085a 0xb245fb4c71809e 0x4040bf42cd859a 0x1baa63ac07118e7)))) (q (q (q (w 0x114c2cf405380a6 0x1346384c77889a 0x31e62a7894c98e3 0x1a2263dc5790b19) (w 0x242a63ec5dd0bb2 0x175c6354c7f8c9e 0x3c406f849898d7 0x5c009872681bf)) (q (w 0xaa433c4c81801a 0x3216358869c9907 0x321e112807104f5 0x31fa644c4c513e5) (w 0x1bcc0bc4c7f8c92 0x1bc6378827a9917 0x5ac1a64c8d82fe 0xf5c28f84b8991f))) (q (q (w 0x324e334868a9923 0xeea64ac23d0699 0x10bc4b04c97802e 0xe0434d4c99885a) (w 0xbc417c87209937 0x340098774993b 0x2fba48bc917002e 0x1d141c84bef83fa)) (q (w 0x1d163a983a88723 0xea264fc48b092d 0x5fa650c6c90e9a 0x2fd41d646ef8dde) (w 0x145428287e897eb 0x329637a8c749947 0x1fa2653c6f502f9 0x29ec2c64ca98856))))))))) (q (q (q (q (q (q (q (q (w 0x17c4216867114f7 0x32b62628c649957 0x1042657c3d70971 0x2a7c5724cb187d2) (w 0x32ce10f8594953f 0x1f1a65ac66113c1 0x2bfc1d44cb78e82 0x14a429187249973)) (q (w 0x14a4291876c9977 0x251c00b8c42997b 0x310e2a7890c928f 0x276a65fc9ed0ab5) (w 0x17943164cc182d6 0x331623985609987 0x331e0bf89550abd 0x325a664c5e50d89))) (q (q (w 0xce264bc3e307d6 0x33363a48ccb92ee 0x333e57883a90c66 0x1204668c3cb0825) (w 0x3356331867099a7 0x104244ec5ed1139 0xf542074cd780fa 0xb941334cd99466)) (q (w 0x12da66dc5b10b56 0x2246694cdd8a8e 0x31763218c5c99a7 0x337e20880350811) (w 0x1262670c3d50811 0x338e2ad89df93be 0x1a64672c2e90c35 0x12042054ce78d3a)))) (q (q (q (w 0x2fda674c0890796 0x277424b4ceb8bfe 0x2fdc137862699db 0x12e2677c7dd0b1e) (w 0x1a22678c3eb02da 0x34a4e5c55b1396 0xe645ed4cf38176 0xb3616683ac97b7)) (q (w 0x157a67ac7030455 0x1441e24c7798ee 0x1ee452a849699ef 0x17c4655858d0c62) (w 0xefc4b04cf9885a 0x25864be89dd0be2 0x31ca67dc3870671 0x33d42c74c7380de))) (q (q (w 0xe1c125833699eb 0x33fe126833a99fb 0x1c8438e86bf1582 0x112c223859e9a03) (w 0x34a63bcc771a07 0xeba682c0d5005e 0x9541a342fd85fa 0x34262a284b69a0f)) (q (w 0x342e1e08101093d 0x1a0c2d5827d0b59 0x147421085189a1b 0x14660f8855a8843) (w 0x150428ec4790ae9 0x180433089a69a1f 0x77417380c49a23 0x344e212853703be))))) (q (q (q (q (w 0x1e9a68ac7291015 0x2c423d3c6010cc2 0x34664058d1792fa 0xdc21f81b7016d) (w 0x2de06880d5056a 0x25a268dc45d07e9 0x6524b4c5e50cc2 0x15ea68ec08d0246)) (q (w 0x189268fc14f02aa 0x19da690c7910fba 0x5644fb46778be2 0x15c5f14d23899e) (w 0x2f8e084885a80af 0x29ee2f28a7b0cf1 0x34962ad89c90955 0x202a693c15f0975))) (q (q (w 0x34ae3308d2992a2 0x18c44f04d2d92b6 0x156c3d089dd15c6 0x34c604281949a5f) (w 0x292699c4750c59 0x11d459e46df8dbe 0x5540c94b3d860e 0x34de03c82011a6b)) (q (w 0x15ea69cc6010d1d 0x158269dcd1d029e 0x65269ec62b1676 0x349269fc18f00aa) (w 0x9426a0c9e10c62 0x19e26a1c6b30eae 0x351623a897f92fe 0x15ea6a3c0c503c5)))) (q (q (q (w 0x16b26a4c111023a 0x2fc26a5c5ab02ea 0x45c2bd4bf185d2 0x4bc08d857a9a9b) (w 0x30266048b4c9a9f 0x156a6a8c06104d1 0x17046a54acb9596 0x12bc4e9859e8b83)) (q (w 0x35564e985a29aa7 0x355e26883e90811 0x2e4450dca1b0c49 0x65c0d44d598c02) (w 0x357616c82689ab7 0x163a6afcb990d15 0x35326b0c5790b6e 0x123c6924d4d8252))) (q (q (w 0x320c1d74d638a42 0x30ac1258c209907 0x1262610c33d0672 0x50c25644ed89da) (w 0x359e18883229acb 0x5e2645cc8b0e65 0x22c55248ed91da 0x35a637a8178954b)) (q (w 0x5e26b5c0fb02f1 0xe244c84d6d83ee 0x2c243454d6f8a4e 0x1fe46b9c3a71ae3) (w 0x1ca43f2874b1016 0x19841db83b50622 0x17fc2e04d758712 0x35e629385189aef)))))) (q (q (q (q (q (w 0x35ee34f82eb03c5 0x128a6bec9751081 0x15ba6bfc12b079e 0xf942d54d81890a) (w 0x13245174d838c26 0x361e2698a2e9b0b 0xc8a6c4c53f0d3d 0x4241914bd397a6)) (q (w 0x363604b81909b17 0x33826c7c3e9081d 0x1fcc3ca4cdf99be 0x338639a83228fe7) (w 0x36461db83b106f5 0x632573cae70f75 0x11f42ba4d93811a 0x365e39a87ba9b2b))) (q (q (w 0x2a1a6ccc3e30979 0x13344fb4a878402 0x804048818a9b37 0x367e351869c9b3b) (w 0x15826d0cccd0751 0x171c5194da383ee 0x20445b74da587d2 0x18fc4754da795a6)) (q (w 0x36ae1c4868a9b53 0x12e26d6c2050ae9 0x134425e4daf87e2 0x13026d9c0611b63) (w 0x36cc2d84db582d2 0x36de03084bc9b67 0x1a626dcc2090ae1 0x25b43124dbb8c26)))) (q (q (q (w 0x1b2c631496d8b1a 0x36a42f2864111c2 0x1b2a631c63d11ea 0x15c66c4da98bca) (w 0x171c1f686410c7e 0x7fc2b84dbd800e 0x37061c483389b7f 0x1d0454c4dc38622)) (q (w 0x3ac1914dc58f8e 0x2c360fa8b0c9b8f 0x352631cc6311e1 0x97c2d8496592ca) (w 0x2040c64dc987da 0x373618887289b97 0x373e29e84cb1899 0x15ba27cc4f914c9))) (q (q (w 0xf342514a6588fe 0x36be0ae8dae9ba3 0x5e26e9c2c30bf9 0x15042b74dd583d2) (w 0x376629984fa9baf 0x376e22c845b0d3d 0x15ba6eec2030add 0x37862878ddf83fe)) (q (w 0x36b26f1c1431b85 0xb042fe4dad8a86 0x3796181862a8583 0x171c1f48db319b5) (w 0x379e10d85969b67 0xea26f4c3e50821 0x5640c64deb83e2 0x37be12e82889bdb))))) (q (q (q (q (w 0x56c6f8c0810325 0x37d6104818e9be7 0xd326fbc303074d 0xd545354df9873a) (w 0x37f61ce83469bf7 0x63a6ffc15f0691 0xf40c84e018406 0x25c0c94035806a)) (q (w 0x38162678bf89c07 0x381e2e5808f0511 0xcea704c1031311 0x5c3a34e0b9326) (w 0x38364838013001a 0x2ad2707c3971695 0x33f419d838301b6 0xb7c30e4ab5866e))) (q (q (w 0xf425083d49c23 0xe341c78a208943 0xe3e3308982871b 0x301a709c35713b1) (w 0x19844e54c0788f6 0x3dc08586c29c2b 0x4c00b879a9c2f 0x2ea270cc851001a)) (q (w 0x13fc6ec4ba981c6 0x6961b881a49bb3 0xdc623c847f0025 0x25dc0a189930671) (w 0xdbc1504e1b92ea 0xe401782829c3b 0xec0188282805f 0x1f7e3ef83228073)))) (q (q (q (w 0x772518c1551461 0x24c0c541a5834a 0x38862e289e49c3f 0x1c0c0a38c410459) (w 0x388e390871d0d7e 0x186a712c2ad0cf1 0xc82175c2eb08ca 0x38964be8a371c4a)) (q (w 0xdf614a829d06f9 0xc82713c44707bd 0xd1a107c20f0426 0x32840bc421384ba) (w 0x2eee5dd85a29943 0x1f92714c5e50b1d 0xe042d34e2b8cc6 0x96c0ad834a9c5b))) (q (q (w 0x38c604b828c9c5f 0x5fa719c3d700cd 0x174c14f4e3580e6 0xd9e13683669c6f) (w 0x168271cc6d900e9 0x2abc3454c0b9816 0x147c5c84aaf8712 0x198429386889c77)) (q (w 0x38fe321888c9c7b 0x221a720c2310519 0x221e33c85e50c7e 0x221a721c6a7176d) (w 0x21ec1078735100a 0x197a107c88d1c7e 0x290424c487b89ca 0x110416185fa910f))))))) (q (q (q (q (q (q (w 0x17ee2718b728587 0x62a520c0971741 0x11a42044b73812e 0x22325d0c3bd07ae) (w 0x83e10788910c7a 0x2da2446c5430ae1 0x25c0c648918612 0x391622c85769c7f)) (q (w 0x1262723c6670e51 0x22c0ca4e49947e 0x39360a989f29c97 0x2e42727c4d313e5) (w 0x1a5c1a44e519732 0xedc10a4e538976 0xede1db8428842b 0x1282214c4411ba5))) (q (q (w 0xd4c6044441887a 0x30262698e4c8943 0x2c7a6d2c4d11b49 0x16dc61e4b1f8b76) (w 0x1ff600387fc987b 0x26a578c1f115e1 0xbfc44e409b820e 0x4cc0048136913b)) (q (w 0x4ce2dc8c1a8013 0x336209bc0830ff9 0x20ba3fec40f007a 0x23ca60dc8ad012a) (w 0xdea6e9c8ad0106 0x3e4076437b8af2 0xb0c0e240ed841e 0x14fc34c42c38d02)))) (q (q (q (w 0x1cd419046818c26 0x163a72ac3111c9b 0x4cc72a87bb0c42 0x15e412285b904ea) (w 0x17642f4871c9caf 0x8a41924e59841e 0x350e1078d429cb7 0x382a72ec6a50d31)) (q (w 0x1642705c97712ea 0x25726cbc3251b2e 0x2caa4c6c179131a 0x1682595c6330c72) (w 0x17944bf4ac5958a 0x32064978c809cbf 0x12aa730c047049d 0x96c1444e63827a))) (q (q (w 0x1c09a4e6580fe 0xf6455d4e67801e 0x83c4ae84a9027a 0x1c6c3cc852e9577) (w 0x1e662f3858c8a5f 0xcea734cd43092d 0x125a735c1450632 0x2a764be89dd153a)) (q (w 0x432736c2d107c1 0x43610786b30dc6 0x34c21adc35b16e5 0x44c0c74d318246) (w 0x18543504e6f82a6 0x34462f28d109ce3 0x15c2739c3111525 0x27244ae4e459c8a))))) (q (q (q (q (w 0x51c08649c98ab2 0x18aa73ac143028a 0xbf273bc2c905a2 0x33341d342fd83e6) (w 0xe2473cc311199b 0xb9c15f8e1c9cf7 0x77c50881bf0382 0xcdc026814a857f)) (q (w 0x16425c414b8672 0x58c25d42e780aa 0x1a3a73ec53d1c3b 0xfa45d94b219642) (w 0x199c29586889cff 0x3a0e10281dc9d03 0x2882742c76707bd 0x3a1e107852b0a5a))) (q (q (w 0x2014744c753074d 0x3a36189896e9d17 0x3a3e241847d0019 0x183a748c6a518d1) (w 0x83c3f3460f841e 0x27fe10789fe8fcf 0x12359c20f0d65 0x83c35b4005841e)) (q (w 0x23a610788e88d6f 0x1ae2361c20f0d85 0x83c35f46b9841e 0x1c8610787208d7f) (w 0x1c72391c20f0e45 0x83c35e471d841e 0x1b3e10786ce8d7b 0x3072149c20f0525)))) (q (q (q (w 0x83c5104c1d841e 0x32761078c9c9443 0x3402560c20f1581 0x83c6104d01841e) (w 0x2ad61078ab49843 0x1f7a1c6c20f0719 0x83c70b47df841e 0x83e1078e229c2f)) (q (w 0xa2a711c11111e5 0x24aa749c07f04b6 0x23ca74ac5c90b9e 0x84274bc111023a) (w 0x1c8274cc6bf0e1a 0x40c57a4e9b8d7e 0x9742e285ac9d3b 0x38c62e98e308b8b))) (q (q (w 0x302a3a2c7451025 0x302e2bc86010b6e 0x1dc369c6b30da5 0x8b435f87049d3f) (w 0x1c74385824e8e0b 0x3a862908ce2849f 0x1e72751c1431319 0x248c00b800d0026)) (q (w 0x3a96361841a9247 0xefc06d804f088e 0x12a44ae85590056 0x2aac4f58499092e) (w 0x202c406881113ba 0x3272753c5270912 0x3aa61d483af0706 0xc92755c1650975)))))) (q (q (q (q (q (w 0xcc1424ead8446 0x8644a94eaf8516 0x3ac61a88bf292a7 0xb9e0ae82e70319) (w 0xc8419180290e09 0x281e35b8a068e0b 0x16c21c8c2930721 0x432759c25f07e6)) (q (w 0x14843b64eb581b6 0xd5c1a44eb78a4a 0x28dc0848b789d73 0xe543504b7992fa) (w 0x49426e84a29d77 0xc42054ebd879e 0xce275fc3cf0946 0x256a760c3110286))) (q (q (w 0x1d7c1ef495b8a4e 0x38c0ca4ec38eda 0x9145634ec58326 0x183e307868a9d8f) (w 0x25a2764c6611315 0x32bc2d24ecb8c02 0x3b362f68a20995f 0x2afa3d9c7b30fc1)) (q (w 0x1f861118711146e 0x35461a38d510691 0x9d2573cae70b1d 0x50c7054ecf8fc2) (w 0x3a163618e849c17 0x1e3e1a683d70f1d 0x3b4619d86391ac9 0x12aa769c11d0315)))) (q (q (q (w 0x17c5664ed5828a 0x4441dd405f80c6 0x3b5e103818d023a 0x138c76cc1571369) (w 0x18c1fa4edb812e 0x3b7e04a84129dbb 0x11da770c34f068d 0x74c0e04ee383e6)) (q (w 0x2c3c32188c483a7 0x18f44a18641120e 0x3b9e3a983ae9dcb 0x702514c6a71451) (w 0xe9a774c1c3006e 0x16dc7654eeb93e2 0x3bb64be8ae49d97 0x16e412282231d9d))) (q (q (w 0x3bbe04984109d9f 0x3bc6189831513fd 0x3bba779c16b0971 0x4e41a64eef89a6) (w 0x1b4c03a4ef58702 0xf740a38bc48da7 0x3bde0fb83ac978b 0x367277cc26d0619)) (q (w 0x281a6cec111029e 0x1946db4efb81ee 0x3bf639187d49b6f 0x156277fc6051441) (w 0x1ef45fb4f019d6e 0x29dc7604ad795ae 0x2146772885094ef 0x24bc3f88b631155))))) (q (q (q (q (w 0x42443880eb0c7e 0x231431e894311f6 0x21c63218641120e 0xc8c19c80db0e09) (w 0x2c4412683111d8e 0x1d043308adf160e 0x202c4be88130e6a 0x2142455c3891d92)) (q (w 0x1ed4677485190e2 0x1fe43ff880114ba 0xe0476448718af2 0x241e2448496918b) (w 0x24be3308d170f7d 0x28824a1ccbf075d 0x1fd265fc5e90bce 0x50c5b789911326))) (q (q (w 0x2ab45c847f58712 0x2ab611183209323 0xe9a677ce8b1621 0x38a268bcec91406) (w 0x3b02714c5790446 0x3bc6804ee58702 0x14a430686889e07 0xa406d8e9a9e0b)) (q (w 0x87c17c827a9e0f 0x2e5e0b08b9685f3 0x12ca649c3851925 0x37c60e44b38996) (w 0x1c7412186b8983b 0x3c2e181862c9e13 0x3c3609e81410d85 0xd22787c6650ce5)))) (q (q (q (w 0x19845c84f11869e 0x3c5617f83a69e27 0x15ba78bc1f70751 0xbdc5104f1989ae) (w 0x3c7602486b89e37 0x50c02480471da1 0x3c7e24285729da3 0x1892790c16b0985)) (q (w 0x1c82791cbc30bd6 0x262a792c38b070a 0x122454e4bcd979a 0xca410e87e69e4f) (w 0x3cae03c8a309e53 0x1682796c11f06b5 0x18045c88f2f8c5e 0x3cce1aa89da9e63))) (q (q (w 0x3b4a79ac355175d 0x51c35c4f378116 0xe9c1378ac69e73 0x2f0c6a18c9e9e77) (w 0x9345e24f3d88e2 0xb3c16a85a0978b 0x52c00286e69e7f 0x3d062698e028297)) (q (w 0x24fa7a1c10b0d71 0x87c390485190a2 0x14413c493f8e4a 0x18aa7a2c3df0092) (w 0x3a427a3c4530892 0x51c3614e918a86 0x3d2e352869c9e93 0x1b0c7a6c3dd0959)))))))) (q (q (q (q (q (q (q (w 0xb8c1344f4f9e1a 0x37e41ce81e300ba 0xefc24b4f5183fe 0x217c6fc88769ea7) (w 0x3d462a18f509eab 0x12a27abc1f300ed 0x1b6403b4f599c4e 0x11341ef4f5b8836)) (q (w 0x3d7e7a9841a9ebb 0x350a7b0c05104ed 0x276c4654f638762 0x3d9e11183289ecb) (w 0x14b43308f270835 0x89c1944f698a56 0x3d5e0248f569ed7 0x3db630a839f0d35))) (q (q (w 0x1a82137c26f17ed 0x3dbe1ce81e305d6 0x2fee7988bfb1a71 0x3dc600f802904f5) (w 0x3dce223844f0c49 0x3bea7bac21d0651 0x3dde6318efb8216 0x1a3422786670835)) (q (w 0x1d6c1284f798d1e 0x3dee6318a068eb7 0x3bee631804f1df5 0x1c8a7bec0b900cd) (w 0x138c0c742fb85f6 0x13c06d8f7a9eff 0x1c7433587e49f03 0x3e0e2ce86248cd7)))) (q (q (q (w 0xdb619b836d0fc9 0x19c27c2c335074d 0x1741344f878c66 0x78c23286a09f13) (w 0x3d860248f6088cb 0x12b4026804504ed 0x10cc3164f619ec2 0x15c27c5cbc30836)) (q (w 0x8641a34f8d8a22 0x3e460a284ac9f1f 0x1b9c22681490959 0x122470b80050836) (w 0x52607b810b18c6 0x3dfa373c381176d 0x30a27bfc1570406 0x21441504c29828a))) (q (q (w 0xdde42883768543 0x28d259ac8511669 0x21441ca4a3590a2 0x30564288c14872b) (w 0x32601c8511805 0x2144009400d90a2 0x5e42880168027 0x325a623c851188d)) (q (w 0x21441b84c9790a2 0x3a3e4288e8e86e3 0x3aea15fc851057d 0x21444a94ebb90a2) (w 0x254e18b87e490a3 0x15821b6c31706d9 0x1b0c0f8841b085a 0x4360158c63021a))))) (q (q (q (q (w 0x63c7c9c14f0ee1 0x254e33289529f2b 0xd127cbc00d0f51 0x11342974f9982ce) (w 0x3e761c387209f37 0x1dda1c6c38d0a5d 0x26d27cfc00d002e 0x1dc27d0c4e30126)) (q (w 0xdc40068fa3802e 0x251a7d2c47f08f2 0x3e327d3c47f08f2 0x1e5a7c6c20309c6) (w 0x3ea600680170026 0x26da7d5c97d1501 0xf5c2564fad88a6 0x3ec62808e189f5f))) (q (q (w 0x3e5e00b80131f2d 0x1c127d9c139031d 0x5c2bd4fb59c4a 0xefc75b4fb7801a) (w 0x3eee2bc858e9f73 0x78a7dec39f0541 0x6960aa80c1034a 0x22cc7dfc103107d)) (q (w 0x3f0e05380409f83 0xc827e2c0490959 0x30847424fc78c66 0x80c2fd4c2180a2) (w 0x340098fa29f93 0x38fe2718e3e9f47 0xc8438282a5074d 0x3f3610485fa9f97)))) (q (q (q (w 0x232a7e3cfc70ce9 0x97430d4fcf975e 0xbf423b862c9fa3 0x7cc40b4fd385fe) (w 0x3f5e2268d649fab 0x15d27ecc5790b21 0xbac0f14fdb890a 0x35ee1cf8d7a9fbb)) (q (w 0x20f27efc39f0d3d 0x2c4e58988350212 0x212a7f0c1ff0ae5 0x3f9645f8fe38206) (w 0x3f9e23d83e512cd 0x3052738c39f1ce1 0x80c4344d7b9af6 0x80440b4fe983f6))) (q (q (w 0x2440ca4feb83f6 0x5261ee81489fdb 0x16bc23482ef1861 0x9742e589671d5e) (w 0x3fbe0fd8b729863 0x26d27f8c1fb10b5 0x17942ca4ff389c6 0xe5459a8a248b2b)) (q (w 0x138c0c84a258736 0xc240674ff5812e 0x6fc0e281cb06ee 0x1ac0be4ff7814e) (w 0x56e0ad8a2a80d7 0x28ae088811d0f39 0x3602116c7010459 0xe4c150470189c6)))))) (q (q (q (q (q (w 0x29a40c94ff98732 0x29a64fd8aa5012e 0x3cb27fdc19f057d 0x2ec5054f2d83f6) (w 0x70415f83770d2e 0x2fc033469783f6 0x3bec254425784ae 0x71418483769df7)) (q (w 0x3ff624080ad01ae 0x3d9215fc19b057d 0xf0435c4fff8272 0x400e1138320a003) (w 0x13c802c1031eed 0x402673882a0a00f 0xf847368387158d 0x3ede0098fb69cdb))) (q (q (w 0x4c7cf500b979e 0x27ee4fd8e029f3f 0x342806c3c11d49 0x1814315500f8176) (w 0x404e222861ca023 0x77a80ac2cf0421 0x2c4006405b80b6 0x406612a82a0a02f)) (q (w 0x62a80dc25b1f31 0xafa80ec07f02aa 0x34fc69d42bf829e 0xb441084d3b831e) (w 0x407e2718df28423 0x341a6e5c4e31b95 0x25644ab8b351ff2 0x5840b3879c9a0f)))) (q (q (q (w 0x3c408086c2a043 0x4096304868aa047 0xafa813c5fb11a5 0x25c7f942bf802a) (w 0x40a64ee8f529fe7 0x3fd2815c6671721 0x17842e2502d82ae 0x2ca415045c59c42)) (q (w 0xd5476d502f9ff2 0x318663083a6a063 0x30c2819c6090c4d 0x12b43cd83d7011e) (w 0x712618c13902c2 0x3dcc742503586ee 0x3abc11d8284a06f 0xe4e1c98a34a073))) (q (q (w 0x28d60ad8e651d26 0x1a3a732c2091c7d 0x3f32108cac70422 0x4e46fc4e93823e) (w 0x38060ab8e009f9b 0x190c447503b937e 0x190c45e503d90fa 0x40ee81d903f924a)) (q (w 0x41060b3816111e5 0x8bc821cff90691 0x41046008b350662 0xa0a822cd070c86) (w 0x2bc0de82b3011e 0xd1c7fc81cd12be 0x257e0b381610f52 0x22fc40c892f17ed))))) (q (q (q (q (w 0x97446090478c7e 0x7fc81e895f047a 0x8f4823495f918e 0x257c535834b1182) (w 0x147c0ff9045118e 0x16b2823c0eb207a 0x3f442950498bc2 0x2c4c321904b90e6)) (q (w 0x3ac293903b208e 0x26ba81dc527207e 0x40ee81d90479366 0x231c46586a718d1) (w 0x413681e81ff208a 0x23cc15080e706e5 0x2cd41988959045e 0x3c441a3825504b6))) (q (q (w 0x27621b9c94b144a 0x413e3538a2589c2 0x414610484e5031d 0x10321b9c64306e5) (w 0x117c22d808f077a 0x2fdc30d87bf1992 0x1a8445f86530bfe 0x367c464863f0d3a)) (q (w 0x102329c8c1118e 0x414e2cb84298852 0x95412e86530f51 0x3d941a38161047a) (w 0x194e465839d2036 0x194a59dcb3b0c55 0x194e28f903d06e6 0x190c4a58c172095)))) (q (q (q (w 0x232c5d78b12a0ab 0x40ec329905520af 0x7fc822465381d6 0xd2459a81d2a077) (w 0x14dc3f4850f17e6 0x341c81d90410a82 0x214a0e9d03d03fe 0x32d40f381f716e6)) (q (w 0x74c4928d072082 0x3ac81e86491292 0x3e044f141d38ca6 0xd6c49281e71a4a) (w 0x3f40838157205a 0x12240e988732096 0x190c07586530666 0x23041c08c0a820f))) (q (q (w 0x29ac1a488bf047a 0x257c199863f1762 0x41c463865301d6 0x74e08388c7143a) (w 0x79c0fb8ba31079 0x22f450e80eb196a 0x231c32981d306b7 0x3ac7bf41d3820e)) (q (w 0x231c0e9835b1626 0x4152083c653020e 0x41320e9c0eb06e6 0xd6e46580eb0a86) (w 0x1e7c4ba8fff12b9 0x3f3c41e81f70ab6 0x41c0e9835b117a 0x74c82b903d0ca6))))))) (q (q (q (q (q (q (w 0x35e2083d03d020e 0x1bea0e9c48913be 0x26ca04fc3bf013e 0xd6e08384891772) (w 0x147c52e8ceb0d41 0x24c424c8bb50efe 0x8f412e89370c9a 0x122409c839d068e)) (q (w 0x41c1ad894b13b6 0xdce2e9828a86b7 0x2ed21adc64306b5 0xbac0f046538a4e) (w 0x277e05781bc92bf 0x12625d8c4e71c05 0x18fc50e88bf1b52 0xd6c08388c70912))) (q (q (w 0xd6e3268930820f 0x2e443448d771181 0xd5c1a788c697e7 0x2c42083c107069f) (w 0x1540b74c0b934a 0x33ae198828901c6 0x31b439483171d0d 0x202c5fb82c905fe)) (q (w 0x24bc76486011d96 0x12242e589370af2 0x33ba683c3890cc2 0xcb6196828505de) (w 0x3f9c4058ec9126d 0x2d43f488e3012a 0x70421f850107aa 0x2d62f2857d037a)))) (q (q (q (w 0xdc42068c1f0ae5 0x39c0b78dd300c6 0xcbc35580b5033e 0x2564675821b045e) (w 0x19bc2be826d065a 0x7fc1c486610d06 0x78205ac8db1d26 0x16ac13582e305c2)) (q (w 0x12b434583d70bfe 0x1d040738ad31026 0x18419e816f0e7e 0x147c68380b5047a) (w 0x3a4c0ff88530fea 0x129463184890926 0x236c1c481390cc2 0x3ac7e4904a816b))) (q (q (w 0x2d624480b51772 0xcb60a7815511e5 0x307e2938da712b9 0xbbc1838c1b0515) (w 0x2d44924ceb84da 0x41c46d8139183e 0x35de28087e8816b 0x78a675cceb19dd)) (q (w 0x2cd467582e305c2 0x3043f442e3911e 0x704479843f0a02 0x7fc19780e9037a) (w 0x236c1c48cea865f 0x400424d443f8cc2 0xf7439490230632 0x33ae4ee84890af2))))) (q (q (q (q (w 0x45c0cd832f0661 0x96412f8acd11e6 0x1db42568ceb126e 0x1cfc6368f6915a6) (w 0x10fc11e833d0e72 0x14b468382e312b2 0x50c3fa851f0a56 0x12240ff8e9310a6)) (q (w 0xe24330868318c6 0x47c7f742e391b6 0x249460f814310a6 0x2d408388db05c6) (w 0x27ac6bc892485c7 0x3ac82588031fea 0xb8c4398bb90cea 0x2d605a86610912))) (q (q (w 0x1c82171cb9917ed 0x3d3c35f877d1fa6 0x254c7a9802d0632 0xf746b0858d0fca) (w 0x113480489370af2 0x1ed43ee8d6512ba 0x20043a9897513ea 0x2c4440287f90ffe)) (q (w 0xcbe2f2888f0912 0x31b45698fd70a5d 0x10fe24487390e7e 0x14bc6368cf917d5) (w 0x16362f2844d0b3a 0x31b43e18fad0a5d 0x16346b2878d0f22 0x10fe244843f0676)))) (q (q (q (w 0x25742c6c8950f19 0x198c7388937087e 0x179419786330c5e 0x2cd41ba8379058e) (w 0x223c74988530aaa 0xa821bac94b0a86 0x3ac5964b999c1e 0x2fae244822f0662)) (q (w 0x2e6414e82c7065d 0xdd4429855517d6 0x179463188db0272 0x41c4478e930a86) (w 0x3a8a197c0b51296 0x20bc49b81f3087e 0xa0c144830b0b96 0x38c0b78dd300c2))) (q (q (w 0x9b4117833101d6 0x236c429813918c6 0x374c141416f894a 0xcc435080e305be) (w 0xcec2c7823d0436 0x1e543c6874112d6 0x39c449b843f12ba 0x198c0b78b99073e)) (q (w 0x179419786330c5e 0x214c2a1837512b2 0x318c13681391d26 0x252c2aa810711b6) (w 0x26220b7c88f016a 0x122424d8283969e 0x114c6908d64865f 0x10fe297844d0892)))))) (q (q (q (q (q (w 0x2d3e242830b17dd 0x10fc376897d19a9 0xcbc7518989077e 0x45c5a7882f03e6) (w 0x1224117833101d6 0x3a4c2f288530aaa 0x66c05f88f2969f 0x2e641cf81df03c6)) (q (w 0x150c1ba8959169e 0x50c4a5888f03fe 0x318c0b78e9310a6 0x5be05a810711b6) (w 0x10417282df005d 0x125c28f83bd0d3e 0x1ffc4ba89f512ba 0x1ac42f286790ff2))) (q (q (w 0x8d44ac8b35073e 0x122408f8097065a 0xbe09c866f111e 0x1c8a1bacd551ac9) (w 0x25fc3fc8bc312a6 0x15e42f2889d0cf2 0x2cd41638e71126e 0x349428f8d63111e)) (q (w 0x304a5a7c48903ee 0x3ac5968b2f12ee 0x3d3c5e14beb8662 0x158449b80f10202) (w 0x1e343d08e711ada 0x8bc62a8b990dda 0x1ac42f28beb0436 0x34946b1851f169e)))) (q (q (q (w 0x1224017885303ee 0x4e4492866f111e 0x2e52017c8db18c6 0x3ebc12b4ceb822e) (w 0x8bc62a8b990f1a 0x1ac42f28beb0436 0x147c67588f31ba6 0x7dc5a78d2512b2)) (q (w 0x122479688530286 0x223c46d8c6304da 0x5bc01789250cde 0xbe05a894b020e) (w 0x27041018d1d0659 0x2daa05ac55510a6 0x2d407e816f83d2 0xa0a05ac4890272))) (q (q (w 0x214c12bc49903d2 0xa0e43984892096 0x21cc14180b51fe5 0x2d6017810711b6) (w 0x4344b383dd126d 0x125c1eb80f5077a 0x27d44f584ad0932 0x1ffc401846912ea)) (q (w 0x358c33c897f0ff2 0x7c42448d250a4a 0x2d3e17a83aa821b 0x25c0b885e50219) (w 0xa0c43980b5124a 0x43608388db005e 0x20bc5f082011c3d 0x25fc3ff847513ea))))) (q (q (q (q (w 0x43409c85e50cf2 0x2d449281f10912 0x236c017828310e6 0x15043f4402f820e) (w 0x4360d18d12816b 0x214c439904b02dd 0x2fae18580d482df 0x15243f44cf98542)) (q (w 0x149c6b7895c9a0f 0xbe01789b29a43 0x26522fec5fd0b2d 0xd6a6bcc73913ba) (w 0x1ec624402f805e 0x30361838c0c86b7 0x31262e583ed0ff9 0x26d26d3c14f0eed))) (q (q (w 0x3e526d4c07f02aa 0x2e626e9c203203a 0x2f143614e03966a 0x3a4e4a7841b1c1f) (w 0x3cb6045807f0ee1 0x63c7c0c14f0e4d 0x47c59a83309f2b 0x3ebe35c8eb69f5b)) (q (w 0x107422b83d50825 0x1d4c3f14fc999b2 0x3f4e2ff85ac9f9f 0xe2017c643005d) (w 0x1b9c19c403984d6 0x3fbe0288e849faf 0x1d044ba833d1aca 0x3fd60a187bb0f62)))) (q (q (q (w 0x238c7ffc7390671 0x4047fa858f0c6e 0x238e0a1848901e2 0x5e40bd8f571ac9) (w 0x3d5e0a186f315a6 0xcfa7fac2a50c4d 0x15ba19fc3dd049a 0x1cfc615500186e2)) (q (w 0x1c827abc6c31eae 0xc2c1ad500985fe 0x25d452e8e9286b7 0x40ee768817ca05b) (w 0x3d3c1ee824d1aa9 0x2e3e1ec8b8e9aab 0x348281ec52508d6 0x92c2d050458286))) (q (q (w 0x17ac766504d8c0a 0x41563548a249d9b 0x5a82bc14f0f51 0x2ee282cc5010a1e) (w 0x232c1018ba301d6 0x278282dc489209e 0x198409c819303ce 0x125a60fc527183e)) (q (w 0x1fdc1454a499492 0x115c1fa800700ca 0x29241de8413081e 0x122425288c10af2) (w 0x1fde45f88c70ba6 0x292452a862f1649 0x417e2f2905d892e 0xa243ec821b18a9)))))))))) (q (q (q (q (q (q (w 0x103c234827d0c4a 0x17fc82f83bd0826 0x22fc2f287f71a96 0x18fc46385d30912) (w 0x25c82d88bd183e 0x41c45988c7141a 0xeb23fbc02f1192 0x7cc183862d1f9e)) (q (w 0x307e2348485103a 0x2dea82dc48920bd 0xf5c40e8d6503e6 0x104c2048069012a) (w 0x179460f905b077a 0x13840a185d30912 0xe2458a8b7b918e 0x2324463904f1196))) (q (q (w 0xbc45987f7107a 0x417c4644c1f820e 0x355282dc02f0912 0x1e3481d4d558af2) (w 0x1ae47d587390dda 0x416c1df90619d6e 0x34945b580f10202 0x22f4631848903ee)) (q (w 0x1fdc41e8143183e 0xbc46481071166 0x1fde01788c7162a 0xbc3fb863d118d) (w 0x2e9476287a8805f 0x26644a9860e8fef 0x29243bf85f30be2 0x183e3308579092e)))) (q (q (q (w 0x106c36c90231ead 0x14b430783bf0782 0x50c19f88210a56 0x183e24488530712) (w 0x8aa396c6610e59 0x106c3a987071e2a 0x342c1df880511c6 0x179482f8b110932)) (q (w 0x1224330860f0e5a 0xe24410852b0a5a 0x318c4d988530286 0x41c46d826d13fa) (w 0x183e017835d1262 0x238a383c19f0fd1 0x30846b2422b8456 0x1d044ba8f15067a))) (q (q (w 0x335440287f90ea6 0x1cb60a1843f0832 0x1fe43a0898f1621 0x50c4ae8e1b0f2a) (w 0x1224078872c91c7 0x332c597472d8bca 0x50c471872d1662 0x417c1e083bf0bca)) (q (w 0x33d438e472d8912 0x2e6419d82a30c6e 0x3a147388051166a 0x238e447826d126e) (w 0xbfc17e847717c9 0x3d3c35f877d0e42 0x1ed46b288e3178a 0x1d4c3a0897514ba))))) (q (q (q (q (w 0x335440287f90ffe 0x50c21f841909de 0xf041df85e50506 0xe1c1c1848920be) (w 0x27f4429872d0a86 0x41c46d826d18c6 0xbc1ae894b124a 0x18b422586268507)) (q (w 0x16362f2858c8897 0xa0c27780f11659 0xefc2c6895d087e 0x318c24485e520be) (w 0x9b44fe88530286 0x41c017835d11b6 0xd74498860f1362 0xefc82e4283805e))) (q (q (w 0x404830843f8be2 0x12245b58d2501e2 0x41c46d814318c6 0x214c14181f71262) (w 0x9b401789fd06ba 0x16bc49b42839366 0x163630b86a089df 0x22f2141c64d0505)) (q (w 0x22cc4fe883d16f6 0xa0c1368107005e 0x231c50e8283117e 0x390c465460f8506) (w 0x183c1c0872d8712 0x22f446381071166 0x14446df460f8506 0x231c31f860e91c7)))) (q (q (q (w 0x2274115460f8506 0x1c0c35c8d550bca 0x149421f8eb70836 0x4040788d250a42) (w 0x12240fb814316d6 0x1c0e58a88c68457 0x27f441e8c630456 0xa0c459826d005e)) (q (w 0x231c4d6860f020e 0x10fc510422b8506 0x14842928703113a 0x7dc0a184891a4a) (w 0x349428f8d9f1192 0x8ac1c08383070e 0x183c69081f71196 0x231c459883d0286))) (q (q (w 0x318c01789fd0506 0xbe1368489020e 0x2b4c3e188110d21 0x14b430684a90f22) (w 0x143c6bb410787b2 0x14d429f87e88457 0x18362a88d068507 0x19ca307c2291489)) (q (w 0x25f447b83290b16 0xe2c6304691946e 0x3dac11487df0e07 0x202c3c487350652) (w 0x188c19c498f8e96 0x188e188838907ae 0x263e24d88f7131d 0x824552832d0325)))))) (q (q (q (w 0x26b62aa89bf012e 0x26b44d8cb0f10a5 0x1b2c5714b3190e6 0xbc2f28b310d97) (w 0x42c81b4b318912 0x12b42bc805101ee 0x1f943ee833b0646 0x20043a0873512ea)) (q (w 0x122458888050ff2 0xe325bdc3110bca 0x400c256895d1ee6 0x18bc53d438d8672) (w 0x1f741c64b9996f6 0x20043a0873512ea 0xc4424488050ff2 0x198c5cc83bf0cf2))) (q (q (w 0x39921c6c5e516f6 0x201439a832301d6 0x179436588731622 0x2e6601783110912) (w 0x39945f2c0eb11f5 0x28e41c68139183f 0x1b2c43988f10aaa 0x3086244802f0bca)) (q (w 0x26c2630cb0f005d 0x2cc4610c02f1842 0x409a598c9491262 0x13942aa8fe91c02) (w 0x3fa40c7813916f6 0x318c2728555005e 0xbc24485e50d96 0x1997))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,954862087519273109),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(23,6235476935654773530676),(26,7969880750134456926341),(28,4665409825786960047547857780129925),(41,84929621543246900267909127),(43,127558852092039),(45,8191210140627507470471),(47,76774980796214072717869191),(53,10330320810210796642311),(77,30528513261074680861827077),(79,250089580634926449253391958033),(90,1117016417613070540),(91,66800826099900788803485832),(111,1531270604228059155),(112,130869245464505973024653331),(118,14942159953224739758086),(131,38387232159450403762200638),(134,68010157747885589478375558),(153,13208364209366676987945),(155,8523422683936004055175),(164,31240779577655693579139149103243956897457499209749),(165,51509329287318229683920247373133037572),(173,7010591510957722378375),(183,9150287705670396035094),(186,1121523314164293729),(208,999920078253432979),(210,549711271537550547573542109319),(233,4685909891720541347860),(263,28317776298909169624835092882556359134184931999748),(264,520002970203373528736757681221962320642054),(265,1040435979876753577),(266,222108194734179),(277,1117016417478754461),(278,14315123785353289572356),(285,1026919682631049348),(295,262460819745340580137078677510),(296,1459221259950268420),(297,10847144912192706764806),(299,26297272892436123134140436),(307,819750800968704134),(308,1035923583082487942),(309,1035927981531652230),(311,886398317425758372751909134373),(318,1121523314164293758),(321,1148554259522642124),(329,1806001728584532012),(335,1153058409375269017),(336,102266259734690),(343,15975366782983526973452),(349,170977615298580),(351,67103500276666613709832339),(352,138554371571901),(353,633901773084911518938060529812),(358,886461786031288140784453672992),(363,130870278536229392593764366),(369,14130701413602044977190),(371,67103352950413652806238343),(373,16040902799),(380,10920940921525658525704),(381,15089914065744040411177),(382,175924880547857),(399,16020111946448388237721612),(406,136349710737540),(407,26297272829385728552280084),(415,257522661221316971963724513287),(423,101717107875892),(429,6383334645811997974663),(435,1116994424628510761),(438,124833028297934009629335590),(440,123709689569415),(441,9187307307807158878344),(442,2109625644049759195788039638269977),(443,1139514621251829917),(445,107598235332395619655786537),(446,138551150149807),(447,1135011021691650204),(454,170158797841034073552142437127658133692438),(455,4686036004055785652256),(456,38085074311363111413989420),(457,105015642824869),(458,1148522920622260386),(466,2287634982310930284564),(475,224307217989731),(476,887298196832829572),(477,896305396087570564),(481,1459212463857246212),(482,1468220762757849094),(490,1026937276964839556),(495,1468229558850871302),(496,13503584176538181550126),(506,1035945575865442438),(525,15053020595190753755202),(527,923326993851793540),(528,1135030266232471708),(529,932334193106534532),(531,986377388634980484),(532,76171071275208273185276037),(539,15680218895398507937804),(543,4612154448319676563533),(544,125359158239381),(549,1657384043480211504),(554,128452427041132916653998094),(562,9408839390521353044118),(592,1121500773102297223),(601,1013430876867526816),(607,999917878961684615),(609,1013431976379195542),(630,1531276106215890964),(631,9150657044827889516646),(633,15237560095721782919194),(636,9445746396066468855963),(652,193520556818461),(654,9445746397715736682656),(663,311992929976338370547801489474),(681,9371954918370892693659),(701,756685010740740136),(710,1148539964663251119),(714,13134644787616005259300),(723,136901949841561),(736,1121527164602982497),(738,9371986446864738533545),(751,76171071437359852419358856),(752,139654017376430),(762,13429788191944442740780),(764,138554371768492),(765,8301863588420205617300),(766,76170886956408317247062180),(774,140204377366732),(775,250089580634885929502739955717),(776,140202229817479),(780,139654017630382),(781,131407076245678),(782,139654017433774),(785,60148745390680774917136406),(797,1909593318791725106),(809,4685909891720541290516),(810,13134568226422339821604),(821,8377615646859404097766704512614444),(822,14757962780698666025018),(827,1711436586065633357),(832,1153061707843379407),(840,126035128930338204432113684),(843,349852647469084756942244755539606044311697),(857,1751936540138848260),(858,136897519493157),(859,1769950938648330244),(860,1787965337157812228),(861,139654687866980),(862,1751958533056086060),(863,1823994134176776196),(864,3318039),(865,1842008532686258180),(866,15385071003414905397316),(867,229256563433492),(868,3449113),(869,4612172453921891459101),(870,1445714860993806384),(871,1769972931565568044),(872,118761685434463),(873,19948161548430509430849540),(875,3318025),(876,3350793),(878,3318029),(879,15089778950056423038980),(880,15680218877804174147596),(883,140754602958911),(884,3514653),(887,1445673074249859080),(888,10367538570177045364744),(889,3514649),(890,3547417),(892,3416349),(893,25692699239101327122530316),(894,2072660),(895,3547421),(896,8302034753243592204433),(897,1720550988039798831),(898,6247229765881803170348101124898822),(899,1117005970977038491),(901,3252519),(905,163283986939936),(906,881506399244266231986032812052),(907,3547433),(908,14352044320389790793794),(909,14499618272979467206722),(910,1783483730447679532),(911,14794766178158820032578),(912,1819512527466643500),(913,1842030525603495980),(914,14942340130748496445506),(915,1026900988382969956),(916,1878068121400131634),(918,75263934161626724898889780),(919,20737663084),(922,3547445),(923,563017029469773844),(925,3449143),(928,3547447),(930,25703202848),(931,954843394345042004),(937,3547457),(938,3187015),(940,262473514794756239832709087236),(941,1824012829767278596),(943,3252551),(945,3252585),(946,3318087),(948,1896082519909613618),(949,1945622115810689074),(950,14610298737421724516418),(951,3318111),(952,1134987379439861884),(953,1143994578694602878),(954,963850593599782998),(955,819735405523927094),(960,22884515872),(961,7674552683927042113669),(963,7969822202790015082644),(965,2810153),(967,103370500236976676494098519),(969,9445746396616225038496),(971,1035908187637710950),(972,13134550210374361784388),(973,684627416702812184),(974,1008886589873487968),(979,38388006945228844958466096),(980,810728206269186100),(982,657604719426961424),(983,4612176960270029594628),(985,202866405654608),(986,3449189),(987,3481957),(990,2941225),(992,3449191),(993,3481959),(997,107598382910851808959569961),(1001,15385052987364913618985),(1005,33249445004553216239992870),(1006,3481969),(1007,6247244621162274576897000062631940),(1008,1337624618357661737),(1010,1860053722890649650),(1011,6247244621162274576897001472032774),(1012,136354073264332),(1013,176480005300244),(1014,4612068853535994019869),(1015,1116993323170717828),(1016,68726255165481),(1017,1544768760739938326),(1018,4686035996358532849689),(1019,4381456090730783379424932338384948),(1021,154484940881940),(1022,70126110225840184721842312),(1027,3137893),(1028,7859069664260307075112),(1036,1035926878865449012),(1040,38386863152510234679238678),(1046,27649876076),(1051,1157562006184059030),(1056,12618144956902162448454),(1057,6752319063033396625460),(1064,1040433780048076967),(1068,1071984270166646953),(1073,11400574283493642354724),(1080,115154243088435586265817129),(1085,9445854489604955504793),(1087,1720444882952609847),(1089,238718271262851104),(1090,1747442840008957956),(1091,3136315816840482029588),(1094,9445881507354093748384),(1096,7674633757517434462344),(1098,27985420396),(1102,8388976672),(1109,4686036001304925888565),(1115,68726255067168),(1122,1720480069539831911),(1126,114861087508179586827198500),(1137,9445872500154973225117),(1139,140754602877118),(1140,262468981064678267941168398340),(1142,3136252754899148914708),(1143,3984965147613991403552),(1145,136349240836228),(1147,1878047778421514260),(1149,68725181423636),(1155,186922815889476),(1163,981902380337037398),(1169,1008926177124515936),(1175,197370861035621),(1183,17614319690372888063741565640026431525),(1185,53332622573600),(1187,1144034165945630846),(1191,12618036870511105556559),(1192,27985420410),(1193,15237573608719084118071),(1194,2892057),(1195,828761848849604741),(1196,6936804533563372576901),(1197,14093884498192760496190),(1198,1540282755446382614),(1199,8818579617206003564698),(1200,1878069770868924493),(1201,1720444882952806462),(1202,4564057206446336809721012212007047),(1203,8523332619641111781512),(1204,38388006954236044078727216),(1205,3416421),(1206,33249445004552116728627268),(1207,1387155418031472665),(1208,1387155418165714969),(1209,1148536666665377990),(1210,3383639),(1211,3383607),(1212,18740379517029239962648584),(1213,25691961310803128658108438),(1214,3416445),(1215,563009333559427104),(1216,4612235516962065334352),(1217,4612235516962065334304),(1218,131401304367238),(1219,140204444410009),(1220,10330568524683647590420),(1221,1720444884832018494),(1222,28412966877236173258014740),(1223,172883715272957966974168034506966216900614),(1224,38387896242240905932324934),(1225,1540282755446104086),(1226,186922815889428),(1227,122060287959193),(1228,3383679),(1229,3137917),(1230,6936791011218812985484),(1231,954847243776589908),(1232,123709488226454),(1233,10330559503190271901704),(1234,3121521),(1235,4612235518062315241552),(1236,1387137825643929625),(1237,1387154318519672857),(1238,9150598471642508402841),(1239,12080611380),(1240,1116976278860898357),(1241,1482876),(1242,8302007711854148894856),(1243,13208364209916567396422),(1244,119309091897396),(1245,14563876948),(1246,14563311640),(1247,14563876960),(1248,14563409944),(1249,188571949088788),(1250,3121473),(1251,311992929939422362203222278210),(1252,3579091736499086557206),(1253,4686022494356415168544),(1254,101716973527080),(1255,3121461),(1256,119307280056406),(1257,2941271),(1258,2287643989510319243286),(1259,1148519072331514006),(1260,1153058408301527209),(1261,140200082071702),(1262,3416405),(1263,56825896815999337094086789),(1264,563017030140936224),(1265,3579091736498885148704),(1266,1044962120432017577),(1267,1044962121572868265),(1268,5608269612852319682584),(1269,3514721),(1270,2892097),(1271,1445708813008764960),(1272,2629941),(1273,127008090284182),(1274,3449173),(1275,123709555400854),(1276,28723617914),(1277,628929156780395609567706202208),(1278,101715093651496),(1279,2150190453584585897409895756611588),(1280,1720444884831944759),(1281,3137857),(1282,4612235518061979672614),(1283,19949268380100378662846468),(1284,2629943),(1285,7010469897823791005838),(1286,119309092462644),(1287,990910679573176468),(1288,8191061518541202309262),(1289,1860020734655873062),(1290,11363577185613537116185),(1291,945882303675396962261567692846),(1292,6198795141428650868776),(1293,1724939137671037008),(1294,16711122996),(1295,1116976830227316788),(1296,262470492037476332793191841836),(1297,968383332164452484),(1298,1153058408905506985),(1299,101167351906367),(1300,140204444598497),(1301,8264848494286016135264),(1302,1657456061760471088),(1303,140202229817497),(1304,7969700589106596216967),(1305,1044953874564694152),(1306,8560118013149324714119),(1307,3416373),(1308,101716168220726),(1309,9187311807007665078312),(1310,1955580069388444942356),(1311,2793781),(1312,6789226070776395014292),(1313,25692699239112873404039188),(1314,25692699239113973116993556),(1315,14563876950),(1316,32644834507279763442909252),(1317,257522057164249056065618214932),(1318,29319661241973535297241117),(1319,1026904286313685016),(1320,20737032224),(1321,3579051200253008281620),(1322,3514709),(1323,1044936279962443912),(1324,68010047053911997807755400),(1325,1013428677844189334),(1326,3383655),(1327,1720444883154198590),(1328,10921224649951651635236),(1329,9445881507353825247385),(1330,8302034753247350726816),(1331,1531271707766267929),(1332,5152187652345000851594696985411638),(1333,1040432681274646678),(1334,209462670016580),(1335,84122774044758),(1336,69521204589656107308613785),(1337,175926021455889),(1338,563017029335293981),(1339,3210012722242485747737),(1340,4612235516959112183828),(1341,563007134804754500),(1342,20737663098),(1343,454892702174281748),(1344,25502392421),(1345,972894631258988692),(1346,176475173437460),(1347,972861642219094161),(1348,113260906021007),(1349,21475172384),(1350,139654687866964),(1351,1715941285405900855),(1352,3121463),(1353,572025875844186150),(1354,1873552973880434726),(1355,1121498015665127448),(1356,1396185707164614694),(1357,53331683049504),(1358,15385147574503101579341),(1359,69827377479712),(1360,2531625),(1361,454892702778335270),(1362,65288783422205409042309253),(1363,628941247698974383220416757902),(1364,169330361147412),(1365,3449175),(1366,1387164214124494889),(1367,1400689311288770615),(1368,38387896201690914952200230),(1369,139102919516317),(1370,421967749342159458715783104809592705564676),(1371,572025879065829414),(1372,3449129),(1373,31240779577655527425639675988981227375052806209540),(1374,1153058409375260825),(1375,169328482099236),(1376,14647012062339038109700),(1377,1441221703438303264),(1378,886458763938104537795170590758),(1379,1396149973036736550),(1380,62871706505693199774892168),(1381,4686022487209387999264),(1382,76774980719648480066453646),(1383,210562987049040),(1384,3121495),(1385,3514711),(1386,2810167),(1387,272378244514577812723161440294),(1388,10920927384338698674214),(1389,4686035998007800537158),(1390,562996686222671901),(1391,1396185707164639270),(1392,136899399221272),(1393,1531270608053510173),(1394,25502408829),(1395,267426484283635801780595769380),(1396,1400666217047826457),(1397,53332622688288),(1398,1540282755446382662),(1399,187473242865696),(1400,563017030140674077),(1401,279252317310844960),(1402,279252317310812180),(1403,76472122102460217629556876),(1404,216190375977730068),(1405,4685909891720340357152),(1406,136903559659604),(1407,176480005865580),(1408,563017030878756896),(1409,1544764912113598486),(1410,175925081907225),(1411,208915598884909),(1412,1711436586065715249),(1413,120411020517526),(1414,1585320401456799761),(1415,68725181423641),(1416,208915598884965),(1417,810733705034899477),(1418,136901278072884),(1419,3121493),(1420,1711554783766814740),(1421,169882935795732),(1422,231452902572052),(1423,13208440770560342286377),(1424,38387453524886736060530736),(1425,186922681393172),(1426,235303877951589),(1427,6641584539998018142233),(1428,8191210155471317213334),(1429,68725181407252),(1430,4612235516961259929620),(1431,1855551773201834004),(1432,5111781307296780009484707668090965),(1433,114861087508179586827198532),(1434,851279847053607069),(1435,21542969452),(1436,229256563695684),(1437,1589831148581290032),(1438,486445940870479889),(1439,53330474958865),(1440,140202498285725),(1441,2531609),(1442,1333121018595975206),(1443,11363577184513824161817),(1444,1860056471401062438),(1445,104466222637213),(1446,1121500773102297238),(1447,1441185968773398545),(1448,229253879316500),(1449,27917680672),(1450,1135032458745290793),(1451,2810165),(1452,26297272838392927807021076),(1453,3481897),(1454,140203706269879),(1455,1585320401456832537),(1456,26297162157928486757777430),(1457,1121489226485145748),(1458,10330415389651463372805),(1459,1148554806459539606),(1460,7674638264415596716168),(1461,3136315805293932101652),(1462,140203706245310),(1463,1720444885033271351),(1464,136903559774294),(1465,6789163015433339715732),(1466,12618144956902162473030),(1467,1396146124611698710),(1468,1878069769794920477),(1469,20771662145633012776334384528580059158),(1470,1044953873960206417),(1471,229251731570708),(1472,1396161517908705302),(1473,14093884498192760496183),(1474,1540278906014556182),(1475,1445673074249875464),(1476,216190375977730056),(1477,69827377422368),(1478,136903425556564),(1479,255044968012293734397450125334),(1480,1720444884832018526),(1481,9371909852130196578344),(1482,86321730322579),(1483,117110270566547),(1484,22655784442520134493905287926439164759760700088375),(1485,235303877386260),(1486,176478126473248),(1487,66497856833787026402869393),(1488,1044953866242154565),(1489,1121489226686472340),(1490,7969822190145430036613),(1491,1134986279256465449),(1492,999887088206897294),(1493,175924612169745),(1494,9187334333802767368244),(1495,140200082071705),(1496,9187307303958264094870),(1497,1013430327178879174),(1498,423386199433068564),(1499,140754602959038),(1500,572025877857714196),(1501,257522661627167870579594543126),(1502,4686035992510107721753),(1503,109413756493959),(1504,42540407589477549259031706479166587036),(1505,15053020599039849799746),(1506,108211478896886720403791879),(1507,77379554476576516559077533),(1508,13577299091390624038989),(1509,1607845547359404080),(1510,945894393560854487196821405758),(1511,9445872500154570481824),(1512,9445746394417134698656),(1513,3136315825087020679188),(1514,7969822190145161576581),(1515,127558852329543),(1516,127558851551271),(1517,127005942538415),(1518,846777897163235461),(1519,1035944471051493460),(1520,186926976639058),(1521,6198808617041080418325),(1522,81922005573685),(1523,828762946817564807),(1524,1040432681274491015),(1525,62870525954606528277364872),(1526,8191210148874247389329),(1527,9150521906049991196817),(1528,131403989049519),(1529,7748497031952146794153034841309236),(1530,4685968442362444513312),(1531,13208364209916567396390),(1532,1148541614534877334),(1533,7748766889280406320438367570681950),(1534,13577375654783514107952),(1535,101167352037439),(1536,8191183131675536392342),(1537,9408668240540165488790),(1538,97318457376933),(1539,1071978770998018193),(1540,127008022667411),(1541,202868284932197),(1542,563005482919526417),(1543,1720444885033402430),(1544,846816276540187612969203023894),(1545,93701196901639459355156502),(1546,9445881505701738938530),(1547,140200014946457),(1548,10330320812410021150725),(1549,136348636086288),(1550,6896232216620433909786073026838532),(1551,557124100587266614146785517621),(1552,41210631869582109949496283964809863253),(1553,202317321011248),(1554,118207835963539),(1555,118209647976595),(1556,1396163717401862163),(1557,1396149973036507155),(1558,136354743525417),(1559,1585336894333083680),(1560,275401534672840234668051076287312601763432940566102040),(1561,140202229817542),(1562,108202698242201285109932073),(1563,108202698242202934377373737),(1564,140202229817551),(1565,136354408882380),(1566,1612358492500041798),(1567,1396183508611162150),(1568,11437229051169969717255),(1569,1004420928631717972),(1570,7674638256169058181253),(1571,65893984233300869403254917),(1572,571997214891512016748615368839),(1573,193520556679200),(1574,122060287959175),(1575,25503432811),(1576,208915733127269),(1577,14020660528483910279252),(1578,1878069771070382116),(1579,25502392427),(1580,972895730905170070),(1581,25502392379),(1582,1026920227352682521),(1583,136353871487108),(1584,51081728042175250964324377),(1585,67),(1586,127008492945623),(1587,122060220833942),(1588,140754602934455),(1589,1603340298196131876),(1590,15385147564608570695757),(1591,114861087508177387602452557),(1592,13208337187768711176199),(1593,10330559504839539302405),(1594,10330559509787811454981),(1595,886471457437845056170932953120),(1596,1135029716073300092),(1597,13134568226422474448964),(1598,210015244607582),(1599,12147720276),(1600,1026940575633997924),(1601,1711543788650209312),(1602,9408974521052444737726),(1603,89464348029139843910148101),(1604,127008023158934),(1605,1391629878721429524),(1606,257506036793989633953746812936),(1607,118210252169382),(1608,972895727079120967),(1609,210015244632123),(1610,104465886789671),(1611,8043748802220791185540),(1612,14021056788617746849869),(1613,140754603065407),(1614,1819512527466668073),(1615,186923084324932),(1616,279240770760917012),(1617,1139547059999326365),(1618,15975263196342934249477),(1619,1950076232515371016),(1620,136354073264205),(1621,37783433336941040001228877),(1622,127008492937429),(1623,7261652348774667755357265938145318),(1624,8560329700476840444040),(1625,107598382910851808959504425),(1626,572025878663118880),(1627,2941239),(1628,563017030878871584),(1629,122408425186410819356295234),(1630,119688342092277903713206338),(1631,269902968825080357342314709038),(1632,140202162454711),(1633,13577366645385034596400),(1634,1585320400316006417),(1635,29319919473846178935898120),(1636,15385147564608570695748),(1637,22747128315272916458445070828079024803183011225685),(1638,279253416822571030),(1639,562984041973022742),(1640,8560262142083711697029),(1641,1044953874564259973),(1642,208915598770267),(1643,8560262142083242008711),(1644,70126110225840184721735812),(1645,8560329690579020873862),(1646,120411020517574),(1647,70126110225840185393381574),(1648,238047824592916),(1649,3579091735399373209620),(1650,131407076245695),(1651,1153061707776245966),(1652,972890232742617221),(1653,99516339634323),(1654,229253879316548),(1655,563017030409109552),(1656,999917878961954951),(1657,7674638264415596716172),(1659,1468220762757849127),(1660,4219201763848670492047683966058632),(1661,1396146124410445846),(1662,1396172513025081391),(1663,11437445226701466550279),(1664,3456759802610970293228846808983953707041439748),(1665,13208337187768711651407),(1666,7674638256168252850309),(1668,1148538315999994054),(1669,1531279404347629573),(1670,1148554810150944999),(1671,1153045214162182304),(1672,4686036001857165107280),(1673,68010157747887788702957702),(1674,1724945734069534770),(1675,572025879065509936),(1676,210564866326629),(1677,1035950524204638342),(1678,7969822201690503454853),(1679,756688860172288040),(1680,4685909891720541560854),(1681,15101255833),(1682,3579091736498884837398),(1683,999917878961954969),(1684,25703719034),(1685,25703735421),(1686,69827377741886),(1687,37782510954692559136620573),(1688,65288783476248604302254213),(1689,13577290084191100600337),(1690,7969822190145161461895),(1691,972878684850626695),(1692,1720444883556876350),(1693,534845714237464599089913167912),(1694,4058752123909030936608),(1695,7969822190145161560199),(1696,4612122919274128080918),(1697,30225949706249592599789572),(1698,563009333559033873),(1699,549707644132965457773498335366),(1700,6198813158030546354216),(1701,1121527164670107745),(1702,6678478045741919027240),(1703,7859128219301800099880),(1704,8486358059002946240680),(1705,272378244514564324466885181462),(1707,9187523510828929777860),(1708,38387896264764402701156432),(1709,1279107508472094740),(1710,1035925232349929606),(1711,1616862093402554430),(1712,1603340847884836900),(1713,436899197472735254),(1714,12617964804669589348377),(1715,169328482099220),(1716,1950076232515371028),(1717,10330415389651731947542),(1718,1261061223655587860),(1719,12655038445049581330454),(1720,115466435870718985784246321),(1721,115466436739914813580197950),(1722,572025876649533493),(1724,170979897286676),(1725,77380661294707545201705110),(1726,15237582615368918777926),(1727,990910679572783237),(1728,8302034753247350358161),(1729,140203303690447),(1730,140202162692249),(1731,17114521753),(1732,9445881514501254799550),(1733,1387155418031472669),(1734,7969822195092963901588),(1735,8560329700476840345736),(1736,13134550210372281212969),(1737,7969714099905612644485),(1738,77379554490087314904318097),(1739,257522057164172478927826354196),(1740,118761685901462),(1741,136904298913942),(1742,6789163013784072249489),(1743,1148557009912316094),(1744,279253416822439958),(1745,193520556703769),(1746,1121523315238346888),(1747,6715303976595386040374),(1748,8302007711855222661255),(1749,1720444884832075831),(1750,9445881507353825247377),(1751,8191327264457945718919),(1752,136903627686038),(1753,1121523315238158504),(1754,122060220711047),(1755,118761685573767),(1756,77379554490089514531528857),(1757,1153061707843354831),(1758,136904701575303),(1759,9445746397716005191837),(1760,1396185707164614678),(1761,1396185707164639254),(1762,1616862088905768998),(1763,169334790332466),(1764,127558852354183),(1765,8301755493232384573575),(1766,15385134050509878386741),(1767,15101255815),(1768,1031445275444158612),(1769,5111724358426682790159972077437052),(1770,1261023840260243476),(1771,8302025743848535875744),(1772,1139534415481462938),(1773,1153061706366836926),(1774,8302034753247350751385),(1775,8302034753247350751389),(1776,8302034751047790600349),(1777,11437553330685045284889),(1778,1657385142991847465),(1779,1062977070777794597),(1780,8560329700476370673800),(1781,175928370511901),(1782,7969961801733610045576),(1783,70126220762173494038659208),(1784,7969822190145161576583),(1785,7969822202790015082631),(1786,68010047175511386971357332),(1787,21475344425),(1788,140200014823574),(1789,1040432130579177622),(1790,140200082071718),(1791,968378385838825625),(1792,8302007711856162185364),(1793,9408654724793481052317),(1794,1148541614467260566),(1795,8523224517305122979973),(1796,84628017489329076144701465),(1797,15237433991081509568537),(1798,981901280825409620),(1799,67964043233924354043150126101660057604),(1800,139654017433777),(1801,1153058408301519017),(1802,4686036005155297280032),(1803,15089819494550180372486),(1804,981897982155882520),(1805,15237433991081979469849),(1806,122060287959187),(1807,6789122479188201341073),(1808,1040457421293019305),(1809,9150292209824074612868),(1810,1878069767647412269),(1811,1468229559052197894),(1812,107599010100151416810545193),(1813,15237573608719688286258),(1814,136901479833663),(1815,828762948092764295),(1816,9187307307807158861977),(1817,6124994650490130194503),(1818,10330361346455935025169),(1819,1153058406153920665),(1820,15089544747482167164932),(1821,1720497661725851751),(1822,14093884498193632993367),(1823,8301796029477522948244),(1824,70124486732196270763475077),(1825,140204444491966),(1826,9445746396616225054880),(1827,15385156568508619440178),(1828,169880251416596),(1829,65288783422205408773832837),(1830,238047824592932),(1831,127008022667414),(1832,1616862093402497118),(1833,77682892722613245707739286),(1834,238047958835236),(1835,886454532439467932373360123940),(1836,14610321265866765189166),(1837,11363649242107861958661),(1838,1148557009174143198),(1839,563005485268729888),(1840,10846928735012546469897),(1841,12617996332616565071891),(1842,8301796027828255506580),(1843,954862087519248519),(1844,6896266878942124295345860362944516),(1845,1396163716931960851),(1846,906265805156997957200971751477),(1847,65289927187903518518485139),(1848,140203236507823),(1849,572025875844210726),(1850,215421516141055859897210675204),(1851,1657381842846081063),(1852,279253417023897622),(1853,571987392802979862),(1854,123709555400851),(1855,1040455223679320279),(1856,1720444884026613847),(1857,8302034716959037333646),(1858,30830486412040401280090116),(1859,2576128491667288936085707345477676),(1860,29058646064),(1861,25568985136),(1862,1387155418434150425),(1863,1013429776952729733),(1864,140204712927415),(1865,267918644895784199447479418080907264428498130846236676),(1866,1121524411662123108),(1867,1116979029519540358),(1868,252559716987521837668862312452),(1869,262463237744553761983627837444),(1870,3136225744847934586905),(1871,19948751844240868136501252),(1872,29319808824936074953621524),(1873,28412966877248818111520788),(1874,262470492037476332790507159556),(1875,7768477347008829157950831796592706),(1876,14906410421715883860000),(1877,999917878961954963),(1878,11363649242107862130708),(1879,8560118009301034123397),(1880,824258249356419222),(1881,1044962121572753543),(1882,163423802254450953630540414980),(1883,119687567288493311217205314),(1884,1121500773102198934),(1885,9408911456361258516642),(1886,120960574496901),(1887,8117540287063663362181),(1888,11437373172956055117849),(1889,262474119257666047147430658054),(1890,7969822190145161552008),(1891,11437445230550093045801),(1892,1720444885033345086),(1893,4686036001307274756144),(1894,309517956961044677848063229998),(1895,3800484172986658979881),(1896,103374594950219900188172295),(1897,55616491367525793297137797),(1898,12617996332616565317651),(1899,4381493223491685054086858595696774),(1900,8302007711856162185352),(1901,1013411083510423705),(1902,1035945575865442455),(1903,8560262142083107987601),(1904,855784546662424742),(1905,101553310987325458780266521),(1906,11437841561061196996633),(1907,29058531360),(1908,8117414157133615939717),(1909,20737146928),(1910,27985436797),(1911,8560257638483614703761),(1912,2150190453584401461496005454520324),(1913,999917878962077879),(1914,100616454529047),(1915,1441205211233648665),(1916,97318457409577),(1917,56826403581735156358489833177929146389),(1918,1652879341253935148),(1919,2251609940426824538008949281472556),(1920,980554900497293905711885549634),(1921,28317776302989068642130713966038496449290116964356),(1922,14093884496543895789647),(1923,2150098843603384418180325745795078),(1924,17613609726801645310645872814238875652),(1925,1657384043480219689),(1926,15089828501747556081668),(1927,208915598770235),(1928,855784546662424726),(1929,1720444885033345118),(1930,21475344429),(1931,175928370511897),(1932,8302034753247149424800),(1933,262470492037476332793191866412),(1934,14647034586384019038212),(1935,9445746397716004733073),(1936,1013431976379195575),(1937,67798092021283112525372815009882153026),(1938,1819524075560099884),(1939,15385147574503235821645),(1940,762603103169222970812420751366),(1941,7969700589106596290695),(1942,9297920205609078169724),(1943,13208422760010325221414),(1944,115465624213968196417077286),(1945,1148518521636069526),(1946,140200014848153),(1947,55616823422432118175875205),(1948,119989097627488584571437060),(1949,96725502829749450922336293),(1950,555397317154975466611347349097239116038148),(1951,13208337187768711503919),(1952,7932928706946014584982),(1953,119989023840511190087385094),(1954,807226369962101599172454383657),(1955,1657381843852976176),(1956,123615875086332472095555588),(1957,1148557008301703358),(1958,12618036865013211381767),(1959,8296352310013454361379438493581316),(1960,77077507516117049029140630),(1961,1531279404348096589),(1962,6125021676485269176348),(1964,846849518089057877544720277510),(1965,17614096554156082120555970151365787652),(1966,1468229559991721990),(1967,8276064949556856459018673599397954),(1968,846840451219166216171825692679),(1969,3689691126247949647876),(1970,6789226076823037657140),(1971,1387164214124421140),(1972,8458775002182810373307018299220034),(1973,1387164214124453908),(1974,140754603008175),(1975,9408875427564239454358),(1976,10920940892388331790341),(1978,1387137825308483604),(1979,25691666153874806527926278),(1980,8276168942867201469388755357417534),(1981,1992356458997280194564),(1982,7305658333200229924999),(1983,1013411083510292628),(1984,8412404431376664789092),(1985,111225160369696796800770087),(1986,1441182120549867543),(1987,208915598770227),(1988,1035923583082487951),(1989,67798091974239577311694488451628417072),(1990,9445872500154972741785),(1991,104465954168995),(1992,12617964804669589348371),(1993,9297848146914723266684),(1994,4624924235346043490447374649688164),(1995,981897982156111924),(1996,855785096552431751),(1997,311992929976338370547667230786),(1998,14905446627756328017964),(1999,981897982156128310),(2000,1013411081497002129),(2001,1135026966690889852),(2002,1135030815786934396),(2003,1144038015041675390),(2004,1035947774888738918),(2005,27985420389),(2006,55617266207344130883035289),(2007,2150175607069896720337864199553028),(2008,68010231742057154660728856),(2009,7969822190145161560087),(2010,69292256571961899991645889225044410374),(2011,981897982156013608),(2012,8032096676863346030010875498766402),(2013,13134568226422474448932),(2014,1148522920823586978),(2015,6715299436706505596949),(2016,6715425574331791884309),(2017,59243416400319521383055493),(2018,12617964804666367746055),(2019,1711537191580508196),(2020,70126110225840185325715588),(2021,53175367061162517051377537936527605766),(2022,140200014823447),(2023,3023169),(2024,8818471509373396263079),(2025,127558852329583),(2026,702640708921819161),(2027,93701196901641104059154454),(2028,13134550211474074664996),(2029,9445746397715736297617),(2030,8818579617206003564694),(2031,1153061708313116847),(2032,9445746397716005126301),(2033,8412399899736201928725),(2034,8412526029114077519893),(2035,8523328114940160647304),(2037,88520953921552),(2038,65288783422205408773832849),(2039,30830486412040402689474564),(2040,756693258352263196),(2041,1013411082570768534),(2042,13577299093589848334373),(2043,344402312522002174164126464620489035808901),(2044,105015642783906),(2045,4503239691822622491080336920985748),(2046,42041298004417267048426539611791171720),(2047,1873531533537984534),(2048,68010268698603397403902087),(2049,1387164214124494893),(2050,3136189716049103593478),(2051,3136266277794537988117),(2052,1819512527466668078),(2053,5192923324204827137579404213092392),(2054,17614319690375003757757909580850020358),(2055,7674633752568625463432),(2056,13577272069241694453807),(2057,139654017171535),(2058,10847144917140509089798),(2059,981897979001675909),(2060,6863013048721104756898),(2061,855785096552456327),(2062,6789163015433339699335),(2063,8301863596116787011719),(2064,1008906931979452512),(2065,15089819494548301324294),(2066,1720444884831682607),(2068,1878056575655624781),(2069,1720444883556876379),(2070,37726193094674034116331834788630563544042649567236),(2071,549700692219197857197966205078),(2072,123707340431513),(2073,13577375654783513657391),(2074,626464157218677832465591206028),(2076,574473093789347045242760929446),(2077,6937351691901245574968838457573383),(2078,3800466176182080241686),(2079,15033172020),(2080,136351724003460),(2081,828762948294164630),(2082,4685909891720541560857),(2083,1015860),(2084,9371990951564951273638),(2085,1116978479696093205),(2086,13208337187768711438383),(2087,1148554809278136489),(2088,75263934134592488791523476),(2089,623991905946860888497117528197),(2090,1139547610023395497),(2091,6641517000300547833908),(2092,1013431426018943123),(2095,4612154448319676563524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332a67ac2f72065 0x27ea5f2c02f17ca 0x824534838d0272 0x19842f286cb10ee) (w 0xbc2448c6317ca 0x4dc61849fb8aaa 0x35841de884d14d6 0x25d42f284890b2a)) (q (w 0x1f743ff87b50ff2 0x215c3308b111002 0x27942bc884c8b2b 0xf5c2ca831d0fca) (w 0x12245bd84ad107e 0x318c3fc89750636 0x165608185d31622 0x29ac0278c3d1099))) (q (q (w 0x40c42b883f1eee 0x51c74c4a698272 0xc445f2ca991156 0x215c67a859514d2) (w 0x9b408180f70216 0x297440287410bca 0x318c40087dd0ff2 0x1224596802f1622)) (q (w 0x2c3c42b45958bca 0x1a9c4fd85950cc2 0x2f945bd4595805e 0x3dc0858fc10622) (w 0x1d04631831b04da 0x20043ee8cf5100a 0x179401786611622 0xe32534c02f11f6)))) (q (q (q (w 0x29a446f88570286 0x16541ab836118c6 0x16563538555005e 0x374a5bdcedb11b9) (w 0x3a625f2c2031c96 0xe9c02682c90782 0xce4614898b0936 0x266452a874b1532)) (q (w 0x1cac3998a3712ee 0xe245f280eb0646 0x9b42448b7b0622 0x2dee272894d11ea) (w 0x3a6a665c3d70951 0x13416483c105fe 0xce4614849b074e 0x25dc52a874b1532))) (q (q (w 0xc8c3958733146e 0x23741c48be501d6 0x2dec31986691db6 0x253447a802f0912) (w 0x5547c94a9989ca 0x27945ed904896f7 0x1e347a64be584ba 0x40c24488f7131e)) (q (w 0x104c22b83f49a0f 0x341c1de8d55881e 0x1dc40478be51272 0x23d4252816102ce) (w 0xb8c4c54d07929a 0x20dc1a58381047a 0x4e468342e38c02 0x13845f2893905c6))))) (q (q (q (q (w 0x1a9c017894d0ba6 0x2f96724832285c7 0x40c24482e30c66 0x165454c8855005e) (w 0x16ba171cb310d4e 0x3c3420d4d078bfe 0x374e51b89709aef 0x2ba61c48ae91d81)) (q (w 0x2a6442a82e311ba 0x1a9c2ca894d005e 0x2ba442a42e39662 0xb8c1ab836111ba) (w 0x1a9c0178595129a 0x54439342e39662 0x82455290511a7e 0x4247f2886b09ca))) (q (q (w 0x2ee22cac31b01d6 0xc546704a998912 0x2c3c4254ae98f12 0x24d42ca8a989773) (w 0x3e022cac02f0d4e 0x414480e84e5154a 0x392e0ff80eb1fca 0x26643a588051ae5)) (q (w 0xc8c3958a370e6a 0xe2453a886b1c96 0xc6c2ca88d50622 0x1a9c49a8661005e) (w 0xe246bc8ec08b2b 0x23547f2884b14eb 0x24d42ca835706c2 0xbc18d82e31266)))) (q (q (q (w 0x21da171cb310d4e 0x3ac0848ba30412 0x2cc603187708b2b 0x165a725c6830d55) (w 0x3d362e8823707a2 0x252c5d78c6110a5 0x1fa2725c9491c96 0xd544d84f5788fe)) (q (w 0x392e01789491c96 0x83a7b9ca371f69 0xce41908c5b070e 0x1d0439a897d1c4a) (w 0x3e4e18887950f1a 0x3f2e3a987351f95 0x1e543c687351f69 0x8545e28e169f6b))) (q (q (w 0x1f0c56987250646 0x28dc7b487291e4e 0x1cf439f852d0a56 0xe2419c88210e72) (w 0x85618884890cc2 0x8dc1e884291e99 0x25c7b4c32d0853 0x3fa6075810310a6)) (q (w 0x3e6e2568f9b12b9 0x25240178fe911f5 0x307c4394fe985c6 0x409e1888c1f95ba) (w 0x40ce3998a551329 0x409c429810312e2 0x252472588db1fd2 0x1bb40bd4e4b805e)))))) (q (q (q (q (q (w 0x385c1db876a9fd3 0xe2445581471f96 0x122407b8fc10622 0x409e3308c630636) (w 0x2014409874b1ae5 0x5141918fcb146e 0x19841888389028e 0x392c31f82e29ae7)) (q (w 0x392e552877085c7 0x3ac0848e6510e5 0x67c80088f29ccb 0x394101811d0362) (w 0x6c60aa8da681cb 0x369e0aa814f0ee5 0xc84800c58b0cf1 0xc4451b897d1672))) (q (q (w 0xcec2268feea06f 0x3fbe24484ad12ba 0x257282dc2e30d61 0x2b462938ae515a2) (w 0xe36469838d123d 0x217a82ec0eb16c5 0xc447f7506196c6 0x1ae41ee906120c7)) (q (w 0x126475b80eb01ee 0x25d44fa84ad12ba 0x20143fc87ff0e82 0x417c36586790782) (w 0xbc631843f0bca 0x417443550618912 0x23541888add11f6 0xbc09c906120bb)))) (q (q (q (w 0xb8c09c8157071a 0xe36631802f20b6 0x13c3ff8f771639 0x2c762448adb15ca) (w 0x1ca419085830ce5 0x2c722c1ca3712fa 0x149c5688ae5151e 0x418617186ac951f)) (q (w 0x2cf2832c36113b5 0x139c6c64b3d83f2 0x1ffc4fa849901d6 0xd8424485e50cf2) (w 0x4184832802f20ba 0x21221c6d05b071a 0xe3401782e3161e 0x14840a4884c9b1b))) (q (q (w 0x12b44ae84991862 0x20044ba89f50fba 0x19e41de87f90ffe 0x4e40b385e520be) (w 0x122421f802f161e 0x2b420a4c3570666 0x86c6b04b1d963a 0x29ac146884d1863)) (q (w 0x174c3da80950616 0x19e459e87ff102a 0x2c7442b8c030bca 0x20e419983570292) (w 0x3c020a4c02f161e 0x51c70b86b91786 0x1f943318e9320c6 0x1fe439a83210b0a))))) (q (q (q (q (w 0x179482f8679100a 0x1e843df80f70216 0x40dc47d87390f1a 0x318c0a4883f0622) (w 0x122421f802f161e 0xe346c68b0f1096 0x2ec20a4d05b005e 0x4240e9438d83f6)) (q (w 0x115c01a841283a7 0x1ff45df83f51f92 0x174c27380970322 0x1294249815714d6) (w 0x2cc2601d05b06c2 0x2d8c07187fd023a 0x363604b84e70ba6 0x28fe5718a3f1b15))) (q (q (w 0x124c6c64f018622 0xbc46e8f0110ea 0x3c0443a838d0912 0xbc2448c0311ba) (w 0xe3682d83610292 0x1224081813916d5 0xe3442a81f7005e 0x300e1718149124e)) (q (w 0xd5c60189db20c1 0x3dac5104c03a0b6 0x36361c18387146e 0x300c46e814316d5) (w 0x7dc01784890206 0x524493838d10aa 0x52682d863f05c6 0x9aa171c1fb1e6d)))) (q (q (q (w 0xa34144826b85b2 0xcec2f58f82871b 0x1ce43ec8bc30836 0x9b41ee8f731c2e) (w 0x300e01780f70622 0x2ce47c1c7af0cf1 0x3dc831873912fa 0x148429288fb0216)) (q (w 0x1484601505b92ba 0x12247c984ad12ba 0xbc47d810b01ee 0x295433189f89807) (w 0x51c70b8e691786 0x1224238846b1806 0xbc47d810b01ee 0x27242928c0293f3))) (q (q (w 0x20141d18fca9393 0x3adc2f586790c5a 0x1e843ec85610ab2 0x27240a38f730d72) (w 0x42c07b831104da 0x27264fc802f11f6 0x102a4fcc72f1b15 0x17fc4d34c0388c2)) (q (w 0x172c4b385ab08d2 0x12b42bc83d7126e 0x2c443fc89750fca 0x25d47f747e58bca) (w 0xc4440287f90e82 0x259e2f2867901ee 0x3dc4b3902d1059 0x20b6244843f0bca))))))) (q (q (q (q (q (q (w 0x163c1138cfb1441 0x1e1429289770f6e 0x20b424c8bb5165e 0x1f9431786630cca) (w 0x179482f843f077a 0xbc18888f10912 0x1f96244905f0782 0x198471e861f1659)) (q (w 0x26643d085590912 0x122424c877f13ba 0x11d42b0482d8a4e 0x2fea597c1f512cf) (w 0x1e4456987c31022 0xd5476d89249023 0xce42c1873899f7 0xc443308489042a))) (q (q (w 0x2e646b942158712 0x236c10a81391cca 0x23c4136866119f6 0x160e492802f1292) (w 0x214c2c18f351295 0x30847b489308b07 0x21cc4d680970302 0x25242c188db1e02)) (q (w 0x214c4928489005e 0x2ca61cb8b28935b 0x236c18889ad183d 0xbc4a489250b06) (w 0x1f94498458390a6 0x236c47d80eb0852 0xbc09c8157065a 0x2e0a214c0971292)))) (q (q (q (w 0x252a4d6cae51336 0x16147154a8f951e 0x1cd42ac83211786 0x1ae440287f91d6e) (w 0x1e840a386791c2e 0x1f9421f85e520be 0xc444788489206e 0xbc47d810b01ee)) (q (w 0x3dc7c9905a8fcb 0x15625ccc8fb0216 0x39b47914c1f9eb2 0x307c29285211d6e) (w 0x1e843ec87670faa 0x3dcc70b86b90e72 0x27245cc81471f6a 0x23ec07b810b0fca))) (q (q (w 0x1a0c79988db0622 0x160c04b8429151e 0x23c4136848910a6 0xd32214c02f1292) (w 0x9742e285838732 0x10a463089488b8b 0x1f9629a87e88853 0x524547c3571449)) (q (w 0x143c70c4c218852 0x3cd651b8d8a99f7 0x24d446a88ab1d29 0x139432f85cf13f6) (w 0x10a40a4802f06c2 0x85453490268b9f 0xbc1368857107e 0x318c2e749fb98c6))))) (q (q (q (q (w 0x8545348d728b9f 0x173c42b883f13f6 0x856631802f04da 0x5242e7c3611449) (w 0x11fc7d849fb8852 0x7fc68785750ae2 0x20d42aa89c10a86 0xbc0a484891e02)) (q (w 0x35ce4e0857094d3 0x8544fd8a69107d 0x173c42a42159842 0x8562148149042a) (w 0x173e4bb8ee5176d 0x6fa4fdc5431b7d 0x18fc46a4a69833e 0x36fe63082149843))) (q (q (w 0x7cc28f8fdb1061 0xe244bd882103ce 0x173c3954e958286 0x138474a894d12e2) (w 0x8546df8a8f11ba 0x8562148149005e 0x2fda2e7c39d0b4d 0x17fc11e895d13a6)) (q (w 0x1a6c1a381390a3e 0x274e1ce89db0d3a 0x274c1a3825d1099 0x270458e8857073a) (w 0x52401789d91c6e 0x2a3e21483570666 0xd5c5478e371095 0x31840a484290c7e)))) (q (q (q (w 0x2c761b08e36951f 0x19e47498e2b0ff1 0x1e343df80f70216 0x15e421f88fb0bca) (w 0x20fc4268311206e 0x5242448b1d1092 0x31860178c630852 0x1ae43b38eb7183d)) (q (w 0x42c82d81470d86 0x23ec3c687a101ee 0x212441f9037087e 0x12246308599163a) (w 0xbc63184290292 0x318658e8848887f 0x308458e89c91099 0x318c214814918c2))) (q (q (w 0x3c8c75b49c9887e 0x1e843ec8c1f0a42 0x1b0c35c8f730ece 0x17fc5cc81471f6a) (w 0x42c58e884b0b82 0x308418888fb01ee 0x10fc4e4859918c2 0x10a40a4826d0912)) (q (w 0xbc587802f18c6 0x215221fca8f042a 0x10fc2148149163a 0x12242938ce28b83) (w 0x27260fb802f0206 0x85449389d3129a 0x10fc0a483570b82 0xe4c14549d38852)))))) (q (q (q (q (q (w 0x27941a383fb1bde 0x384c4e9893904ba 0x10fc2e9814906ae 0x14846c641498852) (w 0x25ec37683bf089a 0x38241978b591d46 0x23d40a488dd0286 0x17040fb802f0206)) (q (w 0x52610a843f124e 0x52410ac63f1265 0xa2a0a4c429087e 0xcbe12e89e507f6) (w 0xe4e1ee83d91d49 0x842214c3d71a0d 0x3cd439c443f8e12 0x47419c88730b83))) (q (q (w 0x3fcc2fd8139065a 0x236c18883890406 0x23ca4bdc02f1db6 0x2dcc79b8111146a) (w 0x1aba4e9c15703f6 0x3a4a4bdc97b0d06 0x2aac3e08e5b0cce 0x203439a90290e52)) (q (w 0x122469c88131016 0x5142bc83110a4e 0x11d431546538ca6 0x17fc2ce84ee946b) (w 0x13be347823d07ae 0xe0c19f8e170645 0x1ca420d871f0cda 0x19bc2448a372052)))) (q (q (q (w 0x15e401783110292 0xc1c622882e867f 0x32fc313471f85de 0xcec25683830b3a) (w 0x1e343ec833919fa 0x1494290833f0e72 0x2a3e01783110912 0x1ae427880f701c1)) (q (w 0x934149871d0cda 0x33f419d90030706 0x1d0439a87290672 0x2a3c4ae87950f1a) (w 0x6c5d284050e3e 0x23c4337832d03f6 0x3c0443983110272 0xbc0a4815711b6))) (q (q (w 0x172c49b85790912 0x3fdc2828c4681c3 0xc1c38f882f0902 0xe9a149c88f05de) (w 0x2882278c9770e92 0x39e41c183871ea6 0xc4451b89dd2006 0x1a8465f8a2c8e3f)) (q (w 0xce41c08383070e 0x148438f87390fb2 0x23c4244851f0a4a 0x28b601783111296) (w 0x8f4144821b0641 0x1e543a087350676 0xa4c0708a2d12ba 0xc4419681fb023a))))) (q (q (q (q (w 0x236c78088730272 0x25c244802f02ae 0x191449840e18292 0x3860a480e1151f) (w 0x3845ccc9db1295 0x5244a586a5124a 0xcfc7ff4c2192f6 0x29ca19fc02f0622)) (q (w 0xc445bf4c4583f2 0x2f92630c02f188f 0xc440708b7301d6 0x1a944928c2111b6) (w 0xbc0a4897b1296 0x3c0443981fb0912 0xbc2448c2111b6 0x24c4322814881c3))) (q (q (w 0x386070885292f7 0x352366c6cd074d 0x1f7473b4be5817a 0x2b7c1088e99101e) (w 0x203e35b87090712 0x4e419682931cf5 0x3ac0848e6510e6 0x4032610c203012e)) (q (w 0x36365e98d07877e 0x2b7c19c8c29009a 0x23c42448b510e72 0x14ac29683890622) (w 0x38ae1888bd29b7f 0x12144178307074d 0x1d2c71583bd0826 0x36fc49885d116a2)))) (q (q (q (w 0xbc0a484891842 0x38de4928389012e 0x266435b8d39087d 0x1e243bf82290e82) (w 0x10fe1c4849b148a 0x24dc40785cb16f9 0x202a407c8f104da 0x41c69c841b1c8e)) (q (w 0xf5c5764b7d8af2 0x1cfc3fe8ad31c8f 0x2df449b880f0b96 0xef41df83c10d86) (w 0x1224249857d087e 0xbc18888f104da 0xe244108145028e 0x2b7c2778aec887f))) (q (q (w 0x174439c878d1016 0x38fc21f893116a2 0x38dc41081391cca 0x1a944a583890406) (w 0x52424489251382 0x25c01780e11472 0x2f4654443f90a6 0x77c0f18a21033e)) (q (w 0x13be47883810706 0x71410d867f0589 0xddc15080ab0642 0x1ce449b8a371ce2) (w 0x2ca42778339067e 0xc440fd888f11e2 0x12240178f0110e6 0xbbc29085250a3e)))))))) (q (q (q (q (q (q (q (w 0xc1c41782f705fe 0x3844298a39145a 0x52421f85271296 0xb14149832c858b) (w 0x3c0443981fb012e 0x28e45168489005e 0x149c070814910a6 0x312449b4293887e)) (q (w 0x47427788f3067e 0xa4c0c481810222 0xc1c17f82f7105e 0x25c4788493145a) (w 0x28e4780887303f6 0x122401780e110a6 0x149c29085250a3e 0x18920c0c57d087e))) (q (q (w 0x15e439c87d91cda 0x179c1df8a490d8a 0xa4e3ea8bc30836 0x1b0c162c3c10c1d) (w 0x514149833f9c2e 0xbc2448181028e 0x214c0708a3911e2 0x10fc29385210a4a)) (q (w 0x1e143ee862c8303 0x1c7424b85ef05fe 0x385c35c8bc30836 0x121a277c10b01ee) (w 0x19fc2fb84571fee 0xf447a68413081e 0x25c4478185065a 0x1fa20c2c5d103f6)))) (q (q (q (w 0x6044bd45ef9ff6 0xc2c18482a08303 0x1dfc2ce8d7c8c1f 0x3a9c24b868f0422) (w 0x33b439c467f8912 0x2102407c4890d8b 0x41c7bc821115aa 0x9b4244841b1d4e)) (q (w 0x1fcc4ae4107805e 0x7e44f78c448fe7 0x1a5c7fe870692f7 0x328c0fd8097111e) (w 0x15e4125866a8d2f 0x1e8419b9003183e 0x27743a0873512ea 0x19ae18887890efe))) (q (q (w 0x33e24bdc47512f5 0x11ec05e8b291122 0x25ec41786970aa2 0x25c44787f30272) (w 0x3f4c22a4a2d83f6 0x189a22acbc30526 0x34941d183210b16 0x115420c8c9f07c2)) (q (w 0x14402589370b96 0x1c743e886b9049a 0x400c11e86cf0e46 0x1cd44ee87dd0676) (w 0x1e543c687910e82 0xc44478848912ba 0x1a0c017810b01ee 0x18b2025c3870706))))) (q (q (q (q (w 0x1f745768d611c4e 0x1cac39889750f6e 0x400c11385e905fe 0x385c35c87670e3a) (w 0xe0c1c3804b028e 0x23c40a486af145a 0x3c0443985550622 0x3844298a39087e)) (q (w 0x3dc07581810912 0x842025c02f0216 0x26645ba868f0b3a 0x28b4357421192ea) (w 0x3c0443983110aaa 0x18b222ac0eb0912 0xbfc19082ad1e7a 0x3dc70b86b90e3a))) (q (q (w 0x27743ca87350216 0xab63c887dd0f1a 0x1a4c30a86971a8d 0x24dc2d885ad07ca) (w 0x8f41568043049a 0x25743ca87410676 0xe042e881fb11e2 0x252c0c283870706)) (q (w 0x3ac0c084550712 0x21cc188804b1262 0x12240178a391e02 0x214c070843f0aaa) (w 0x1f7431d459d8292 0x253c22783b70c56 0x12245e1866d09de 0x1470b81490cde)))) (q (q (q (w 0x3dc35c871d05fe 0x301a002c02f0216 0x20bc2ff86970aa2 0xebc31781f90b42) (w 0x1dfc3a98a5d09e6 0x106464f8e850f12 0x24c40758185000a 0x66419a855510e6)) (q (w 0xbfc2448f010dee 0x42c07b86b90e3a 0x51c1568aed07ae 0xe1c1c4894b0b3a) (w 0x12c0a484550706 0xbc4788311087e 0x214c0708a390302 0x11c43d98f8a800b))) (q (q (w 0x146a18415082e 0x385c35c871d05fe 0xe0c1c3859d028e 0x3dc085804b08aa) (w 0x28e44788149005e 0x60421f885301c2 0x2b7c3848210800b 0x1dfc11487410d6e)) (q (w 0x122424d8a450f12 0x34840a281470712 0x61633584988097 0xcdc576823d1c65) (w 0x2e463087390f1a 0x20bc088811d11e6 0x1fcc4bd8a2d0272 0x3c0443980970292)))))) (q (q (q (q (q (w 0x28e401783110912 0x38435780050302 0x66621f855510a6 0x8464ae8c610f19) (w 0x1d2c05181f9075d 0xbfc3988a370dc2 0x1c747b582270bd2 0xf0435986b90db6)) (q (w 0x8440a28e2b077e 0x28e244802f1e02 0x51c4ae8ce10f29 0x6641c183870146) (w 0xbc51c831111e2 0x214c07080050302 0x11ec34b4199887e 0x11a42af81f9105e))) (q (q (w 0xef4207840d0312 0x2bb409c83d717a6 0x25c3c687a112ba 0xc442448f0110e6) (w 0x174462382119472 0x1435781991262 0x28e421f85550302 0x524017885301c2)) (q (w 0xefc1e08f5a800b 0x5e40bd81f317a6 0x3860818b510dda 0x341c0c0c633131d) (w 0x4f46c64199862a 0x9b4244819901c2 0x5ea070c02f0206 0x504376878d1f8a)))) (q (q (q (w 0x23c424480e116a2 0x14b401780050206 0x2494352894b0a56 0x69c0b742ad8292) (w 0x40cc191443f82e2 0x1c1c0ef444f8206 0xf441c08c072082 0x10344c586190792)) (q (w 0x388424289371122 0x7cc03483d7105e 0x26640bc817b095a 0x1e243bf86f512ea) (w 0x12642e881ff1296 0x113c319831111b6 0x40c244843f10e6 0x1a9401780050a3e))) (q (q (w 0xab44988149124a 0x115635f8f24887f 0x14227c44f005d 0x167c5a887be89df) (w 0x18dc2e289370c02 0x50c25388db09de 0x40c244843f0272 0x1a944a5802f000a)) (q (w 0xab44988149124a 0x7dc0818b6a855b 0x13be6258fae887f 0x26dc6fc825d126d) (w 0x17fc4ca877f14ba 0x129c46d839d0d42 0x122421f81390286 0x14017851f0206))))) (q (q (q (q (w 0x10fe15685271296 0x2daa279c14116d5 0x7dc01781030912 0x10422cec2ad000a) (w 0x97430d845b08be 0x276c6fc827f04aa 0x50c46d8b5d0ba2 0x10fc498859d0272)) (q (w 0x155429384e91296 0x1294249851f055a 0x2ed2156c00502e2 0x13a6017843f8206) (w 0xeba0ccc1991b19 0x40c4ca459d85fe 0x94c17b82d68c33 0x2aec3908f2508a2))) (q (q (w 0x2aac3848f6b0952 0x203435b86bf0e6a 0x60434483c11026 0x181c22786330626) (w 0x9b42448199082a 0x4f40a1802f0206 0x1a320ccc4e90282 0x26647b58e5b08aa)) (q (w 0x18643c4877f0e6a 0x199c0a0813d0206 0x2fd47718b2084a7 0x1c8479282f70c12) (w 0x89c2f4886285af 0x1afc3be82d71ed6 0xc4c0c083c11e1a 0x106420b82530c6e)))) (q (q (q (w 0x13a409e81410332 0x60601781030912 0x666002896f005d 0x202a129c1032065) (w 0x24dc5c882d796a2 0x94c0cc86330b8a 0x10fc09c814311b6 0x24c401781030912)) (q (w 0x2494352894b0302 0x23c400282ad0292 0x40c57789948333 0xab4017843f83ee) (w 0x2632002c0050332 0x8246b9419983ee 0x113e43982ad8a22 0x140a4802f0212))) (q (q (w 0x1146492851f10a6 0x1156492903110a5 0x13a64398e491b15 0x115446d8311055a) (w 0x524017848908a2 0x249428f8853000a 0x13fc28687e8855b 0x343c27f87e888a3)) (q (w 0x80c4e08bcf0ae2 0x9341ee8b6088ab 0xe0c1c38e9a8b8b 0x400c8318bc50c77) (w 0x1cd44ba8a5d0672 0x125c3c4877f0e82 0x31a446d831111e2 0x42c07b8489000a))))))) (q (q (q (q (q (q (w 0x184c651466d805e 0x39c41bb86990586 0x3adc35c85c5126e 0x3dc085866d077e) (w 0x15f444788f101d6 0x236c78088730622 0x524293894b18d2 0x1224017851f000a)) (q (w 0xe0415d83388cdb 0x21cc0fd866d0d3a 0x236c18884891e02 0x14293894b18d2) (w 0xa4a336c02f0a3e 0x51c0a2833f11e2 0x252c63488db0cda 0xab429385250a42))) (q (q (w 0x23c401784890a3e 0x3b6a156c853000a 0x1d046e188db1472 0xbc4a5895d0f2a) (w 0xcfc7488148867f 0x19b64928853055a 0x1a3649289c1179d 0x1cd46c58543089d)) (q (w 0x236c188895d0f2a 0x524017833f0cda 0x24941568853000a 0xcfc09c8e64867f) (w 0x113e0178853124a 0x19b668785370fd1 0x80c4e0868d11c6 0x2bb234bc92510a6)))) (q (q (q (w 0x25d44cc86c31ef2 0x2f4c39583bf0782 0x51434b88731b16 0x236c1888389028e) (w 0xbc244894b2062 0x214c00288f10292 0x113c19f8925055a 0x1a5e7488924867f)) (q (w 0x3e32357c149067e 0x236c18884e90a86 0xbc244833f0d5e 0x249442980050292) (w 0x7ec439433f889e 0x13a64a581d3089f 0x23cc09b8811126d 0x2904088811d0fde))) (q (q (w 0x370c46d8a3909d2 0x74c3ca88730e82 0xbc18d894b12ba 0xd5452046af8afa) (w 0x42422746e181d6 0x34ca370c6e1005e 0x1b845da46f7860e 0xddc28a82c28dc3)) (q (w 0x1a6c34e86150c1a 0x42c35f85c5126e 0x23c424480eb01ee 0x1c841918311111e) (w 0xe1c39a81fb2006 0x21cc3ca83810706 0xc44780895d0fe6 0x122435786e111b6))))) (q (q (q (q (w 0x15f40028149005e 0x1abe19f82ad10a6 0x34e45be90291015 0x14547fe46e18912) (w 0x41c27587e88e0f 0x23c41de83bf1fce 0x19ac33f8ade8efb 0x1c1c3be8497101e)) (q (w 0x20bc04886e1126e 0x1ae43b3870d12f6 0xe240a38e170d7e 0x13a45b98a390622) (w 0x122407580f70216 0x223c478814904da 0x252c0e988730272 0xb5c69c467f805e))) (q (q (w 0x24dc244815b0702 0x2dcc08888f3026e 0x252c0e988731e6e 0x56e2be802f0636) (w 0x56c46d83890ca5 0x4444798137126e 0x23c418d8b731e6e 0x252c0e988730afa)) (q (w 0x19ac083415b805e 0x1b0c38687610932 0xf0435f86b90d6e 0xe240a38145077e) (w 0x9b42448a390096 0x19fc4a588f1005e 0x41c0fd815a820f 0x252c0e988730cfe)))) (q (q (q (w 0x340a083c139005e 0x1e7c3c885590f86 0x56e20d902d129e 0x40b455a83350cd5) (w 0x1dfc2f485e70e82 0x122424b8a490f12 0x15e43b386b90622 0x3dc08581471c2e)) (q (w 0x2f423d8bea85af 0x1c1c30687e91af6 0xe0c7ce4335911e 0x2cf44bd85e90ca7) (w 0x56c2758335105e 0x12242bc82d7077e 0x3ac09c80050292 0x3dc35f810910e6))) (q (q (w 0x23c40a38e170216 0x36ec3f4415b805e 0xb0c28a85050c1a 0xcd67b6837705af) (w 0x52404b815b126e 0x41c2be8005111e 0x2dcc51c810910e6 0x7ec01780eb0272)) (q (w 0x56e017810910e6 0x19aa33fcf3311b5 0x33f45e180a30706 0x1ce43d084990ab2) (w 0x1b0c35c831118c2 0xbc16286b70ec2 0x4dc71140a38912 0x23ca335cb7305c6)))))) (q (q (q (q (q (w 0x624088811d1892 0xddc33582d7012e 0x21cc05189371eda 0x19fc7808147028a) (w 0xbc18d84890926 0x1444788f10292 0x56c08381390afa 0x236c780844e8147)) (q (w 0x122408380a31e66 0xcfc3578139005e 0x214a051c853055a 0x19b2083c92508aa) (w 0x80c4e081070d1a 0x21ca083c92510a6 0x2a3a0adc511147e 0x2dca051c1490146))) (q (q (w 0x7cc27942ad89d2 0x15cc242882f01c2 0x122428f852d0a56 0x28c081800511e2) (w 0x7fc0a48511005e 0x3a444a58181124a 0x249405188f10292 0x3c945a7872281c3)) (q (w 0x28dc3a88f6b1d1a 0x7a408186ed0de6 0x5fc0378f0c85af 0x106c39282d702f2) (w 0x7a40818489013e 0x3a0a04fc52b0a5a 0x1e2405e86ff1ab6 0x5bc24c87e90272)))) (q (q (q (w 0x81478f84ff0a1a 0x122428f809f105e 0x7a4081817111e2 0x3a444a5818110e6) (w 0x249400288f10292 0x27e05180e1005e 0x27a070c527087d 0x5be05188db1392)) (q (w 0x4e46fc82551fa1 0x1a6c28f85510332 0x5bc4a58c69073a 0xbc0518103000a) (w 0x52454788db013e 0x20bc0f98b6a813f 0x50c244851f1e3e 0x25c20b7c92503fe))) (q (q (w 0x50c4ae87950e6a 0x362c5a18e088303 0x5ba0ccc31103d2 0x40c244892502b6) (w 0x66443981810622 0x35b46e986ec82b7 0x27c0a1815b02df 0x28c08180050292)) (q (w 0x18cc4c54005805e 0x1431e8148813f 0x5261ab8a6a8147 0x106a0c0c4e50ae9) (w 0x1ae41df8761030a 0xb1402586b70d86 0x51c1c485270912 0x21da0c2cd21028a))))) (q (q (q (q (w 0x40c0b742d78212 0x297472b416f8286 0x88c3f083250e56 0x2c0c255433f8622) (w 0x113e0a385c4887f 0x2d8222ac223110d 0x16b42d5823d07ae 0x1ca4333839289d3)) (q (w 0x25746a9878d2052 0xdb2279c5790912 0x173432f436d92ee 0x7d471a45c589ce) (w 0x19fe31b8a4a8cdb 0x1c5234dc6f102f5 0x1e243c287350f6e 0x1b865a582a08d5f))) (q (q (w 0x20ea0bdcb4302f5 0xfb447946f189ce 0x4740c481110ffa 0x392472d4189830e) (w 0x2fc15047078216 0x51c121843e817f 0x1ca613288f28e2b 0x1c1a3bec08d1da5)) (q (w 0x1c1e08583c10cfe 0x23ca3c8c0810315 0x25c52b47d18102 0x1fbe30a85ac8fc3) (w 0x395a407c7a10ab1 0x88c39e8b5b0f86 0x224622f840a9023 0x238e52e89991e61)))) (q (q (q (w 0x1b824b7d0490b61 0xca2370c34d04c6 0x1cd447b897b8b12 0x1fba47bc7950f1a) (w 0x21023f7c2a110a2 0x2cc3f448519ef2 0x2ce0e081c5033e 0x2664428498d9946)) (q (w 0xc94361872b12ea 0x5141888489058a 0x214629383891042 0x338a3e8c08d0fa1) (w 0x2726081898f83ee 0x1d2520c5b91f75 0x12244434a4983f2 0x8f42144a578622))) (q (q (w 0xe5e1cb8fbc8853 0x2d1413d80470da5 0x2bec3ca81f90e2e 0x149c1118c630952) (w 0x12aa535c5bd0606 0x1440278ad90f16 0x318c1818a6b1d0a 0x1cd4194478b8a4e)) (q (w 0x2aee24484990f12 0x1ef656c87bd0b45 0xdda56ac47b01a1 0x1ecc3154ad99eda) (w 0xc0c3c5846b0c0e 0x3582315c5270b7a 0x88c52b478b9796 0x31f44038c6a8f67))))))))) (q (q (q (q (q (q (q (q (w 0x2aee1118aba900f 0x2bbe1ac81570325 0x2c0e03981f31919 0x25d43a58f8512b9) (w 0xc84551872b146e 0x2d3e18882230606 0x51c121871f1529 0x149429082931c2e)) (q (w 0xc0c6318489169e 0xd643c342938b7a 0x1c443c68f608e3f 0x13cc18987208f0f) (w 0x1afc7bb82410bd2 0x18041ee8ad70f16 0x201c5a7862b14d6 0x3dc08584890a4e))) (q (q (w 0xc0c111810318c6 0x2a1c40d44f38b7a 0x31d4277462b8272 0x50409e86f50f42) (w 0x12645b5878913ba 0x15247db44ef8912 0x29ae036817c900f 0x81c5d288430325)) (q (w 0xb0e56c82c2952b 0x362a2c1c2630b05 0x2b6618883891dd6 0x169a5a7c3111b15) (w 0x13bc4e44b739ff2 0x30b2277c1f70912 0x272631e88ad0c8a 0x1e0657181f10f01)))) (q (q (q (w 0x231c478893d09dd 0x184c5ae44ef915a 0x141428a87e90c1a 0x1e1c5038bb496fb) (w 0x1c1c44389dd062a 0x1c1e11184890932 0x2cc0cd80af0845 0x99474b81c1038a)) (q (w 0x55c447834d0dc2 0x2b48074a0783f6 0x2f1641780930902 0x29fc73881f90c1a) (w 0x2f2e0fd888f06ee 0x281e1ce8b7d140d 0x281c46d8311110d 0x88c27788531796))) (q (q (w 0xc0c3c088731262 0x18f424488c7115a 0x180c77f4a078c8a 0x1c1e3d987069797) (w 0x147c5e7cfdd16b9 0x214c0fd81570e0e 0x1e04439839d09de 0x1ecc46d84890606)) (q (w 0x2a3c46388ad11e2 0x13be31e89c9140e 0x1c1e1ce8157179d 0x145424080ad0885) (w 0x236a2fbc5f70792 0x1a940838e9102b6 0x1f942b84107924a 0x231c277810682b7))))) (q (q (q (q (w 0x1ca2277c63d1296 0x66c3708df9015e 0x2df444781c1038a 0x98c6fc46e1873a) (w 0x7ec0ab86e106ee 0x40c42980eb111e 0xa4c46d810910e6 0x22b4547894b127a)) (q (w 0x37e2131c63d118e 0x2c4150841f04c2 0x7144c6819d0336 0x986651888f0382) (w 0xddc4a181f91789 0x147c2a8860d04c2 0x223c0fd81570e0e 0x40c42980eb0606))) (q (q (w 0xa4c46d810910e6 0xeba130c94b127a 0xc82149c1f913de 0x98454746e1843a) (w 0x231c27788ad04c6 0x1a343f242618c7a 0x82428885711c8a 0x98449289c10d4a)) (q (w 0x40c084885310e6 0x18f4463894b09de 0x98e55d8a8e84c3 0x22b2277c1e914fd) (w 0x98e31e88c704c6 0x22b413184f3151d 0x13ce31e88c704c2 0x1c3c4ba8efb12b9)))) (q (q (q (w 0x55c0c6806904f6 0xccc08180eb0912 0x17ba394c10310a6 0x15bc23f847902ae) (w 0x3ac44787290a3e 0x21cc08188530412 0x3ecc73d45ef8212 0x1ca646388db06c6)) (q (w 0xc0c11185bd0bdd 0x22b41818729151e 0x14444e080eb04c2 0x214c27989250412) (w 0x98c08488730206 0xc8a130c63d118e 0x98e18883891dd6 0x349a279c4cb1cfd))) (q (q (w 0x55c0d844c98992 0xdee2dc837a8363 0x1c022f7c3611c61 0xd845d84701841a) (w 0x1e061da88e88e53 0x3ad2369cc630da5 0xecc74247b398c6 0x23a62db8e288fcb)) (q (w 0x1d62086c00f0219 0xecc76147598762 0x69600781a4931b 0x3b32197c5cb065d) (w 0x175c65f49c98bae 0xe4e1d9839293df 0x3a82503c5d91795 0x16e456b448f891e)))))) (q (q (q (q (q (w 0x1e2e2db878a9577 0x3de2438c5bb10e1 0x138c0724ad78766 0x2df61d88f8a81cb) (w 0x3fba5d8c7811cd1 0x7f41ad4bc598c6 0x69621281a486b7 0x2b5a15fc111057d)) (q (w 0x308c5be4ad798fa 0x2f2e103819496fb 0x2bb25e7c2031a1d 0x25d44cc86c315ae) (w 0x20843a48147028a 0x28a410c389074e 0x10544284ad78b6e 0x318c0c2804b0b12))) (q (q (w 0x12e69081470a4e 0x6161b08357107d 0x1272428c36110f5 0x343c805487b877a) (w 0x5545154bd38406 0x28ae0fd8b630e52 0x7dc2448fcd16d5 0x16dc4a5893704ba)) (q (w 0x5bc46d800501c2 0x18f43228931127a 0x38631e8853124a 0x2d25b1c1071295) (w 0x23dc25640b58a6e 0xf5c2f085830272 0x236c12e89e50b5a 0x1224083894b14ea)))) (q (q (q (w 0x142db89370b6a 0x1914498863d127a 0x98446380e10aaa 0x2e62070c63d10a6) (w 0x24944e9887303a6 0x24f400285b5118e 0x55c13083550c7a 0x984070903101c2)) (q (w 0x28dc7b58720820f 0x28b41c18211070e 0xf7c2228ca30586 0x16640fd888f0952) (w 0x624136804b1296 0x3c0443985b50afa 0x144e1849301c2 0x1afc188893d04c2))) (q (q (w 0x51c0a286b70ec2 0x41c46d82c511e2 0x846244863d118e 0x1e140fc80a1086d) (w 0xa8424c8a530546 0x2ca45e183bf0bce 0x147c2908eb71ce2 0x1b0c35c86db0422)) (q (w 0x23c40a381450d66 0x3c0443981fb111e 0x252c24482c501c2 0x236c463826d0096) (w 0x24f41308005020e 0x23dc25540a18c7a 0x2ca43f742118912 0x84433e851f0166))))) (q (q (q (q (w 0x19ac0c480a10586 0x3840fd888f0926 0x16d46c18ca30afa 0x14136804b1296) (w 0x3c04439893d04c2 0x231c08388db124a 0x40d2050c63d0912 0x13a408e80b10c2a)) (q (w 0x1fa40508139065a 0x252c6c18ca31682 0x16d4136888f0096 0xc4449e8261000a) (w 0x2494780887303f6 0x1224463810711b6 0x24da025c0e10c7a 0x984002804b0b6e))) (q (q (w 0x18f4547863d127a 0x270c66587fc8097 0x36fc3f981391c7e 0x16d4249809709c6) (w 0x80c49e8261000a 0x231c188804b01c2 0x236c1c4857d0912 0x231c5b1863d020e)) (q (w 0x2a3c02585550c7a 0x1f92025c6490c7a 0x40ba050c6070c02 0x782070cff917da) (w 0x32dc2d141078176 0x15443098c068313 0xb0e2dd82748423 0x77a162cefd07c1)))) (q (q (q (w 0x11042054437833e 0x39140ad4441832a 0x13a629f851c82b7 0x1a94346815b08a2) (w 0x7dc41a415b924a 0x18dc5b0466b83e2 0x9821bac14306ea 0x18347ef42618c92)) (q (w 0x2cfa346c88f1c06 0xe7c2c646db83f2 0x2f456a458d8aa2 0x15ca3f9c0ab0f0b) (w 0xf9410848f788fa 0x25d4364903a8423 0x1d243a689c392ee 0x2084814874a945b))) (q (q (w 0xe242938489074e 0x1f9480985ae9043 0x2b1c420823d07ae 0x204c40687411556) (w 0x1a0c16386090d1e 0x3f2c40942c78a4e 0xf747bd4a539a72 0x176c68a868a94eb)) (q (w 0xcd22edc5dd0bb2 0x6743f74335911e 0x19f46c181c10166 0x3ac32283350cf6) (w 0x98400285b5111e 0x42443981fb127a 0x12c463810310a6 0x16dc54741c18c7a))))))) (q (q (q (q (q (q (w 0x24f400281c1126e 0x40220e0c63d04c2 0x16fc55888210cd2 0x12242cc82c71d32) (w 0xe2429383110b6a 0xb1e69081470d7e 0xb1c49b85b714a5 0xe240a38e170f9a)) (q (w 0x7044a585271a42 0x23c41368a390622 0x249449e8261000a 0x40c429810b01ee) (w 0xb1e31e804b118e 0x214c07581390559 0x236a156c9250206 0x1e544e987411b86))) (q (q (w 0x252c29382ad0956 0x21cc42982c70382 0x122446381090206 0x98400285b50096) (w 0x1631e8925127a 0x70617f82f70e45 0x252a002c6490009 0x15544e0815b1842)) (q (w 0x1408488730412 0x40c42982611472 0x8242fd863d0096 0x424081887310a6) (w 0x98402580eb118e 0x1632480050c7a 0x126a025c4791bad 0x2f5c420426192f6)))) (q (q (q (w 0x4e47f942ad92ea 0x9741ca8346858f 0xe561488704866b 0x370a322c15520ad) (w 0x322c19246698272 0x1f7a33dc315027a 0x19f67b583290452 0x1bf23f7c6411201)) (q (w 0x2cec2af4821800a 0x25ee4aa81789083 0xd2a36ec6dd0e41 0x8f41a549d38432) (w 0x294e4e990429473 0x1f92547ca391689 0x3a3c0684ab1889a 0x78a0e5c19f0396))) (q (q (w 0x116406a4ad5817a 0xa8259dc0bd03c6 0x19044674b3f85b6 0x375477a83a896c7) (w 0xbfc7924bd783d2 0x17fc3c785ae97d7 0x18c44b186890702 0x26644ba8527055a)) (q (w 0x1e3e02487e4855b 0x72e05381ff0395 0x258e1d48beb075d 0xc8a17ac2f51ded) (w 0x12142094beb8626 0xca415283ae97db 0x308626b8dd0983f 0x12a2623c25d0559))))) (q (q (q (q (w 0x29aa1d9c3b3076a 0x8741074a6b8282 0x312663183110446 0x1e3a630c1a1002d) (w 0x1e3e25584ad0a4a 0x318c35986e3021d 0x1b8e2488ed4821f 0x31ae18183071035)) (q (w 0x4a63ec0b901a1 0x3102645c43908b6 0x2a841944c41828e 0x63c03480eb04f6) (w 0x3bac55643298326 0x328e1888aac9543 0x359a654c1051cb5 0x32de0bc8b439686))) (q (q (w 0x2cec0ed855303c5 0x18d40c445538176 0x18e40c4cb610676 0x50c65b437586ea) (w 0xdd60a183749677 0x3b02098c0e30261 0xbc41d64b618576 0x2de05e80b685e3)) (q (w 0x2622178c38b05e1 0xacc1864cbf83d6 0x13740498412861b 0xea417f86529997) (w 0x1c47864ce1875e 0xecc3718f4899db 0x30660388c188767 0x33e630183d9136d)))) (q (q (q (w 0x3c3436184910959 0x32ce2f48cb29a0f 0x12a4255804f1319 0x120423d8fb69a2b) (w 0x351e3008e809a87 0x3ce26a9c72519c1 0x11ec6f44d5b828a 0x35f66258d529ae7)) (q (w 0x1b0a6b5c1431ad5 0x2f926c6c0ff01de 0x1d943864be588f6 0x2f5e07d8bd68e1b) (w 0x33fa1a6c1670699 0x194c38e86bf1ab6 0xf742574dbb8706 0x12447314dbf8282))) (q (q (w 0x37540768ce09ba3 0x82c6c040ed83d2 0xe5618983949b03 0xd32076d03b01d9) (w 0x974770426584ca 0x374e06d810e869b 0x205e0f881f9102d 0x7c41d789f11559)) (q (w 0x22c41c48898955b 0x1f4e3e98b529baf 0xc825a9c359031d 0xce40a38e990452) (w 0x1d0439a8ac71852 0x117c30d4de98622 0x388627b85169c13 0x7140de843b0ace)))))) (q (q (q (q (q (w 0x57c7274e2381ae 0x38a626584b69c4f 0x38ae1f485cb0b61 0x2502718c6411209) (w 0x1904482863d161e 0x12dc1cd8e089c67 0x14ec353869d0d32 0x330446c4e09899a)) (q (w 0x230a71ac945122a 0x236449e83531c66 0x381271ac84f1c6a 0x153c6934e0582be) (w 0x23644a28e3509a6 0x147c3474e35922a 0x38de1a284bb0702 0x19ca6ffc3591bfd))) (q (q (w 0x175c347880b12fa 0x37fc1c085d90bba 0x57c368863d1282 0x1b4646c893d09aa) (w 0xd226ffc16b0975 0x39161c08e3f82d6 0x1262724c6431279 0x40c0bc4e579552)) (q (w 0x230c719893c9cb7 0x38d4368884f1c92 0x171c2d546d1922a 0x38d65e1855c9c67) (w 0x35c2724c23f1e11 0x1cac39a8999100a 0x1984188832304c6 0x1cd4624832084c7)))) (q (q (q (w 0x2ab26b8c3110e82 0x18f44854aad8606 0x39964ed890c9cc7 0x18f44808ab71215) (w 0xd2c486823d0c7e 0x55c6fd890313b6 0x16f43134dfb86ae 0x3bc41904e698bca)) (q (w 0x1a946734e6d84ea 0x37640e384ba9cf3 0x1448c84ff0ae2 0x3f3c31441c78dfa) (w 0x71e31e81c69bb3 0x236c18885c11b85 0x39fe31c8b508b83 0xe82052c6dd0149))) (q (q (w 0x1445d43a185d2 0x208448c46dd9172 0x3a0e1f184b69d03 0x3ab2742c96b18f5) (w 0x132c741486390c6 0x14e428e4e838a72 0x14706451d8996 0x14e46ca4917922e)) (q (w 0x71e29981c69b2b 0x4040bf8023093d 0x1e844ee87ab0dea 0x2d062818b409c1b) (w 0x3a3e0b681650771 0x7e0be801f02f1 0xdd612683dd06e9 0x1b24615801f0d85))))) (q (q (q (q (w 0x3a4e3a4874d12ee 0x5f466280471d49 0x30ac19e8525003e 0x25dc70d86c913d6) (w 0xea43a4874d0ea2 0x333274ac1431ac6 0x14ec7a54ccd8ca6 0x1f04137858e9d37)) (q (w 0x1e9c405880d12d6 0x17942bc8f130c02 0x3a86049881c84df 0x24c046814f0f59) (w 0x3a9e0ca818f1a7e 0x126402280230f01 0x1e060bc817f093e 0x12da75ac0490b45))) (q (q (w 0x19846774ec38776 0x144674cef8712 0x1f3c2fa4ecd91a2 0x11c45e445f58e46) (w 0x2f263f8890a8f9f 0x3b4e31f87f11201 0x22e46fd889f1cc6 0x17246f74dfb8c86)) (q (w 0xc445b04ed586ae 0x152c2a28f9696c3 0x1fc431f88889db7 0x1ea4770c63d1126) (w 0x262c2dd8f2e9dc7 0x1cf43a087c31026 0xc3a4c5c2451d8e 0xa5c142838d0122)))) (q (q (q (w 0xa6c10c82170022 0x36c0148e98842f 0x6c44e94297809a 0x2c00a877706b2) (w 0x174c10b429b8022 0xccc2cc821786c2 0x15ea187c88f0536 0xa6c1c4830f1316)) (q (w 0x4432187a90c02 0xa6e44780150016 0x5444786431dc5 0x21e2187c0110016) (w 0x1664199830f042e 0x1dda10bc88f1072 0xa6c3b982170b9e 0x540058011111e))) (q (q (w 0x17243f042179072 0x3b842bd429b86c2 0x1ea410b888b0536 0x5441c888f0c86) (w 0x378210bc0110016 0x14ec72e429b8906 0x1f861818cee861f 0x52a41cc50f14c9)) (q (w 0x52e18880f70216 0x1262445c0f71e85 0x141c3c9448d891a 0x262e2dc826e8f27) (w 0x274e2d08cf70b3d 0x29960fb83031919 0x1ea25abcb571ac9 0x19043218881161e)))))))) (q (q (q (q (q (q (w 0x2c00a863d1126 0x15c2440c2170022 0x302c31348938876 0x17942db86010cc2) (w 0x33de40286789817 0xeba6f0c4fd0ae1 0x23ca72ec30703e6 0x5400580111102)) (q (w 0x220624284b28023 0x1e5a770c4cd096d 0x296a2d9c23d0b66 0x38a23cbc4cf02b2) (w 0x296e29e80110776 0x441dd84d30979 0x248c0fb8e1914de 0x107c211842714b6))) (q (q (w 0x103a52dc4a50022 0xc446d04e19812a 0xeec2688c329c53 0x107c21384230fd2) (w 0x13447614c338022 0x3b962f586709dc7 0x36c2351c6a311cd 0x239e00883bb02d6)) (q (w 0x2d2469c85ff0b65 0x266400883bb17ea 0x16ce1c483ad0e92 0x16cc5a4c51f1dc5) (w 0x1dcc52d80110606 0x36c647387771866 0x38625a4c0111691 0xc1c3d684d10ba6)))) (q (q (q (w 0x36c42bd8b490b66 0xeec1dc88e70eee 0x30cc3b98a5b0022 0x40435f45b391e6) (w 0xb9430e477781e2 0x274a172c5b10b56 0x3b82473c76d0ebe 0x171c66d4a5b8a76)) (q (w 0x30ce05581bc9693 0x1c9a6d8c63f11e5 0x245a70ccdb10fe2 0x16cc70c87710c8e) (w 0x44213841f0846 0x3b8e32088f29c33 0x103c775c095090d 0x36c46404ef58812))) (q (q (w 0x44211841f084e 0x16cc48b86509b63 0x44211841f084e 0x139c587879a8ca3) (w 0xc6c6d8857d0ca2 0x3b8c48b87710e8e 0x108c20f84270b66 0x7cc37746518022)) (q (w 0x1e6c3d681031cba 0x103c0348097012a 0x1d1c32887e90ba6 0xee470c857b1dc6) (w 0x107c21184270776 0x190c3d443bb8022 0x9a21ddc8f30776 0x1a9c4fd46519802))))) (q (q (q (q (w 0x1d1e2e38ce68ddf 0x6923b8c3551c5d 0x31320d2c5410406 0x14cc626479b8a72) (w 0x36c631884ac93f7 0x18a2206c4810819 0x26962f28b11134a 0x1dd608981230ee9)) (q (w 0xb3270cc0ef0d6d 0xeea166c5791e7e 0xdc400b8e2f801a 0x1a9c446437188fe) (w 0x1f463e488d89c2 0x12245ab89709df7 0x19e44e28a8a96af 0x337a77fc1e91dfb))) (q (q (w 0x3f1a784c5c707ca 0x2cac1934f1f92fa 0x7e45d54b1b9636 0x3c7e51b8f1e9757) (w 0x19ee07782230cf5 0x2b9e122857915cd 0xb0a5bbc24516ed 0x68c27d42c38606)) (q (w 0x3c8e3198b108347 0x1edc39a88010642 0x3cc62f28d610f76 0x1dce0b181690ee5) (w 0x3cce2d58463096d 0x118e22f84630971 0x3cd628985030019 0x6f279bc5791b2d)))) (q (q (q (w 0x19e279cc0e301ce 0x3d1c7a24f3d8bda 0x30827a1c4ab095a 0x7ec15f4c218a16) (w 0x3d160f683ae857f 0x12ea79bc2231e6d 0x3c8c1934f478a66 0x1eec3db87351002)) (q (w 0xe32193c5e51ac2 0x3df26dbc2891b6e 0x2e4553855305b2 0x2a9e2858f188aa7) (w 0x3d34209847f0bbd 0x10d47b145df87a2 0x6b424f80df00da 0x29540bc8c1902fe))) (q (q (w 0x306607e86f30dd2 0x250a78cc0eb1ecd 0x1ddc64e81f71d6e 0x1ae44be8c5b1186) (w 0x2774244849901e2 0x10cc4bf4f23916a 0x29ac24b8f231932 0x7dc63a88bb0912)) (q (w 0x1bd4268897d13ba 0x1e8464cc8c70f56 0x3d262938cb49e47 0x20f27a5c0951039) (w 0x3d360fc81f71d42 0x325e64b83e30019 0x3c227a5cf4b0825 0x38cc172841d08b6)))))) (q (q (q (q (w 0x116421d8f969ea7 0x1a4c3564f5989ea 0xc0c0fb88409eb7 0x382c5ec84ae9083) (w 0x2dba257c14312ea 0x9bc4604bd99a56 0x232c2e685c7117e 0x80c0c08a630a3e)) (q (w 0x197c2da802f112e 0x1446488c309ca 0x2692137cd231176 0x22fc40e8819060a) (w 0x11a42e684850b8e 0x16d401788970cc2 0x232446184e50cbe 0x9bc69188bb000a))) (q (q (w 0xe0418186cc934b 0x18fc45f85e5176e 0x9bc23489a51196 0xbc00288971192) (w 0x139432f85b51186 0x22e2137cd231176 0x9be13786cd8c82 0x225678588950fb1)) (q (w 0x33bc4658a6308d2 0x139445f85e50b7a 0x27f41818171152e 0x4746c9426f84de) (w 0x33bc0ab88b2934b 0x287431f88bf0606 0x12140f6881c9a57 0xf41c484130756)))) (q (q (q (w 0x2e942fd88b310ba 0xeae045820302ae 0x207401d820d0329 0x22c1778307051a) (w 0x20143a983aa9b27 0x364c33085e50ce6 0x1394695889713fa 0xeae50e863f117e)) (q (w 0x1b9c7348e890fc5 0x197c2ff89fd0606 0x1b9e46586a71a1a 0x18fc45f84e50756) (w 0x1f8454b43ab943a 0x18fc45f817113fa 0x80c5ea4d2b943a 0x1b9c1d584e51a56))) (q (q (w 0x18fc45f84e5143a 0x3e5c0468a328757 0x14d429d853f1a36 0xc0c3ed85ff0d32) (w 0x16e42bc80070bca 0x27f454b82451182 0x13940b886a70cbe 0xeac460863f117e)) (w 0xdcf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(4,954862087519273109),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1261025489527685125),(23,6235476935654773530676),(26,7969880750134456926341),(28,4665409825786960047547857780129925),(37,1013430876934627488),(41,84929621543246900267909127),(43,127558852092039),(45,8191210140627507470471),(47,76774980796214072717869191),(53,10330320810210796642311),(77,30528513261074680861827077),(79,1720444883556614195),(80,4685972933314735030276),(81,761166618121920597),(82,262466260059102798556430442500),(89,614084758006532751171349880980),(90,136354543165644),(91,66800826311576018872311944),(95,837764099563708551),(111,1531270604228059155),(112,549700692145365843807141281937),(114,74961702850825617472168085),(118,3813863041891659532259938387156781063519543318),(131,8191210148874247422097),(134,8302021209458690121872),(135,25388475337673277540712452),(152,6641530511650326749316),(153,13208364209366676987945),(155,8523422683936004055175),(164,1121523313090568342),(165,51509329334361160360861263421866418182),(173,77078356169945372502523928),(183,3579060210200169848857),(186,1121523314164293729),(189,1391626030229389320),(192,77380439947316950446899353),(194,1121498023382663192),(196,257522661221262924919569956886),(204,3210116305033915244569),(208,999920078253432979),(209,122060556427411),(210,1013423726082072711),(216,84122774044726),(224,224857241894961),(227,9445872500154771898583),(229,68007870329103000978653317),(233,4685909891720541544477),(263,28317776298909169624835092882556359134184931999748),(264,140203236384913),(265,1040435979876753577),(266,138555176222820),(267,1335320),(277,1117016417478754461),(278,14315123785353289572356),(285,1026919682631049348),(295,262460819745340580137078677510),(296,1459221259950268420),(297,1391660119317979161),(299,26297272892436123134140436),(304,841892317876440079153974648852),(305,4686035978764199305236),(306,127006345191559),(307,819750800968704134),(308,1035923583082487942),(309,1035927981732978822),(311,633900564159114417908506140724),(318,1121523314164293758),(321,1148554259522642124),(329,436900846270545937),(331,252559716987521837670137520149),(333,8302034751047588880529),(335,1153058409375269017),(336,102266259734690),(342,1022608598670481767612419940439),(343,15975366782983526973452),(349,170977615298580),(351,999920074092650643),(352,138554371571901),(353,1333122117302272036),(354,311994441502579288907440308268),(355,1013411082570768407),(358,108210667240147478122979360),(363,9371648620261259255829),(369,6789163013784072274053),(370,1144041864204763334),(371,67103352950413652806238343),(373,16040902799),(376,1441221702901375008),(378,11806353090425982754833),(380,10920940921525658525704),(381,15089914065744040411177),(382,175924880547857),(390,103915728519336),(391,1148557009174143191),(399,16020111946448388237721612),(403,4612149944717901332500),(404,35892888245746859994174370069849907236),(406,136349710737540),(407,8523373144340304363689),(410,77077544224957611994587298),(415,3800484172986658922516),(422,1040435979809628329),(423,101717107875892),(429,779215654804922503),(435,1116994424628510761),(438,15237452002731508555814),(440,123709689569486),(441,9187307307807158878344),(442,3837386685925652897799),(443,1139514621251829917),(445,13134545706772720951337),(446,138551150149807),(447,1135011021691650204),(454,574473698252265855907775185030),(455,4686036004055785652256),(456,38085074311363111413989420),(457,262474421489161483201370275844),(458,762601289780520574314646487046),(459,140200551743650),(464,1144045709810942134),(466,2287634982310930284564),(469,616564265785066196328183275572),(473,123625283051928447866822660),(475,224307217989731),(476,887298196832829572),(477,9798992004),(481,1459212463857246212),(482,1468220762757849094),(490,1026937276964839556),(495,1468229558850871302),(496,13503584176538181550126),(506,1035945575865442438),(518,8560212596989648576648),(525,15053020595190753755202),(527,923326993851793540),(528,1135030266232471708),(529,932334193106534532),(531,986377388634980484),(532,1044962114592628775),(539,8191340761509778399382),(543,28412966863738020437475350),(544,4624936624419613991280009341509768),(549,1657384043480211504),(551,3800421137435417001991),(552,1139547060267884750),(554,30528513261086227143401492),(561,1076479072627450006),(562,9408839390521353044118),(582,186922681139219),(583,3579078225700204052500),(592,1121500773102297223),(599,124830151204843860328374297),(601,1013430876867526816),(607,999917878961684615),(609,1013431976379195542),(612,999917329071923353),(628,9445881507353825239200),(630,1531276106215890964),(631,3726481016211514794004),(632,20871364656),(633,127008694296791),(636,9445746396066468855963),(652,193520556818461),(654,1153045214095073440),(663,311992929976338370547801489474),(681,42207532655818064186526375102639046791),(701,756685010740740136),(705,127005875363990),(710,17114456239),(714,5152348601475401448999324421103637),(718,21475205152),(723,136901949841561),(729,118207298977924),(736,74960116002953724585811990),(738,1153058409173942425),(743,140204444147865),(749,572015982051573810),(751,5111741693517754543931635992166533),(752,139654017376430),(759,1121493075581239449),(762,307042076882518952194490089516),(763,1139536613564719249),(764,138554371768492),(765,8301863588420205617300),(766,76170886956408317247062180),(774,140204377366732),(775,837766848812695697),(776,140202229817479),(780,1531271707766464537),(781,131407076245678),(782,139654017433774),(785,60148745390680774917136406),(789,65288193054330851376160784),(797,262463237929061735117369688068),(802,810732055700734004),(808,4665503909834666873650400097124486),(809,1819512527802261548),(810,13134568226422339821604),(820,1396198906136027189),(821,85772108308513),(822,10330613552982870097937),(827,1711436586065633357),(829,30528586917451534510006291),(830,762603104460553606615871422470),(831,257522056684620191652565516308),(832,1153061707843379407),(838,633902378285772162791825047709),(840,126035128930338204432113684),(843,1148557009844887648),(845,257506036793989630105254789128),(849,1148557009912258750),(855,103064911087296948547690516),(857,1751936540138848260),(858,136897519493157),(859,1769950938648330244),(860,1787965337157812228),(861,139654687866980),(862,1751958533056086060),(863,1823994134176776196),(864,3318039),(865,1842008532686258180),(866,170979763044420),(867,229256563433492),(868,3449113),(869,4612172453921891459101),(870,136901277941812),(871,1769972931565568044),(872,7181353014),(873,885524789128048197636),(875,3318025),(876,3350793),(877,6510067729),(878,1139528367697461300),(879,15089778950056423038980),(880,1387137825644060713),(881,1540282755446136851),(883,5172631013196739460697164765700148),(884,3514653),(887,9408960997608910422173),(888,1121515615501484056),(889,3514649),(890,3547417),(891,1657384043480358929),(892,3416349),(893,25692699239101327122530316),(894,2072660),(895,3547421),(896,1013431976714248337),(897,1720550988039798831),(898,6247229765881803170348101124898822),(899,9408875427564239454361),(901,3252519),(902,2679079),(905,163283986939936),(906,28412966863738020437499911),(907,3547433),(908,14352044320389790793794),(909,14499618272979467206722),(910,1783483730447679532),(911,9187451426842921345172),(912,1819512527466643500),(913,1842030525603495980),(914,14942340130748496445506),(915,1026900988382969956),(916,1121489226686472342),(918,75263934161626724898889780),(919,20737663084),(922,3547445),(923,563017029469773844),(925,3449143),(928,3547447),(930,25703202848),(931,9445881520549105746126),(937,3547457),(938,3187015),(940,32040223973969267557703684),(941,1824012829767278596),(943,3252551),(945,3252585),(946,3318087),(948,1896082519909613618),(949,1945622115810689074),(950,14610298737421724516418),(951,3318111),(952,100616656593031),(953,1144032512986611838),(954,7896021699202881994838),(955,14942245541958624911366),(958,6789122481387425939589),(960,6896712543703238274698767224741908),(961,7674552683927042113669),(962,932333093527847048),(963,125732122554547016065908743),(965,4058770141607484588068),(967,6936836653536546730996887590084612),(968,6789122479188201341063),(969,9445746394417000456352),(971,123709488152729),(972,13134550210374361784388),(973,1013428677844263047),(974,1008886589873487968),(979,38388006945228844958466096),(980,810728206269186100),(982,657604719426961424),(983,4612176960270029594628),(985,15717068780757343856017412),(986,3449189),(987,3481957),(990,2109625644956859334816091282415654),(992,3449191),(993,3481959),(997,107598382910851808959569961),(999,13577299091390624178253),(1000,136349710696585),(1001,31435797858557162812678176),(1005,33249445004553216239992870),(1006,3481969),(1007,6247244621162274576897000062631940),(1008,572025878931234857),(1010,3763487110841554223108),(1011,6247244621162274576897001472032774),(1012,136354073264332),(1013,176480005300244),(1014,4612068853535994019869),(1015,136904499298388),(1016,68726255165481),(1017,7637731257222756966536),(1018,4686035996358532849689),(1019,4381456090730783379424932338384948),(1021,154484940881940),(1022,70126110225840184721842312),(1027,9408843893572164190248),(1028,7859069664260307075112),(1031,228704928907344),(1032,11474338740137988890665),(1035,85771571437601),(1036,1035926878865449012),(1040,2072663),(1046,4686035998007800537108),(1051,1157562006184059030),(1052,8302034751047588905117),(1056,33249297399070480161644569),(1057,6752319063033396625460),(1064,9445854489604955381913),(1068,1071984270166646953),(1073,2190757759251544510709586683265044),(1080,14056914439506230026281),(1085,1531332180906229780),(1087,1720444882952609847),(1088,1013430876867133585),(1089,238718271262851104),(1090,1747442840008957956),(1091,3136315816840482029588),(1093,14647097636781151133702),(1094,1148554809278431392),(1096,8818516559115780128904),(1097,77379554490087315038904480),(1098,563009334029189161),(1102,8388976672),(1109,4686036001304925888565),(1115,68726255067168),(1122,1720480069539831911),(1126,114861087508179586827198500),(1137,15237582619218283315238),(1139,487302628465918862921509111511357606953026),(1140,13134644787066249322537),(1142,3136252754899148914708),(1143,3984965147613991403552),(1145,136349240836228),(1147,77379554490089513927573649),(1149,68725181423636),(1155,186922815889476),(1163,9335034403677772824780),(1169,1008926177124515936),(1175,197370861035621),(1183,17614319690372888063741565640026431525),(1185,53332622573600),(1187,1144034165945630846),(1191,12618036870511105556559),(1192,27985420410),(1193,15237573608719084118071),(1194,2892057),(1195,828761848849604741),(1196,6936804533563372576901),(1197,14093884498192760496190),(1198,1540282755446382614),(1199,8818579617206003564698),(1200,1878069770868924493),(1201,1819630179841818656),(1202,4564057206446336809721012212007047),(1203,193520556310545),(1204,38388006954236044078727216),(1205,3416421),(1206,33249445004552116728627268),(1207,1144041864204501158),(1208,1387155418165714969),(1209,1148536666665377990),(1210,3383639),(1211,3383607),(1212,18740379517029239962648584),(1213,1589788262325731348),(1214,3416445),(1215,563009333559427104),(1216,4612235516962065334352),(1217,4612235516962065334304),(1218,131401304367238),(1219,140204444410009),(1220,10330568524683647590420),(1221,4686036001307275018281),(1222,32040297760945562395926534),(1223,3579091735399373152276),(1224,38387896242240905932324934),(1225,1540282755446104086),(1226,186922815889428),(1227,122060287959193),(1228,3383679),(1229,3137917),(1230,6936791011218812985484),(1231,954847243776589908),(1232,123709488226454),(1233,10330559503190271901704),(1234,7969714102104837243013),(1235,4612235518062315241552),(1236,1387137825643929625),(1237,1387154318519672857),(1238,572025878663061559),(1239,12080611380),(1240,1116976278860898357),(1241,1482876),(1242,8302007711854148894856),(1243,13208364209916567396422),(1244,119309091897396),(1245,14563876948),(1246,14563311640),(1247,14563876960),(1248,14563409944),(1249,1042470337879146586326182313991),(1250,3121473),(1251,311992929939422362203222278210),(1252,37782953658532082238308398),(1253,4686022494356415168544),(1254,101716973527080),(1255,3121461),(1256,119307280056406),(1257,886463599641382996314285588558),(1258,2287643989510319243286),(1259,1148519072331514006),(1260,1153058408301527209),(1261,140200082071702),(1262,3416405),(1263,56825896815999337094086789),(1264,563017030140936224),(1265,3579091736498885148704),(1266,1044962120432017577),(1267,1044962121572868265),(1268,5608269612852319682584),(1269,3514721),(1270,2892097),(1271,32946955232168386186657838),(1272,2629941),(1273,127008090284182),(1274,3449173),(1275,123709555400854),(1276,4612172453919945277469),(1277,1013430327178879111),(1278,101715093651496),(1279,2150190453584585897409895756611588),(1280,1720444884831944759),(1281,3137857),(1282,4612235518061979672614),(1283,33551491928950896100589612),(1284,2629943),(1285,7010469897823791005838),(1286,119309092462644),(1287,990910679573176468),(1288,8191061518541202309262),(1289,1860020734655873062),(1290,11363577185613537116185),(1291,945882303675396962261567692846),(1292,6198795141428650868776),(1293,1724939137671037008),(1294,16711122996),(1295,1116976830227316788),(1296,262470492037476332793191841836),(1297,968383332164452484),(1298,1153058408905506985),(1299,101167351906367),(1300,140204444598497),(1301,9187487447943157588064),(1302,97019507005258390101475335),(1303,140202229817497),(1304,7969700589106596216967),(1305,1044953874564694152),(1306,13577299091390355341329),(1307,3416373),(1308,101167351906343),(1309,9187311807007665078312),(1310,1955580069388444942356),(1311,382851051860410397),(1312,13134568225872583925796),(1313,25692699239112873404039188),(1314,25692699239113973116993556),(1315,14563876950),(1316,79792682911547807630409732),(1317,257522057164249056065618214932),(1318,29319661241973535297241117),(1319,1026904286313685016),(1320,20737032224),(1321,101167352086678),(1322,3514709),(1323,3210116305033915301908),(1324,68010047053911997807755400),(1325,1148554809278390470),(1326,3383655),(1327,1720444883154198590),(1328,10921224649951651635236),(1329,9445881507353825247385),(1330,31435650162998035804749832),(1331,1531271707766267929),(1332,8117553768722064375948),(1333,10330568516987066195975),(1334,209462670016580),(1335,84122774044758),(1336,69521204589656107308613785),(1337,175926021455889),(1338,255041944849045820856086970372),(1339,3210012722242485747737),(1340,4612235516959112183828),(1341,563007134804754500),(1342,20737663098),(1343,454892702174281748),(1344,25502392421),(1345,972894631258988692),(1346,176475173437460),(1347,972861642219094161),(1348,113260906021007),(1349,21475172384),(1350,139654687866964),(1351,89467299877542886002565161),(1352,3121463),(1353,572025875844186150),(1354,4381456091638215613898853205475380),(1355,1121498015665127448),(1356,572025877991956500),(1357,53331683049504),(1358,15385147574503101579341),(1359,69827377479712),(1360,3726521555206640369705),(1361,454892702778335270),(1362,65288783422205409042309253),(1363,8302034749398522790045),(1364,169330361147412),(1365,3449175),(1366,3726679181193598279709),(1367,1400689311288770615),(1368,3763563672035219521540),(1369,139102919516317),(1370,421967749342159458715783104809592705564676),(1371,572025879065829414),(1372,3449129),(1373,33249260523574189116170278),(1374,1153058409375260825),(1375,169328482099236),(1376,14647012062339038109700),(1377,1441221703438303264),(1378,886458763938104537795170590758),(1379,1396149973036736550),(1380,62871706505693199774892168),(1381,4686022487209387999264),(1382,76774980719648480066453646),(1383,210562987049040),(1384,4686035998007800537110),(1385,3514711),(1386,8191286718314249896081),(1387,6235476935105957257301),(1388,4685855830930679529501),(1389,4686035998007800537158),(1390,562996686222671901),(1391,1396185707164639270),(1392,136899399221272),(1393,1531270608053510173),(1394,25502408829),(1395,267426484357436292723076571172),(1396,187470289469459),(1397,53332622688288),(1398,1540282755446382662),(1399,9187451426842921345160),(1400,563017030140674077),(1401,279252317310844960),(1402,279252317310812180),(1403,76472122102460217629556876),(1404,216190375977730068),(1405,4685909891720340357152),(1406,136903559659604),(1407,176480005865580),(1408,563017030878756896),(1409,31433842382078812268691473),(1410,175925081907225),(1411,208915598884909),(1412,1711436586065715249),(1413,120411020517526),(1414,1585320401456799761),(1415,68725181423641),(1416,208915598884965),(1417,810733705034899477),(1418,136901278072884),(1419,3121493),(1420,1711554783766814740),(1421,562996686222557204),(1422,140754199847065),(1423,13208440770560342286377),(1424,38387453524886736060530736),(1425,186922681393172),(1426,235303877951589),(1427,6641584539998018142233),(1428,9408839379524223475862),(1429,68725181407252),(1430,4612235516961259929620),(1431,193520556253201),(1432,9298055312498387615868),(1433,114861087508179586827198532),(1434,851279847053607069),(1435,21542969452),(1436,229256563695684),(1437,3209981195944173182996),(1438,59380608016401),(1439,860289795288826018),(1440,140202431127709),(1441,154485075124244),(1442,1333121018595975206),(1443,11363577184513824161817),(1444,9187518989085145628806),(1445,104466222637213),(1446,1121500773102297238),(1447,1387155418165714973),(1448,229253879316500),(1449,75263602088697211659665556),(1450,1135032458745290793),(1451,3210116313280386867225),(1452,26297272838392927807021076),(1453,3481897),(1454,140203706269879),(1455,1585320401456832537),(1456,3210012722242485690388),(1457,136901412159542),(1458,10330415389651463372805),(1459,1148554806459539606),(1460,7674638264415596716168),(1461,3136315805293932101652),(1462,140203706245310),(1463,1720444885033271351),(1464,136903559774294),(1465,1121496924073246873),(1466,12618144956902162473030),(1467,11437445226701668032534),(1468,1878069769794920477),(1469,1134991228871409788),(1470,1010270297069634516180458315824),(1471,229251731570708),(1472,1396161517908705302),(1473,14093884498192760496183),(1474,1540278906014556182),(1475,1445673074249875464),(1476,216190375977730056),(1477,69827377422368),(1478,136903425556564),(1479,255044968012293734397450125334),(1480,1720444884832018526),(1481,9371909852130196578344),(1482,86321730322579),(1483,117110270566547),(1484,1116993874939789438),(1485,235303877386260),(1486,176478126473248),(1487,66497856833787026402869393),(1488,1044953866242154565),(1489,1121489226686472340),(1490,7969822190145430036613),(1491,1134986279256465449),(1492,999887088206897294),(1493,175928370339857),(1494,9187334333802767368244),(1495,140200082071705),(1496,56494340003890612084253989675800248324),(1497,1013430327178879174),(1498,423386199433068564),(1499,140754602959038),(1500,8412399913481104171061),(1501,257522661627167870579594543126),(1502,4686035992510107721753),(1503,109413756493959),(1504,42540407589477549259031706479166587036),(1505,15053020599039849799746),(1506,56830784619348350871457587738250985476),(1507,77379554476576516559077533),(1508,9298113831801591341097),(1509,65288783368158364619120776),(1510,945894393560854487196821405758),(1511,1153045214162182297),(1512,9445746394417134698656),(1513,633901772974222062690248106024),(1514,7969822190145161576581),(1515,96724396570101606156312601),(1516,69827377741879),(1517,127005942538415),(1518,846777897163235461),(1519,1035944471051493460),(1520,186926976639058),(1521,6198808617041080418325),(1522,932341890627543176),(1523,828762946817564807),(1524,1040432681274491015),(1525,169328750534676),(1526,8560302678877800636552),(1527,9150521906049991196817),(1528,131403989049519),(1529,7748497031952146794153034841309236),(1530,4685968442362444513312),(1531,13208364209916567396390),(1532,1148541614534877334),(1533,7748766889280406320438367570681950),(1534,13577375654783514107952),(1535,101167352037439),(1536,8191183131675536392342),(1537,7969930302377627345032),(1538,97318457376933),(1539,1071978770998018193),(1540,127008022667411),(1541,572025879065829424),(1542,563005482919526417),(1543,1720444885033402430),(1544,846816276540187612969203023894),(1545,93701196901639459355156502),(1546,9445881505701738938530),(1547,140200014946457),(1548,129660983885312231360143385),(1549,136348636086288),(1550,6896232216620433909786073026838532),(1551,11807303344999421444116),(1552,1031448024021442708),(1553,202317321011248),(1554,118207835963539),(1555,118209647976595),(1556,1396163717401862163),(1557,1396149973036507155),(1558,136354743525417),(1559,1585336894333083680),(1560,1603372184301789285),(1561,56825896815999337094086801),(1562,108202698242201285109932073),(1563,108202698242202934377373737),(1564,140202229817551),(1565,136354408882380),(1566,1612358492500041798),(1567,1396183508611162150),(1568,11437373169107428777991),(1569,1004420928631717972),(1570,175928370511889),(1571,1022608598670481769261687382103),(1572,421967749017621098016838501415330152333316),(1573,193520556679200),(1574,122060287959175),(1575,25503432811),(1576,208915733127269),(1577,14020660528483910279252),(1578,1878069771070382116),(1579,25502392427),(1580,972895730905170070),(1581,25502392379),(1582,1026920227352682521),(1583,136353871487108),(1584,8191345273908451582099),(1585,67),(1586,127008492945623),(1587,122060220833942),(1588,140754602934455),(1589,11275468849),(1590,15385147564608570695757),(1591,114861087508177387602452557),(1592,13208337187768711176199),(1593,10330559504839539302405),(1594,10330559509787811454981),(1595,886471457437845056170932953120),(1596,1135029716073300092),(1597,13134568226422474448964),(1598,7674566190327542120583),(1599,12147720276),(1600,1026940575633997924),(1601,1711543788650209312),(1602,9408974521052444737726),(1603,89464348029139843910148101),(1604,127008023158934),(1605,1076480171736342663),(1606,257506036793989633953746812936),(1607,118210252169382),(1608,972895727079120967),(1609,210015244632123),(1610,104465886789671),(1611,981902929958592674),(1612,69293169508199212238631208339875635225),(1613,140754603065407),(1614,1819512527466668073),(1615,186923084324932),(1616,279240770760917012),(1617,1387164214258737193),(1618,15975263196342934249477),(1619,1950076232515371016),(1620,11363649242107862032389),(1621,37783433336941040001228877),(1622,127008492937429),(1623,7261652348774667755357265938145318),(1624,8560329700476840444040),(1625,13134550210372348256297),(1626,572025878663118880),(1627,2029380556482165260308),(1628,563017030878871584),(1629,122408425186410819356295234),(1630,119688342092277903713206338),(1631,84628386433217747979804692),(1632,140202162454711),(1633,13577366645385034596400),(1634,1585320400316006417),(1635,29319919473846178935898120),(1636,15385147564608570695748),(1637,8560248631284225745041),(1638,122105418738546643587923990),(1639,562984041973022742),(1640,8560262142083711697029),(1641,1044953874564259973),(1642,208915598770267),(1643,8560262142083242008711),(1644,70126110225840184721735812),(1645,8560329690579020873862),(1646,120411020517574),(1647,70126110225840185393381574),(1648,1819630178432114720),(1649,3579091735399373209620),(1650,131407076245695),(1651,1153061707776245966),(1652,972890232742617221),(1653,99516339634323),(1654,123615875086324775648419849),(1655,572025878931234864),(1656,999917878961954951),(1657,7674638264415596716172),(1658,1657394489109315631),(1659,28992053356),(1660,13208337187768913027151),(1661,68010231796101449700802584),(1662,1396172513025081391),(1663,11437445226701466550279),(1664,3456759802610970293228846808983953707041439748),(1665,13208337187768711651407),(1666,7674638256168252850309),(1667,1012738318503066872746860396548),(1668,1148538315999994054),(1669,1531279404347629573),(1670,1148554810150944999),(1671,1153045214162182304),(1672,4686036001857165107280),(1673,68010157747887788702957702),(1674,6936846558568276579038940627583052),(1675,572025879065509936),(1676,210564866326629),(1677,1035950524204638342),(1678,7969822201690503454853),(1679,756688860172288040),(1680,4685909891720541560854),(1681,15101255833),(1682,3579091736498884837398),(1683,999917878961954969),(1684,25703719034),(1686,69827377741886),(1687,37782510954692559136620573),(1688,65288783476248604302254213),(1689,13577290084191100600337),(1690,7969822190145161461895),(1691,972878684850626695),(1692,1720444883556876350),(1693,534845714237464599089913167912),(1694,4058752123909030936608),(1695,7969822190145161560199),(1696,4612122919274128080918),(1697,981899629007347752),(1698,563009333559033873),(1699,1720444883556851799),(1700,6198813158030546354216),(1701,1121527164670107745),(1702,6678478045741919027240),(1703,7859128219301800099880),(1704,8486358059002946240680),(1705,792313664997628419433094897696),(1706,70126184012817578937352326),(1707,9187523510828929777860),(1708,38387896264764402701156432),(1709,14647106643980540108804),(1710,1035925232349929606),(1711,1616862093402554430),(1712,1603340847884836900),(1713,436899197472735254),(1714,12617964804669589348377),(1715,169328482099220),(1716,1950076232515371028),(1717,84628017354219986402648089),(1718,1261061223655587860),(1719,12655038445049581330454),(1720,71946615422695656987404639681611186180),(1721,8560329700476303057032),(1722,572025876649533493),(1723,2150158273491163044391430960373764),(1724,170979897286676),(1725,77380661294707545201705110),(1726,7140200494150643926110192521371680),(1727,990910679572783237),(1728,8302034753247350333585),(1729,140203303690447),(1730,140202162692249),(1731,17114521753),(1732,9445881514501254799550),(1733,1387155418031472669),(1734,15089733919008555704326),(1735,8560329700476840345736),(1736,13134550210372281212969),(1737,38552175954769096140631403572157120561),(1738,77379554463065167384281233),(1739,257522057164172478927826354196),(1740,118761685901462),(1741,136904298913942),(1742,6789163013784072249489),(1743,1148557009912316094),(1744,279253416822439958),(1745,193520556703769),(1746,1121523315238346888),(1747,1143998428126150782),(1748,8302007711855222661255),(1749,1720444884832075831),(1750,9445881507353825247377),(1751,8191327264457945718919),(1752,1540298698364862486),(1753,1121523315238158504),(1754,122060220711047),(1755,4706088545755186001186284773867656),(1756,77379554490089514531528857),(1757,3456759802611396243639982158753626492445540356),(1758,136904701575303),(1759,12618036868861837647879),(1760,1396185707164614678),(1761,1396185707164639254),(1762,1616862088905768998),(1763,169334790332466),(1764,127558852354183),(1765,8301755493232384573575),(1766,15385134050509878386741),(1767,15101255815),(1768,1540282755445891091),(1769,25388475337674377253666820),(1770,1261023840260243476),(1771,1144014372185038888),(1772,1445715960773869616),(1773,1153061706366836926),(1774,8302034753247350751385),(1775,8302034753247350751389),(1776,77379554490088964776173728),(1777,11437553330685045284889),(1778,1657385142991847465),(1779,1062977070777794597),(1780,71946534327728328598774704618162470952),(1781,175928370511901),(1782,7969961801733610045576),(1783,70126220762173494038659208),(1784,7969822190145161576583),(1785,7969822202790015082631),(1786,68010047175511386971357332),(1787,21475344425),(1788,140200014823574),(1789,1121512867729973332),(1790,140200082071718),(1791,122060287959223),(1792,8302007711856162185364),(1793,9408654724793481052317),(1794,1148541614467506329),(1795,8523224517305122979973),(1796,9408961000358025027767),(1798,1589817399853654021),(1799,67964043233924354043150126101660057604),(1800,139654017433777),(1801,1153058408301519017),(1802,4686036005155297280032),(1803,15089819494550180372486),(1804,118779396986059571631013892),(1805,15237433991081979469849),(1806,122060287959187),(1807,6789122479188201341073),(1808,9298167940976408625307),(1809,343040685466027991641699281211697637982344),(1810,1878069767647412269),(1811,127008022913177),(1812,279253417023766550),(1813,127008022798502),(1814,136901479833663),(1815,981897982155833478),(1816,16710983764),(1817,136905171460294),(1818,1010265461440143036158426234912),(1819,7748415323678461416582051009650798),(1820,15089544747482167164932),(1821,1720497661725851751),(1822,14093884498193632993367),(1823,118210252177591),(1824,70124486732196270763475077),(1825,140204444491966),(1826,118209849516095),(1827,1540340480276619349),(1828,2150098843603716459575852614696964),(1829,41875063323312256233845407101609885820),(1830,238047824592932),(1831,127008022667414),(1832,1616862093402497118),(1833,77682892722613245707739286),(1834,238047958835236),(1835,1531393203801333780),(1836,14610321265866765189166),(1837,10330559516384881221654),(1838,21475041297),(1839,563005485268729888),(1840,10846928735012546469897),(1841,136903425753172),(1842,7822248250199667359828),(1843,954862087519248519),(1844,13577366648683569217577),(1845,1396163716931960851),(1846,3434717672510530924721753663605627746267725828),(1847,65289927187903518518485139),(1848,140203236507823),(1849,572025875844210726),(1850,215421516141055859897210675204),(1851,1657381842846081063),(1852,9408979014756534567118),(1853,571987392802979862),(1854,123709555400851),(1855,229253879062548),(1856,16980574422),(1857,15101255887),(1858,15385071003415039746116),(1859,2576128491667288936085707345477676),(1860,29058646064),(1861,25568985136),(1862,1387155418434150425),(1863,7932987261437885997188),(1864,140204712927415),(1865,8296300305348318085153005750108166),(1866,2150175604651270254801068891512849),(1867,1116979029519540358),(1868,252559716987521837668862312452),(1869,1148557008301646014),(1870,3136225744847934586905),(1871,19948751844240868136501252),(1872,810732054760554512),(1873,28412966877248818111520788),(1874,262470492037476332790507159556),(1875,7969822190145161560080),(1876,14906410421715883860000),(1877,999917878961954963),(1878,11363649242107862130708),(1879,8560118009301034123397),(1880,824258249356419222),(1881,1044962121572753543),(1882,108202698242201282962071559),(1883,119687567288493311217205314),(1884,1121500773102198934),(1885,9408911456361258516642),(1886,120960574496901),(1887,8117540287063663362181),(1888,11437373172956055117849),(1889,67103352950414751847989380),(1890,7969822190145161552008),(1891,11437445230550093045801),(1892,1720444885033345086),(1893,4686036001307274756144),(1894,1139528367697477686),(1895,3800484172986658979881),(1896,103374594950219900188172295),(1897,9187433380553473564713),(1898,9187518980837935972488),(1899,4381493223491685054086858595696774),(1900,8302007711856162185352),(1901,9408843898519966613556),(1902,1035945575865442455),(1903,8560262142083107987601),(1904,1121520017173307590),(1905,117107787350148),(1906,208915598884941),(1907,29058531360),(1908,8117414157133615939717),(1909,8265082710607388811401),(1910,27985436797),(1911,8560257638483614703761),(1912,2150190453584401461496005454520324),(1913,999917878962077879),(1914,574471886044236160316217000105),(1915,1441205211233648665),(1916,97318457409577),(1917,936836693155217543),(1918,68726724829216),(1919,563009329800912921),(1920,382851051994652701),(1921,28317776302989068642130713966038496449290116964356),(1922,14093884496543895789647),(1923,2150098843603384418180325745795078),(1924,616563963442890313427863593164),(1925,1657384043480219689),(1926,15089828501747556081668),(1927,208915598770235),(1928,855784546662424726),(1929,1720444885033345118),(1930,21475344429),(1931,175928370511897),(1932,1387190605624811561),(1933,262470492037476332793191866412),(1934,14647034586384019038212),(1935,229256563433508),(1936,1013431976379195575),(1937,7160227910472363520265322762674201),(1938,1819524075560099884),(1939,15385147574503235821645),(1940,762603103169222970812420751366),(1941,7969700589106596290695),(1942,9297920205609078169724),(1943,13208422760010325221414),(1944,563006585048571940),(1945,8560329700476840435910),(1946,995412629462950021),(1947,257522661737762750684671057940),(1948,6936696433976968110220),(1949,96725502829749450922336293),(1950,25502392365),(1951,13208337187768711503919),(1952,7932928706946014584982),(1953,500952475217239646101190400850580063199254),(1954,175925081907217),(1955,1013430327178879126),(1956,572025878663061536),(1957,574469467897403976686154186768),(1958,810723255983177761),(1959,8296352310013454361379438493581316),(1960,77077507516117049029140630),(1961,628948804149573897388857917638),(1962,6125021676485269176348),(1963,1117016417277452494),(1964,1004424226965717044),(1965,1157563658740170975),(1966,1468229559991721990),(1967,8276064949556856459018673599397954),(1969,3689691126247949647876),(1970,6789226076823037657140),(1973,1387164214124453908),(1974,140754603008175),(1975,9408875427564239454358),(1976,10920940892388331790341),(1978,1387137825308483604),(1982,7305658333200229924999),(1983,1013411083510292628),(1984,8412404431376664789092),(1985,14020088495455938846724),(1986,1441182120549867543),(1987,208915598770227),(1988,1035923583082487951),(1991,104465954168995),(1992,12617964804669589348371),(1994,4624924235346043490447374649688164),(1995,981897982156111924),(1996,855785096552431751),(1997,465527215438950560121555613528082893783062),(1999,981897982156128310),(2000,1013411081497002129),(2001,1135026966690889852),(2002,1135030815786934396),(2003,1144038015041675390),(2004,1035947774888738918),(2005,27985420389),(2006,55617266207344130883035289),(2007,2150175607069896720337864199553028),(2011,981897982156013608),(2012,8032096676863346030010875498766402),(2015,6715299436706505596949),(2016,6715425574331791884309),(2017,59243416400319521383055493),(2020,70126110225840185325715588),(2026,702640708921819161),(2027,93701196901641104059154454),(2028,13134550211474074664996),(2032,9445746397716005126301),(2033,8412399899736201928725),(2034,8412526029114077519893),(2036,1873511190358032392),(2037,88520953921552),(2038,65288783422205408773832849),(2040,756693258352263196),(2041,1013411082570768534),(2042,13577299093589848334373),(2044,105015642783906),(2048,1711436584656085029),(2049,1387164214124494893),(2050,3136189716049103593478),(2051,3136266277794537988117),(2056,13577272069241694453807),(2058,10847144917140509089798),(2059,981897979001675909),(2060,6863013048721104756898),(2061,855785096552456327),(2062,6789163015433339699335),(2063,8301863596116787011719),(2064,1008906931979452512),(2065,15089819494548301324294),(2066,1720444884831682607),(2069,1720444883556876379),(2071,549700692219197857197966205078),(2072,123707340431513),(2076,574473093789347045242760929446),(2077,6937351691901245574968838457573383),(2078,3800466176182080241686),(2079,15033172020),(2080,136351724003460),(2082,4685909891720541560857),(2083,1015860),(2085,1116978479696093205),(2086,13208337187768711438383),(2087,1148554809278136489),(2088,75263934134592488791523476),(2089,623991905946860888497117528197),(2090,1139547610023395497),(2092,1013431426018943123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2064695cd5f0265 0x5c44fe8a970712 0xeac460863f117e 0x357e37388cb0cc2) (w 0xc0c4598bff12d1 0x24bc5fb823d048a 0x2ffe31f88bf0b6e 0x364c144821b0f15)) (q (w 0x8f45ff88970116 0x17942db892f17ee 0x1b9c4658d5f1032 0x230431f88bf09ca) (w 0x9ba1d5ca1d0756 0x3d12373c8cb0d4e 0x302c3734bff966e 0x225c31f88bf0606))) (q (q (w 0xeac2e388c10ba6 0x34645b743ab943a 0x9bc46446e78cc2 0x30f2137c63d0c7e) (w 0x2c7c54b4b6f925e 0x302a58fc17113fa 0x2304049809718d6 0x1a9c46586a91192)) (q (w 0x346631f88bf04de 0x3b2c44b82ef06e5 0x210c4598389048a 0x8f458f8d19136a) (w 0x20642db892f17ee 0xeac35488c91182 0x232c272863f117e 0x19121b9c26f0d4e)))) (q (q (q (w 0x44482848438756 0x357e6358f449a33 0x3e847f98753103a 0x346442e8b11100a) (w 0x19047a983ed0f52 0x232433088430b8e 0x9bc35388cb0d52 0x139431f88bf0756)) (q (w 0x9be137865706e6 0x23423d8c030f05 0xdce1ce88b2811b 0x15d21d5c39d0d45) (w 0x40aa231c4630392 0x1d843af871b197a 0x1c6e64a85a08d47 0x210e6258c7711cd))) (q (q (w 0x1d041228c3f1a55 0x3b0a473c1330f8e 0x300e25d816902c6 0x2b163a087c11589) (w 0x339a61fc53d0ae1 0x12dc1f18c7787d2 0x132c64ac6a70a76 0x171c74182e49a57)) (q (w 0x2fcc45f4d9387d2 0x1e7c4be89991622 0x2fce50e86610f42 0x1794705c5b718f5) (w 0x3d9e18b8e489ec3 0x20327b4c46b138d 0x2b163458813158a 0x274a7b9c2952071))))) (q (q (q (q (w 0x1a8e52e89990d46 0x197a7bbc19f03c1 0x15827bcc4e10b8e 0x58c3d4497b92f6) (w 0x100620084a29ef7 0x2574015804f0f65 0x25d424c84970952 0x15643d0879f13ba)) (q (w 0x165a3d9c4890a4e 0x11e47cb42c18582 0x257e4af86a09f17 0x1cda7c6c43b1f15) (w 0x13f428088b91626 0x2874330826f1f1a 0x35a44024737918e 0x2c4c09c81e90cea))) (q (q (w 0x140425d88b910ba 0x1984137883d09fa 0x1cdc45d8f8b143a 0x159c463843b1eb2) (w 0x22fc606881c8acf 0xe0450e863f090a 0x3d642b388cb0d3a 0x140442e81e90ad6)) (q (w 0x22f4463826f107a 0x1cde0a183728acf 0x22f421d85671f15 0x25ce22b89728acf) (w 0x34247ac842518ed 0x25f460986709627 0x12b43ca878d0e82 0x20f21b9ca1d06e6)))) (q (q (q (w 0xdcc09c8ed70e6e 0x190445c84210912 0x121c2f283f91b7a 0x3d6443e863f117e) (w 0x231c50e866f0876 0x339c1eb85670aaa 0x22ec7ac869d084a 0xd8441e43739626)) (q (w 0xd044598b490286 0x1cde2e38dbd0b62 0x3bd419e83bd0d89 0x8f41a082671166) (w 0x36f42e387370b62 0x231c2b385550876 0x109467384890702 0x3d6434e869905d2))) (q (q (w 0x99e1b98b131176 0x140c42e81f11cbd 0x159c23482671172 0x22fc32f88c7143a) (w 0x231c21287470c7e 0x7dc74a42679eb2 0xdce26888ba8683 0xe7445981431825)) (q (w 0xbc24b85870ce2 0x225c1b988c30912 0x1d044ee897d1932 0x7dc2b087ab0f42) (w 0x22fc45c8a0d107a 0x1a74133863f0c82 0x28742b38f5908d2 0x13444634267918e)))))) (q (q (q (q (q (w 0x5ac5c588b286e7 0x232c7ac83730976 0x7dc4638a1d04ce 0x2fcc2ae43738ace) (w 0x7dc1b988bb0a4e 0x99c465856708d2 0x149c5f94373918e 0x1b1626a89968abb)) (q (w 0x20f42b0855d1176 0x1b143d988ba8abb 0x7c442e85031172 0x232c1b9883d0aba) (w 0x159c7ac846904ce 0x190428b4267918e 0x159c2aa826706e7 0x231c50e866f0876))) (q (q (w 0x131e26384b684cf 0xa2c2aec2b10669 0x311c12e8def1196 0x7f40f0473790fa) (w 0x2d741ce848705d6 0x106c79386611196 0x1cdc460894f1e9e 0x126444b802b01e2)) (q (w 0x109427584f7092e 0x145c21084891e46 0x196426d84071372 0x3d6446188b50cba) (w 0x99c2aa866f0876 0x25d43d089dd1166 0x7dc23485610f3e 0x101e4638a1d0ace)))) (q (q (q (w 0x59c77a821307e9 0x19844658f65073a 0x125c2c383bd0ce2 0x12240518425117e) (w 0x190445c85170c7e 0x19bc46185d306ae 0x19662528555143a 0x231a32ec5e51e15)) (q (w 0x16f432e46718c7e 0x196444b8671117e 0x25f44ee88b30876 0x15843d287dd0f42) (w 0x28742b381f708d2 0xdca203c407118e 0x19bc21d8373884a 0x231c2b38555143a))) (q (q (w 0x19760498a948cb3 0x139c32e86410841 0x1554337843b090e 0x19644638a1d0ace) (w 0x22cc203883d152e 0x2e41dd4407918e 0x6345088111023a 0x195c5d2465983fa)) (q (w 0x20f427386590c8a 0x7f446381f71e9a 0x34942928f828c8b 0x125c24c802b1cea) (w 0x15843d089dd12fa 0x140c45c84890c8a 0x13ac7ac88b5034e 0x101c7cb848709ee))))) (q (q (q (q (w 0x99c4638469143a 0x99e2b385550876 0x7c43258e5f117d 0x19bc133842110ba) (w 0x15544638469143a 0x155421d83730ace 0x231c50e866f0ace 0x115c263851684cf)) (q (w 0x20f21b9c43b084a 0x1d6a203c1f70d8a 0x2ce467085e50bd6 0x1d4c32088b912fe) (w 0x230c2b087ab0f42 0x6c0b588b308d2 0x21f425d8163084e 0x3e5c20384d1189a))) (q (q (w 0x155413388bb06e6 0x231c50e866f0ace 0x225a133c43b1eb2 0xeb417783030516) (w 0x8f42ff86a10702 0x231a1b9c5a30b3e 0x2f32210c8b90c82 0x121e3008a5d1332)) (q (w 0x1d62263cc7119fd 0x125c24c84f78056 0x168e64b84b88acf 0x18d425b83d70b3d) (w 0x19662428dac8c8b 0x232a338c53b1cf1 0x30bc42147478a9e 0x1ece05e8f968eb7)))) (q (q (q (w 0x210e1e580b10885 0x15c24cbc07918f9 0x159a508c57504ce 0x1f622b3c4890a42) (w 0x48452c4a959d0a 0x24bc2db89b694b3 0x2c4e0b48f7a936f 0x140c5344b498976)) (q (w 0x4245548ae294d3 0x1e844ee87ab0e6a 0x25ac4be8b329553 0x1876174861c979b) (w 0x2a562db8a950c4d 0x2fce1e78e8f1911 0x11dc1e287550ef1 0x1e9c0288447060e))) (q (q (w 0x24bc2d089b71ab2 0x19842bc86010b6e 0xd8442a44478bca 0x201433a4755915e) (w 0x1e9e3308a7c8ef3 0x2cfa4dbc0ff1c31 0x3bea59fc36f0566 0x3ec4334c2f8902)) (q (w 0x7c44f04c77908e 0x33fe01183c29933 0x126c31c86351b2d 0x35a630e85ac9ab3) (w 0x2a2a6d6c1290081 0xbfc1c84b87970e 0x4a41dd4def85ee 0x144234e19822e))))))) (q (q (q (q (q (q (w 0x144504e5f908a 0x4245954e79913e 0x122451f4b2b95ba 0x252456e88729d0b) (w 0x2462747c909118e 0x1e5274ac909000a 0x357c40d4e899d12 0x13f42838fb69abf)) (q (w 0x3c8e1808f449deb 0xeea7a6c64b1261 0x2882092c115024a 0xea433c82cb085e) (w 0x10be6418c5b075e 0x1c361ef870d2029 0x3d3e19c90150675 0xaa61d382a90ce5))) (q (q (w 0x3d6610184e515dd 0x3d9627e85070fd1 0x3a027bdc19d03c1 0x14f47904e818c7a) (w 0x1b162a386c49e43 0x22025e7c4e3179d 0x13444f94881840a 0x136626c8a589f07)) (q (w 0x1192455cd751155 0x175c2fa44658aa2 0xfbe1f78f328beb 0x35ea386c0510e19) (w 0x7f40704a598022 0x56e4e0815a81c3 0x3cda6bac41d1e11 0xc045814d7b8b72)))) (q (q (q (w 0x2f4e2718bd29607 0x177a573c5b915cd 0x318c0a545df811e 0x3c260f88d7c8297) (w 0x1042217cc57085d 0x104a799c09709c6 0x40c4644f378792 0x178c6f34f8b90aa)) (q (w 0x25f41de86791e3e 0xc446bc833a9bcf 0x126462b84f69f1b 0x14dc7f044f7892e) (w 0x66c7174f938a02 0xa541bf4f9d833e 0x3ec6331867486ff 0x3ece0fb81431a49))) (q (q (w 0xc44712865315d5 0x125c0158e750d7e 0x1e840a3814513ba 0x12242ad8ce31a4a) (w 0xa7430d8eba95d7 0x2b461742998532 0x14be276852e8c37 0x36aa617c5011b71)) (q (w 0x1d160f483890e8a 0x359425585250e19 0x4047f44db98286 0x26343f28f2700e2) (w 0x3c9c1548a209ceb 0x1e543c6875312fa 0x9141218e751aca 0xcf4296852b047e))))) (q (q (q (q (w 0x50c24483890fea 0x14f44498bd09ceb 0x1432389029d77 0x11e47d44f279226) (w 0x14440ff8c3e9f6b 0x3c9a61fc4cd0d52 0x3ed42b74fbb8a7a 0x3c9c28881ff1566)) (q (w 0x14e42998fa89f6b 0x20e27dacf271f6a 0x3ed67da8fbb03fe 0x3c9e7da84cb1e4d) (w 0x66c0de8b3f03c1 0x7dc5244ba99752 0x15240fd84369493 0x1a9c09c8fd69f6b))) (q (q (w 0xc4409c8dc3129a 0x121427c8d129f77 0x399c6e54d139f4a 0x372e18d82031a26) (w 0x3e946f0c5371bc1 0x24e27dec4e50406 0x24cc1eb83e9187a 0x1f0c266863f096e)) (q (w 0x12ec09c8dc30e7a 0x25327e2c4cd0a7a 0x32562668fc5192a 0x146a7e2c50f1f45) (w 0x10ec2ba451b884a 0x53c7964fc78ae2 0x1d542728209032a 0x4240818f8b10ea)))) (q (q (q (w 0x242c50e89b301d6 0x2372796c8af0c82 0x3f2e50e8c9502d6 0x24cc7e6c94115ad) (w 0x246c320890b0c7e 0x35a27e5c8af1f96 0xd5c12e82130d4e 0x3eea6b4c4e11c26)) (q (w 0xaee50e83110576 0x35a64f283e51ad1 0x24e42e982bb11ba 0xaee4578f2d1f96) (w 0x3f344574f2d9b36 0x1904485863f1266 0x3f2e7e483f49f77 0x3eee7968fbb1235))) (q (q (w 0x413c4a686231ea5 0x174c50e863f09c2 0x2374320890b0912 0x3f12311c91b0292) (w 0x343c68985771f26 0x6646de887503fe 0x138431186570eaa 0x3eec49c814911ba)) (q (w 0x22bc15d8f2d1236 0xaee320890b143a 0x23740a18d9b1235 0x4e4457875506ae) (w 0x4e46cd46238576 0x52456b89389a27 0xb1c42a814311ba 0x4e43118d131236)))))) (q (q (q (q (q (w 0x1904499890b0576 0xaee45789410c7e 0xa12163c9410145 0x8347f6428585de) (w 0x7cc1838ac28c47 0x366e320890a9a27 0x36f62d685ff1b55 0x3cb62728fbd14c5)) (q (w 0x3cb46e58c2f1f49 0x13945318543143a 0x116c2e38ce494c7 0x1a7434c865f0302) (w 0xe92672c20309ca 0xe0408483a583da 0x2e9c111869d10ea 0x12144998c2f1062))) (q (q (w 0x60c0c0863f1f4a 0x139450e82bb19ca 0x60e5318d9b0a86 0x24c41883010749) (w 0x24e42e386b50826 0x362c39589771d8e 0x143c21e88750212 0xaec7d28fa30aee)) (q (w 0xd7c464831109ca 0x25341ac88dd0712 0x2e9c56c43a58306 0x30bc2ba8875090a) (w 0x253415d83a50a6e 0x23241ac88dd0306 0x80c2728d0f06be 0x3e8c28385768307)))) (q (q (q (w 0x60c4858de11f4a 0x60e10184e51a1e 0x3aec5e884571f45 0x80c27287970d8a) (w 0x24e47678a1c874b 0x17147bc8ba71266 0x298e15d8183090a 0x77473380c90189)) (q (w 0x190c7008aef1802 0x298c46e815706b2 0x14dc61784f91bc2 0x80c2728fa5084a) (w 0x1ad45d383288193 0x80c15d8157143a 0xca6272865f0b6a 0x3de4499833f1271))) (q (q (w 0x232408482bb0b8a 0x143c43a85071216 0x60429b85411f46 0x139410180c90aee) (w 0xca64d9832911ba 0x3de40498d1b0881 0x60c1948d370b8a 0xe9406481810aee)) (q (w 0x3b72064c4e50406 0x64c22084b508ba 0x121404981810aee 0x3de42e284e5041a) (w 0xaec1818e7a8307 0x253450e815711ba 0xca606481390d4e 0xaec1818aa11265))))) (q (q (q (q (w 0x1a9c4a683890622 0xd2a064c63f0192 0x1d3c6fb43a586b2 0xe9411e8b4516b6) (w 0x289c31f89330576 0xca406488dd06b2 0x180447340c9943a 0x102421e8cde8653)) (q (w 0xefc226852e874b 0x29146e1895d095a 0x50c4bb897514aa 0x246c39587330912) (w 0x3e2c4998c95142a 0x26cc31f8a1d0d6a 0xaec2aa88f51282 0x190448580c910aa))) (q (q (w 0x13e6408833a8883 0x1c42297c67f1485 0x104c034827b16a2 0x88c244852f077a) (w 0x30422e2c3030b7a 0x1e3413d806902e6 0x14bc1de8b510e22 0x20c424283030912)) (q (w 0x138411185bd1606 0x19fe15d80c910aa 0x253432cc6a70cb1 0x13844a0874b12c6) (w 0x3bc43028aba9023 0x204451b8f6b0cfa 0xf044a083150d7e 0x171c49c84890a5e)))) (q (q (q (w 0x2c0c41884850b8a 0x323403688f509c2 0x88c2de83030cfe 0x171615d80c910aa) (w 0x1afc5a38a371021 0x323403685c50cf6 0xc0c58188310cfe 0x215429783c111ea)) (q (w 0x16f411184890192 0x19622e2c91b0576 0x17146cd465989c2 0x19fe2dd8bfc8b8b) (w 0x85650e85c50429 0x110446e816b13ed 0x35fa10ac21509c2 0x3e2c6cd44418a16))) (q (q (w 0x32610a80c91366 0x13ea10ac839192d 0x3cea2e2c19f0a02 0x145a408c7410ea6) (w 0x239e0e181dd09ea 0x25224fbc08f1c81 0x18fc4a44a278192 0x27743d08c4a948b)) (q (w 0x22bc5228b5494c7 0x50c1228f8c95b3 0x3c34652878895df 0x2d5652289329607) (w 0x249c2938489131d 0x88c5aa498f944e 0x39343ca4bd1915e 0x2d125fecbd10622)))))))) (q (q (q (q (q (q (q (w 0x28dc3a583031f0a 0x28dc1904b45957e 0x2d541888b450e22 0x22bc5e88bfd12ba) (w 0x29146518932968b 0x26347c84bd1915e 0x290c1e083bf0d86 0x3d7c18884891c2e)) (q (w 0x28dc4ba8a550f0e 0x88c5e8872b0e66 0x14942908a451266 0x122447a8941168a) (w 0x2b644578a27124e 0x1c4c13a4a439192 0x20c45d381f908ea 0x289c4938139150e))) (q (q (w 0x25242738ad9115e 0x9d418286d28e27 0x1c4c19d4b4584ee 0x3dc5a2870f12ee) (w 0x3ac7c581030216 0x22bc1228ad914ae 0x23241888a43089e 0x13c419b47138912)) (q (w 0xc444a083030ca6 0x23d411086bf043a 0x113c1228145043b 0x51645784890622) (w 0x8741de80f70935 0x2d6c13c8069081e 0x1ce439e830313ba 0x5140c4833b07ae)))) (q (q (q (w 0x113c1228ad909ce 0x25242e684890622 0x51645782231266 0x51442a8f8b15dd) (w 0x23244578a430e26 0x87667e8dba828b 0x10320a2c9b30289 0x67c4af440d8792)) (q (w 0xbfc10f8ae689e3 0x1ae479f87211cb2 0x39ac19e85a10d7e 0x9144bb8a5d06da) (w 0x51c5dd436d8af2 0x2eac369471387ba 0x1c5c3c3827b0da7 0x3dc3dd896b0ea6))) (q (q (w 0x14bc7ec81030216 0x1b4a3c3c2230912 0x123a369c10301ee 0x1adc5be86d51492) (w 0xc5444346d58d86 0x9ec4a786d30daa 0x1d2c388878d0fb2 0x1e1c1e082230912)) (q (w 0x40144ae427b8606 0x3adc736870f12ea 0x17a45a880f70d72 0x9ec51b896b1482) (w 0xf041df82230912 0x1ef213dc3030f0e 0x15e413d824707ba 0x250449985c71272))))) (q (q (q (q (w 0x51456c894911ea 0x22bc1818a27124e 0x252450e89490b9a 0x173650e894884f7) (w 0x190c42a8f8b131d 0x23744a48abd1292 0x1a0c356827b028a 0x312c6bb427b944e)) (q (w 0x1cd433e89328da7 0x157c30587ab148a 0x2504292846b1082 0x249c0fb8ad911ea) (w 0x1b42e68103144e 0x19ec361455f915e 0x23ba305c7590836 0x40c247860b0866))) (q (q (w 0x1e843698e5a8c17 0x126c3c489dd0dea 0x1b4038855f0c16 0x2b6424488f51282) (w 0x40c24788af0606 0x1734513892703ee 0x157c35a8a648abf 0x252451389270206)) (q (w 0x157e45785cd15b2 0x25342af85cf10a9 0x25240a288dd04f6 0x392a13dc2c7028b) (w 0x24e409b81fb1d8a 0x139c31f89330b6e 0x249c5268875012e 0x1d5442a831b144e)))) (q (q (q (w 0x25240a2827b04da 0x3b1401e8b30858f 0x104c1008ba30e52 0x20c404884e70822) (w 0x16d4163846908ea 0x2154513892704f6 0x25240a2826d0eaa 0x79c5d28b7a858f)) (q (w 0x157c0f888748abf 0x1d540f384e70e52 0x25240a2885504da 0xb1e1638a27124e) (w 0x84a13dc5b504f5 0x1bac623894d073a 0xd5c0a481391cb6 0x5bc2db88dd1272))) (q (q (w 0x25045aa80a303ee 0x5144a48a27124e 0x252450e82c704f6 0x84e1f48eee828b) (w 0x37c213dc5510aa5 0x2fe2163c15d09a6 0x29aa2a9c4cf02a6 0x408c786806d00a6)) (q (w 0x2c0c5b540538202 0xb3c16980530932 0x1c945108c9d1dee 0x149424481f70836) (w 0x7dc53140538a42 0x10cc216897e859f 0x12240fb82cf092e 0x22e445d86dd028a)))))) (q (q (q (q (q (w 0x1f747348250859f 0x3bdc2ad82d50f4a 0x1d743908c9d1d6e 0x29ac81187770d72) (w 0x230c3a986f51906 0x125c16781f7116a 0x122424c810101e2 0x1b7445c814518b6)) (q (w 0x39a42b342d39176 0x320c77b8a2105aa 0x327453586f30ea2 0x148475b87250d72) (w 0x1eac3f1855b0a4a 0x22d44618c5b05a6 0x40407882cf03ee 0x122436e81450932))) (q (q (w 0x156a169c8b91176 0x27ac53582d59f5e 0xb4c40288030dea 0x230c24c80f10202) (w 0x22ec24481f7116a 0x5e2169c2cf1172 0x1484253841b2046 0x156c62d80530a4a)) (q (w 0x1e844018c8314d6 0x277452a87530dea 0x51416782d30f12 0x22d446188b90dba) (w 0x5fa029c8bb03ee 0x1582167c17919da 0xb4e2ad85211786 0x3a8426982c70fed)))) (q (q (q (w 0x129e2a18a108867 0x3c3a2afc3071e89 0x16b22b3c3851d16 0x17fc46385c714c2) (w 0x1c5c3ee88c11cd2 0x87c40288011816 0x182e33085bd160e 0x319235ac7191109)) (q (w 0x3bf2369c53b0996 0x335a36ac85d03e2 0x179459946dd87da 0x16f44b589af12fa) (w 0x1c662e38d568e1f 0x2e1a029c49300a5 0x11bc0f9841b1e1a 0x223462888ca88df))) (q (q (w 0x207404487a920b2 0xfb403481ff08de 0x13846ba84090826 0x1c6445d8053117a) (w 0x230c38783bd0782 0x171c249857d116a 0x179466a883d08d2 0x25ac4d7897d18de)) (q (w 0x5043bb446f8b7a 0x27d43b384991e86 0x1ffc39187210912 0x159c6288cf51176) (w 0x230c4658d930c16 0x26bc2f285bd116a 0x230446384210606 0x230446385c71a1a))))) (q (q (q (q (w 0xc0c4d78e690bfe 0x159c6a588bc8acf 0x1e343ec8e690bfe 0x3bfc42e846f0e22) (w 0xc0c4d785e5107a 0x230446384210b8e 0x29546d88b2488df 0x122466484970f1a)) (q (w 0x22ec1eb83bd0272 0x84c20884131dae 0x1b5440e8ea10dba 0x9bc27388bd08ea) (w 0x16f443e846908de 0x10842e389af0bca 0x2252109c8c1118e 0x84c4d785e50b7a))) (q (q (w 0x108666a898c8427 0x11be4598a970cb9 0x15e43e186d5186a 0xf5c40e81710426) (w 0x1bdc75083bd0816 0x17947858a0d08d2 0x9bc45e85bd135e 0x18c1dd4567918e)) (q (w 0x1b760c98ba51d8a 0x17942b388010cf1 0x12403a4567935e 0x2b9c61a8279044a) (w 0x1b642378579048a 0x29744008cd50836 0x1eec3d887b70e2e 0x2074506856718f6)))) (q (q (q (w 0x3c2c37b846b08e2 0x84c2de88b51186 0x22f436a830302e2 0x26bc2f288c704de) (w 0x4e4263836c8093 0x10cc0c988b31176 0x207475082070cba 0x1d042bc88b51186)) (q (w 0x8943eb8a5d0fc6 0x18c47c38a0d1ac2 0x84c4b586d51622 0x9bc45e85bd0bca) (w 0x1243ec897d118e 0x9bc45e8b3d135e 0x16f44d785e5118e 0x196c64d833680eb))) (q (q (w 0x1a4506840f1f0e 0x30d413c85ff07ae 0x2a5c46582450266 0x31ec1de8075163e) (w 0x1c5c4b5897d14ba 0x1f8c3ec87d70e82 0x5c418188c70092 0x15e44d785e50b7a)) (q (w 0x79c25340498426 0x10b466a8a2080eb 0x1d2c4be82079e1e 0x9042d0436d875e) (w 0x3b9c3f144338c0a 0x22d4461836d0c5a 0x33e418189af0bca 0x84c2bc88bb0866))))))) (q (q (q (q (q (q (w 0x3b94392436d8b7a 0x21c47928cd5089a 0x30f440c8ecb1316 0x22d446186610c16) (w 0x26bc10985990bca 0x1814103446f8606 0x3c2c734821f0c06 0x25ac4be87d71ac2)) (q (w 0x17942de87bf14ba 0x14c45e42078606 0x129e26884e11372 0x11be4d7892f08dd) (w 0x232c2ff8a29118d 0x1d41b6456788de 0x166425386a71c12 0x1e2c10f846f1196))) (q (q (w 0x2a5410381331166 0x84c46188b50bca 0x26bc024883d0ace 0x22da03ac8c70606) (w 0x20f403a88bd03ee 0x1d658a89af0092 0x40ea099c0530d99 0x1e7c3a086f512ea)) (q (w 0x1c8c3bb82d30f56 0xe0c1c3889d0ca6 0x50c0fb848916d6 0x22d446188b3143a) (w 0x84e18b8da0840f 0xdb64f58e9305a5 0x3bdc4ea87510492 0x11be0fb814305ee)))) (q (q (q (w 0xdb60a1836d0ea1 0x3c5c3a4874d1386 0x50c45a88c303ee 0x50c51644a79166) (w 0xce22d0c3a90acf 0x182e4bb8975170a 0x17ac2268fb10835 0x32e470d860b12fa)) (q (w 0x18cc3a4874b1d26 0x230c2d08da10752 0x22cc0a18a1d116a 0x122474484ac8b43) (w 0x10441eb86cd0286 0x174c2708095090a 0x22f403a88971166 0x16840f9881d094e))) (q (q (w 0x14043d980d48cbb 0x197441c856f05de 0x225c2708095090a 0x79c25388bd00ea) (w 0x7a442e81f3103a 0x22cc3fa851f0b42 0x1964465465d943a 0x207425388bd0cba)) (q (w 0x128a2d0c5a103e6 0x1d444b43d387a6 0x1b562da8d688cbb 0x230436cc5b71629) (w 0x1d444b802f0daa 0x230c2d086411172 0x1b32137c26f107a 0x18fc45f85b7005e))))) (q (q (q (q (w 0x22ca2d0c8c31182 0x22e401786d50e5a 0x9bc1c088c30c82 0x2fc46a8426f8b42) (w 0x9be137865c8b43 0x22cc6958cef1195 0x287431f8e13117e 0x2844102881d060e)) (q (w 0x9bc45d84cd0a7a 0x1ddc39046cd8cba 0x1c3e2e488588dab 0x3e5c28f842b088d) (w 0x2dbc1eb8bb31dc2 0x1554741863f117e 0x23044658a1d099a 0x1a9c13788bb1b26))) (q (q (w 0x23c209426f8d9a 0x11a47a5444787a2 0x1cb60478cd08d9b 0xf5c5b787471691) (w 0x12f41f488c1143a 0x174c39687479626 0x22fa396c63f117e 0x354a3aac63f0e8e)) (q (w 0x297466a859f0c06 0x1f643eb875312fa 0x15e42db8d330fc6 0x369420788c107ae) (w 0x7e41838755011e 0x1cb42408439103a 0x22f445a88c30856 0x22fc2f285d304de)))) (q (q (q (w 0xdca21cca1d0c7e 0x86c62a874b0f7e 0x16dc2bc86571b6e 0x28744608b6f1196) (w 0x339c13788bd080e 0x23045b788cb1db6 0xccc1eb83e307d2 0x287431f88bf0ba6)) (q (w 0x368a1b9c08f0872 0xd843dc883d13d6 0x16642db838d18f6 0x28742f2826f117a) (w 0x195e76d86ac880f 0x3d4c3098d090019 0x11a420388c11a96 0x10441de83cf007e))) (q (q (w 0x1c0478373081e 0x174c199826f117a 0x1d1c21c863f117e 0x2b2a1b9c63f117e) (w 0x56417144078a3e 0x7c441e885d06c2 0xb8e13788bd03ee 0x20dc25d8381080d)) (q (w 0x2874330826f117a 0x28cc32b84b6880f 0x174c1378a1d0cde 0x5ac2034439811e) (w 0xa2c4fb9018880f 0x334c76d82990c1e 0x17942db8b3d103a 0x10e41f184071196)))))) (q (q (q (q (q (w 0x23c70989e71182 0x22f450e887d0ba6 0x22fc1ab82e304de 0x1d541b988b30c7e) (w 0x109428b42998cba 0xa6409942e3883a 0x104a099c26f117a 0x3ac03484a304ce)) (q (w 0x22f40fb8d6d02fa 0xa6445d814304de 0xdce2ce872284cf 0xef46d18b2f0d99) (w 0x22f409988970ba6 0xe0475c440784de 0x4e40a18c451166 0x1a404a817d103a))) (q (q (w 0x10e613788bd03ee 0xe7439b901b1aa9 0x359446588b306ae 0x7dc20783d715f6) (w 0x4cc44b85d3077a 0x22e4244826f117a 0x25d414c88bb0c82 0x1e7c3a986f50872)) (q (w 0xa6445d84070f56 0x2eb2203c133112e 0x1c3c12e86ad0d2a 0x3a645c0878e8873) (w 0x39aa28bc73b1556 0x382c28b84911b72 0x99c1e688bf0bca 0x7c2e988b91da2)))) (q (q (q (w 0x225c103838702fa 0x22cc03a84a70286 0x22f40fb8a1d116a 0x101c14c88bb04de) (w 0x1ed439d86c91556 0xd5c21c8e12803f 0x3d8446040758666 0x7c31f8075117e)) (q (w 0x9bc50e866f0f6a 0x7e0998897080e 0x1ec452e82cd06e5 0x179446185b71c16) (w 0xe1c1b94267943a 0x230403a88b3094e 0x19bc2f28f0f04ce 0x1d340998897080e))) (q (q (w 0x28743d182d30ffe 0x7c46188b503ee 0x9bc45e82991176 0xec11d401f962a) (w 0x5d414582890562 0x207203ac5d30ffa 0x79c100897f08ea 0x16dc46080751746)) (q (w 0x22f450e857d0bca 0x7c41e836104de 0x22e414c88bb005e 0x2a6a099cb151186) (w 0x12458a417583e2 0x4ca024c01f107a 0x12444b80970c82 0x37aa00fc01f107a))))) (q (q (q (q (w 0xe1c77b40498712 0x225c36c802e8267 0x22f4273883d00a6 0x134445d89b904de) (w 0x129a017c8c3003e 0x26e413788bd040e 0x139c41e84d11176 0x8c47034207803e)) (q (w 0xcd480d81610f52 0xd5c1ce825d0292 0x2304029889710fa 0x122457d88cb005e) (w 0x26e4273883d03ee 0x22f400f84d11176 0x81a0a4c20704de 0x23040a483d713ca))) (q (q (w 0x14c44b85d3005e 0x134427389b9107a 0x7e13788bd003e 0xbe0b5854f18cd) (w 0x1af2029c42f0ac1 0x7c40294149870e 0x150c0ff8aa6840f 0x99e2128ce68463)) (q (w 0x37b210ac4cb0429 0x7c463426f8406 0xa6609d8d00803f 0xcd64fd879b0025) (w 0x3e021b9c02b0d69 0x13746bf8a871462 0x5547c043cd8242 0x320413d8726880f)))) (q (q (q (w 0x6740cf819b0542 0x7f44448a0b03c6 0x9ee05680ab080e 0xe5c46a8b831269) (w 0x24c221cc8891ff2 0x154464044a78c82 0x14dc2a08c808a2f 0x15342a38c808b3b)) (q (w 0x149c4c98da08c1f 0x119a32bc1f71ade 0x11f44b240cb8196 0xbb406684668cbb) (w 0xf32066c9350c2e 0x164065461780f2 0x32e2448fb280b3 0x349409c8b4d1261))) (q (q (w 0x3fe40fb8b0f003e 0x2ac44480cb11aa 0x1449984890a3e 0x167448f860f1222) (w 0x32e2538901015a 0x9ec0cd80790e4d 0x183c2ce81fd03b6 0x32c4258407015a)) (q (w 0x444074427b814e 0x101c05c81d10e4e 0x32e05380cb1096 0x22241cb8ae51269) (w 0x9ec21c880b12fa 0x1449980ab0196 0x129c480859d123e 0x32e056860f1222))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c0d081bb1695 0x2ec05c8c810542 0x2b40558889017a 0x3320ddc0cb014e) (w 0x244432e891f1a42 0x154031806111aa 0x3204393816702d2 0x67c0cd82a10272)) (q (w 0x6ec0f08f7b03c6 0x2b405581fd1112 0x32c2538901014e 0x212c822891080c7) (w 0x19c48f840702d2 0x16406a845708fa 0xa841d082e105b6 0xe5c49a8ff911aa))) (q (q (w 0x92c1ef40599112 0x1db46b28e870ebe 0x2a7455582a9067a 0x20343a9874112fa) (w 0x17fc34588131016 0x1fd423e852b08ce 0x4114499891f0cc2 0x212c48880050912)) (q (w 0x2b3409c840702d2 0x16414e836900be 0xe04475892d088a 0xe5c49a8ff911aa) (w 0x15ba02cc0431112 0x247c498850109c2 0x7f42428935208a 0x2404822891f0196)))) (q (q (q (w 0x24d47fc88d5094e 0x22240558063072e 0x212c48880ad1902 0x67c0ee840702d2) (w 0x2b40fe80591902 0x32c2538901014e 0x3f9202cc0ab00c6 0x3b7a02fc9310c86)) (q (w 0x121427088a50ba6 0x1984475892d1cea 0x247c49880051266 0x35e419c8317208a) (w 0x58c425891100be 0x66c0ee8139080e 0x7f402c872701b2 0x2b425383d51202))) (q (q (w 0x23541c080cb014e 0x18c1cb89351ff2 0x13ea02cc8890156 0x320439380e9036e) (w 0x75405e80b9039e 0x29c065806300b2 0x2c3c4994059815a 0x444425850500bf)) (q (w 0x4644808117003e 0x76405e8c8118c2 0x19e587801e80c7 0x19c499837715ed) (w 0x45c480884b00c6 0x7f444481190222 0x18e05d819b00b2 0x30944cc895b1221))))) (q (q (q (q (w 0x32e1c08ae50ff2 0x35c58780931095 0x336289843b1202 0x3a639a8811157d) (w 0x2a1a0dbc3611b39 0x2c3c425893109ce 0x3346408b411202 0x24cc48f80cb126a)) (q (w 0x2cfc1bb9059003e 0x18c0de81bf166a 0x7f444480bd0176 0x3202031c19b00b2) (w 0x13d4069843b08b2 0x22240de81bf167e 0x239c00289108197 0x77402c859d0c1e))) (q (q (w 0x24ca066c90103fa 0x6e4066851500ce 0x7f402c81dd0196 0x7dc66340cd9202) (w 0x247c241859c8373 0x34c03484690372 0x3340e18b3f019e 0x46408881171096)) (q (w 0x77428f80cb01d6 0x1640fe888900c6 0x11f482c40638336 0x25dc760801e8197) (w 0x5f41cb86eb06f2 0x247c32b81f7126a 0x33c06980690196 0x2ea446a81bf1222)))) (q (q (q (w 0x38c0b18f391096 0x101c0ea81d702c2 0x22241c080630272 0x18e0cd805903fa) (w 0x2402065c4f50a2d 0x2cd45a0801f02de 0x78405e80bb1902 0x32e0fe88890196)) (q (w 0x14942b38e930835 0x12246b18fb30752 0x32c21585131202 0x23ac4968657126a) (w 0x41c59a40cd83ee 0x5bc7d9801f0a3e 0x32c28989010912 0x22240668389126a))) (q (q (w 0x15040f040cb83fa 0x32c48f9059017a 0x212c46a81bf1222 0x101c0b080e302c6) (w 0x66c02c81fd0272 0x3d8c24b40cb80c6 0xe1c6b880cd8f12 0x122418887150706)) (q (w 0x332083c8fb0216 0x1c5408380e90912 0x23ec0db810b114a 0x36449684891262) (w 0x3361888b0f1096 0x24442a78bd91269 0x24c2066c51f019a 0x212c06688d50b4e)))))) (q (q (q (q (q (w 0x10ac2898901161e 0x2f40ef84f51902 0xddc4998b35003e 0x7f40cd81db0176) (w 0x2ee448040cd9112 0x3340df81190222 0x2cd41bb801f1266 0x222406581db0176)) (q (w 0x18c0cd805903fa 0x212c28a805e8197 0x44405e8c811202 0x76c27a801f0232) (w 0x70c4ce81bd03be 0x66c03180cb1e72 0x186a02fc05903fa 0x187c407406383fa))) (q (q (w 0x32e24c8b2d13ba 0x143c640847d1df5 0x1c9a066c1ff0a02 0x34c5d480d10112) (w 0x320405e805908fa 0x7fc287859d0a02 0x33602c80cd1112 0xf4a069cbf3081d)) (q (w 0xc647b340d98a0e 0x5be0408d34820f 0x5bc0dbc14f0775 0x246c0a2890a8373) (w 0x73e2a282668377 0xcfa0eac24509f1 0xc440ea41d78206 0x76629b85c483ab)))) (q (q (q (w 0x6862a281a11445 0x26940c680810775 0xa762a284ba84f7 0x3f0a154c507141d) (w 0x302453842db8112 0xb1c7a08bd50776 0x104a170c15f09a6 0x3afc01883e90baa)) (q (w 0x132c23f850701b2 0x5941dd4031879e 0x135c15440d982da 0x5b6081890282cb) (w 0xaa65458c190ea1 0x17ac4ee897d09ed 0x3bf43a585210a4a 0x12241818a8b1286))) (q (q (w 0xcfe57f83a6862f 0xda626d84d11d99 0x20fa033c0670309 0x37641d743a1961e) (w 0x10e626881ba87a7 0x363a22bcdfb1089 0x152421b445989a2 0x11f64cc8e3c886f)) (q (w 0x71e35484cd038d 0x2c043a5863316fd 0x129e06489268907 0x243a27ac5350d39) (w 0x273c33944f7800a 0x38442ae8ed489f3 0x16b4197845f07f6 0xd5c2e4801113ca))))) (q (q (q (q (w 0x1a5430e432f84ba 0x16b4197845f13b2 0xd5c2e4834713ca 0x190c00f432f84ba) (w 0x20fc282cb0f07f7 0x237426d84e7119e 0x32ec4b14517865e 0xcbc1b485168abb)) (q (w 0x352c7ad84b686d3 0x7c587883f163a 0xda42e4864307d2 0x145e19788dd11a6) (w 0x2b8c0f389671fd5 0x27d44f58075032a 0x20fc3ff8803012e 0x190c00f8b0f0cf2))) (q (q (w 0x18fc46a85e50926 0xd74033459d8912 0x237428b88d10b3a 0x18f419788d306d2) (w 0x233a033c32f16c6 0xd7400f8641161e 0x145e197863d11ba 0x1ffc39a89f504c1)) (q (w 0x19cc0518489100a 0x3f041f4866111a2 0x233c7a988df003e 0x145c320904f0c86) (w 0xda446c85c902e2 0x237431f88d50bca 0x98619780670c7a 0x207c34381ed1819)))) (q (q (q (w 0xbbc23484850c52 0xf442f85ef0826 0x17ec36e84b10076 0x3fcc10181390362) (w 0x1fe440089750fba 0xfa44688c510912 0x233c7a988df07ae 0x6143208097209e)) (q (w 0x23742f28261107e 0x18fc46a85c90c7a 0x19e033832f06d2 0x260a130c63d11b9) (w 0xfea197c6630a42 0x18fc46a83698fe2 0x986033889904c2 0x9841ac81571f41))) (q (q (w 0x1984716833e8963 0x17947bc86a71162 0x12c463587f106b2 0x1fc441d826100ce) (w 0xeea258c3fb00ce 0xd645f48bd51a32 0x37cc1dd81510412 0x5461ac8209174a)) (q (w 0x7b40ab8fa11051 0xd640a8886b0fda 0x190422b83fb0606 0x18fc258884b114a) (w 0x546270806704c2 0x12c631c863114f1 0x200c28bcf870645 0x16763c48a550e6a))))))) (q (q (q (q (q (q (w 0x2c3c2d3c641113d 0x24022f7c7f10b8b 0x18fc2f78641161e 0x5461fd815100ce) (w 0x3222f7c7f110d5 0x5460a8860f8c7a 0x211c3f8882110a9 0x1714457461d9096)) (q (w 0x20ec45088210b8b 0xd4c00f835900ce 0x19040dd461f84c2 0x1fc432ec8210caf) (w 0x18f448d4687803e 0x7c3f886870d2b 0x1b0c169468786a6 0x1b244f58a6b0d3b))) (q (q (w 0x2444545874d0ea2 0x3fc0fb8687125a 0x1a1e1a9801f01de 0x23943f8882111e9) (w 0xb4a35ec01f11d6 0x1d4436489eb059e 0x1fc44968a8b0e9a 0x1af40fb801f0cba)) (q (w 0x7dc53f465d86a6 0x1af4343865d1222 0x9841a9801f0c7e 0x18fc30f861d0c3e) (w 0x9841a9801f06b2 0x187e3a58a8a8c3b 0x1c6232ec64108ad 0xfa47a9468788d2)))) (q (q (q (w 0x2b8235ec5c709a2 0x7c361c84b0fe2 0xd6441d863f06a6 0x1b0a366c06704c2) (w 0x2f2448046c38c7e 0x35641de84588db3 0x187c64689dd00d2 0x40c49982230b7a)) (q (w 0x7dc18186d9161e 0x18fc2e286410b8e 0x18741a9801f00ce 0x1716130863d0d9a) (w 0x1876130816b1f05 0x282366cc5d003d 0x2dd471e895d009e 0xe14550404f8a4e))) (q (q (w 0x1fc448d40a18626 0x7be0f78cb48e1f 0x1449985cf1771 0x11f238cc6411202) (w 0x1864081877f0196 0x32e33085270912 0x32c42584e71ea5 0x1c6449a8adb07ae)) (q (w 0x244448080051266 0x6ea065c6410b8e 0x32c32087f10c7a 0x32e31f82610c3a) (w 0x2c9a23ec63d0e1d 0x17847a9461d8636 0x352c5f885cf0b8e 0x171c30e883b0de2))))) (q (q (q (q (w 0x18f44578641113e 0x984033863f0196 0x23fa065c3fb0b8a 0xda448f42618c82) (w 0x18f449345c59146 0x54431f80670b8a 0x1fc448f40678196 0x54607d84ee8197)) (q (w 0x13be28785010019 0x2d322e2cb0f0d99 0x187654f838102d6 0x1c660028b0f0289) (w 0x139c1fd872790ae 0x1b743fe472d923a 0xd8404b85fb0c7e 0x21dc38c88570412))) (q (q (w 0x17242448493147e 0x21da2fdc0670622 0x1d45d181fb147e 0x1c9c1b080970c7e) (w 0x7c18885fb1252 0x247424480670926 0x39a22fdc6430e5a 0x1fc435d47278606)) (q (w 0x7c48e8005028a 0x17ee2fd88b10c86 0x1af2396cfb100a5 0x17ee31f85fb0926) (w 0x1ce03983011711 0x2a3235ec3111559 0xdac51045fb8bf6 0x1cee3298da08e6f)))) (q (q (q (w 0xc446b580fb0ff5 0xa9439182d28e8f 0x1d241908c4f075e 0x25dc51b897d13d6) (w 0x1d560fb87390e7e 0x25f44ba8db10ce9 0x1440be86ed0dd6 0x1d5419d8e99008e)) (q (w 0x318c53b83870706 0x3bc18881f70286 0x1664136865701fe 0x5f603384a51042) (w 0x5f4375cb431ad9 0x11ba0bec0670286 0x318c1698723070e 0x1d44641446f83ee))) (q (q (w 0x1d5637686f312fa 0xdb44f5838308dd 0x7dc63187510ace 0x84e1c1821286db) (w 0xa4a237c17d07f5 0x17ac78d4293860e 0x1d7e17f867918b6 0x103c2d78c8b0821)) (q (w 0x125c015804e8b5f 0x25d44cc89f50dc6 0x2112027c7f90ffe 0x153c60147878c82) (w 0x8f44cc8dbc8f37 0x19845728a930ff2 0x1ea61b087868f47 0x3ac18386231045)))))) (q (q (q (q (q (w 0x19bc356826319de 0x240403383890d06 0x1ea43c386410c7e 0x1e1c33786ad09ca) (w 0x1ea43c3829f0d06 0x26f432f429f8b92 0x1afa3d8c5c90f52 0x400c32981470052)) (q (w 0xcec73583210646 0x318c3a08735158e 0x351441147b38622 0x1d45d181e70402) (w 0x1a9c47f831b012e 0x18fc48085e50f62 0x17ec3c38641137a 0x1d61fd87a9053e))) (q (q (w 0x1d603a86411cc5 0x149c4168489009d 0xeec0a78d18809f 0xa7e1048aa51b52) (w 0x1d2c40587031bd1 0xc446318dcd0ed6 0x1c0e1c486610912 0x16042bf84f9157d)) (q (w 0x21a227cc6610e06 0x190c00f86cb1456 0x1d424488490bca 0x6de0aa81b68aff) (w 0x15fc2c0c63f123d 0x140467d457f921e 0x21444e086810dde 0x28a340c5c90d4e)))) (q (q (q (w 0xe242ed84f989f2 0x166424486810bf6 0x19c188807504da 0x188c41245db803e) (w 0x33bc131830701d6 0x139435385fb0712 0x1724423836110a2 0x13e42fd462380ce)) (q (w 0x20d443788510d4e 0x17944fc86230bb6 0x1d42e4826d0b32 0x7c03383110afe) (w 0x176e31f886a89f3 0x18fc5528d3f1f01 0x3ac1b0820920a2 0x1a0631f884a8c47))) (q (q (w 0x7c08485db0c46 0x98a2edc4e100ea 0x17ec2ed86238712 0x1a022edc01f00ce) (w 0x13e42ed86a710a2 0x13e6321857f0b92 0x13e42bfc63d094d 0x40745528f9489f3)) (q (w 0x3faa2edc86b03f6 0x17945d181e71a8a 0x2b7447d80eb0bb6 0x18fc033831106c2) (w 0x18f40dd8643003e 0x176e27c80750926 0x176a365c88b1d6d 0x1340a545db89ce))))) (q (q (q (q (w 0xc842c484968297 0x20143ff873513ea 0x2f12377c5e50cf2 0x20143fc874112ea) (w 0x3adc124843e8e07 0x19e42f685eb0e46 0x1adc0a3870318b6 0x16fc3e487cd0ec6)) (q (w 0x23ec07b810b0dde 0x1664321801f0622 0x28c136806718c6 0x21544238489109e) (w 0x1d424985db1cbe 0x3c041fd40a389f2 0x13e669580a28493 0x172427c87a30bf5))) (q (q (w 0x19c321801f0622 0x1d040a58dc289f3 0xe247398ae5100a 0xce40a583368b7f) (w 0x20143a0814b8622 0x1294321801f11f6 0x176e03380750146 0x19e43b1c63f149d)) (q (w 0x1daa2edc5db0ed7 0x1a1c312476b900a 0xef431f884b0dde 0x18c435085ff092e) (w 0x1f743ff89f50a9e 0xc443b186791002 0x16fc2fd85db0702 0x1d405184a511f6)))) (q (q (q (w 0x1a1e321801f00ce 0x116440a80890f35 0xef42c486f709a2 0x116610b80a30b92) (w 0x14c41d184530c51 0x327c5e189810ac2 0x194c391876f08b2 0xe1c4278c632006)) (q (w 0x1f743ff89f50706 0x19e440189eb1002 0x1dac39a83210ec6 0x16fc2fd85db0622) (w 0x1d405184a511f6 0x7c27c884900ce 0x2b8434086870c86 0xe8e09c84c080eb))) (q (q (w 0xec0ca81e71105 0x3abc14482ef0436 0x9f40a983bb0116 0x343434984b70976) (w 0x197c03383110bf6 0x172475984d506c2 0x38442d48f7284fb 0x18846d544538bc2)) (q (w 0x1d244098673074e 0x1ce44bb874112fa 0x114c2d6823d15be 0xb9435682bb0cc2) (w 0x18f431f801f04da 0xe2434185c90cbe 0x13541f7827d00ce 0x190c00f807506c2)))))))) (q (q (q (q (q (w 0x23fa03ac0a30b92 0xe1c16240a389ee 0xda4425427d8712 0x20ec42a863f08a7) (w 0x41c19e445980ea 0x1162083cc630672 0xe242fd44598c7a 0x224c0c044c180ce)) (q (w 0x184c6c4418189ca 0x3edc3f88c8089ef 0x367c25382030302 0x13dc321801f0a86) (w 0xe0435384f50c7e 0x7c3f8857e8303 0x228c31f8643123e 0x1164260818109eb))) (q (q (w 0x1d427a418180ea 0x5c2d989168983 0x1434284800d0026 0x1d04334818e89eb) (w 0x2c4465c880503ce 0x98c07586610bca 0x13e6074877889ef 0x190c00f84f7114a)) (q (w 0x198403384e50c7e 0x604260863d094e 0x13e227bc07508b2 0x18fc45244f98cc2) (w 0xa5a298c4a718a2 0x370c56f8321204a 0x1fe43a087351332 0x98c27c8531100a)))) (q (q (q (w 0x13dc1af801f0622 0x19c63185990cc2 0x11640c0863d094e 0x2f8c44f429780ea) (w 0x15c42bd8ef509de 0x14ec2a982e71b2a 0x37a419188a101d6 0x31ac17b81e70e6a)) (q (w 0x2c4419f8cb9100a 0xb9e2f2831118c6 0xc8c17b804d1e0d 0x3c5456383390642) (w 0x1d4c3a08735074e 0x199467b831118c6 0x22a445285e505ce 0x190c00f863f0b32))) (q (q (w 0x13603384e50d4e 0x2b1c19c80db1c91 0x19d41888c630cca 0x1b8419083230442) (w 0x24b44bb8a3712fa 0x37dc3f887490e96 0x190c00f8311009a 0x129c14b85fb0c7e)) (q (w 0x1d40c080670c7a 0x3162026c4590982 0x13c62840db82b2 0x1d4229883a809f) (w 0x2f348008c548303 0x60214bc97d0bca 0x8044cb41818c7e 0x17e02f83ba85cf))))) (q (q (q (q (w 0x6f4020843d1c41 0x2ec1868c05038a 0x474042878301ae 0xc36173820100be) (w 0xc3443581f1062d 0x19bc2aa88a51202 0x60402680750c7e 0xee408a818c861b)) (q (w 0x332c04983cf080e 0x85c26f82010b8e 0xb9c186863f062f 0x65c0d542e78302) (w 0xe5c3a581db0df2 0x35417782b5075e 0x8040aa80b900f2 0x122412440798132))) (q (q (w 0x17ec03c83171202 0x16443581f11716 0x85c03382e70c7e 0x2eaa03cc181009a) (w 0x7e423a81ab973a 0x20a40268075114a 0x6aa03cc0790c7e 0x2294234804d03f2)) (q (w 0x21402f41ab80ea 0x320202fc617079a 0x29a402f851308f6 0x16602c82010242) (w 0xe1c13e89c90c51 0x25f43ee83ad18b6 0x1eac3d087a50ea6 0x22742b085250a42)))) (q (q (q (w 0x21ac02c890115d6 0xc0c496846918c6 0x11a4026859902ea 0xc0c0d5882900ce) (w 0x21aa02fc075114a 0x13402f81f100b2 0x33da02cc1ab1052 0xa4414785ed1ae2)) (q (w 0x3a4620863a80bf 0x6ae1888c630e82 0x149429085eb0eb1 0x201424b85590cf2) (w 0x17c0d587890f56 0x24b447d80f70216 0x16448083fb0912 0x2294234804d00ce))) (w 0x18fc0c0807900ea 0x5996e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(4,954862087519273109),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1474612),(23,140202162692279),(24,614087176559269874413853802629),(26,7969880750134456926341),(28,4665409825786960047547857780129925),(36,1441221706256932893),(37,1013430876934627488),(38,136904700592152),(39,38388006913699798202359863),(41,7708187255893969360900892949757984),(43,127558852092039),(44,9187518997877412888600),(45,8191210140627507470471),(49,112710479126663),(51,16711999542),(53,10330320810210796642311),(57,184665178586136593),(58,136904701190168),(70,65289632094028340084744325),(77,30528513261074680861827077),(79,1720444883556614195),(80,4685927890723740713001),(81,1139533865390080096),(82,262466260059102798556430442500),(89,614084758006532751171349880980),(90,136354543165644),(91,66800826311576018872311944),(95,837764099563708551),(100,138555177050236),(101,8412724172654006149161),(102,8412728729034286047332),(105,4706091021635264702560020798390408),(108,118209782145156),(109,972895730905170073),(111,1531270604228059155),(112,67102135271651103778979985),(114,74961702850825617472168085),(116,1950092727203307561),(118,3813863041891659532259938387156781063519543318),(131,767554863178799545422083964932),(134,8302021209458690121872),(135,25388475337673277540712452),(146,117108257235078),(152,6641530511650326749316),(153,11806353086577759346713),(155,8523422683936004055175),(162,138546787311701),(164,14352044305545041469484),(165,767548819398283230912360677397),(168,454892702174257177),(173,9408979024647776108568),(178,123709353992340),(182,8486457093106046279701),(183,972878685320454279),(186,53331683049501),(189,1391626030229389320),(190,75264155427934389116772377),(192,1121523311009832984),(193,9445854485753913090193),(194,1121498023382663192),(196,257522661221262924919569956886),(204,3210116305033915244569),(208,631415919036265032420110344324),(209,122060556427411),(210,1013423726082072711),(213,8782545827965667751368703279775748),(216,84122774044726),(219,10268893316),(220,7969822190145161584772),(221,138552828133500),(224,224857241894961),(227,1139547610023682263),(229,68007870329103000978653317),(231,1153061707776221399),(233,4685909891720541544477),(234,3800484172986658922518),(235,31133566480215799031472153),(236,15101288605),(247,4686035998008269840401),(259,7708187255893969360900892949757981),(263,28317776298909169624835092882556359134184931999748),(264,140203236384913),(265,32439284269078),(266,557140121105158535093331165341),(267,1335320),(270,421967749342211455522458759613479662010372),(277,1117016417478754461),(278,14315123785353289572356),(280,1148541614333493405),(285,1026919682631049348),(295,262460819745340580137078677510),(296,1459221259950268420),(297,1391660119317979161),(299,26297272892436123134140436),(304,136904230830164),(305,4686035978764199305236),(306,127006345191559),(307,1153061707776245979),(308,1035923583082487942),(309,1035927981732978822),(311,8302007728896579109000),(317,65287897924442826694885522),(318,274854729019061315146927759404),(321,1148554259522642124),(322,8560118005452542083121),(329,53332622835729),(331,229256563851365),(332,3456759802610970293228846808983953707041480708),(333,8302034751047588880529),(334,1148538315999994006),(335,75263934278722521348153497),(336,102266259734690),(340,3689731643252372906009),(342,1022608598670481767612419940439),(343,15975366782983526973452),(349,1135044010395533352),(351,999920074092650643),(352,76170886956408317247201444),(353,1333122117302272036),(354,311994441502579288907440308268),(355,968375085693083783),(358,108210667240147478122979360),(359,1012719580152844817852717539348),(361,123323420585954959998599200),(362,58488181990140950046975194948603789316),(363,9371648620261259255829),(365,7231862353554629075077),(368,968375087236645017),(369,1135030266232471759),(370,1144041864204763334),(373,16040902799),(376,1441221702901375008),(378,11806353090425982754833),(380,10920940921525658525704),(381,15089914065744040411177),(382,175924880547857),(391,1148557009174143191),(399,16020111946448388237721612),(403,4612149944717901332500),(404,4685936921013343674409),(406,136349710737540),(407,4612172460519565484064),(410,1013428677844238471),(416,262472607989657013525521047569),(422,1040435979809628329),(423,101717107875892),(429,779215654804922503),(435,1116994424628510761),(436,136897587093545),(438,97020208170714613997207577),(440,123709689569486),(441,262470492258846274375257702421),(442,3837386685925652897799),(443,1139514621251829917),(445,13134545706772720951337),(446,138551150149807),(447,138551150108828),(454,574473698252265855907775185030),(455,4686036004055785652256),(456,38085074311363111413989420),(457,262474421489161483201370275844),(458,762601289780520574314646487046),(459,140200551743650),(464,6715299458698818535477),(465,122060220710935),(466,70126110248360382821957830),(469,1148557009912258743),(473,123625283051928447866822660),(475,224307217989731),(477,9798992004),(481,1459212463857246212),(482,1468220762757849094),(489,495455338007756832),(490,1026937276964839556),(495,1468229558850871302),(496,13503584176538181550126),(503,1044962121640239311),(506,1035945575865442438),(509,2039860),(512,8117540287063730061449),(518,8560320687229130383496),(525,15053020595190753755202),(527,923326993851793540),(528,7707625167042364404917342457880582),(529,932334193106534532),(531,986377388634980484),(532,1044962114592628775),(535,940931148534549566186618109984),(537,13208337187768711372841),(539,9408825870374608806038),(540,1135044009859383420),(543,28412966863738020437475350),(544,1013428677709635717),(547,8560320693277115621509),(549,1657384043480211504),(551,3800421137435417001991),(552,1139547060267884750),(554,30528513261086227143401492),(555,1121512867729408024),(561,5192888661883874720889247201091775),(562,1148531717184946326),(567,9187518973136522108953),(574,9187442374558722990121),(577,97020909196510318693711892),(579,15237582619218283118654),(582,186922681139219),(583,3579078225700204052500),(592,1121500773102297223),(595,138555176222816),(599,124830151204843860328374297),(600,563009332619681812),(601,1013430876867526816),(607,999917878961684615),(609,1013431976379195542),(611,886458763716739102561779728391),(612,999917329071923353),(620,8301994186211859808392),(628,9445881507353825239200),(630,1531276106215890964),(631,1013431426018943109),(632,77077507502626042832748701),(633,127008694296791),(634,1139534415615705294),(642,136897586962457),(651,14020912673431214268436),(652,193520556818461),(653,9298154425229388644508),(654,1153045214095073440),(663,257522056684620191652699734036),(681,1148541614467260563),(686,792320012448562785433919438880),(687,21475074065),(691,11843201538727830822919),(701,756685010740740136),(704,136904230862944),(705,127005875363990),(710,17114456239),(714,5152348601475401448999324421103637),(718,1535796199658266644),(720,8818579599613415055528),(721,67103426741923787264245910),(723,136900472635432),(727,574474001738252494907701788807),(736,74960116002953724585811990),(738,8412278300896995385369),(742,16912449588),(743,140204444147865),(751,623991905946991521476029784197),(759,8412417927876459175964),(762,37480722248663321169739820),(763,1139536613564719249),(764,138554371768492),(765,139654688727166),(766,76170886956408317247062180),(773,15237402456538739040278),(774,140204377366732),(775,16711950460),(776,140202229817479),(780,1531271707766464537),(781,923325895078453383),(782,75263565195220607367618592),(783,27917623328),(785,572025875844210708),(789,65288193054330851376160784),(802,886432171481282662989499785299),(808,4665503909834666873650400097124486),(809,1819512527802261548),(810,13134568226422339821604),(811,138555176960124),(812,140204444491921),(814,136901479268376),(820,1396198906136027189),(821,85772108308513),(822,10330613552982870097937),(824,9408979014756534509774),(827,1711436586065633357),(829,30528586917451534510006291),(830,762603104460553606615871422470),(831,13577375654783446548521),(832,136899399024664),(838,633902378285772162791825047709),(840,126035128930338204432113684),(842,136903559970902),(843,1148557009844887648),(845,257506036793989630105254789128),(846,7139670653093377646226462816124932),(849,4605276765218004650449807174307656252156117058),(855,103064911087296948547690516),(857,1751936540138848260),(858,262470492258846274375257702404),(859,1769950938648330244),(860,1787965337157812228),(861,139654687866980),(862,3726679182293311234077),(863,1823994134176776196),(864,3318039),(865,1121479873656070168),(866,136903896260761),(867,229256563433492),(868,3449113),(869,17614238573116594265094239237217361926),(870,1026874044844417049),(871,1769972931565568044),(872,7181353014),(873,140203236532439),(874,2150145887743171632728846970822662),(875,3318025),(876,9298185950418524610601),(877,6510067729),(878,65289336892081614739415176),(879,15089778950056423038980),(880,1387137825644060713),(881,1540282755446136851),(883,572025878931554359),(884,3514653),(885,3578916077417894428692),(887,37782806134122937827369010),(888,1121515615501484056),(889,3514649),(890,3547417),(891,1657384043480358929),(892,3416349),(893,25692699239101327122530316),(894,2072660),(895,3547421),(896,1013431976714248337),(897,7727850625056573419936166107561988),(898,6247229765881803170348101124898822),(899,9408875427564239454361),(901,3252519),(902,3763487110844574400551),(903,9298122839000980299817),(905,257522661627167870578587910151),(906,28412966863738020437499911),(907,3547433),(908,47834460495897),(909,886422498856947903115492647010),(910,1783483730447679532),(911,9187451426842921345172),(912,1819512527466643500),(913,1842030525603495980),(914,14942340130748496445506),(915,1657393389731881001),(916,1121489226686472342),(918,940940827135494306749791879200),(919,20737663084),(922,3547445),(923,2150158270771006118244576347389979),(925,122105418738546643319390230),(928,3547447),(930,4686022494353596063769),(931,3209981195944173215769),(937,3547457),(938,154489772679200),(940,32040223973969267557703684),(941,3992312529213331984308115368627175835696644128),(943,114852565026839242744545329),(946,3318087),(948,1896082519909613618),(950,14610298737421724516418),(952,100616656593031),(953,1144032512986611838),(954,7896021699202881994838),(955,14942245541958624911366),(958,6789122481387425939589),(960,6896712543703238274698767224741908),(961,7674552683927042113669),(962,932333093527847048),(965,4058770141607484588068),(967,6936836653536546730996887590084612),(968,6789122479188201341063),(969,9445746394417000456352),(971,123709488152729),(972,13134550210374361784388),(974,1008886589873487968),(979,20737679485),(982,657604719426961424),(983,4612176960270029594628),(985,130870131137938629398536230),(986,3449189),(987,3481957),(992,3449191),(993,3481959),(997,107598382910851808959569961),(999,13577299091390624178253),(1000,136349710696585),(1001,31435797858557162812678176),(1005,33249445004553216239992870),(1006,3481969),(1007,6247244621162274576897000062631940),(1008,572025878931234857),(1010,3763487110841554223108),(1011,6247244621162274576897001472032774),(1012,136354073264332),(1013,176480005300244),(1014,4612068853535994019869),(1015,136904499298388),(1016,68726255165481),(1017,7637731257222756966536),(1027,9408843893572164190248),(1028,7859069664260307075112),(1035,85771571437601),(1040,2072663),(1046,4686035998007800537108),(1052,8302034751047588905117),(1057,8707854109071897763973),(1064,9445854489604955381913),(1073,2190757759251544510709586683265044),(1085,1531332180906229780),(1087,1720444882952609847),(1088,123709823836305),(1089,238718271262851104),(1093,14647097636781151133702),(1094,1148554809278431392),(1096,8818516559115780128904),(1102,8388976672),(1109,572025879065452597),(1115,68726255067168),(1122,1720480069539831911),(1126,114861087508179586827198500),(1137,15237582619218283315238),(1140,13134644787066249322537),(1142,3136252754899148914708),(1145,136349240836228),(1147,77379554490089513927573649),(1149,68725181423636),(1155,186922815889476),(1169,1008926177124515936),(1175,197370861035621),(1183,17614319690372888063741565640026431525),(1185,53332622573600),(1187,1144034165945630846),(1191,12618036870511105556559),(1192,27985420410),(1193,15237573608719084118071),(1194,2892057),(1195,828761848849604741),(1196,6936804533563372576901),(1198,1540282755446382614),(1200,1878069770868924493),(1201,1819630179841818656),(1203,193520556310545),(1204,38388006954236044078727216),(1205,3416421),(1206,33249445004552116728627268),(1207,1144041864204501158),(1208,1387155418165714969),(1209,1148536666665394383),(1210,3383639),(1211,3383607),(1212,18740379517029239962648584),(1213,3579028655863706599444),(1214,3416445),(1215,563009333559427104),(1218,131401304367238),(1219,140204444410009),(1220,10330568524683647590420),(1222,32040297760945562395926534),(1224,38387896242240905932324934),(1226,186922815889428),(1228,3383679),(1229,3137917),(1230,6936791011218812985484),(1231,954847243776589908),(1232,123709488226454),(1233,10330559503190271901704),(1234,7969714102104837243013),(1235,4612235518062315241552),(1236,1387137825643929625),(1237,1387154318519672857),(1238,572025878663061559),(1240,1116976278860898357),(1242,8302007711854148894856),(1243,14499438108649850052614),(1245,14563876948),(1246,14563311640),(1247,14563876960),(1248,14563409944),(1250,3121473),(1251,311992929939422362203222278210),(1252,37782953658532082238308398),(1253,4686022494356415168544),(1254,101716973527080),(1255,3121461),(1256,119307280056406),(1257,886463599641382996314285588558),(1258,2287643989510319243286),(1259,1148519072331514006),(1261,140200082071702),(1262,3416405),(1263,56825896815999337094086789),(1264,563017030140936224),(1265,3579091736498885148704),(1268,5608269612852319682584),(1269,3514721),(1270,2892097),(1271,32946955232168386186657838),(1272,2629941),(1273,127008090284182),(1274,3449173),(1276,4612172453919945277469),(1278,101715093651496),(1279,2150190453584585897409895756611588),(1280,1720444884831944759),(1281,3137857),(1282,4612235518061979672614),(1283,33551491928950896100589612),(1284,2629943),(1289,1860020734655873062),(1290,11363577185613537116185),(1291,945882303675396962261567692846),(1292,6198795141428650868776),(1293,1724939137671037008),(1295,1116976830227316788),(1296,262470492037476332793191841836),(1297,968383332164452484),(1298,1153058408905506985),(1303,140202229817497),(1305,1044953874564694152),(1306,13577299091390355341329),(1307,3416373),(1308,101167351906343),(1309,9187311807007665078312),(1310,1955580069388444942356),(1315,14563876950),(1317,257522057164249056065618214932),(1318,29319661241973535297241117),(1320,20737032224),(1321,101167352086678),(1322,3514709),(1324,9445881505701604622486),(1325,1148554809278390470),(1326,3383655),(1327,1720444883154198590),(1331,1531271707766267929),(1333,10330568516987066195975),(1334,209462670016580),(1335,84122774044758),(1337,175926021455889),(1338,255041944849045820856086970372),(1339,3210012722242485747737),(1341,563007134804754500),(1342,20737663098),(1343,454892702174281748),(1344,25502392421),(1345,972894631258988692),(1346,176475173437460),(1347,972861642219094161),(1348,113260906021007),(1349,21475172384),(1350,139654687866964),(1351,89467299877542886002565161),(1352,3121463),(1356,572025877991956500),(1360,3726521555206640369705),(1361,454892702778335270),(1364,194069506990109),(1367,1400689311288770615),(1368,3763563672035219521540),(1369,139102919516317),(1370,421967749342159458715783104809592705564676),(1371,572025879065829414),(1372,3449129),(1373,33249260523574189116170278),(1375,169328482099236),(1376,14647012062339038109700),(1377,1441221703438303264),(1378,314473646274736963220564008998),(1380,62871706505693199774892168),(1383,210562987049040),(1384,4686035998007800537110),(1385,3514711),(1386,8191286718314249896081),(1387,6235476935105957257301),(1389,4686035998007800537158),(1391,1396185707164639270),(1394,25502408829),(1395,32644797613767974040444964),(1396,187470289469459),(1397,20771337609746078179427951922915835932),(1398,1540282755446382662),(1400,563017030140674077),(1401,279252317310844960),(1402,279252317310812180),(1404,216190375977730068),(1406,136903559659604),(1410,175925081907225),(1411,208915598884909),(1412,1711436586065715249),(1413,120411020517526),(1414,1585320401456799761),(1415,68725181423641),(1416,208915598884965),(1419,3121493),(1420,1711554783766814740),(1421,562996686222557204),(1422,140754199847065),(1424,38387453524886736060530736),(1425,186922681393172),(1427,6641584539998018142233),(1428,9408839379524223475862),(1429,68725181423645),(1430,4612235516961259929620),(1431,193520556253201),(1434,851279847053607069),(1435,21542969452),(1436,229256563695684),(1437,3209981195944173182996),(1438,59380608016401),(1439,105016045478050),(1440,140202431127709),(1443,11363577184513824161817),(1446,1121500773102297238),(1447,1387155418165714973),(1449,75263602088697211659665556),(1451,3210116313280386867225),(1452,26297272838392927807021076),(1453,3481897),(1454,140203706269879),(1455,1585320401456832537),(1456,3210012722242485690388),(1458,10330415389651463372805),(1459,1148554806459539606),(1460,7674638264415596716168),(1461,3136315805293932101652),(1462,140203706245310),(1463,572025879065829446),(1464,136903559774294),(1465,1121496924073246873),(1467,11437445226701668032534),(1468,1878069769794920477),(1477,69827377422368),(1478,136903425556564),(1479,255044968012293734397450125334),(1480,1720444884832018526),(1481,9371909852130196578344),(1482,86321730322579),(1483,117110270566547),(1484,1116993874939789438),(1485,235303877386260),(1487,66497856833787026402869393),(1488,1044953866242154565),(1489,1121489226686472340),(1490,7969822190145430036613),(1495,140200082071705),(1496,56494340003890612084253989675800248324),(1497,1013430327178879174),(1498,423386199433068564),(1499,140754602959038),(1502,4686035992510107721753),(1503,109413756493959),(1504,42540407589477549259031706479166587036),(1505,15053020599039849799746),(1507,77379554476576516559077533),(1509,65288783368158364619120776),(1511,140752589545625),(1513,77380587521267338415644712),(1514,7969822190145161576581),(1515,96724396570101606156312601),(1516,69827377741879),(1517,127005942538415),(1518,846777897163235461),(1519,1035944471051493460),(1520,186926976639058),(1522,932341890627543176),(1523,828762946817564807),(1524,1040432681274491015),(1525,169328750534676),(1526,8560302678877800636552),(1527,9150521906049991196817),(1530,4685968442362444513312),(1531,13208364209916567396390),(1533,7748766889280406320438367570681950),(1535,563009330270674961),(1539,1071978770998018193),(1541,572025879065829424),(1543,1720444885033402430),(1545,93701196901639459355156502),(1546,9445881505701738938530),(1547,140200014946457),(1549,136348636086288),(1550,6896232216620433909786073026838532),(1551,11807303344999421444116),(1552,1031448024021442708),(1553,202317321011248),(1555,118209647976595),(1556,1396163717401862163),(1557,1396149973036507155),(1558,136354743525417),(1560,1603372184301789285),(1561,56825896815999337094086801),(1563,108202698242202934377373737),(1564,140202229817551),(1565,136354408882380),(1566,1612358492500041798),(1567,1139547610023649437),(1568,11437373169107428777991),(1569,1004420928631717972),(1572,421967749017621098016838501415330152333316),(1573,193520556679200),(1574,122060287959175),(1576,208915733127269),(1577,14020660528483910279252),(1578,1878069771070382116),(1579,25502392427),(1581,25502392379),(1583,136353871487108),(1584,8191345273908451582099),(1585,67),(1586,127008492945623),(1588,140754602934455),(1590,15385147564608570695757),(1592,13208337187768711176199),(1593,10330559504839539302405),(1594,10330559509787811454981),(1595,7895909108658213396501),(1596,1135029716073300092),(1598,7674566190327542120583),(1599,12147720276),(1602,9408974521052444737726),(1603,89464348029139843910148101),(1604,127008023158934),(1607,118210252169382),(1608,972895727079120967),(1609,210015244632123),(1611,981902929958592674),(1612,563017030140936221),(1615,186923084324932),(1616,279240770760917012),(1617,1387164214258737193),(1619,1950076232515371016),(1620,11363649242107862032389),(1621,37783433336941040001228877),(1622,127008492937429),(1623,7261652348774667755357265938145318),(1624,8560329700476840444040),(1625,13134550210372348256297),(1626,572025878663118880),(1627,2029380556482165260308),(1628,563017030878871584),(1629,122408425186410819356295234),(1630,119688342092277903713206338),(1631,84628386433217747979804692),(1632,140202162454711),(1633,13577366645385034596400),(1634,1585320400316006417),(1638,122105418738546643587923990),(1639,562984041973022742),(1642,208915598770267),(1644,70126110225840184721735812),(1645,8560329690579020873862),(1646,120411020517574),(1647,70126110225840185393381574),(1648,1819630178432114720),(1649,3579091735399373209620),(1651,1153061707776245966),(1652,972890232742617221),(1653,99516339634323),(1655,572025878931234864),(1656,999917878961954951),(1657,7674638264415596716172),(1662,1396172513025081391),(1663,1459212463857246217),(1665,13208337187768711651407),(1666,7674638256168252850309),(1667,1012738318503066872746860396548),(1668,1148538315999994054),(1669,1531279404347629573),(1672,4686036001857165107280),(1673,1441221703438114833),(1674,6936846558568276579038940627583052),(1675,572025879065509936),(1678,7969822201690503454853),(1679,756688860172288040),(1681,15101255833),(1682,3579091736498884837398),(1683,999917878961954969),(1684,25703719034),(1685,140204444491991),(1686,69827377741886),(1687,37782510954692559136620573),(1688,65288783476248604302254213),(1691,972878684850626695),(1692,1720444883556876350),(1693,534845714237464599089913167912),(1694,4058752123909030936608),(1695,7969822190145161560199),(1696,4612122919274128080918),(1697,981899629007347752),(1699,1720444883556851799),(1700,6198813158030546354216),(1701,1121527164670107745),(1702,6678478045741919027240),(1703,7859128219301800099880),(1705,792313664997628419433094897696),(1706,70126184012817578937352326),(1709,14647106643980540108804),(1710,1035925232349929606),(1711,1441244249399296029),(1712,1603340847884836900),(1713,436899197472735254),(1715,169328482099220),(1718,1261061223655587860),(1720,71946615422695656987404639681611186180),(1721,8560329700476303057032),(1725,31133566403653505653219348),(1726,7140200494150643926110192521371680),(1727,990910679572783237),(1728,8302034753247350333585),(1729,140203303690447),(1730,140202162692249),(1731,17114521753),(1733,1387155418031472669),(1734,15089733919008555704326),(1736,13134550210372281212969),(1739,257522057164172478927826354196),(1740,118761685901462),(1744,279253416822439958),(1745,193520556703769),(1746,1121523315238346888),(1747,1143998428126150782),(1749,1720444884832075831),(1750,59244043621148172366184581),(1751,8191327264457945718919),(1753,1121523315238158504),(1754,122060220711047),(1759,12618036868861837647879),(1760,1396185707164614678),(1761,1396185707164639254),(1762,1616862088905768998),(1763,169334790332466),(1764,127558852354183),(1766,15385134050509878386741),(1767,15101255815),(1768,1540282755445891091),(1769,25388475337674377253666820),(1770,1261023840260243476),(1771,1144014372185038888),(1773,1153061706366836926),(1774,8302034753247350751385),(1775,8302034753247350751389),(1776,9445746396066469290144),(1777,11437553330685045284889),(1778,1657385142991847465),(1779,15385629518489786556469),(1781,175928370511901),(1783,4649056922773817311281),(1786,68010047175511386971357332),(1787,21475344425),(1788,140200014823574),(1789,1121512867729973332),(1790,140200082071718),(1791,122060287959223),(1793,9408654724793481052317),(1794,1148541614467506329),(1797,1603340847884836932),(1798,1589817399853654021),(1799,67964043233924354043150126101660057604),(1801,1153058408301519017),(1802,4686036005155297280032),(1803,15089819494550180372486),(1804,99516339626118),(1806,122060287959187),(1807,6789122479188201341073),(1809,343040685466027991641699281211697637982344),(1810,1878069767647412269),(1811,127008022913177),(1812,279253417023766550),(1813,127008022798502),(1815,981897982155833478),(1816,16710983764),(1817,136905171460294),(1818,1010265461440143036158426234912),(1819,7748415323678461416582051009650798),(1820,15089544747482167164932),(1821,1720497661725851751),(1822,14093884498193632993367),(1823,118210252177591),(1825,140204444491966),(1826,118209849516095),(1827,1540340480276619349),(1831,127008022667414),(1832,1616862093402497118),(1833,77682892722613245707739286),(1834,238047958835236),(1835,1531393203801333780),(1837,10330559516384881221654),(1838,21475041297),(1840,10846928735012546469897),(1842,7822248250199667359828),(1843,954862087519248519),(1845,1396163716931960851),(1847,65289927187903518518485139),(1848,140203236507823),(1849,572025875844210726),(1851,1657381842846081063),(1852,1139528367697362984),(1854,123709555400851),(1855,229253879062548),(1856,2072790),(1857,15101255887),(1858,391859900382593053),(1862,1387155418434150425),(1863,9298276022417515315250),(1864,140204712927415),(1866,139104865665236),(1867,1116979029519540358),(1868,252559716987521837668862312452),(1869,1148557008301646014),(1870,3136225744847934586905),(1871,19948751844240868136501252),(1873,28412966877248818111520788),(1874,262470492037476332790507159556),(1875,7969822190145161560080),(1876,14906410421715883860000),(1877,999917878961954963),(1878,11363649242107862130708),(1880,824258249356419222),(1882,108202698242201282962071559),(1883,119687567288493311217205314),(1886,120960574496901),(1887,8117540287063663362181),(1888,11437373172956055117849),(1889,67103352950414751847989380),(1890,7969822190145161552008),(1892,1720444885033345086),(1893,4686036001307274756144),(1897,9187433380553473564713),(1900,8302007711856162185352),(1903,8560262142083107987601),(1905,117107787350148),(1908,8117414157133615939717),(1909,8265082710607388811401),(1910,27985436797),(1912,2150190453584401461496005454520324),(1913,999917878962077879),(1916,97318457409577),(1917,936836693155217543),(1918,68726724829216),(1919,563009329800912921),(1920,382851051994652701),(1921,28317776302989068642130713966038496449290116964356),(1922,14093884496543895789647),(1924,7140200494150643926110192521371677),(1925,1657384043480219689),(1926,15089828501747556081668),(1927,208915598770235),(1928,855784546662424726),(1929,1720444885033345118),(1931,175928370511897),(1932,1387190605624811561),(1934,14647034586384019038212),(1935,229256563433508),(1936,123709488275639),(1937,175924612145169),(1938,1819524075560099884),(1939,1139537164662710374),(1940,762603103169222970812420751366),(1941,7969700589106596290695),(1943,13208422760010325221414),(1944,563006585048571940),(1945,8560302674479888539801),(1946,995412629462950021),(1947,8560320693277115916424),(1950,25502392365),(1954,175925081907217),(1955,1013430327178879126),(1956,572025878663061536),(1958,16644743268),(1959,767611684168060962188527058950),(1960,77077507516117049029140630),(1962,6125021676485269176348),(1963,1117016417277452494),(1964,1121520014555553928),(1966,1468229559991721990),(1968,1603350193733673028),(1969,3689691126247949647876),(1970,1117016417478811854),(1972,2555846082668395386435645477584962),(1974,140754603008175),(1975,9408875427564239454358),(1976,10920940892388331790341),(1978,1387137825308483604),(1979,8191340761509778399374),(1982,7305658333200229924999),(1983,1013411083510292628),(1984,8412404431376664789092),(1988,1035923583082487951),(1989,9297969744653746610197),(1991,104465954168995),(1993,1153045214363517085),(1996,855785096552431751),(1997,465527215438950560121555613528082893783062),(1998,927853683961716870),(1999,981897982156128310),(2003,1144038015041675390),(2004,1035947774888738918),(2005,27985420389),(2006,55617266207344130883035289),(2008,25502392411),(2009,3579091736498885025817),(2010,9408825870374407446678),(2011,981897982156013608),(2012,8032096676863346030010875498766402),(2015,6715299436706505596949),(2017,59243416400319521383055493),(2019,9445746397715736666272),(2020,70126110225840185325715588),(2021,38552277396537348002961844024586059908),(2026,702640708921819161),(2033,8412399899736201928725),(2037,88520953921552),(2040,756693258352263196),(2042,13577299093589848334373),(2044,105015642783906),(2049,1387164214124494893),(2051,3136266277794537988117),(2056,13577272069241694453807),(2059,981897979001675909),(2061,855785096552456327),(2063,8301863596116787011719),(2064,1008906931979452512),(2065,15089819494548301324294),(2071,549700692219197857197966205078),(2072,123707340431513),(2078,3800466176182080241686),(2079,15033172020),(2080,136351724003460),(2083,1015860),(2085,1116978479696093205),(2086,13208337187768711438383),(2089,623991905946860888497117528197),(2090,1139547610023395497),(2092,1013431426018943123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16403a83691141 0x3ac59e8ea680bf 0x23ec37786f11fe2 0x1fc444f84891656) (w 0x190400f83110bca 0x13403a80670c86 0x1e602f80590302 0x3dc3818b3d0c55)) (q (w 0x1bbc37880eb0216 0x166424488fb0cf2 0x17c0c0804d00ea 0x1fc42f280670622) (w 0x1d43f885a700b2 0x1e41af801f00b2 0xccc6d9404d8302 0x13403a805980ce))) (q (q (w 0x163c238893e809b 0x21fc4f7862f0c5a 0x25ac3ee8a5f1402 0x176430486071332) (w 0x2fd43a4874b0e9e 0xe241818c63075a 0x1d402c81ba80bf 0x13631e8641009a)) (q (w 0x16605d839f03c1 0x1647018b351865 0x380a03ac1170336 0x1e602c81bd0156) (w 0x107a009c0131c5d 0x3f459641179086 0xfb402b840e8303 0x15403085ae80af)))) (q (q (q (w 0x76e6318f0880c3 0x92613885e90ca9 0x143c82c85010025 0x4e00b801284e3) (w 0xa3e1df8a6d1621 0x1bcc3a888a903b5 0x2bc20edc6f50f56 0x134445042918cc2)) (q (w 0xb9e09d8d6c856b 0xc3626d84d111f9 0x10e218bc649003d 0x5ec756433f89b6) (w 0x3fc1118e9882f7 0x368457a8af30276 0xee61888c630712 0xf3647f8719121d))) (q (q (w 0x5f4203cb0f11f9 0x18f41fd804d0376 0x5f61fd804d079a 0x15e00383d500ad) (w 0x38cc66f845b1dd5 0x18fc320805719b6 0xf362e380670666 0x33640068cdd02f9)) (q (w 0x337c22d8cdb079a 0x15c03383331c66 0x15e2e3863f0c82 0xf364878b5711fd) (w 0xfec0be86d9113d 0xf56587863f0c7a 0xfec1f4863d0376 0x15e3208057009a))))) (q (q (q (q (w 0x17ea13bc5bd04ed 0x25e432f83890d26 0x8f409c806904fe 0x27cc1f484b71b4a) (w 0x19046a5817d1c56 0x7dc02b85c700ce 0x10e6026863d094e 0xccc21c8db30cad)) (q (w 0x107a21cc63d00ce 0x369410c808f02c6 0x4dc0be8e2b13e6 0x18fc1fd831b0c82) (w 0x9fc6d2413780ae 0x15c320817d1c56 0x2abc6e14057826e 0xf5421c41378cc2))) (q (q (w 0x19c19986411b66 0x15e026805707f6 0xe041c48e430bf5 0x2c2409b416380ce) (w 0xe9c32c85fb0cc2 0x7cc4be87491046 0x3b0453b873912ee 0x19c0a1871902c6)) (q (w 0x15c06483fb009a 0x98c2fd41378c7a 0x397441281630cb2 0x40c4b88a370e96) (w 0x19c1fd813711fa 0x18f402b80c9009a 0x296c17241378c82 0x171c09b83e907de)))) (q (q (q (w 0x94c50a405780ae 0x4dc2e2890e826f 0x1344270804d00ce 0x15f431e8057067e) (w 0x33fa09bc3fb0446 0x9cc2c8858f0be2 0x1edc359833b0eae 0x1cc4036807112ee)) (q (w 0x318c756817b0e56 0x194a0b1c2230622 0x19dc1e185930be6 0x310435f86b30eae) (w 0x25dc3db88051d82 0x318c39587310e6a 0x136c48282230622 0x12440b180ff0c62))) (q (q (w 0x4dc18681430c6a 0x19c02b863d067e 0xc44190804d07f6 0x58e03383fb0446) (w 0x3bc07f878f04ed 0x28dc5ad8ad3064a 0xcec39c873d0e7e 0xfec11183110b32)) (q (w 0x50c27084db11fe 0x13402b8137061a 0x12aa0bec16300ce 0x1cac4ba84ad1562) (w 0x5ea121c2431946 0x18b20bdc0ff00e2 0x19ea129c7cb085a 0x5f40bd824303ee)))))) (q (q (q (q (q (w 0xc3447f814302c6 0x19c1888599026e 0x15c26d84e1009a 0x26dc5b0413787f6) (w 0x113438683df0ec2 0x318c2cc84ad0956 0x19c026814307f6 0x1c244db8d6682c7)) (q (w 0x1e543a087351e9e 0xc44631859902c6 0x1340a1813707f6 0x11bc44f416380ce) (w 0x1341e68b0f02f7 0xcfc26884db09c2 0x4dc1fd863d00ae 0x1440b1417d80ce))) (q (q (w 0x101c026416382fa 0x15c19f84d109b6 0x12620bec3fb0c7a 0x23fa121c9dd0206) (w 0x1ce4121817b82f6 0x5f40a181630676 0x13403383fb0622 0x4dc02b84db09c2)) (q (w 0x5f4244817a80cf 0x1384026813700ce 0x132033c05709b6 0x18f402b833f0a0a) (w 0x19c02b84db171a 0x1edc40288cc809b 0x15e19087310e6a 0x19e3368955165d)))) (q (q (q (w 0xe246d58a031e2d 0x4fc1dc41378cc2 0x39cc1c48da105a2 0x4de18881f7026e) (w 0x58e33989cf1acd 0x31420bdc5350025 0xa64609417d8ff2 0x1cac4bb854319fa)) (q (w 0x25c411382290cca 0x16dc2f2805702c6 0x244c47e89110206 0x15e1888847122a) (w 0x21344278ad71095 0x34ac63180570e32 0x13442886410c7e 0x3243538643003e))) (q (q (w 0x7cc71442438c7a 0x19645db88230702 0x15c12188450286 0x34ac631863d0192) (w 0x1904321801f0c7e 0x15e353804d10a2 0x1a9c44684e904e1 0x2b5c468424389c2)) (q (w 0x235c46788d911aa 0x18fc695835700ae 0x1a9c0268641144a 0xc3c4b9846280af) (w 0x15a139c53b0ce2 0x116c5e040578ba6 0x99c6738699083a 0x9fe1ae801e84ef))))) (q (q (q (q (w 0xa665728a811269 0x25442b8e5d1065 0x382c1de8413012e 0x24d470985e50ac6) (w 0x174c026893b11be 0x397441542d189c2 0xb9604b8095109a 0x12244d582e113d1)) (q (w 0x2efc22e849d07ea 0xb942098411077a 0x159400f89030212 0x384c32186410ac6) (w 0xb4478988d706ae 0x1cd44cc89f50f6a 0x20143fc87ff0ea6 0x13842e9826d0532))) (q (q (w 0x15c28f80c90c7e 0x266c6284299809a 0x21dc186cf1305a3 0x18fc14c886d10d6) (w 0x32428f8057009a 0x147c5ec80c88533 0x27c472e430f8532 0x25442b88331352)) (q (w 0x14dc0094321812e 0x10441e3833f88ba 0x14dc7d3435d8826 0x27e4486832106ba) (w 0x1794321801f0622 0x24321aec4e10ba6 0x192c18381ed0fda 0xcfa1dcc4851066)))) (q (q (q (w 0xee420984110792 0x190c00f83110642 0xc3c43b835d126a 0x32427085d300ae) (w 0x40c73f42998532 0x314a187c1030646 0x25f418786410c7e 0xc3e409880b0e6a)) (q (w 0x20ac208861b07e9 0x14dc72e82e51f52 0x20143a9853d0a82 0x2e4431f892b18a2) (w 0xa6428f804d061e 0x15942b184e10ba6 0xfec0648661144a 0x20cc1de8ede861f))) (q (q (w 0x1d4c3da8e5d1c16 0x93a190c8050ffe 0x19e2164c0510592 0x24d42f283218642) (w 0x158c187893b0c7e 0x32402b804d144a 0x3e7a187c4e10ba6 0x14dc24280951e6e)) (q (w 0x314440f88d50a82 0x202c3a9897d1cba 0x235c46f8f131026 0x174c270830f06ae) (w 0x32402b851f009a 0x25c36e8f32861f 0x212c1868856867f 0x159419f884d0c7e))))))) (q (q (q (q (q (q (w 0xc3c0c28a250ac6 0x15c02685d309c2 0xc3e14c80c90a3e 0x25c4191859510ad) (w 0xc4454088050e6a 0xee63738a8d06bb 0x2c741048563067d 0xcfe27085d306c2)) (q (w 0xc3c1fd83b90d75 0xf0e02b851f0192 0x3ac0818c211205 0xe24131892b109a) (w 0xee419f83c31156 0x147c02b804d07f6 0x18f418782990192 0x1d941528f248533))) (q (q (w 0x274c7648d610c4e 0x340c4cc87b50fba 0x269c3fc87ff1002 0x1804497857918a2) (w 0xa9633085b70bca 0x103c23483bd12d9 0xfea187c0971e66 0x134426833f9156)) (q (w 0xd1c4cc88c48773 0x2adc588823d0ff2 0x61441f863f1096 0x1984026884d0772) (w 0xc3a0c2c63d0192 0x17942db8b6f07ae 0x2352187c6010af2 0x6c439443b9a062)))) (q (q (q (w 0xc3c1dc85df0406 0xd8406484e10ba6 0x6e20d8c0c9067e 0x7c4da82031a3a) (w 0x25c1b084e1061f 0xd84270829e867f 0x235c1708d54853f 0x4e409a8dc3007a)) (q (w 0x2e8c3948ec51cce 0x25c1b085d3009a 0x20143a082030636 0x6c419f829f15ca) (w 0x190431e80c9030a 0xec761413589c2 0x13417082c7071a 0x25c7628ba30ba6))) (q (q (w 0x16dc53d403b86c2 0xf46aa41858af2 0x80c6d38728807b 0x6c4003803c8363) (w 0x25c1018ba30076 0x13410b813510ae 0x13842e9829900ae 0xec38c83fa8077)) (q (w 0x7c5288970807b 0xc1c320890d0c86 0x104c242883303e6 0x15c01d84e10ba6) (w 0x3e9c1fb8bb2826b 0x24d422387728363 0x71c7a380c906ba 0x190c00f84e10ba6))))) (q (q (q (q (w 0x1aa41ae80c8853f 0xf2421e89350ada 0x190c00f829f128e 0x10441f184e10362) (w 0x243427085d30362 0xf601e891c8363 0x15c14c890d0362 0x12ea09ac641026a)) (q (w 0x138414c803d0ee6 0x2a3402b8135011e 0x1214190403d80ae 0x3eac3a58e5d1066) (w 0x415449a82bb0bca 0xf446f83570c7e 0x15c136804d1276 0xf601d84e10ba6))) (q (q (w 0x2adc605823d0509 0x121443d841280af 0x189209ac2e51056 0x2dbc2db8e0b1742) (w 0x1ffc3da81350c02 0x2c4472e84b10b3a 0x1f6433081030bca 0x1342e984e10e96)) (q (w 0x4d633081030d22 0xfd421e80cd0a35 0x104c208856f02d6 0x25410283492036) (w 0x1a2c4148381090a 0x3bb43a5880b1cba 0x22ac30088d506ae 0x13431f81351256)))) (q (q (q (w 0x32433084e10ba6 0x18f401d803d0532 0x86c02b40cd87f6 0x174c82a80c91e62) (w 0x233c1ab863f1202 0x7c31e80c91156 0x13406689030c86 0x7a47ea403d807a)) (q (w 0xc441c48af480af 0xf6320803c819b 0x269c3fc84710d45 0x18042f285b71622) (w 0x198478286610af2 0x6c61de8e0a826b 0x1e2a142c63d1271 0xa6617f85e9044e))) (q (q (w 0x52214fc2450585 0x14cc7db41498706 0x132c2bb857108fe 0x14d413342bb8a3a) (w 0x2b3c78942c3809a 0x4d61688134858f 0xb961e082291b2d 0x20ea190c6311395)) (q (w 0xcfe0758a19197e 0xd7623585250ab1 0x201a1c6c1211505 0x154456a43b98aa2) (w 0x92c12686d48787 0x36e1f180da879b 0xf562f48ff50b1d 0x10ba1efc1030f01)))))) (q (q (q (q (q (w 0x13445643ef9f62 0x193400f442f914e 0x111e27088ac8873 0x7a229c64f003d) (w 0x190c5934459825a 0x118e457889f08bb 0x374022801d1d3d 0x6b40d4817902fe)) (q (w 0x271a06ec6f50dfe 0x3ac5a9446f89da 0x2cac47d88991fe2 0x190c00f81591156) (w 0x12c6457804d114e 0x227c2588a2f1161 0x1904231883b09a2 0x4e45b38b9288c7))) (q (q (w 0x5e45af84b19132 0x1d4436489eb197e 0x2d7a260c8a10e9a 0x1d5451087ab0a4a) (w 0xe0c19f8d630dea 0xb2c25088990286 0x13041d483af0702 0x353c41d885b0cd6)) (q (w 0x226c0758a19025a 0x7c24988a11152 0x3adc00e86b88943 0x2d7c0d68141027a) (w 0x1e84374817902fe 0x3ec3638b9b0dda 0x137e36386ec89b7 0x148429282a70e6d)))) (q (q (q (w 0x14640d681a90596 0x1e8437483a9075e 0x13a63638b9b0e96 0x33a4276cd1f150d) (w 0x10740268f2b07ea 0x7e440d81f110b6 0x10760b886f108c6 0x3adc188844f1115)) (q (w 0x4e40ab8d251132 0x13de24488a91136 0x2bac27cc44f0d95 0x63a282c4890622) (w 0x22641ac8ff109ee 0xfec59588fb0a0a 0x229c21588a91136 0x190444f88af009a))) (q (q (w 0x107620e84631142 0x10c1ac865113ad 0x141427b888b1132 0x226c59588fb1fe2) (w 0x13de02688a71152 0x10760b886f10839 0x107422ec45d1075 0x1076320889f115e)) (q (w 0x5e44c484b10ab5 0x1e2437a81f7164e 0x22844ca89dd0f42 0x141608f801e8963) (w 0x1d4c44d848f00a5 0x253c52a88030f12 0x229c244877f12ea 0x26544ee87a1009a))))) (q (q (q (q (w 0x7a029c0eb1142 0x7c442d811f11f6 0x3ac258883b00a6 0x118c320889f083a) (w 0x7c43964053915e 0x23ec00f811f10b6 0x25d43d08803129e 0x1dfc4ee8a550ea6)) (q (w 0x226c24489950f12 0x3ac02688a7115e 0x158421881ac883b 0x1b1c5cd87a10dd2) (w 0x48442d81f109d2 0x226c20e889f1432 0x107607588af1152 0x5746cc85471f6d))) (q (q (w 0x13a644f8809189a 0x1874289cb8b1131 0x36ba28dc85b03e2 0x22c414e8fb70a96) (w 0x44c2bd815d0a36 0x23ec00f8123023e 0x107445084d509d2 0x47e0758053115e)) (q (w 0xa747db854b0b45 0x1124237429d90f2 0x10b44ee87ab0ab6 0x5e44bd86ed0dea) (w 0x1a0c14e813911da 0x12940fb88a91136 0x10760b58512853b 0x12e41f88d4d0a35)))) (q (q (q (w 0x10745858fb70a9a 0x2c3c00f829d1162 0x7dc0758053115e 0xa762d3811f1076) (w 0xcfa1f8cb4d003d 0xe045a6889903b6 0x130420a81db8752 0x22840fb801f0942)) (q (w 0x227c5a0885b09d6 0x201219fc0eb0962 0x1e841038cc501ba 0x1b1c20a80dd8e96) (w 0x2d0442d833f09b6 0x7dc454889b09d6 0x3ac258889f1142 0x1b1c20b80dc867f))) (q (q (w 0x78a06ec1f709b6 0x22620d7c1e5035e 0x6bc1c0839d14ee 0x4ac08c857b0182) (w 0x22a444d80dd10b6 0x154422281f701d6 0x216c26081da8183 0x7c250812d082e)) (q (w 0xcfc7db84450182 0x12c444f88a103ee 0x10c425040c181d6 0x226c06e81ad0ac2) (w 0x227c45081f71152 0x1bb437c80eb0962 0x105442d86f50f56 0x137c00f84a1025a)))))))) (q (q (q (q (q (q (q (w 0x37607584b1113e 0x4e40608f491161 0x3ac45080dd02f2 0xad414e40c183ee) (w 0x47c41d80c1094a 0x25fa060c053115e 0x5fa06ec4710bd6 0x278208fc1f709be)) (q (w 0xd64753412b8cc6 0x26b47a4889903f2 0x20ec0fd83b91162 0x1bc4595885b161e) (w 0x190444f83fb161e 0x22840608053115e 0x350c3c1412d88c6 0x15ec3788f2a835f))) (q (q (w 0x7dc41d81f110b6 0xafc0d781f91036 0x109405e864105c6 0x216c060812d0aaa) (w 0x20ec0fc881b03e2 0x2cfc06741af83ee 0x13c445841db83c2 0xa8444c836f135a)) (q (w 0x216c026887916e6 0xe043af83a6853b 0x253c2ac8b9309e2 0x1d2c3c687a11006) (w 0x11a44838b3914aa 0xacc02080d7077a 0x76c05d829d0572 0x226c04280a7037a)))) (q (q (q (w 0x13445388791152 0x216c0cf84eb1036 0x6320edc8a10912 0x347c049883b09ce) (w 0x206c0f3889f03b6 0x3edc0fb883b03f2 0x22bc0d7864103e2 0x4b423180c100a6)) (q (w 0x31c0ed84ec835f 0x190444f81a71fe2 0x1b6c1c084f083b7 0x1c7c44c89ad1162) (w 0x3fc402681db1036 0x25fa0edc8a1034e 0x76a14ec5f108e6 0x169a0edc1710de2))) (q (q (w 0x76e7db81db08ba 0x5c44e686f11a75 0x4ac3b642b59fe2 0x7c06e84f71d6e) (w 0x69c454889b056a 0x2e4c65a42b5888a 0x228422e82b51162 0x118c09681af03b6)) (q (w 0x169c45780530182 0x216c59585a680a7 0x14e1fd88af00a6 0x2bc40f8863315e9) (w 0x4ec00e86be8183 0x5e40bf81ad027e 0x1d4c37a86ff19c2 0x201458c412d83d2))))) (q (q (q (q (w 0xdac1c841af8f12 0x4b458283a905ee 0x1bfc0d48753113a 0x1bfc0d6412d83d2) (w 0xde400f41db835e 0x8e611c801e856b 0x7a117c22f003d 0x255c00f42b986be)) (q (w 0xb8e1a9801e857f 0x7a093c127003d 0x267400f43318662 0xd4e4ac801e867f) (w 0x7a094c129003d 0x46c00f41138226 0x48e091801e8237 0x7a097c12f003d))) (q (q (w 0xd4400f4235846a 0xd7e18d836486a3 0x8ea1b1c31b06c5 0xcac00f423b8636) (w 0xd9659a801e8657 0x7a1b7cbdd003d 0x309c00f4379982e 0x105e63f801e8773)) (q (w 0xdf220ecd1d003d 0x39bc00f437d8636 0x1176698801e884b 0x7a004c31b0011) (w 0x3c4400f44639d62 0x11ce701801e88df 0x7a250cceb003d 0x1a3400f44b19f5a)))) (q (q (q (w 0xd361a6801e8983 0x3a3a098c31b0261 0xc6c7c544db8636 0x13a66d6801e8637) (w 0x7a275ce19003d 0x1d400f44ed8eea 0x7e03c801e80eb 0x8424d8639168d)) (q (w 0x13448140798046 0x204276449b9212 0x274a276c18f0326 0x3f0a27bc5790c02) (w 0x4ec35f4513823a 0x14c63a9855c8a37 0x14d604a85cb1ae5 0x20ea0d1c4fd0345))) (q (q (w 0x18fc425803d06d2 0x9ca01ec8530c1e 0xda674d86a50996 0x3a6c26586d304e5) (w 0x191c3528e9504e7 0x114a2a6c60f1292 0x34404c81ad01f6 0x154654588ac8133)) (q (w 0x118449b81b10815 0x21cc49880990a6a 0x2642af882e8133 0x1d4c37f87b50aa2) (w 0x3d9433c88050ffe 0x24c42f284d70ade 0x157a04cc87303d2 0x6c643982970e96)))))) (q (q (q (q (q (w 0xfb41dd81a30fd1 0x104449b83cf07ca 0x6c42da85b70826 0x59414184d7105e) (w 0xa0c01e8099040a 0x1534325893102ca 0x30b414b874a8133 0x31c04a8c1b0aa2)) (q (w 0x26a422940c79262 0x28dc4be86730c66 0x31c417855f0e96 0x21cc0f489310bca) (w 0x16ac2ff83d2818f 0xffc1fb85b7126e 0x20bc25183070362 0x11a423c84851eca))) (q (q (w 0x21cc0f480c70132 0x24c42f284d7007a 0x109a04cc54d0c96 0x360c3f48c611b92) (w 0xa5c70585b5126e 0x3974456874b12d6 0xef46bf85e50fe2 0x360441784530946)) (q (w 0x59414184d70a16 0x24c401e80110132 0x2a2a04cc54d0c96 0x190404c40c78fd6) (w 0x68e23c83708133 0x1384026866f04ed 0x2640d8c5430d4e 0x7fc12142778a9a)))) (q (q (q (w 0x288213bc2770507 0x17944be8cd518da 0xdc645b8930852f 0xf4e13b88ad0a9a) (w 0xfde1b28b9f08e5 0x9dc2a68fab1261 0x109e04480d087ff 0x301c1f388f3014e)) (q (w 0x186c08b4461817a 0x1642fc819f0fd2 0x118411583f7052a 0xffc3ec87270bfe) (w 0x20bc2a18075090a 0x21cc1e981e703e6 0x4445687f11dfe 0x24c42f2866f007a))) (q (q (w 0x32c201ec54d04ee 0x120c72e41178996 0x2a021e9c1f3060e 0xffe3198323139e) (w 0x1c2c0bb8e611d69 0x3a3433e871d18e2 0x58c33988050e6a 0x17941d782f707fe)) (q (w 0x3cc411385790206 0x3eac3df86ed0e96 0x13cc13341638b6e 0xffe29d85750346) (w 0x8ac5e38f570aed 0xd92230c51d0996 0x3cc200fc01f00b2 0x15425e4059844e))))) (q (q (q (q (w 0x30e21f5c3eb0816 0xd441a44483898a 0x153674089488a6b 0x145a2a8c6311931) (w 0x107a28bca3712fa 0x68a08ccd7f0232 0x158e2658ebf1766 0x13cc2b2c641126d)) (q (w 0x130e29e84c28afb 0x15f6741857d0025 0x38c20580550775 0x159464483e90ac6) (w 0x15f423f83c702ca 0xd7c01c40558996 0x110c2fc8295056e 0xeec75e80370062))) (q (q (w 0x1664790864b01c6 0x19040b2864700aa 0x11fc1e383eb08a6 0xf4a018c4c30996) (w 0x2524429882f0bca 0x114c32386411262 0xde075864b1102 0xc426583350775)) (q (w 0xde01b81151d7a 0xcd425183cf1dc5 0xde2658031006e 0x14cc25d80e709f5) (w 0xc47418037002e 0x3a0c00940178996 0x5e00b850709fa 0xc627f850d192d)))) (q (q (q (w 0x51201bc19b0775 0x83422e4039800a 0x28dc4ee8e5680ab 0x134c0ae818c81c7) (w 0x18cc3a240e78102 0xca208ac3891b42 0x11f445041458712 0x24640b8803b1222)) (q (w 0x2fda14ac91907f6 0xca6300892f1472 0x3cba168c2d11d91 0xe2456286331b8a) (w 0x2b143e18f2e866b 0xe2456f86010e7a 0x246431f829486bf 0xfae1fd8918852b))) (q (q (w 0x2f2a221cafd1231 0x1cd441280971b8e 0x219c40286f7148e 0x3eac4fc86790fb2) (w 0x13448985e50b6e 0xa54487891906c2 0x5260a4822c88bb 0xfac188845d16e1)) (q (w 0x246a116c9190886 0x612116c22d1d02 0x246c6aa83eb877a 0x25c4888e810ee2) (w 0x244c523863f0ba6 0x246411688d1009a 0x110e5038f2e845b 0x3d143a889eb12cd))))))) (q (q (q (q (q (q (w 0x7ec43381e70602 0x8b44508201104a 0x244214ac295121e 0x8b474088a10e1e) (w 0x11766f38b38845b 0x8b648c863f0459 0x291c276841d14dd 0x246411682b9052a)) (q (w 0xa562828194845b 0x3c8a15cc2f32021 0x7ac3a342f38ea6 0x149c3008e1488fb) (w 0x30e06184668947 0x1cd412382411e51 0x19d43df88050b4a 0x12ee30086610d8e))) (q (q (w 0xb4c1678a6b1b19 0x130e23d8012859f 0x13b645180531159 0x15ba27dc0890775) (w 0x190445645078346 0x15b413381a28a1b 0x68c2b64533809a 0x159631e80528ac7)) (q (w 0x18fc456457d9146 0xe046478dd68aff 0x1804471868f047a 0x93a2c8c8a10d06) (w 0x132c2b7405180a2 0x712127c20b090a 0x22822c9c0a70252 0x40c0a545958a7a)))) (q (q (q (w 0x135626a8d268297 0x1e02096c12d035d 0xfba216c49f085a 0x38ec32243ef8892) (w 0x22b2224c6010c62 0x54c2bd8ba50cb6 0x14e46d7851d074a 0x3edc64b84791342)) (q (w 0x143443c850f0a02 0x11e610484d30afe 0x6343cb83f90965 0x8242698d4902b2) (w 0x393a1fccdcf08f2 0x162c78f447982b2 0x127e4be86791672 0xfe445185651159))) (q (q (w 0x90c0da803c87f3 0x325c63283a50baa 0x143443c850f0a02 0x14ec26583f90afe) (w 0x12ce29d84cb1bbe 0x13cc13386a71159 0x15f429d84b30346 0x14c43e34267915a)) (q (w 0x1804625875b0ab6 0x2882259c5b70af2 0x148c29487cf07aa 0x16443ee82cd1926) (w 0x1e943a98a5d1332 0x226c45487ab0f3e 0x15fc45285b70af2 0x22a44b584b30c02))))) (q (q (q (q (w 0xb362bf88a51136 0xb343d087bf0eb5 0x229c2bc85b70c02 0x226c45488ad009a) (w 0x22c4252857f114a 0xfe441d81f704ce 0x22942db842e859b 0xa9421743d58afe)) (q (w 0x15fc45288a9115e 0x99e13388b1094a 0x144435481ff0575 0x22b416688a304ce) (w 0x1a9c0da853284cf 0x2cb215dc2770486 0xa3c1ee841b2046 0x19845b7852b0a5a))) (q (q (w 0x22a428f82bb1162 0x13445384891136 0x22942f28447115a 0x99c45080390afe) (w 0xa3e0b8850d113e 0xfea15dc30d0071 0x22c412181e702c6 0x226c454828f0576)) (q (w 0x229c01c857f114a 0x143444f88ad009a 0xca2147c2671142 0xb4215dc35902ae) (w 0x90c45882bb1bae 0xf54147883b0412 0x2294456804d114e 0x99c45080390afe)))) (q (q (q (w 0x39e4276850d113e 0x95a133c50d04ce 0x28ea07ec48901fa 0x1a9c1fd8183169e) (w 0x102c1eb8b6f1162 0xef44df8093090a 0x299c7b0881b1076 0x1cd44fa87b50abe)) (q (w 0x19e440287ff0ea6 0x13402988a709da 0x1401c85e5115a 0x143444f857f114a) (w 0x2d3a029c26710b6 0x19e440283fb0e6a 0x15fc45288af0bca 0x99c42d850d113e))) (q (q (w 0x1aa40e38bd28307 0x60e0c180531142 0x22bc29d83291161 0x18f426a815f06b2) (w 0x15fc45281831132 0x13445380531142 0x6c4458418387aa 0x15fc45288a9054a)) (q (w 0x229c02982670a1a 0x14c2ca41b1809a 0x15b40188ef284af 0x1aa40e381a304ae) (w 0x134443c81b1115e 0x4520d8c0531142 0x15b401884b90272 0x68c29e860103d2)))))) (q (q (q (q (q (w 0x2e2c45786a9038e 0x13445388791162 0x7a402988a109a2 0x99c42d81831076) (w 0x357a08ac1b11132 0x19e440286590ea6 0x4541b488af0bca 0x99c42d857f114a)) (q (w 0x15f402680531142 0x18c453e8d8a80a7 0x2e6c52a849d0c72 0x14e02988ac822b) (w 0x13d20c1c3e90f2d 0x150447b41b189fe 0x99e7288c3c84af 0x5742528a47097d))) (q (q (w 0x21c03d88f2851f 0xbbc18180cf00a6 0x2534587890c8577 0xc361908ce2859b) (w 0x1d344ee86c90f01 0x11ac186855d0e96 0x99a186cd3d08e2 0x3ac53f4321878a)) (q (w 0xf1650d868a86d3 0x28f21eac1610775 0xe2474e43f98206 0x452217c1f70622) (w 0xa3402941158212 0x54c0ae88f2851b 0x576100882e82a7 0x14a223c1550f21)))) (q (q (q (w 0x1fc4029407f80fe 0xa24029403b8076 0xebc1c282fa8513 0x374a178c2f10752) (w 0x9541b242fb8052 0x12ce1a78f8f068e 0x214a067c089019d 0x13561bc84bf87f6)) (q (w 0x3e22220c4d70881 0xe740f1846f0176 0xccc02b8f550a86 0x13540f4868303ce) (w 0xd3c4ed40579ea2 0xfc4492405780ae 0x13540fb8057073a 0x9a405d80ce80af))) (q (q (w 0x408405381671aba 0xd1c1718924819f 0xd4a067c39d019e 0xe74067834f0966) (w 0x33e43488272042 0xd3c25983530775 0x17541d24269873a 0x71428585690872)) (q (w 0xd9422d845f015e 0x2c2c686a108e6 0x79c2a18bb70252 0x104044882e8017) (w 0x2c40e2832b0796 0xb8c005800d09de 0xeec278812904d2 0x33c2a1816702c2))))) (q (q (q (q (w 0x7cc0fb81e900ae 0x2e1ce81e709aa 0x9a400585a116b9 0x150c1ce816702c2) (w 0x7dc0f48057019e 0x2e0f384d503e6 0x7a400583fb10e5 0x7a4439400b89aa)) (q (w 0x134429800b009a 0x10e401e400d8016 0xe7413284eb069a 0xf60058157001a) (w 0xf402681f71249 0x2c02688530016 0x7c400c403d86f2 0x119427740198f3a))) (q (q (w 0x66c1dd80af038a 0x77c817836509d6 0x160c6fc85430432 0xf40f3839d04ca) (w 0x214a020c00d0016 0x10f416d4057809a 0x1e7409485930472 0xf0c0558923067e)) (q (w 0x15c0f981f7104e 0x10dc10c847306ca 0xe7413285831bf2 0xf40f3800d0082) (w 0x407a005c3790016 0xeea006c35103ce 0x347bf81230226 0x7b4434400d86a2)))) (q (q (q (w 0x118c2588817104e 0x48c0c580850066 0x5c410b835103ce 0x1e72019c157001a) (w 0x14140c58be7172a 0xd4470f403d86a2 0x21a40f688270083 0x79c0ab8033007a)) (q (w 0x2a642e64057801a 0x2be47f80a3121e 0x34dc05784a513a1 0x3ac09381130032) (w 0x21a40f6882700ae 0x2c0f38929007a 0xcc0ab800d06a2 0x34dc2738872807b))) (q (q (w 0x141408988170032 0x7c4019800d06a2 0x62c0498816801b 0x55c01e800d03ce) (w 0x2e543d6401986a2 0x62c00c804117ce 0x79c01e81f9001a 0x36019815706a2)) (q (w 0x29c1b781cb0379 0x40fc0fb84be8033 0x12146824033801a 0x59c16c83bb0176) (w 0xf61cc834702c2 0xd941dd81290031 0xf4008816102ce 0x12fa00cc03303ce))))))))) (q (q (q (q (q (q (q (q (w 0xfec4174033801a 0x6401ec03303e6 0xafc25088f28033 0x1061a4888f1ff2) (w 0x14c2dc8969208d 0x2ac1ad89310576 0xd241c08ff90872 0x2fa405c89370c02)) (q (w 0x223c4a58041001e 0x79c00c803d07f6 0x7a4429400f8016 0x3c1fd801990e6) (w 0x3400c400f801a 0x772006c00f05c6 0x108a01ec1e10686 0x6cc0688efb0112))) (q (q (w 0x2f412b803d0336 0x107a01ec4850a82 0x6fc0cd81d1084e 0x15cc056861b09d6) (w 0x3e4c01e82710026 0x4400681e7090a 0xc5c00782e30d56 0x3c171882f0016)) (q (w 0xb8c492803303e6 0x2e01981f7001e 0x362a2854b0025 0xb0a007c4d301b5) (w 0x2b6c01c40338d4e 0x1060b08b94807b 0x319202bc4d70f25 0x21428940898a96)))) (q (q (q (w 0x2be26583fe810b 0x10ca058cbbd0071 0x13c01c40b98b76 0x33e2ec82c4809f) (w 0x1c4a06dc5bb0571 0xec435a4127849a 0x6ce1d8837282c3 0x1d20dfc5d904f9)) (q (w 0x42c1724015802a 0x7165f08a1e80eb 0xe20e5c54909e1 0x7cc03941d19e92) (w 0x78623a829280e7 0xfda00fc1fd003d 0x884624421783fa 0x8e62f382528433))) (q (q (w 0x13da03cc10100f1 0x16dc19442538b6e 0x9961888ccc84af 0x197c134c36100a5) (w 0xa4e185805284fb 0x14a117c22f00a5 0x174402942b98ba6 0xb0e2e580528577)) (q (w 0x14a162c35700a5 0xa0402942d98612 0x24604880528503 0x14a04ac09500a5) (w 0x22c0294097812e 0x21e04380528117 0x14a03dc07b00a5 0x8d402940838106))))) (q (q (q (q (w 0xb6e1aa8052846b 0x14a171c34f00a5 0x964029425584aa 0x97e12f805284b3) (w 0x14a12ec25d00a5 0x8dc02942338466 0x23e0478052846f 0x14a12dc25b00a5)) (q (w 0xa2c029427f84fe 0x14e14380528517 0x12ea136c26d06c5 0x139c66c42878b76) (w 0xa4c04380d685cb 0x96c1dd40878152 0x6407d8cb68153 0x4b2184c85310e6))) (q (q (w 0x214c49e88732096 0x73415a89de825b 0x4a609481c9072e 0x72615f858d08e5) (w 0x7363bb848d0d7d 0x7418f86390df5 0x12e2011c0210046 0x218a15ac159148e)) (q (w 0x1abc24c86390c6a 0x9b404b42bf8446 0x28ba185c18f031a 0x2a14670431f948e) (w 0x8dc1e890528653 0x4b6478812c8657 0xeea1a1c2d919e5 0xc54192434d80fe)))) (q (q (q (w 0x3cd46bf431581de 0x342428181a0864b 0x9920d0c483064a 0x9963b687251ab6) (w 0x19d433c86630bd6 0xa7c1c18218864b 0x2d6c19b8e6b19fa 0xc44395873112ee)) (q (w 0xbbc0294219848a 0xb0c1f480d2853f 0x58e3f8816281a7 0x38dc28f823d195d) (w 0x180452e899917f6 0x34e46488486866f 0x4e46e0434f9332 0x48c11a833086a7))) (q (q (w 0xd5e1a7874886ab 0xa221adc08b0329 0xeea135c28d04d6 0x78c0cd819d017e) (w 0x55c13540bf83be 0x1c6aa8035007e 0x25c134804d094a 0xb9201ac4e70572)) (q (w 0x18fc12d86411f96 0x139c15c8097009a 0x25c32082e4807f 0x9ac032863f0572) (w 0x9a40268289007e 0xfea01fc2b9012e 0x19414582b10476 0x13466c8fc907ea)))))) (q (q (q (q (q (w 0x139c15c809704d2 0xd431f8641007e 0x1fc401c4035894a 0x19041fd891f11fe) (w 0x2eba01ac0350c7e 0x1134255403f85b6 0x161c33c419d895a 0xd601a89248477)) (q (w 0x28e25286410145 0xa2e2dd824506bd 0x89e2f982270b1d 0x68a172c21f020d) (w 0x135c2ba857109fa 0xd7c29f817a86bf 0x22c1dd417b80ae 0xaf4146407f80fe))) (q (q (w 0x153c7b742b7856e 0xd601a890e857b 0x5220e0c1c10835 0x8bc25841498052) (w 0xd861ed859e845f 0x8be4fe822f08e5 0xaf21b1c3071469 0x9ca1b7c16b03fa)) (q (w 0x44405442738d4a 0x55c0c583450efa 0x7ec04b82db073a 0x3ed41e180128153) (w 0xaec19543458402 0xdce1df87988657 0x82c20885010429 0x4424280951b02)))) (q (q (q (w 0x85425b43998996 0x4429d81ff03b2 0x17ac33c42158996 0xa521d2cfb10eda) (w 0x25f458c42958412 0x138c18743c393ba 0xa24032826a861f 0x3d8c301836080cb)) (q (w 0x19d42f587af0c5e 0x25f459c8fb10cf2 0x7ae0f58c4a8513 0x4a01ac0351091) (w 0x134c68480891466 0xd861f482c3012e 0x1fa1e5c9a50775 0xfc60ca83db829e))) (q (q (w 0xfd6041808f0775 0x7f4055829301ad 0xffe12e8dfc87ef 0x97c03d81691ef9) (w 0xb64176407b87e6 0x185412c839f0176 0x97e0b582bc82d3 0x36d215ec88b0fbd)) (q (w 0xbb600883bb1446 0x110a1f9c8390025 0x3f0c01b4411848a 0x3be415982b1037a) (w 0xde06b80d105ba 0xcfc21e80850775 0x34416e8365042e 0x1414056806301ae))))) (q (q (q (q (w 0x7a042c09303f6 0x3be200fc549033e 0x341a0dec2dd0562 0x11ac2388bc3131a) (w 0x1c9c22581be842f 0x47b887e6837f 0xac60af85348003 0x1b82159c39d11b9)) (q (w 0x1ddc173433f8622 0xd12173cc630d7e 0x120c673434582ae 0xe565888394883f) (w 0x10ec20081190261 0x103c2048061011e 0xf1c26283e91912 0x46616180618022))) (q (q (w 0x165a098c2330519 0xacc71f4237846e 0xace16288dd129a 0x1cd41738c1f0ca5) (w 0x2fa1e3c7530dea 0x4405380ab072e 0xea4504814a814f 0x2f5a05fc0cd0712)) (q (w 0x3d320a5c7530dea 0x3302200c9370b6e 0xa47814409858a 0x2afc6b3838305fe) (w 0x1cd478b83af19fa 0xa618887530e82 0x36425a808f1465 0xae4162865f1ca6)))) (q (q (q (w 0xca2006c00d09a2 0x40c18883f90a36 0xace15988dc81b3 0xc441fc813f01b1) (w 0x20343e0871a81b3 0x108e323894887f3 0x2aea073c0e70795 0xc0c050829913fe)) (q (w 0xdbc41843cb8c02 0x266450b8eac86df 0x37943f187d70e6a 0xc0c65d8bc31642) (w 0xed41d88a4a884f 0x1c8c3678743084e 0xa6455d82410e42 0x16ec11185790142))) (q (q (w 0x14ba1d8c3030c02 0x16e41118d7b0c72 0xcc29d8562876b 0x19a41a740338d4e) (w 0x1602213c38912ee 0x234c162816b04ae 0x13449084a71156 0xa36177828c84af)) (q (w 0xeea019c4cd0065 0x14f42b144339d8a 0x71e0e386a9099a 0x14f40ff8ab30a0d) (w 0x9e40b98a8a886f 0x25dc5ad874b16ee 0x25c43958731146e 0x97c2dd88db048a))))))) (q (q (q (q (q (q (w 0x5ce18181ff126e 0x242211bc3d1046d 0x33446d425f9e9a 0x214c07d80191e42) (w 0x37fc46d443b90e6 0x214c07d8019019a 0x170221ec53d10e6 0xf12221c13902be)) (q (w 0xae432f43c58c02 0xbc46d444d89a2 0x19e440287351ace 0x24c409a85e51296) (w 0x24f425289370c96 0x3d3222dc0fb11e2 0x1cd440286790bca 0x18222fc0fb1ace))) (q (q (w 0x32b41618c3b0a8e 0x118e53e8d6680c3 0x364376802316c9 0x108a232c0fb01c6) (w 0x24f4232890908be 0x117e42981f711e2 0x4c0148119126d 0x19e424181a1100a)) (q (w 0x25245c585e51296 0x192c26289310c8e 0x214c0fb88f1127a 0xf1a08cc011124a) (w 0x25ec3d58e0d027e 0x7dc36d8475165e 0xd0c15041a18206 0x29c594846907ee)))) (q (q (q (w 0x6c7068c5f0ac2 0x36400881fd0a9e 0x20bc4a581f711e2 0x68460d893d0342) (w 0x21cc08c8909085e 0x2494429893d08be 0x191c22d894881b3 0x1f7a030c85300c2)) (q (w 0x11401187890e6a 0x5fc1ef82ff05ee 0x1bb423583af1baa 0x38c62585610e96) (w 0x3ec03089091552 0x214c0fb88f1127a 0x157420f894a8047 0x306c2ad80d30a3e))) (q (q (w 0x11c423a875313d6 0x19e44bf88051006 0x252435889310bca 0x24f4323864b098a) (w 0x4449281f711e2 0x312c65d855a80c3 0x1bd43a887ab12c6 0x1e8459740d38de6)) (q (w 0xc06f807713ba 0x11436b86c1029a 0x277403c8c1c8007 0xc4b1874b146e) (w 0x34c0bf8e5b008a 0x3da2001c10303ee 0x312c2ad85610916 0x1bd44ee87ab0932))))) (q (q (q (q (w 0x277460e40778dda 0x38203cc7a11c1a 0x1584417846907ee 0x1140348079165e) (w 0x153c03b8e5b02fe 0x23c449e84a502d6 0x444a5810311b6 0x21cc03089090006)) (q (w 0x129406c88db0046 0x214c0fb88f1127a 0xfbc2b04023924a 0x25f43a887ab0ab6) (w 0x11637686f30dea 0x28dc4ee8b231d59 0x10b457486b880c3 0x15840368529197a))) (q (q (w 0x31d40bf8c4b0ab6 0x40c07186ed0f42 0x24c43f8894880db 0x1e6011864b0c8e) (w 0x3be2069c1510551 0x78c06a80ab05d2 0x2f423d84670f0a 0x7f43f48c3b192e)) (q (w 0x252a05ecab30022 0x7dc478893d00da 0x66c176406d924a 0xddc2f181c31086) (w 0x24c461682dd057e 0x12042fb80d701a2 0x1a405380bd0a2a 0x1dc72d817f0272)))) (q (q (q (w 0x24f4252854f03fa 0x40c033882f11e2 0x1a0c0fb80d310e6 0x2c3c4a4802300da) (w 0x249442980791212 0x2c2c00940238022 0x26847a3801280db 0x23c19540798996)) (q (w 0x3560088364817b 0x11ca06cc0111829 0x441cb40df8022 0xc6008803081c3) (w 0x8ba071c0111445 0x440e441198022 0x4a600881288337 0x7a042c0110109))) (q (q (w 0x10ec48440118022 0x214c01183891d3a 0x252a00fc3110032 0x8c46d801f04e6) (w 0x8c265843c803f 0x70c748894a8387 0x29200fc023003e 0x6b41b58027086a)) (q (w 0x1d2c37483a90352 0x2de45cd830705ee 0x24f444e87ed022a 0x6400f80a59292) (w 0x5c484810310e6 0x10da00fc8530046 0x72626581c38a22 0x102a117c01f0046)))))) (q (q (q (q (q (w 0xaec1f1893107d6 0x36041cc89370456 0x1184355853b0da6 0x20bc60d820b090a) (w 0x2524363874b1cba 0x242408184cb045e 0x7c4298023002e 0x5cc044822a845f)) (q (w 0x14f441786ab049e 0x31c0f381f308c2 0x242408184cb1292 0x8bc4298023002e) (w 0x8c26581c3003e 0x8e0ac801f803e 0x226252851f0569 0x19e47d885eb0821))) (q (q (w 0x201479e8c5b0cea 0x2d3c5bc87350f7e 0x5ce2dd88f111b6 0x12621387490091) (w 0x10040248d851295 0x12649b801f09a6 0x6a4175819703c9 0x1ba40ac854f0d42)) (q (w 0x2bd44a587330702 0x242408480bf169e 0x7c25283110092 0x1f5c1b1404983e2) (w 0x165a05fc601066e 0xf2452982b70466 0x2fc2da85b71262 0x2c2c10087e9105e)))) (q (q (q (w 0x25c0af84d3001e 0x4c205fc01f05b6 0x2fc5cc41318576 0x57c49b82db05c2) (w 0x21cc492804911b6 0x18dc6c540bf803e 0x2524323871b1212 0x18041a78ae50702)) (q (w 0x297400f815f09a6 0x65c6c3894a832f 0x1d243a58a3712fa 0x2fc18185bb075e) (w 0x7c449b804911b6 0x12600f892510e6 0xb0c5198c3b0569 0x7c26984a5012e))) (q (q (w 0x2d3c48440bf87d2 0x24c43a5864b146e 0x65e0f886bd1516 0x2fc0cb8e2711b5) (w 0x21cc00f89250092 0x1144380882e8093 0x25244d081ed0a7a 0x7c4558443019a)) (q (w 0x2fe00b89090212 0x2fc4a5827309b5 0x21cc02480170622 0x2fc0c18936817f) (w 0x377205fc049003e 0x7c267853d08a2 0x147c1018fc6819b 0x19843fc89991722))))) (q (q (q (q (w 0x3344a486ab15ca 0x33600f84cf0d06 0x24dc0668e051295 0x57c03c847f1342) (w 0x2fc46d8e27003e 0x136a024c01f0092 0x44403f40bf8622 0x12f2066c193031e)) (q (w 0x6344d2811101c6 0x44626981fb02b2 0x60e024801f012e 0x2040c3804111e5) (w 0x7ec4d282e10222 0x60c145802311b6 0x7c26980491296 0x8e00f89371b0e))) (q (q (w 0x10624f845d1261 0x7a024c39d0689 0x249a00fc02308f2 0xc32011c8ff161e) (w 0x20608181f70606 0x1b1c78f81490751 0x15843d587a10ea6 0x1140bf4111913a)) (q (w 0x34e0f480d2808b 0x10c431b80b90be9 0x362c7ba8de50c4e 0x28dc3ee8c93035a) (w 0x1d3c52e89990df2 0x7a454587490e96 0x52618181030c02 0xeb20c1cdfb119d)))) (q (q (q (w 0x273c5a7418786ae 0x16dc688419795ca 0x318c09a88d48387 0x18f400f41e58da2) (w 0x24e409b892a8457 0x242a09bc84d1276 0x8be4558855085e 0x4dc11782cd10ad)) (q (w 0x95c4944137809a 0x8ac320863f026e 0xc4674137803e 0x318c41f88df11a6) (w 0x1904356844d058a 0x129409b86d10456 0x5b44264003803e 0x4de1c488ab04c6))) (q (q (w 0xef40b6c09517d9 0x397424e822b9066 0x118c52a874b0c62 0x25c40818733146e) (w 0x4de09b8857121a 0x13448182a51719 0x18fc414422f8da2 0xef40b6882b054a)) (q (w 0x40c1918639093a 0x1d4c368804d1cba 0x1ffc4fa88050e6a 0x18f42aa84a715ca) (w 0xec340424f8572 0x129c127822e84af 0x8aa117c63d0aaa 0x24d43a581851cba)))))))) (q (q (q (q (q (q (w 0x2434081863f0d8e 0x4dc12b822f1276 0x155400b863d094e 0x134402684a50006) (w 0x3a7a001c01f0572 0xeec09f813b0036 0x184470e8e5b02fe 0xc6c0d08c7900ee)) (q (w 0x1a0c25289411216 0x240209bc1f718c6 0xeec2f185e5046e 0x20143088e1d0cf2) (w 0x240c48280291886 0x1340fb8137161e 0x134415c863d0d06 0x34ac011864118c6))) (q (q (w 0x1c72011c6410c7a 0x359c15e849512a6 0x1fe467e84c70e6a 0x19e439c87bf100a) (w 0x61402c8fab00ea 0x212c2db85790bca 0x213442a88450c7e 0x18f40268023109e)) (q (w 0xc3208c630622 0x1a0c1594023803e 0x102446740758c7a 0x1d603a8b0f0c82) (w 0x163c661821b0519 0x104c3da87dd08d2 0x19e41de87ff1002 0x15e42f28185011e)))) (q (q (q (w 0x3aac42583bb0b6e 0xb14006863f19e2 0x1d44268855107e 0x134415c863d009a) (w 0xe00f80030046 0x2fdc2248ef108a9 0x1efc40585e90782 0x233c03082bf076a)) (q (w 0x16ec25286d118c6 0x2a84495400d8c02 0xe2418883030516 0x24d41228aa28047) (w 0x8c188893b00eb 0x18f43f880c88047 0x13431f80228193 0x233c7df800c8047))) (q (q (w 0x235c31f88d50c82 0x37fa006c4d1009a 0x38d209bc9991c76 0x1f143a989eb05e2) (w 0x4ee342871b0f8e 0x18042dd8c630101 0x18bc333813a8103 0x16ec0c383810c02)) (q (w 0x40c030413b8606 0x7dc30f86411206 0x4fe026884d1256 0x4ec1c083f90d11) (w 0x238465d816b17ea 0x179c12087210c82 0x2843c582991576 0x2043f782230af2))))) (q (q (q (q (w 0x18042dd84d103ee 0x199c19040818606 0x222c65d83b10832 0x1c8442287610277) (w 0x91c32086cf0e3a 0xa6455d85e70482 0x212c11180a10f16 0x4fc300808118c6)) (q (w 0x129436883030c7e 0x7c0018023001a 0x24340818a7e801b 0x7dc31f89350c82) (w 0x7c001800d10ae 0x234c06488d4801b 0x3c9c0a8886c8103 0x21aa064c9211256))) (q (q (w 0x247c4808149187e 0x13406485bb0cde 0x340c6f2413f803e 0x16ec3df87d904a6) (w 0x1a6a0a4c5790c02 0xf2c0158071029a 0x25ac18a8d9106f6 0x1b943b08149146e)) (q (w 0x2aec12082470d9e 0x4fc11180a10532 0x190406485bb0c02 0x129401186d1009a) (w 0xc006863f0606 0x4dc3fc402b803e 0x1fc4330892b15ca 0x18fc040802b094e)))) (q (q (q (w 0xc01184d1009a 0x522015c00d003e 0x1c743b0888b00c2 0x2aec12082470d9e) (w 0x18fc42580a10532 0x21243008017108a 0xc0c0158c63109a 0xc01186d1009a)) (q (w 0xae00684a5003e 0x71c0b580310971 0x1fc425384d10a7a 0x24a446f863f126a) (w 0x7c011800d0056 0x75c485400d8006 0x8e46e89391266 0x1a9c05781b50011))) (q (q (w 0x21d2015c2770066 0x40c069806706de 0x171448040319216 0x190401180338fe2) (w 0x8e31f804d0c7a 0xcc01840618756 0x18fc011802f00c2 0x5c0654023809a)) (q (w 0x1fc4015891e805f 0x8c31e84a7005e 0xc00686c30c7e 0x348c3564003803e) (w 0x28bc134863d089a 0x18fc00f400d89a2 0x24ac3f882848047 0x1d2015c00d009a)))))) (q (q (q (q (w 0x4ea017c3110516 0x1c8438e81830ece 0x90412386470e46 0xa640508abb11ba) (w 0x237c46a860103ca 0x1294368830318c6 0x29fa018c42b005e 0x1d2419b893505ae)) (q (w 0xce2dd8303075e 0x191c49a88e918f1 0x37ec19b896b0992 0xebc01987490e96) (w 0xd6417081e703f6 0x3c36280130062 0x16ec18184d102b2 0x24d2018c00d0056))) (q (q (w 0x1d3419b8ab9151e 0x16ec18183af0e92 0xac01780808067 0xc0118031001a) (w 0x79c019402f803e 0xbc0af835905c2 0x8c015800d09a2 0xc4c3801f0006)) (q (w 0xe8446e4003803e 0x2c3c49c400d919e 0x2b4c4a7401f9206 0xf6429689908047) (w 0xf6429682668057 0x20844a4402f8cc2 0xce001854c8063 0x3584655802d02c1)))) (q (q (w 0x17942bc81c31ec2 0x124c32584011262 0x1862cc8661127a 0x14b403086191211) (w 0x26644fa87b51e26 0xc48c87f90ffe 0x15c05a835e80c3 0x9741568925040a)) (q (w 0x192c49887f10586 0x182033c0031232 0x242403389371a8e 0x378c41788db161e) (w 0x1d4c3a089991cba 0x2b9435588050ff2 0x24644a580330cde 0x30c8530006)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,419277059632633158338654975964024892891141),(1,1761333),(2,16979255381),(4,954848893111279669),(5,12281348129),(6,9298113876336375676981),(7,14430101657),(8,9408825852231861542964),(9,14631420108),(10,77077212075463598836686900),(11,15101255893),(12,136349912072225),(15,9298194957618987311129),(17,15827770339336567537743),(20,8782545832802920614882254856126489),(21,4686022490507453284431),(23,4686036001307274960975),(24,16644014167),(25,16644014133),(26,123159664394264),(27,34563903638878396793532984130305835049),(28,8322211925),(29,9187491927349770231832),(30,572010484829167686),(31,140200014716968),(32,15385701577733092057141),(34,37782510828562630632964104),(36,9408758312531706192017),(37,1013430876934627488),(38,2040039),(39,4685927911616743645239),(40,262464748901864310168371920935),(41,8560081975006121230376),(42,68010047175509187411091508),(43,1153045213960839328),(44,563006585048571949),(45,8191210140627507470471),(47,314468205776475773916842106912),(48,139654620971061),(49,112710479126663),(50,574473698805677192465142054952),(53,10330320810210796642311),(54,972895730838110358),(57,22541666271249),(59,5699669091556132580452726600892436),(60,123709488201878),(61,1040449721154461736),(63,84122438541352),(65,9195020328),(66,631412291742067647797374623796),(67,7674624745369370665000),(68,118210788794463),(69,84121834528808),(70,65289632094028340084744325),(71,9195003944),(72,84122371432488),(74,9731907624),(75,10268778536),(76,1148541614333034644),(77,30528513261074680861827077),(79,1720444883556614195),(81,1139547609955565655),(82,76171476603617305476440084),(83,77077212075463599038013581),(84,1148518520830763048),(88,572004987136352281),(89,614084758006532751171349880980),(90,136354543165644),(91,66800826311576018872311944),(92,1612345298024521769),(94,1135033010111946792),(95,9298276022415903875125),(96,4612122901679660310548),(97,8781650092566125265071),(99,562979093231173652),(102,65288783381671362860073000),(103,38085258954455229361668140),(106,103915527053364),(108,1153061707238981804),(109,1657381293090267177),(110,68725986926624),(111,1148513574035103796),(112,17114325164),(113,118210855846020),(114,74961702850825617472168085),(115,534855082637753817925822873746),(116,1950092727203307561),(118,3813863041891659532259938387156781063519543318),(126,391859900516638745),(131,767554863178799545422083964932),(134,8302021209458690121872),(135,25388475337673277540712452),(136,2535563673971511822645924362256416),(137,84122639949876),(138,562996687229329437),(139,8560329705424642769032),(140,9408623190248964653096),(141,117107988783156),(143,4612122896729978863624),(145,84122639835188),(146,117108257235078),(147,31435871780660140451487751),(148,9408699751442496397364),(149,563003286044237856),(150,9150287705673147850837),(151,117107988668468),(152,8449437544859045003304),(153,11806353086577759346713),(154,314474552821523216905978691650),(162,572013784303329321),(165,15975704617827302613017),(169,1117010915356762244),(173,9408979024647776108568),(174,136350247624720),(177,2535563674878353783833531370438681),(178,123709353992340),(180,1148544910317723688),(182,8560302678877800636456),(183,972878685320454279),(185,614073270222491017899223097373),(186,53331683049501),(189,1153061707440627872),(190,226507919171685),(192,37783433354946641343520793),(194,68726389776452),(195,4381532833945057702065119435292704),(196,257522661221262924919569956886),(203,4686035991408583024669),(204,3210116305033915244569),(205,9408771823880343953460),(206,1540278906820091926),(209,15101280465),(210,1013423726082072711),(213,8782545827965667751368703279775748),(215,237502900903956),(216,139103322218702),(217,32039855012066195602448405),(219,10268893316),(220,7969822190145161584772),(221,138552828133500),(222,97317853192233),(223,4103507275659782693539743623110338000789536809),(224,32039854985043497655418929),(226,12544902946952722399284),(228,139103322169501),(229,9408875425915441774749),(230,122416283404793580322078724),(231,1153061707776221399),(232,572010484829167648),(233,4685909891720541544477),(234,3800484172986658922518),(236,15101288605),(237,4612068841989846761484),(240,6510329873),(245,1585320400315981849),(247,4686035998008269840401),(259,7708187255893969360900892949757981),(263,28317776298909169624835092882556359134184931999748),(264,140203236384913),(265,32439284269078),(266,140202833797277),(267,465523892287833935297345225051994960478212),(268,93393430738892324237385769),(270,421967749342211455522458759613479662010372),(275,107599010100150317097590829),(278,14362550358),(280,1148541614333493405),(281,125905692565544),(282,90718635196456),(284,911231467149363257551010267177),(285,1711436584924782661),(289,1148554809277939869),(292,881444743768972747298807537673),(296,1459221259950268420),(298,100617059360808),(299,9187491942194787819544),(300,127005338427432),(301,100616522227752),(302,127005875298344),(303,16643817556),(304,136904230830164),(306,144294679154193265947890638209596766126084),(308,136901614051368),(309,574473698252265853157117050920),(310,1116994424627699753),(311,8302007728896579109000),(312,123709890871453),(315,1148554809277874324),(317,65287897924442826694885522),(318,9445854489604351270952),(319,136901613223976),(320,128105521225768),(321,140204444491933),(323,2576175536713918053265144348483604),(324,8458651207573644148713067760467972),(327,122060220342407),(328,572025878662856733),(329,97318390079528),(330,68010047175511386971242548),(331,567611759361752436411184634296069907660844),(332,495452590638014509),(333,8302034751047588880529),(334,4612140935321233915921),(335,8560036937908456136744),(338,4686036002956676735062),(343,15975366782983526973452),(344,968378385771470900),(348,16712015912),(349,15638241320),(352,76170886956408317247201444),(353,15638257704),(354,136901614297128),(355,4686036001307006582864),(356,262464748901864311817639362599),(359,58491711151697928865143224459474501657),(360,572025879065829438),(361,123323420585954959998599200),(362,58488181990140950046975194948603789316),(364,97318524297256),(365,101717107744808),(369,101717106917416),(370,6287809450948010921296975135686660),(371,1002816060207582233216747094020),(377,238047019114513),(378,11806353090425982754833),(380,10920940921525658525704),(381,25388807397082652425232390),(382,175924880547857),(388,9150287705668382531606),(389,614083548195143309218762883125),(391,1013411081496887348),(395,2072628),(399,140202162200662),(402,517249969057411446905244946817963998412804),(403,4612149944717901332500),(404,122105418738548292989485076),(406,136349710737540),(407,4612172460519565484064),(408,846777896022474804),(410,4685968447862754172966),(415,1387138925357015081),(416,262472607989657013525521047569),(418,77076548127799228436258961),(422,689131016531509288),(423,1022603762376758858507292041278),(424,101717107744820),(425,1396198906136027186),(426,6936804518167793008680),(429,65288783381669163501133864),(430,193520556761167),(432,1148544913002143784),(435,1116994424628510761),(436,671091873372512288),(438,97020208170714613997207577),(440,1117018060302393376),(441,13134550210374361849933),(442,3837386685925652897799),(444,140200014716980),(446,138551150108725),(447,138551150108828),(454,972894631258988697),(455,4686036004055785652256),(456,38085074311363111413989420),(457,262474421489161483201370275844),(458,63144577091463313171500685278740365318),(465,122060220710935),(466,14611532742962956582978),(473,123625283051928447866822660),(475,224307217989731),(476,118208037281844),(477,9798992004),(481,229256563695636),(482,38387896264764402701041726),(486,17614360242809067532637432951517421589),(489,4612172436325879939089),(490,100615448477828),(493,84122774085672),(496,13503584176538181550126),(504,65288783381669163702583336),(505,68010268689595097966444701),(506,9799016488),(507,7674624743720103247912),(509,2039860),(511,1148544910922014760),(512,136354878627945),(515,7896161295393939169305),(518,8560320687229130383496),(523,8322187316),(525,15053020595190753755202),(526,7969822190145161437236),(528,7707625167042364404917342457880582),(529,16644743292),(530,65289927187891973176582196),(532,1044962114592628775),(537,65288783381669162695835780),(540,1876020),(543,28412966863738020437475350),(544,123709353599109),(547,828750302635262087),(549,1657384043480211504),(551,3800421137435417001991),(553,1744948),(555,1121512867729408024),(556,117108525670452),(558,15385629518489786687541),(560,9445849982156366151837),(574,3579060193707361017881),(583,3579078225700204052500),(589,14227914836),(591,1878069770868924469),(593,4686036001307006525472),(595,138555176222816),(599,124830151204843860328374297),(608,633902378285772162791220944948),(609,119860794851473),(620,8301994186211859808392),(623,154489772744724),(628,59243416400315122732539956),(629,86321663098932),(633,127008694296791),(636,9683596967740300872745380916173842785266185945109),(637,80274080735366),(642,86321931657268),(651,1878069771338424340),(652,193520556818461),(680,563003286044172317),(681,1148541614467260563),(687,21475074065),(691,11843201538727830822919),(710,17114456239),(743,140204444147865),(759,8412417927876459175964),(766,76170886956408317247062180),(773,15237402456538739040278),(774,140204377366732),(775,16711950460),(785,572025875844210708),(809,1819512527802261548),(811,138555176960124),(814,136901479268376),(831,13577375654783446548521),(832,136899399024664),(842,136903559970902),(843,1148557009844887648),(846,7139670653093377646226462816124932),(859,1769950938648330244),(860,1787965337157812228),(861,139654687866980),(863,1823994134176776196),(867,229256563433492),(868,3449113),(870,1026874044844417049),(872,7181353014),(873,140203236532439),(879,15089778950056423038980),(881,1540282755446136851),(884,3514653),(885,3578916077417894428692),(890,3547417),(891,1657384043480358929),(894,2072660),(896,1013431976714248337),(898,6247229765881803170348101124898822),(899,9408875427564239454361),(902,3763487110844574400551),(906,28412966863738020437499911),(907,3547433),(908,47834460495897),(910,1783483730447679532),(912,1819512527466643500),(914,14942340130748496445506),(915,1657393389731881001),(919,20737663084),(922,3547445),(925,122105418738546643319390230),(928,3547447),(937,3547457),(940,32040223973969267557703684),(946,3318087),(948,1896082519909613618),(950,14610298737421724516418),(955,14942245541958624911366),(979,20737679485),(983,4612176960270029594628),(985,130870131137938629398536230),(986,3449189),(993,3481959),(1000,136349710696585),(1001,31435797858557162812678176),(1005,33249445004553216239992870),(1006,3481969),(1008,572025878931234857),(1010,3763487110841554223108),(1012,136354073264332),(1014,4612068853535994019869),(1016,68726255165481),(1017,7637731257222756966536),(1040,2072663),(1046,4686035998007800537108),(1052,8302034751047588905117),(1088,123709823836305),(1089,238718271262851104),(1093,14647097636781151133702),(1096,8818516559115780128904),(1102,8388976672),(1109,572025879065452597),(1149,68725181423636),(1155,186922815889476),(1185,53332622573600),(1191,12618036870511105556559),(1192,27985420410),(1193,15237573608719084118071),(1198,1540282755446382614),(1200,1878069770868924493),(1205,3416421),(1207,1144041864204501158),(1210,3383639),(1211,3383607),(1214,3416445),(1215,563009333559427104),(1218,131401304367238),(1222,32040297760945562395926534),(1224,38387896242240905932324934),(1226,186922815889428),(1228,3383679),(1231,954847243776589908),(1233,10330559503190271901704),(1240,1116976278860898357),(1245,14563876948),(1246,14563311640),(1247,14563876960),(1248,14563409944),(1250,3121473),(1251,311992929939422362203222278210),(1252,37782953658532082238308398),(1258,2287643989510319243286),(1261,140200082071702),(1262,3416405),(1264,563017030140936224),(1265,3579091736498885148704),(1269,3514721),(1270,2892097),(1274,3449173),(1276,4612172453919945277469),(1278,101715093651496),(1282,4612235518061979672614),(1289,1860020734655873062),(1296,262470492037476332793191841836),(1305,1044953874564694152),(1307,3416373),(1310,1955580069388444942356),(1315,14563876950),(1318,29319661241973535297241117),(1321,101167352086678),(1322,3514709),(1324,9445881505701604622486),(1326,3383655),(1331,1531271707766267929),(1337,175926021455889),(1338,255041944849045820856086970372),(1343,454892702174281748),(1344,25502392421),(1347,972861642219094161),(1348,113260906021007),(1349,21475172384),(1350,139654687866964),(1352,3121463),(1370,421967749342159458715783104809592705564676),(1371,572025879065829414),(1372,3449129),(1375,169328482099236),(1376,14647012062339038109700),(1377,1441221703438303264),(1380,62871706505693199774892168),(1384,4686035998007800537110),(1385,3514711),(1394,25502408829),(1395,32644797613767974040444964),(1398,1540282755446382662),(1400,563017030140674077),(1404,216190375977730068),(1406,136903559659604),(1410,175925081907225),(1411,208915598884909),(1414,1585320401456799761),(1415,68725181423641),(1419,3121493),(1421,562996686222557204),(1429,68725181423645),(1430,4612235516961259929620),(1431,193520556253201),(1435,21542969452),(1436,229256563695684),(1437,3209981195944173182996),(1438,59380608016401),(1440,140202431127709),(1452,26297272838392927807021076),(1460,7674638264415596716168),(1461,3136315805293932101652),(1462,140203706245310),(1463,572025879065829446),(1467,11437445226701668032534),(1477,69827377422368),(1479,255044968012293734397450125334),(1482,86321730322579),(1483,117110270566547),(1485,235303877386260),(1490,7969822190145430036613),(1496,56494340003890612084253989675800248324),(1498,423386199433068564),(1505,15053020599039849799746),(1511,140752589545625),(1514,7969822190145161576581),(1517,127005942538415),(1519,1035944471051493460),(1522,932341890627543176),(1525,169328750534676),(1527,9150521906049991196817),(1535,563009330270674961),(1539,1071978770998018193),(1541,572025879065829424),(1543,1720444885033402430),(1549,136348636086288),(1553,202317321011248),(1556,1396163717401862163),(1557,1396149973036507155),(1558,136354743525417),(1560,1603372184301789285),(1563,108202698242202934377373737),(1568,11437373169107428777991),(1573,193520556679200),(1576,208915733127269),(1578,1878069771070382116),(1579,25502392427),(1581,25502392379),(1585,67),(1588,140754602934455),(1593,10330559504839539302405),(1595,7895909108658213396501),(1598,7674566190327542120583),(1602,9408974521052444737726),(1603,89464348029139843910148101),(1615,186923084324932),(1616,279240770760917012),(1619,1950076232515371016),(1620,11363649242107862032389),(1621,37783433336941040001228877),(1622,127008492937429),(1625,13134550210372348256297),(1627,2029380556482165260308),(1628,563017030878871584),(1639,562984041973022742),(1642,208915598770267),(1644,70126110225840184721735812),(1648,1819630178432114720),(1649,3579091735399373209620),(1655,572025878931234864),(1669,1531279404347629573),(1673,1441221703438114833),(1674,6936846558568276579038940627583052),(1675,572025879065509936),(1682,3579091736498884837398),(1684,25703719034),(1686,69827377741886),(1687,37782510954692559136620573),(1691,972878684850626695),(1695,7969822190145161560199),(1696,4612122919274128080918),(1699,1720444883556851799),(1705,792313664997628419433094897696),(1706,70126184012817578937352326),(1709,14647106643980540108804),(1713,436899197472735254),(1715,169328482099220),(1720,71946615422695656987404639681611186180),(1726,7140200494150643926110192521371680),(1728,8302034753247350333585),(1729,140203303690447),(1734,15089733919008555704326),(1744,279253416822439958),(1745,193520556703769),(1749,1720444884832075831),(1759,12618036868861837647879),(1760,1396185707164614678),(1766,15385134050509878386741),(1767,15101255815),(1768,1540282755445891091),(1770,1261023840260243476),(1773,1153061706366836926),(1776,9445746396066469290144),(1781,175928370511901),(1783,4649056922773817311281),(1786,68010047175511386971357332),(1787,21475344425),(1794,1148541614467506329),(1799,67964043233924354043150126101660057604),(1803,15089819494550180372486),(1806,122060287959187),(1807,6789122479188201341073),(1809,343040685466027991641699281211697637982344),(1810,1878069767647412269),(1812,279253417023766550),(1816,16710983764),(1820,15089544747482167164932),(1822,14093884498193632993367),(1826,118209849516095),(1827,1540340480276619349),(1834,238047958835236),(1842,7822248250199667359828),(1845,1396163716931960851),(1848,140203236507823),(1851,1657381842846081063),(1854,123709555400851),(1858,391859900382593053),(1864,140204712927415),(1866,139104865665236),(1867,1116979029519540358),(1871,19948751844240868136501252),(1873,28412966877248818111520788),(1874,262470492037476332790507159556),(1876,14906410421715883860000),(1883,119687567288493311217205314),(1886,120960574496901),(1892,1720444885033345086),(1893,4686036001307274756144),(1897,9187433380553473564713),(1900,8302007711856162185352),(1908,8117414157133615939717),(1918,68726724829216),(1919,563009329800912921),(1920,382851051994652701),(1925,1657384043480219689),(1926,15089828501747556081668),(1927,208915598770235),(1929,1720444885033345118),(1931,175928370511897),(1932,1387190605624811561),(1934,14647034586384019038212),(1935,229256563433508),(1944,563006585048571940),(1956,572025878663061536),(1958,16644743268),(1964,1121520014555553928),(1966,1468229559991721990),(1968,1603350193733673028),(1970,1117016417478811854),(1974,140754603008175),(1979,8191340761509778399374),(1984,8412404431376664789092),(1996,855785096552431751),(1997,465527215438950560121555613528082893783062),(1998,927853683961716870),(2005,27985420389),(2008,25502392411),(2009,3579091736498885025817),(2012,8032096676863346030010875498766402),(2017,59243416400319521383055493),(2033,8412399899736201928725),(2037,88520953921552),(2049,1387164214124494893),(2051,3136266277794537988117),(2059,981897979001675909),(2078,3800466176182080241686),(2080,136351724003460),(2083,1015860),(2085,1116978479696093205),(2086,13208337187768711438383),(2089,623991905946860888497117528197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c451082a301b1 0x11c4033c51f0a4a 0x24c42f28d4112fe 0x358c48483870c96) (w 0x1ac45878e290426 0x24f447888211292 0x50c0fb855500c2 0xc48c885311b6)) (q (w 0x1eac74f8ca680e3 0x2f0c2f38561167a 0x3fc0778d8d0836 0x7546b181f70dd6) (w 0x10041ba864b1262 0x24f447889491d2a 0x50c0388937207a 0x246442981f711b6))) (q (q (w 0x383c16940758006 0x1f1c07f80ef0802 0x32dc48487950f56 0x24dc03a8b0f0052) (w 0x23c446d814300e2 0x7dc0018919127a 0x147c634407190a6 0xbbc5cb8bee80eb)) (q (w 0x1d4c0a583af10e6 0x11a423a8805105e 0x179412e897f0cf2 0x242432589310fe2) (w 0x24dc4108949161e 0x214c0fb80031232 0x137c0bc408180e2 0x246403a8d408143)))) (q (q (q (w 0x25fa03ac1f70006 0x8a403a8f0d1786 0x179479886b1065e 0x192c49884230cde) (w 0x24642aa893d11e2 0x242203ac1f70006 0x1c404080750e32 0x18442980031232)) (q (w 0x2d040d1823080e3 0x236c42981430612 0x249403080031232 0x1c434b407580e2) (w 0x37ba03ac06100ea 0x28f46508af90626 0x15bc05b8f648103 0x306c24280af840a))) (q (q (w 0x1fc42f283d3105e 0x26426b893101d6 0x18442985430c96 0x1d44a48071124a) (w 0x1c62a180ae80c3 0x18448489b10071 0x1aa030c0031232 0x7dc050406b83ea)) (q (w 0x7dc07d804480eb 0xc441228188808b 0xdcc1138a208143 0x16dc2bc8953209a) (w 0x2b444a540af94ba 0x1cf43e18288816f 0x1fc42dd8b770e72 0x32647d810b01ee))))) (q (q (q (q (w 0x222c59c87391881 0x23ec0858eb70eb2 0x32e29285210622 0xf44829821b1ca9) (w 0x62c33c832d100a 0x32c07585c30bd6 0x1fc447d89371262 0x18449e88f10192)) (q (w 0x32e00189190cde 0xedc6b886651b99 0x3dc08587950f1a 0x25743f88e17047e) (w 0x1c5421f8bb50192 0x62a064c4890622 0xd741d2407f80fe 0x2ce452a87a11006))) (q (q (w 0xfb44c240d3920e 0x360c54485ad0b62 0x34b401941038b86 0x24644a585270712) (w 0x2e5c03f41378006 0x48416d815703f6 0x21cc0f7842280ff 0x7e40e8890900fe)) (q (w 0xc48c894b0a4e 0x1fe09b88db00c2 0x3ac4dd882d0071 0x20bc100818b0326) (w 0xc48c815700fe 0x4dc46d82db1296 0x250a03fc061012e 0x4ee0f885270602)))) (q (q (q (w 0x4ec4178369150d 0x24244dd864b1262 0x24644a581f103a6 0x1840ab807f0006) (w 0x63203fc13711b6 0x26ec5cb81210fa2 0x4ee0fd81571212 0xf405b900711f5)) (q (w 0x1fc439813b0072 0x252c03080031232 0x194a01ec13711b6 0x356c51b8e292006) (w 0x354c75b87250e96 0x1494290831103e2 0x7c42a889e280ff 0xe1c0008324816f))) (q (q (w 0x1cd4074897d1c4a 0xc0c3f187d90e2e 0xbec39d40018622 0x310419f8d67157e) (w 0x1d243a58977146e 0x1fa074c3111d52 0x1d4411489eb1896 0x4de18883af1106)) (q (w 0x1fc39281050651 0x1fe29285210622 0x87409fc2c3126d 0x86c079805380a6) (w 0x2afc1918ca9047a 0x1d0439a87b31bd6 0x1fc62587ab0ea6 0x23c409b82ef05fe)))))) (q (q (q (q (q (w 0xc440018919127a 0x1fe030809711b6 0x1b8c177821b00a5 0x2afc8018ca9047a) (w 0x1ecc4ba8deb075e 0x1e7c3a987410e6a 0x246449e88f10f56 0x18404b83110006)) (q (w 0x24c446d807f0a32 0x376c44840538c96 0x38a41e783810d3e 0x18343f48139065a) (w 0x7ec5a0830b0d62 0x21cc0908647071a 0xf42aa809700a6 0x14e03084dd11b6))) (q (q (w 0x14c03fc7f10845 0x2bc2029c64b1262 0x1c9451086530cca 0xcb41e7808c826f) (w 0xe345a0830b0fd2 0x7c441788730242 0x137402981e703f2 0xc92029c03d00c2)) (q (w 0x354a046c3af138a 0xaec238845d0e96 0x149429089310222 0x236c02989090072) (w 0x23c449e80031232 0x1d2c3d08d7c8223 0x14842928111093e 0xe446d893d11e2)))) (q (q (q (w 0xc48c80531212 0xbdc6ad871c8223 0x27844a18d410cca 0xc0c0464121913a) (w 0x227409085250222 0x23ec085893d11e2 0xc48c803911b6 0xb02046c0531212)) (q (w 0x8cc711848107fa 0x2964053829307ee 0xaec05e832d150e 0x19a053c09303f6) (w 0x162449b89531cee 0x125c05783bf0b0a 0x1ecc4fa87b5157e 0x20143fc87ff0e6a))) (q (q (w 0x127c2f287d90cf2 0x122401e893d11e2 0x1ac448488db0072 0x14840298e950aaa) (w 0x155c00189190a4a 0x4e470f40af811a 0x29c13680cb0223 0xf428f80af1262)) (q (w 0xe40fd88fb01d6 0x246448488db017e 0x2340fc882f0126 0x3a542aa86b100c2) (w 0x391a057c00300a6 0x1834020840d0f1a 0x2fc01e80a70576 0x236c01c88fb01d6))))) (q (q (q (q (w 0x20bc04989191212 0x1ac4030808d03f2 0xc0298e950aaa 0x198c3b44041815e) (w 0x1ecc3f28bc30b36 0x20143ff81470766 0x2574576835d0ab2 0x17943c687a10cf2)) (q (w 0x3dc2448311093e 0x29e01c88fb0216 0x10413681110191 0x23c405780a71262) (w 0x7ec47d80eb127a 0x236c74a80bf0072 0xc48c80531212 0x2340fc882f00c2))) (q (q (w 0x1f7411c81b28083 0x1d2c3a787d312d6 0xc0c5458a7f185a 0x24c443981f1007e) (w 0x24f4249864b0276 0x1484020803d00c2 0x14e00189190a4a 0xe740298e951909)) (q (w 0x10400185550a3e 0xfc0204053807a 0x24c403f8061007a 0x7c4697403f8c96) (w 0x18c1e4803680ff 0x24c1a280ad0902 0x78449880eb105e 0x2a40fd87f111f6)))) (q (q (q (w 0xe403f8873073a 0x184029803f1212 0x1040018919007a 0x2f3c02b87e8806f) (w 0xf627182031bc2 0x124c01e86fd0d55 0xf601b892500c2 0xf448481970071)) (q (w 0xfe00189191296 0x1d2a020c87311b6 0xc2c2af80eb0a2e 0x3af4380832d105e) (w 0x24c42f284e30406 0x18401b89250c96 0x2f94140841280a7 0x157c196882f079e))) (q (q (w 0x4943a9830b032a 0x15ac33c81a5100a 0x24c42f280531eca 0x138c2a1817b0c96) (w 0x80c0ad8949012e 0xdc020892510e6 0x5b2029c06102e2 0x7b4498882f0576)) (q (w 0x45405285e5077a 0x14c484810913f2 0x104271815b1292 0x1840b888730406) (w 0x236c1888037124a 0x110419684d88083 0xdc49280611212 0x15e08e80bc80a7))))))) (q (q (q (q (q (q (w 0x1741d38233053d 0x77c0ee838101c2 0x188c4a5854301ca 0x3a5c6b38a370e96) (w 0x15c196830b01d6 0x249427182090576 0x14c01c8005006e 0x236c0208061012e)) (q (w 0x359a02bc0031232 0x236c18580eb0e5e 0x249403084e30412 0x2a446e0405d806e) (w 0x23ec01c407f98a2 0x2b4c7d88f9a811b 0x1ce439f897d12c2 0x312052c0390912))) (q (q (w 0x3e747bb8ee906fa 0x20e40258d810fd2 0x249403084e30412 0x874386404b806e) (w 0x1cd44ba9003095a 0x19e422288050ff2 0xce41c0804b04e2 0x23407b80a50676)) (q (w 0x14244893d11e2 0x150c196801b02aa 0x17409c807f1296 0xe402b89310bca) (w 0x104030809700a6 0x236c18880031232 0x3b62020c037124a 0x10416d84e3012e)))) (q (q (q (w 0x10601b892500c2 0x3a52025c2710165 0xfc43940538a12 0x3a5453f8f4c807f) (w 0x63435580eb03da 0x15bc0d1810d0fa2 0xc10181570ae2 0x249403084e30082)) (q (w 0xfc46d882f006e 0x3c64498403f90e6 0x1d2c3258165146e 0x1aac0f683af1d2a) (w 0x80c05a847f0aee 0x249403084e30006 0x1044178305006e 0x201201fc873007e))) (q (q (w 0x2524330867505e6 0xc439803f00a6 0x252c01b89250082 0xcb4185403f905e) (w 0x9b40b78ba51d2e 0x249410484e30082 0x2d2029c061006e 0x9c42b8857708fe)) (q (w 0x4ec00286ab179e 0x15e029820909c6 0x1840018919007e 0x3a5201fc037124a) (w 0x24da01ec003007a 0x104c1eb85c3050e 0x295424e83bd0816 0x242424481091736))))) (q (q (q (q (w 0x25243f889310c96 0x24f44788873007a 0x24644a584e30082 0xdc49284850006) (w 0xf6030803f0126 0x249400180571231 0xf601e8061006e 0x7b43f887ed04bd)) (q (w 0x5c4101815b1292 0xf401b892500c2 0x21cc4178041060a 0x24dc3838172807f) (w 0x4541de84130b86 0x1fc4498864b1212 0x21cc27180410a86 0x56c4a48093090a))) (q (q (w 0xf4492803f041a 0xfe0308171006e 0xe740f181030e0d 0x1fc4498805302ae) (w 0xcc01e80410a86 0xdc492803f0412 0xa6c024403380c2 0xfc271854300a6)) (q (w 0x18401b8925007a 0x2c3c57e40338066 0x18f448d822d108e 0x195a01bc0330006) (w 0xf600180330c7a 0x312c0a0813d05a9 0x11f47a488de807f 0x9415586de8083)))) (q (q (q (w 0x2c6c23a84711786 0x424526848f03b6 0x215c5c5883e804b 0x139c15c827c8093) (w 0x25f45728a8c80a7 0xc0c3f68a8b0e96 0x104356804900a6 0x7401f40418cde)) (q (w 0x1ba446c8081035a 0x2e6c23e80450f42 0x7663180fb0d8e 0xef410d8065081d) (w 0x25c48081851e62 0x240c422863f04d2 0xae402689bd0c82 0x3c0446c403f8066))) (q (q (w 0x318c01f8489004a 0x83a00ec683003a 0x190448188cf0172 0x19d462d831d0c5e) (w 0x25dc52e897d1e3e 0x4142eb87490e96 0x2a2c44e87ed01e6 0xc0c0638efd0fe2)) (q (w 0x10400e804d18c6 0x7c40198037007a 0xdac7188390803b 0x6b40d482cb054e) (w 0x3043a586e9160a 0x3d2458786c71736 0x315a01fc33301f6 0x26540128a551006)))))) (q (q (q (q (q (w 0x96631865d0212 0x10602985cf0d59 0xdc019803f0049 0x760f8801d007a) (w 0x2192012c63d10e9 0xfe01c80378c82 0x1d4436489eb059d 0xda022ca8b0e9a)) (q (w 0xca01bc03f161e 0xefc27c4025804a 0x61424488fb014e 0x18fc320886b10ca) (w 0x21b4188886f10c2 0xc4338025009a 0x17bc02040258066 0x217c31f803f0cde))) (q (q (w 0xcc01b8835004a 0x7600e800310ce 0xc48780a3094d 0x2cac13040258066) (w 0xcc00e8869004a 0x961168846803b 0xca01bc52d1391 0x3a1201fc01d0c1e)) (q (w 0x10646b89030622 0x2472024cb2b1201 0x8b463b88d10c46 0x22ac49a40578006) (w 0x1904019405d91aa 0x15c004827680c3 0x740198003045a 0x243202bc061007e)))) (q (q (q (w 0x233a032c8ab0332 0x9dc03288df0162 0x1340b880410012 0x10631f892a8013) (w 0x1a9c0294065809a 0x19431f884b00ba 0x18402b80090076 0x2601f801d0066)) (q (w 0x244c48882a51239 0x2c449d4057922a 0x2fac164405d9206 0x1e9c5028b6f1816) (w 0x2f7c48289010532 0x1fe07d80b10cc2 0x24d4486894502c5 0x7a402e807f11f2))) (q (q (w 0x95c04b8f5880bb 0x134001805700ba 0x1a9c31f86410666 0x138415c82c50cbe) (w 0xfc00e80090066 0x1fc431f80488013 0xcc004803f00c2 0x21ac587803a8013)) (q (w 0xcc03088650c7e 0x26004801d007e 0x760fd83f10199 0x1aa4029403f84d2) (w 0x33842b38d8c8093 0x36fc34e40539676 0x1e543d580ff01de 0xa60fb80291676))))) (q (q (q (q (w 0xbfc1c886650729 0xebc6df8dd10596 0x1cd44be89751e2e 0x1eac3d0879f0ea6) (w 0x106a014c02903ee 0x3a2029c72500a6 0x15e63180dd0e4a 0x17638a82fb087d)) (q (w 0x2adc1c5838500a1 0x16602c8b6f05a2 0x2ad43e382890e71 0x864227833f0356) (w 0x12243f88311048a 0x1fe47d810b01ee 0x27744be8c511761 0x2644405847107ba))) (q (q (w 0x38f407b810b058e 0x180441685270056 0x3992015c4890cc2 0x2cec46782c50a4e) (w 0x2402040c03300c2 0xa4c0108131064e 0x2040f088231d3e 0x1a446782c514a6)) (q (w 0x2cec09c813d0282 0x2c3c4708075023e 0xcc01e81f700c2 0x40f46b180528043) (w 0x14e0fb80dd0286 0x2f4034c3d513b5 0x1ae40c280431202 0x14842928eb70366)))) (q (q (q (w 0x3bc07f80eb01ba 0x14c46782c50042 0x128c486890511c2 0xcc026866f003e) (w 0x1840fb8003080e 0x156a010c03d161e 0x7c25180210052 0x7dc019804d0cde)) (q (w 0x23844828003080e 0x114030803d161e 0x2c3c0fb890511c2 0xc01e8061080e) (w 0x7c58788fe803f 0x267a00fc03d00c2 0x7ec13480cd174a 0x17ac0008f0a8043))) (q (q (w 0x149402b82650aae 0x61818c630a42 0x43c09c83dd0141 0x1744118491150e) (w 0xc44422800103c2 0x3ac19f82450b76 0x86455f82211ace 0x26f44678021120a)) (q (w 0x1344818457108a 0x18400481a70066 0x60018025007a 0x265400ec0eb0039) (w 0x179433c87ff13ea 0x134134863f1256 0x1fc4020402189ce 0x86026884d0042)))))))) (q (q (q (q (q (q (q (w 0xa64ed816700d1 0xc01a88fb0001 0x17f2020c03d003e 0x2afc382821b0546) (w 0x10ac1d288050e6a 0x19bc7f18251082a 0x222c188810b01ee 0x1161de8e170eba)) (q (w 0x3552029cfb9014d 0x9a404b81e71a7e 0x94402280dd09ce 0x1d7406983bd00a6) (w 0xc442278e171116 0x122401e804d0006 0x42c07580330572 0x3f0c3da8c30808b))) (q (q (w 0x2cf41de87ff102a 0x17942db81850cf2 0xa404780bd1096 0x19bc42b800d058a) (w 0x114075802b00c2 0x2401e80210082 0xd401280010066 0x3600f8c630006)) (q (w 0x3ac00684e7007d 0x3601980090082 0x2cb427382690039 0x342eb85dd109e) (w 0x424480090066 0x7c0018035004a 0x29d4254400d807a 0x2c5c62d401d8956)))) (q (q (q (w 0x36c3d789c9120e 0x7429085571e16 0x1e343ec8a8b129e 0x16ec63184890e96) (w 0x7647d810b01ee 0x3ec43e280230f5d 0x25f41448b390cf2 0x308c03f40238912)) (q (w 0x42c01187d9003a 0x1fc42dd88fb01ee 0x4010800d0606 0x7c6318035004a) (w 0xf400480330006 0x18fc02c89008003 0x241402689031156 0x34141890c801b))) (q (q (w 0x2e940dc400d961e 0x1a041048269019a 0xcc270800d0076 0xf400080610012) (w 0x1845878ed2801b 0x76019803d001a 0x19fa00fc7f100c9 0x1f747898d47006e)) (q (w 0x2b943fc88011332 0x7c68b838b070a 0x1aea00fcc630606 0x7c34082090486) (w 0x343f8801d004a 0xf400480330006 0x148409540018002 0x2612a83468007))))) (q (q (q (q (w 0x68c08b8e7d07e9 0x3616184cb09e6 0x2da200ec4810985 0x2d04009401f85b2) (w 0x20e403c40219b06 0x3c036402382d6 0xfa451984d302b2 0xae0008438801f)) (q (w 0xc5a019c00108a5 0x41fd40358002 0xeec045826a806f 0x1d243198a128077) (w 0xf60f88af10752 0x4da01fc803040d 0x5d444e838708d6 0x4da01ec1f1007a))) (q (q (w 0xc235803d047e 0x7c40ba889d01ba 0xe434a403d8606 0x11603e84fa8083) (w 0xf9c60382df01bd 0x18c63e80130156 0x40fe8015008a 0x15e000833080a7)) (q (w 0x44a02cc00108b1 0x408d405d8002 0x18e000812280c3 0x411a032c001025d) (w 0x406a40698002 0x1d6000837880db 0xee203cc0010389 0x420b407d8002)))) (q (q (q (w 0x20600086cc80ff 0x1092046c0010839 0x406f408f8002 0x28e00084c08143) (w 0xd42052c00109d1 0x428240a78002 0x5600080148153 0x152057c00109d5)) (q (w 0x413f40558002 0x2ce00089fc8163 0x2a05ac0010469 0x4171400b8002) (w 0x2f600083548173 0x46205fc0010529 0x418740c18002 0x31e000819a818b))) (q (q (w 0x212064c0010251 0x400840858002 0x600082b08023 0x6dc1dd805d031d) (w 0x80c046c16f011a 0x33600c8b8a8197 0xd3a069c0371249 0x3561c4897706a6)) (q (w 0x22041028be50361 0x2b0c60d882f05de 0x5c40e480191a26 0x37e253894881b7) (w 0x214c05980970189 0x6ec0208e94818b 0x1afc03781768083 0x18cc5838721079a)))))) (q (q (q (q (q (w 0x25f436483391856 0x1d34125824d12ee 0xeb44ea87490e96 0x1be0f98213060e) (w 0x2daa072c1f31139 0xdd407286530eee 0x7cc0a184890072 0x3a60f68a7281cb)) (q (w 0x7fc0ec80c707e5 0x14ec2658e1d0776 0x1941dd40c79b9e 0xcc484406180c2) (w 0x1f405480e680cb 0x7c443984d302b2 0x61c09f40e783ce 0x20bc071830719b2))) (q (q (w 0x644100805d00c6 0x134c0598097011a 0x22202ec02b02b2 0x51402f893707d2) (w 0xe24498849300ba 0xac492885301ce 0x25c007893680bb 0x1742da8c2d0b6e)) (q (w 0x214c49888db09a6 0x2522007c0650056 0x7dc5c5805d806a 0x3e00788db124a) (w 0x2e5452387d10321 0x214c0af80a70152 0x21cc148806880bf 0x214c000838100be)))) (q (q (q (w 0x24dc09a89488003 0x5ac1a5825d006a 0x249400080810172 0xccc36888f11262) (w 0x648c802b001e 0x2007c09d03b5 0x91419a4001806e 0xac49840358c02)) (q (w 0x2e412d8f9880bf 0x401c807e80cb 0x2424027805e80ff 0x236c005838e809f) (w 0xcc027805f0bca 0xdc000852700fe 0x2f541a6400181a6 0x564047804f8326))) (q (q (w 0x1fe26780b30406 0x2a46fa40898002 0x14f42658022813b 0x2704046402383fe) (w 0x42aa820310a6 0x303a069c8530166 0x2664305833d0852 0x2d482040e392ee)) (q (w 0x19405780570692 0x194004806c80cb 0x132c271884680cb 0x24c43f0808881cf) (w 0x214c03480250056 0x39c065402591b6 0x214c01280a70002 0x235401a892a804b))))) (q (q (q (q (w 0xdc01240898056 0x54c031835a804b 0x3b22027c08f009e 0x235449583891a52) (w 0x92047c02b0cc2 0x42aa80df01b6 0x266404f80d4814f 0x132c1c480a70e92)) (q (w 0x3449b409f8002 0x236c000809f001b 0x27c2db800c813f 0x3601589310002) (w 0x456181c90031 0x370204fc30302e2 0x268c08389d50492 0x12e443980190272))) (q (q (w 0x1b24643853d0392 0x1d344bb896b1572 0x242404f87490e96 0x4265801707d2) (w 0xe2449e893102e2 0x30b401a89370606 0x37c006802b11b6 0x3601280010aaa)) (q (w 0x4066820b08c1 0x20bc341866f0d56 0x314200bc1711a26 0x5c04fc74b12fa) (w 0x94006893111b6 0x391465c400d8056 0x1794330800b0172 0x21ca00bc02b1262)))) (q (q (q (w 0x4011ceff0046 0xac49885e5002e 0x36012800d00d2 0x5e46780350935) (w 0x2462006c0370019 0x222006c00d006e 0x24c4026892b0b76 0x2cc42940258056)) (q (w 0xb435b40358162 0x30a47b0858f0ef6 0x32ac3a0896b08ee 0xf14409880b060e) (w 0x15541c48dab1d96 0xbc2f286610002 0x2dbc1ee85790c02 0x235a016c5b7001a))) (q (q (w 0x124422402f9816 0x155401c80df1212 0x3e02024c00d0002 0x2fc04e8d3f0116) (w 0x212c27280a90412 0x22601580350002 0x139405f83db0139 0x2132045c0350002)) (q (w 0x124044808b005a 0x22c41f4089809a 0x34c0198c630112 0x15469b84328113) (w 0x213427282030122 0x21b404f80e91056 0xd40008389005a 0x14202ac04d0092))))))) (q (q (q (q (q (q (w 0x2adc1c5838505fe 0x235c5b782d11816 0x224047805511b2 0x318c02480d3009a) (w 0x38c0be40498066 0x50c01689370586 0x236c49880df0712 0x129400085551d2a)) (q (w 0x1240198c63001a 0x236a016c0370056 0x5c01c830319de 0x9400680330b7a) (w 0xc0c0174049805a 0xcc2de80170072 0x1340168025001a 0x5c01c8cef0092))) (q (q (w 0xb418180250b7a 0x3dda00bc00d0066 0x960cf853700b6 0x32016c98d0c15) (w 0xe04168402f8062 0x3140c0887300ca 0xbc2f286610002 0x122400b80b91262)) (q (w 0xac00680331212 0xb0c5ed896e8003 0x1a0c000893704ba 0x3bf2000c0170172) (w 0x179400b800d8016 0xac0008931005e 0xb640504001806e 0x1bdc0ae401787ee)))) (q (q (q (w 0x179433c88010fba 0x13c2db805f00d2 0x214c01a805f148e 0x1fc492402f9232) (w 0xbe4298919005e 0x3352018c3830751 0x27744e38c9f0b0e 0x126000896112fa)) (q (w 0x122027c38705e9 0x1eac2ad8da308da 0x734560806b0dea 0x1c7439089dd1a16) (w 0xbf40fb8031009e 0xb9c560806a8093 0x1c7402486ed18e6 0xbf4018804f0e42))) (q (q (w 0x5c5f7403183ee 0x44a5807d002f 0x73c4178c1b003a 0x16dc2f286b1167a) (w 0x24644a5866f0aaa 0x42cc805f00d2 0x12410a89248093 0x12600089191296)) (q (w 0x448481710259 0x2424024812c809f 0xbc0b880690066 0x405c052402f8002) (w 0xec201858d0396 0xe7c196814f016a 0x304223808d0316 0xd44a580a903f6))))) (q (q (q (q (w 0xee0008853012e 0x55419680b504d5 0xfa024c853006a 0x29543a985250f42) (w 0x1e40d78ce30786 0x7c4001848901d6 0x14941ec80b6807f 0x3684007865280a3)) (q (w 0x2542007c31901ea 0x12b4227878d0c66 0x356c00783930d72 0x26c14e87250eda) (w 0x1440f880030912 0x3e04380d88007 0x101428f837f0d62 0xcb40248d25017a))) (q (q (w 0x80470f808d0272 0x7c401f8003105e 0x318c492803b10e6 0x166402f80690cde) (w 0xd446d894b127a 0x24242448853012e 0x314000802f0066 0x25f411d8b388007)) (q (w 0xf7409384ad0f1a 0xee2448579028e 0x2ffa01fc0590131 0x1c2024c5e5060e) (w 0x20c024882f090a 0x2e3a024c09900c2 0xbf202ac52508da 0xa7451085f3166e)))) (q (q (q (w 0x50c1a0838700aa 0x7c050405583ee 0x306c0fe801d07ee 0x84c5a08055105e) (w 0xfc49281f71ac6 0x24f4034805f18c6 0xc0a181711296 0x7e000802f11b6)) (q (w 0xe1c06e889d026d 0x50c0288d63199e 0x249426b8048807f 0x7c4398019007e) (w 0x24f4034805f18c6 0x236c00181711296 0x3a9200fc001005e 0x4046b1803b053a))) (q (q (w 0x7dc0a18b6b01e2 0xee2448fb30a4a 0x4400a801d002d 0xec4178c1b03fa) (w 0x2dac7d980eb0a3e 0x252c49e8c6303ee 0x3f443984890286 0x236c017801f1212)) (q (w 0x4001805f00d2 0xfe072806e8077 0x306c2428015002d 0x7fc4a58543105e) (w 0x16dc01f80178002 0x3f4439803b124a 0x1a4631801f1212 0xc0a1893d00be)))))) (q (q (q (q (q (w 0x22001c02f11b6 0x15a004c0b90736 0x252a00fc0af00da 0xc429800100ea) (w 0x252c05c80288077 0x24c2014c0010006 0x200c01c802b1502 0x7c4398a6714aa)) (q (w 0x240148007016a 0x252c01989090172 0x401d802f0006 0x5a41fb80a08007) (w 0x24da003c095003a 0x252c48c800306c2 0x1e82004c00110a6 0x2cf200fcc4b12c2))) (q (q (w 0x42014c5e50062 0xbe003807b015e 0x20bc59789ed0051 0x24f46318069005e) (w 0x252c49b88db1262 0xcc001849b1232 0xa601580010012 0x252c01486d31249)) (q (w 0x448c8003126e 0x153c1d18dd48053 0x126c492904b00ee 0x318c1f486470da6) (w 0x252c0018937127a 0xa400c88731232 0x2524000800902e2 0x153c656804e8033)))) (q (q (q (w 0xa400c80011296 0xc49b89190012 0x147c007832c8013 0x345403c82011c3e) (w 0x11d44ba89f5105e 0x1fe43ff846908d6 0x7c197867912fe 0x3db4060887303e2)) (q (w 0x3a5424486b10bca 0x214c019849b0082 0x24dc498893d006a 0x1554252894b0006) (w 0x3e01580010012 0x19c58684af0f3d 0xd041c380210856 0x24f435882131ac6))) (q (q (w 0x7dc0a185551296 0x1c41786470002 0x24007894b1682 0x24dc1618c6311b6) (w 0x3b2003c0010006 0x1d4c3a086f512ea 0x660a187ab0f3e 0x1582010c1f70ab6)) (q (w 0xb2014c1f70032 0x11c46a987490ace 0x7dc0a18d630052 0x85a014c0210a4a) (w 0x159c57c897501f2 0x15846a981c10e92 0xa41c1801903d6 0x21cc6b180210a4a))))) (q (q (q (q (w 0x50c001893d000e 0x236c004800f03ee 0xdb4099400798c6 0x7c44e80670382) (w 0x358c7d985250d62 0x10474a84890426 0x50c0fb80070936 0x24f46318555001e)) (q (w 0xc49b894b1262 0x446d8009094a 0x31449240078056 0x674210400f800e) (w 0x25d4305897d12c2 0xeb43a4874b0ace 0x12a00cc1430912 0x7fc4a580a100da))) (q (q (w 0x9642d6401f8002 0x1d947ae40218c2a 0x194c7518b590086 0x7c15180eb015e) (w 0x646c180210142 0x24f41618017060e 0x3c07e8873126e 0x126c02085e511b6)) (q (w 0x2425280030066 0x1c492894b1262 0x5a00cc02b0002 0x1c492801903e6) (w 0x236c00780fd10e6 0x2400180330936 0x252c1ff8936800f 0x400180070172)))) (q (q (q (w 0xdc4844003806e 0xac0408002800f 0x16ec026892a8013 0xac0018c2d0b7a) (w 0x1e0198006801f 0xc01580811249 0x66000894a802f 0x6448c831f10a5)) (q (w 0x1fcc0094017802e 0x86c2ff80850146 0x15e41228ae70fb6 0x4400e80931262) (w 0x8601580030152 0x2b406b81bd01a1 0x24dc1088013010a 0x24c008801d0042))) (q (q (w 0x21cc4178feb0152 0xc0c2f2803d167a 0x24c4478893d0d62 0x249400b8039000a) (w 0xc00c885311b6 0x24007802b000e 0x2c1b84005924a 0xc00b8039000a)) (q (w 0x9ba002c02b000e 0xa3c3e883bb00c6 0x26265853b0aa6 0xd9c77f80c710e5) (w 0x1742f2800910a6 0xc00c80051262 0x179401140098056 0xc70288531262))))))))) (q (q (q (q (w 0x2474880df0056 0x2600c80050aaa 0x39ac13c8f1d186d 0x1c7439c87110f7e) (w 0x2b9c10f8225052e 0x9143ed86050c06 0xc00785e50af2 0x254c3fc400b800e)) (q (w 0x12242bc800b1e1e 0x1c00185e50606 0x80c5ca827a8017 0xb9462a40178152) (w 0x37dc3a4874b12ee 0x6fa00ec003001e 0xc0c0078fab0fb2 0x741c1800b0bca))) (q (q (w 0xf94061401d8006 0x18545b681a30026 0x32400e82a30142 0x5c09c832d0036) (w 0x236c00589371072 0x150c49e893111e2 0x38e200bc02b0406 0x1f5413a8027008e)) (q (w 0x87c15782f91966 0xe0c1c380cf07c2 0x1f746fb87270896 0x20043a987170f6a) (w 0x2ffc33c88050ffe 0x5c44df801710e6 0x1794181800f0aaa 0x246402088db0016)))) (q (q (q (w 0xc49e893111e2 0xac01980070002 0xc0a180728003 0x2ec5648012801f) (w 0x460ff801f0022 0x31f401280ab01c1 0x2fbc00880af00a6 0x121400a8211008a)) (q (w 0x150c0ff800f105e 0x442980fd10e6 0x24f446d800b126e 0x10448c893111e2) (w 0x601580070066 0x10400085e50019 0x1400c89310012 0xac01980070006))) (w 0x6e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h28 h30 h32 h44 h46 h56 h58 h59 h64 h79 h100 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u79 Z808 79),(R u100 Z1857 100),(R u56 Z2811 56)⟩,⟨⟨(R u100 Z176 100),Z3996,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1033,(R u100 Z2050 100),(R Z3208 u125 125)⟩,⟨⟨Z474,Z4116,Z474,Z474⟩,(R u32 Z1199 32),Z2359,Z3488⟩,⟨Z594,Z1553,Z2545,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u101 Z1891 101),(R u56 Z2863 56)⟩,⟨⟨(R Z268 u5 5),Z4024,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),Z2161,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2383,Z3524⟩,⟨Z651,(R Z1601 u96 96),(R Z2616 u59 59),Z3759⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,Z943,(R u101 Z1941 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u79 Z344 79),Z4043,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1111 85),(R (R Z2222 u105 105) u123 123),Z3326⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,Z1372,(R u79 Z2417 79),Z3579⟩,⟨Z720,Z1732,Z2675,Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,Z979,(R u101 Z1997 101),(R u57 Z3106 57)⟩,⟨⟨Z429,Z4081,Z429,Z429⟩,(R u85 Z1166 85),(R u100 Z2266 100),Z3410⟩,⟨(R u79 Z550 79),Z1440,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3644⟩,⟨(R u79 Z774 79),(R Z1788 u36 36),(R u101 (R u85 Z2742 85) 101),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,Z816,(R u100 Z1865 100),(R u56 Z2815 56)⟩,⟨⟨(R u100 Z180 100),Z4002,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1039,(R u57 Z2067 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z478,(R Z4121 u60 60),Z478,Z478⟩,Z1214,Z2367,Z3500⟩,⟨Z607,(R u32 Z1560 32),Z2557,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z285,Z4028,Z285,Z285⟩,(R u21 Z1080 21),(R (R Z2191 u44 44) u59 59),Z3302⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2390,Z3543⟩,⟨(R (R Z694 u30 30) u46 46),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2639,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,Z953,(R u37 Z1960 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,(R u21 Z1130 21),Z2253,Z3333⟩,⟨⟨(R Z533 u15 15),(R Z4165 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1390 u89 89) u123 123),(R u79 Z2424 79),Z3614⟩,⟨(R u79 Z756 79),(R u100 Z1750 100),Z2682,Z3794⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,Z985,Z2011,(R u57 Z3118 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4086,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1170 85),Z2272,Z3428⟩,⟨(R u79 Z556 79),Z1447,Z2473,Z3661⟩,⟨(R u32 Z789 32),(R u100 Z1799 100),(R u56 Z2766 56),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z842 1) 21),(R u100 Z1869 100),Z2832⟩,⟨⟨Z184,Z4013,Z184,Z184⟩,(R u21 Z1046 21),(R u57 Z2080 57),(R Z3237 u59 59)⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,(R u57 Z1239 57),Z2371,Z3509⟩,⟨Z615,(R Z1579 u15 15),(R Z2565 u58 58),Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,(R u37 Z1909 37),(R u57 Z2924 57)⟩,⟨⟨Z291,Z4033,Z291,Z291⟩,(R u85 Z1103 85),(R Z2196 u59 59),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z506,(R Z4145 u60 60),Z506,Z506⟩,(R Z1335 u89 89),(R Z2408 u15 15),Z3568⟩,⟨Z704,(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u113 113) u123 123),Z3775⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z959,(R u37 Z1971 37),(R u122 Z2998 122)⟩,⟨⟨Z401,Z4055,Z401,Z401⟩,(R u21 Z1142 21),(R u100 Z2257 100),Z3341⟩,⟨Z541,Z1423,(R u79 Z2428 79),Z3618⟩,⟨(R u79 Z765 79),(R u100 Z1754 100),(R u100 Z2689 100),Z3820⟩⟩,⟨⟨⟨Z155,Z3956,Z155,Z155⟩,Z992,(R u56 Z2025 56),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z463,(R Z4097 u60 60),Z463,Z463⟩,(R u32 Z1187 32),(R u37 Z2296 37),Z3436⟩,⟨Z565,(R u85 Z1487 85),Z2484,Z3668⟩,⟨(R u32 Z793 32),Z1809,Z2770,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R Z2854 u120 120)⟩,⟨⟨Z247,Z4018,Z247,Z247⟩,(R u85 Z1062 85),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z492,(R Z4130 u60 60),Z492,Z492⟩,(R u57 Z1251 57),Z2378,Z3517⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1596 79),Z2594,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3921,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z331 79),Z4039,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1107 85),(R Z2218 u105 105),Z3321⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R (R Z1364 u28 28) u59 59),Z2413,Z3574⟩,⟨Z716,(R u101 (R u65 Z1692 65) 101),Z2651,Z3782⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u101 Z1986 101),Z3095⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,(R u85 Z1156 85),Z2262,Z3359⟩,⟨(R u79 Z545 79),Z1430,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3635⟩,⟨(R u79 Z770 79),Z1782,(R u37 (R u21 Z2716 21) 37),Z3827⟩⟩,⟨⟨⟨Z172,Z3982,Z172,Z172⟩,(R Z1014 u28 28),(R u100 Z2042 100),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z470,Z4101,Z470,Z470⟩,(R u32 Z1193 32),(R u101 Z2317 101),Z3452⟩,⟨(R (R Z588 u28 28) u44 44),Z1543,(R u57 Z2490 57),Z3689⟩,⟨(R u32 Z797 32),(R u100 Z1851 100),(R Z2801 u120 120),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u79 Z810 79),(R u100 Z1858 100),(R u56 Z2812 56)⟩,⟨⟨(R u100 Z177 100),Z3998,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1036,Z2052,Z3211⟩,⟨⟨Z475,Z4117,Z475,Z475⟩,(R u56 (R u32 Z1200 32) 56),Z2362,Z3491⟩,⟨Z597,(R u32 Z1554 32),Z2548,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,Z898,(R u101 Z1894 101),(R u56 Z2875 56)⟩,⟨⟨(R Z269 u5 5),Z4025,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,(R Z2165 u105 105),Z3291⟩,⟨⟨Z499,Z4136,Z499,Z499⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2385,Z3525⟩,⟨(R u79 Z657 79),(R u32 Z1614 32),(R Z2618 u59 59),Z3760⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z944,Z1957,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u79 Z346 79),Z4044,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1112 85),Z2250,Z3327⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,Z1373,(R u79 Z2418 79),Z3608⟩,⟨Z721,(R Z1734 u36 36),(R u100 Z2676 100),Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3948,(R u65 Z129 65),(R u65 Z129 65)⟩,Z980,(R u101 Z1998 101),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z434 65),Z4082,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),(R u100 Z2267 100),Z3412⟩,⟨(R u79 Z551 79),(R Z1442 u96 96),Z2469,Z3645⟩,⟨(R u79 Z775 79),(R u100 Z1796 100),Z2753,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,Z818,(R u100 Z1866 100),(R u56 Z2816 56)⟩,⟨⟨Z181,Z4004,Z181,Z181⟩,Z1040,(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,Z1220,Z2368,Z3501⟩,⟨Z612,(R u32 Z1562 32),Z2560,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,Z904,Z1905,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z287,Z4029,Z287,Z287⟩,(R u21 Z1082 21),(R (R Z2193 u44 44) u59 59),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,Z1325,Z2394,Z3563⟩,⟨(R (R Z695 u30 30) u46 46),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z2641 u113 113) u123 123),Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3932,(R u1 Z100 1),(R u1 Z100 1)⟩,Z954,(R u37 Z1961 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z392,Z4049,Z392,Z392⟩,(R u21 Z1131 21),(R u100 Z2254 100),Z3337⟩,⟨⟨(R Z534 u15 15),(R Z4166 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1391 u89 89) u123 123),Z2425,Z3615⟩,⟨(R u79 Z761 79),(R u100 Z1751 100),(R u100 Z2683 100),Z3795⟩⟩,⟨⟨⟨Z146,Z3953,Z146,Z146⟩,Z988,(R u56 Z2019 56),(R u57 Z3124 57)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,(R u85 Z1171 85),Z2276,Z3432⟩,⟨(R u79 Z557 79),(R u21 Z1461 21),Z2475,Z3663⟩,⟨Z790,(R u100 Z1800 100),(R u56 Z2767 56),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z847 1) 21),(R u100 Z1870 100),Z2849⟩,⟨⟨(R u100 Z185 100),Z4014,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 (R Z1059 u5 5) 21),Z2117,Z3245⟩,⟨⟨Z488,Z4126,Z488,Z488⟩,(R u57 Z1242 57),Z2373,Z3510⟩,⟨Z616,(R u79 Z1591 79),(R Z2566 u58 58),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨Z293,Z4034,Z293,Z293⟩,(R u85 Z1104 85),Z2201,Z3317⟩,⟨⟨Z508,Z4146,Z508,Z508⟩,Z1341,Z2409,Z3569⟩,⟨Z706,(R u37 (R u1 Z1672 1) 37),(R (R Z2646 u113 113) u123 123),Z3776⟩⟩,⟨⟨⟨Z113,(R Z3937 u60 60),Z113,Z113⟩,Z960,(R u37 Z1972 37),(R u122 Z3089 122)⟩,⟨⟨Z403,Z4056,Z403,Z403⟩,(R u21 Z1143 21),(R u100 Z2258 100),Z3351⟩,⟨Z542,Z1424,Z2429,Z3619⟩,⟨(R u79 Z766 79),Z1756,(R u100 Z2693 100),Z3823⟩⟩,⟨⟨⟨Z158,(R Z3958 u60 60),Z158,Z158⟩,Z999,Z2026,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z465,(R Z4098 u60 60),Z465,Z465⟩,(R u56 Z1189 56),(R Z2299 u46 46),Z3437⟩,⟨Z570,(R (R Z1496 u89 89) u125 125),Z2485,Z3670⟩,⟨(R u32 Z794 32),Z1811,Z2771,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,Z883,(R u37 (R Z1888 u5 5) 37),(R Z2855 u120 120)⟩,⟨⟨Z258,Z4020,Z258,Z258⟩,(R u85 Z1065 85),(R (R Z2141 u44 44) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,Z1288,Z2380,Z3519⟩,⟨(R u79 Z645 79),Z1597,Z2610,Z3755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z934,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z334 79),Z4040,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1108 85),(R (R Z2219 u105 105) u123 123),Z3322⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,(R (R Z1365 u28 28) u59 59),Z2414,Z3575⟩,⟨Z717,(R u101 (R u65 Z1698 65) 101),(R u56 Z2654 56),Z3783⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3943,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u101 Z1987 101),Z3096⟩,⟨⟨(R u1 Z408 1),(R Z4062 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1157 85),(R u100 Z2263 100),Z3372⟩,⟨Z546,Z1434,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3639⟩,⟨(R u79 Z771 79),Z1784,(R u37 (R u21 Z2719 21) 37),Z3828⟩⟩,⟨⟨⟨Z173,Z3983,Z173,Z173⟩,(R Z1015 u28 28),(R u100 Z2044 100),(R u122 Z3196 122)⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,(R u56 Z1195 56),(R (R Z2325 u105 105) u125 125),Z3454⟩,⟨(R (R Z589 u28 28) u44 44),Z1546,Z2511,Z3690⟩,⟨(R u79 Z804 79),(R u100 Z1853 100),(R Z2802 u120 120),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u79 Z812 79),(R u100 Z1861 100),(R u56 Z2813 56)⟩,⟨⟨Z178,Z4000,Z178,Z178⟩,Z1037,(R u100 Z2055 100),Z3227⟩,⟨⟨Z476,Z4118,Z476,Z476⟩,(R u56 Z1201 56),Z2365,Z3495⟩,⟨Z601,(R u32 Z1557 32),Z2551,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3908,(R u1 Z41 1),(R u1 Z41 1)⟩,Z899,(R u101 Z1895 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4026,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1077 21),Z2170,Z3293⟩,⟨⟨Z500,(R Z4138 u60 60),Z500,Z500⟩,(R (R Z1312 u28 28) u58 58),Z2387,Z3531⟩,⟨(R Z669 u69 69),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z2619 u59 59),Z3761⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3929,(R u1 Z90 1),(R u1 Z90 1)⟩,Z945,Z1958,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z349 u69 69),Z4045,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,(R u100 Z2251 100),Z3328⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,(R Z1388 u89 89),Z2420,Z3610⟩,⟨Z723,(R Z1735 u36 36),Z2677,Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,Z982,(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),Z2268,Z3424⟩,⟨Z554,(R Z1443 u96 96),Z2471,Z3649⟩,⟨(R u79 Z776 79),(R u100 Z1797 100),(R u56 Z2764 56),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,Z821,(R u100 Z1867 100),Z2823⟩,⟨⟨(R u100 Z182 100),(R Z4011 u60 60),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1041,(R u57 Z2074 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z480,Z4123,Z480,Z480⟩,(R (R Z1230 u96 96) u120 120),Z2369,Z3505⟩,⟨Z613,Z1566,(R Z2562 u58 58),Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,(R u37 Z1906 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z288,(R Z4031 u60 60),Z288,Z288⟩,(R u21 Z1083 21),(R (R Z2194 u44 44) u59 59),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z504,Z4142,Z504,Z504⟩,(R u122 Z1332 122),Z2399,Z3564⟩,⟨(R (R Z697 u30 30) u46 46),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2642 u113 113) u123 123),Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,Z956,(R u37 Z1969 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z395,Z4052,Z395,Z395⟩,(R u21 Z1133 21),Z2255,Z3339⟩,⟨⟨(R Z538 u15 15),Z4167,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1393 u89 89) u123 123),(R u79 Z2426 79),Z3616⟩,⟨(R u79 Z762 79),(R u100 Z1752 100),(R u100 Z2687 100),Z3800⟩⟩,⟨⟨⟨Z149,Z3954,Z149,Z149⟩,Z989,Z2020,Z3129⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,Z1180,(R u37 Z2287 37),Z3433⟩,⟨Z558,(R u21 Z1462 21),Z2482,Z3665⟩,⟨(R u32 Z791 32),(R u100 Z1801 100),(R u56 Z2768 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2850⟩,⟨⟨(R u100 Z186 100),Z4016,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1060 85),Z2126,Z3246⟩,⟨⟨Z489,Z4127,Z489,Z489⟩,(R u57 Z1245 57),Z2375,Z3512⟩,⟨Z617,Z1592,(R Z2567 u58 58),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z923,(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨⟨(R Z296 u69 69),Z4036,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),Z2214,Z3318⟩,⟨⟨Z510,Z4147,Z510,Z510⟩,Z1358,Z2411,Z3570⟩,⟨Z710,(R u37 (R u1 Z1677 1) 37),Z2647,Z3778⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,Z967,Z1983,(R u122 Z3090 122)⟩,⟨⟨Z404,Z4057,Z404,Z404⟩,(R u21 Z1144 21),Z2259,Z3352⟩,⟨(R u79 Z543 79),Z1428,Z2435,Z3620⟩,⟨(R u79 Z767 79),Z1763,(R Z2695 u120 120),Z3825⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3959,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1011 u28 28),(R u56 Z2031 56),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z466,Z4099,Z466,Z466⟩,(R u32 Z1190 32),(R u101 Z2304 101),Z3439⟩,⟨Z576,Z1532,Z2486,Z3675⟩,⟨Z795,Z1817,Z2778,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3901,(R u1 Z36 1),(R u1 Z36 1)⟩,Z894,(R u101 Z1889 101),(R Z2856 u120 120)⟩,⟨⟨Z261,Z4021,Z261,Z261⟩,(R u85 Z1066 85),(R (R Z2142 u46 46) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,Z1296,Z2381,Z3521⟩,⟨(R u79 Z647 79),(R u79 Z1598 79),Z2613,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,(R u101 Z1936 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u79 Z335 79),Z4041,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1109 85),(R (R Z2220 u105 105) u123 123),Z3323⟩,⟨⟨Z516,(R Z4156 u60 60),Z516,Z516⟩,(R (R Z1366 u28 28) u59 59),(R u79 Z2415 79),Z3577⟩,⟨Z718,Z1712,(R u56 Z2660 56),Z3784⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,Z971,(R u101 Z1995 101),Z3097⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1158 85),(R u100 Z2264 100),Z3378⟩,⟨Z547,Z1435,(R (R Z2459 u46 46) u64 64),Z3641⟩,⟨(R u79 Z772 79),Z1785,(R u37 (R u21 Z2720 21) 37),Z3829⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3984,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1020,Z2046,(R u122 Z3197 122)⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R u32 Z1196 32),Z2356,Z3456⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1548 u96 96),Z2541,Z3696⟩,⟨(R u79 Z805 79),(R u100 Z1855 100),(R Z2803 u120 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,(R u100 Z1862 100),(R u56 Z2814 56)⟩,⟨⟨Z179,Z4001,Z179,Z179⟩,Z1038,(R Z2061 u120 120),Z3231⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,(R u56 (R u32 Z1202 32) 56),Z2366,Z3496⟩,⟨Z605,(R u32 Z1558 32),Z2553,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3909,(R u1 Z42 1),(R u1 Z42 1)⟩,Z901,(R u101 Z1898 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z284,Z4027,Z284,Z284⟩,(R u21 Z1079 21),Z2188,Z3296⟩,⟨⟨Z501,Z4139,Z501,Z501⟩,(R (R Z1313 u30 30) u58 58),Z2388,Z3534⟩,⟨Z671,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2630,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,Z946,(R u37 Z1959 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z353,(R Z4047 u60 60),Z353,Z353⟩,Z1129,Z2252,Z3331⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,(R (R Z1389 u89 89) u123 123),(R u79 Z2421 79),Z3613⟩,⟨(R u79 Z751 79),(R u100 Z1749 100),(R u100 Z2681 100),Z3792⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,Z983,Z2009,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z443 65),Z4084,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1169 85),(R u100 Z2269 100),Z3427⟩,⟨(R u79 Z555 79),(R Z1445 u96 96),Z2472,Z3651⟩,⟨Z777,(R u100 Z1798 100),(R u56 Z2765 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1868 100),Z2824⟩,⟨⟨(R u100 Z183 100),(R Z4012 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1044 21),(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z481,Z4124,Z481,Z481⟩,(R (R Z1232 u96 96) u120 120),Z2370,Z3508⟩,⟨Z614,Z1571,(R Z2563 u58 58),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3915 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨Z290,Z4032,Z290,Z290⟩,(R Z1102 u30 30),(R (R Z2195 u44 44) u59 59),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z505,Z4143,Z505,Z505⟩,(R u122 Z1334 122),(R Z2406 u15 15),Z3566⟩,⟨Z698,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2643 u113 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,Z957,(R u37 Z1970 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,(R u21 Z1140 21),Z2256,Z3340⟩,⟨(R u79 Z539 79),Z1422,(R u79 Z2427 79),Z3617⟩,⟨(R u79 Z764 79),(R u100 Z1753 100),Z2688,Z3817⟩⟩,⟨⟨⟨Z152,Z3955,Z152,Z152⟩,Z990,(R u56 Z2021 56),Z3158⟩,⟨⟨Z462,Z4090,Z462,Z462⟩,Z1182,(R u37 Z2290 37),Z3434⟩,⟨Z562,(R u85 Z1475 85),Z2483,Z3666⟩,⟨Z792,Z1808,(R u56 Z2769 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),Z2852⟩,⟨⟨(R u100 Z187 100),Z4017,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1061 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3247⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,(R u57 Z1248 57),Z2376,Z3515⟩,⟨Z618,(R u79 Z1595 79),(R Z2590 u113 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3920,(R u65 Z66 65),(R u65 Z66 65)⟩,Z925,(R Z1931 u46 46),(R u57 Z2927 57)⟩,⟨⟨(R Z298 u69 69),Z4037,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R (R Z2217 u105 105) u123 123),Z3319⟩,⟨⟨Z511,(R Z4151 u60 60),Z511,Z511⟩,(R (R Z1363 u28 28) u59 59),(R u79 Z2412 79),Z3572⟩,⟨Z715,(R u37 (R u1 Z1678 1) 37),(R u56 Z2648 56),Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3939,(R u65 Z117 65),(R u65 Z117 65)⟩,Z968,(R u101 Z1985 101),(R u122 Z3091 122)⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,Z1154,(R u100 Z2260 100),Z3357⟩,⟨(R u79 Z544 79),Z1429,Z2444,Z3632⟩,⟨(R u79 Z769 79),Z1765,(R u37 (R u21 Z2710 21) 37),Z3826⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3960,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1013 u28 28),(R Z2033 u36 36),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2311 101),Z3445⟩,⟨(R Z586 u28 28),Z1536,Z2487,Z3684⟩,⟨(R u32 Z796 32),(R u100 Z1845 100),Z2796,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,Z896,(R u101 Z1890 101),(R u56 Z2862 56)⟩,⟨⟨Z262,Z4023,Z262,Z262⟩,(R u85 Z1068 85),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3261 u125 125)⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,(R (R Z1309 u28 28) u30 30),Z2382,Z3522⟩,⟨(R u79 Z648 79),(R u79 Z1599 79),(R Z2615 u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,Z941,(R u101 Z1940 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u79 Z343 79),Z4042,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1110 85),(R Z2221 u123 123),Z3325⟩,⟨⟨Z520,(R Z4157 u60 60),Z520,Z520⟩,(R Z1367 u59 59),Z2416,Z3578⟩,⟨Z719,Z1729,(R (R Z2671 u36 36) u60 60),Z3786⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,Z972,(R u101 Z1996 101),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4064,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1159 85),Z2265,Z3380⟩,⟨Z548,Z1436,(R (R Z2460 u44 44) u64 64),Z3642⟩,⟨(R u79 Z773 79),(R Z1787 u36 36),(R u101 (R u85 Z2736 85) 101),Z3830⟩⟩,⟨⟨⟨Z175,Z3986,Z175,Z175⟩,Z1023,(R u100 Z2048 100),Z3198⟩,⟨⟨Z473,Z4115,Z473,Z473⟩,(R u56 (R u32 Z1197 32) 56),Z2358,Z3458⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1550 u96 96),Z2542,Z3707⟩,⟨(R u79 Z807 79),(R u100 Z1856 100),Z2806,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
