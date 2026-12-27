import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s2755598 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 139652339056726) (lf 26940786663461) (lf 26940786663461)) (lf 98531217821735768159698950) (lf 1892521)) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 7449731143) (lf 2023651)) (node (node (lf 100615985488019) (lf 123155906297886) (lf 100615985488019) (lf 100615985488019)) (lf 4228341787) (lf 1540282755446259734) (lf 8523849793)) (node (node (lf 53328528793629) (lf 15772074038) (lf 53328528793629) (lf 53328528793629)) (lf 105015911309471) (lf 52232641437727) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 483375) (lf 15436021862) (lf 483375) (lf 483375)) (lf 1477224663142154308) (lf 1941613)) (node (node (lf 113811198713999) (lf 3211649) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 53331750412361) (lf 1135041811574325428)) (node (node (lf 17044376608787) (lf 15033172003) (lf 17044376608787) (lf 17044376608787)) (lf 35738221912093) (lf 119311374647496) (lf 3285391)) (node (node (lf 123705863954577) (lf 139650862661696) (lf 123705863954577) (lf 123705863954577)) (lf 12953575601) (lf 140202699579599) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3424613) (lf 9597689991) (lf 9597689991)) (lf 3020201997) (lf 745539) (lf 69826438291503)) (node (node (lf 188435) (lf 9664659472) (lf 188435) (lf 188435)) (lf 1482805) (lf 14027432137) (lf 17114833147)) (node (node (lf 4093911069) (lf 125355600674856) (lf 4093911069) (lf 4093911069)) (lf 106115557073053) (lf 14698586269) (lf 3326223)) (node (node (lf 55528894308389) (lf 983107) (lf 55528894308389) (lf 55528894308389)) (lf 46734412161093) (lf 15101272225) (lf 3211583))) (node (node (node (lf 4899020805) (lf 3211631) (lf 4899020805) (lf 4899020805)) (lf 4228259887) (lf 7315497029) (lf 1941681)) (node (node (lf 10182981059645553131524) (lf 126454307012636) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 12819292311) (lf 6107586579) (lf 1139548161054703804)) (node (node (lf 105014166282391) (lf 126455917625396) (lf 105014166282391) (lf 105014166282391)) (lf 69823216705591) (lf 1135026967093543068) (lf 3522845)) (node (node (lf 30239724216359) (lf 117661971955796) (lf 30239724216359) (lf 30239724216359)) (lf 125907840311429) (lf 15369543845) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508196) (lf 15772418144) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 127008023109831) (lf 15369576617)) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055115281) (lf 14027448519) (lf 2056403)) (node (node (lf 118208171532423) (lf 15771877406) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 122609976533143) (lf 8389599329)) (node (node (lf 2214830097) (lf 12885450816) (lf 2214830097) (lf 2214830097)) (lf 140200551833775) (lf 123710025195735) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (node (lf 1433773) (lf 1925240) (lf 1433773) (lf 1433773)) (lf 13490512069) (lf 13429788191944845393964)) (node (node (lf 927837191354310790) (lf 92368640737296) (lf 927837191354310790) (lf 927837191354310790)) (lf 12953460881) (lf 44535388905489) (lf 16577781975)) (node (node (lf 50031738740763) (lf 983075) (lf 50031738740763) (lf 50031738740763)) (lf 68723570745373) (lf 6376087635) (lf 3416479)) (node (node (lf 123708011454621) (lf 14228676692) (lf 123708011454621) (lf 123708011454621)) (lf 12953460897) (lf 8265145767599913156766) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3359079) (lf 10134610055) (lf 10134610055)) (lf 90673421238059478307602444) (lf 1679555) (lf 16040911055)) (node (node (lf 945853788618670227) (lf 10469269532) (lf 945853788618670227) (lf 945853788618670227)) (lf 1098981675319574692) (lf 14027432081) (lf 17114816699)) (node (node (lf 12684861595) (lf 11275272232) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 15101239453) (lf 3277077)) (node (node (lf 55528894275589) (lf 17046683715) (lf 55528894275589) (lf 55528894275589)) (lf 55530236715013) (lf 6913040483) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 1712333) (lf 1007699)) (node (node (lf 5838659603) (lf 138548935098396) (lf 5838659603) (lf 5838659603)) (lf 12953510069) (lf 14698602707) (lf 8523604031)) (node (node (lf 105014031999119) (lf 138550545711156) (lf 105014031999119) (lf 105014031999119)) (lf 96114251527134608856891438) (lf 69825498701915) (lf 3211553)) (node (node (lf 56627600613383) (lf 14227955796) (lf 56627600613383) (lf 56627600613383)) (lf 8412670172895966150788) (lf 1612349146651181126) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 126459138850916) (lf 11879653543) (lf 11879653543)) (lf 7896134315035445444742) (lf 893035)) (node (node (lf 43432789794823) (lf 3391869) (lf 43432789794823) (lf 43432789794823)) (lf 11215908654132681342992) (lf 14966972615) (lf 1728691)) (node (node (lf 963857191810515078) (lf 11274616867) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819325083) (lf 9076770979996205891734) (lf 1729451534465302592)) (node (node (lf 4362346513) (lf 117660629778496) (lf 4362346513) (lf 4362346513)) (lf 9371806279240076607646) (lf 140202833862871) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 1925307) (lf 17047576702) (lf 1925307) (lf 1925307)) (lf 7969930299079227113608) (lf 16980484301)) (node (node (lf 82209907429036952849072136) (lf 13087408144) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959873587) (lf 12396644407632502292496) (lf 2056315)) (node (node (lf 87421711769747) (lf 100066832859176) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187765) (lf 1827035) (lf 3383707)) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (lf 581699) (lf 53332689952801) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3506535) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 1794255) (lf 16040714415)) (node (node (lf 237573) (lf 105563585773596) (lf 237573) (lf 237573)) (lf 1396149973036711974) (lf 15101206673) (lf 8389615677)) (node (node (lf 52228882882575) (lf 105565196386356) (lf 52228882882575) (lf 52228882882575)) (lf 9298010295745849426076) (lf 16980287693) (lf 3375385)) (node (node (lf 99517413499013) (lf 123158724870216) (lf 99517413499013) (lf 99517413499013)) (lf 97926090784102505085681668) (lf 55531981545509) (lf 3506497))) (node (node (node (lf 756683911430455428) (lf 3391859) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819243183) (lf 1679501) (lf 679987)) (node (node (lf 3691175943) (lf 98966650126366) (lf 3691175943) (lf 3691175943)) (lf 12215287976) (lf 186922681647172) (lf 1148555360443678942)) (node (node (lf 8191210140627843104918) (lf 13087719478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 53332690001951) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687899719) (lf 1612349146650951718) (lf 3457353)))) (node (node (node (node (lf 106501) (lf 3490135) (lf 106501) (lf 106501)) (node (lf 368675) (lf 138553766936676) (lf 368675) (lf 368675)) (lf 1646665) (lf 1941739)) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 14966972559) (lf 16980549813)) (node (node (lf 2214780937) (lf 1597475) (lf 2214780937) (lf 2214780937)) (lf 68723839311931) (lf 119311441764553) (lf 3195139)) (node (node (lf 88521357631633) (lf 12885778496) (lf 88521357631633) (lf 88521357631633)) (lf 4362477601) (lf 140202833862815) (lf 3260721))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 876621) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 123154966773776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 15101206735) (lf 8523833435)) (node (node (lf 981886983818403986) (lf 109962437656616) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 15101288661) (lf 3211535)) (node (node (lf 1351717) (lf 15436636262) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 15101321433) (lf 3244349))) (node (node (node (lf 2751537159) (lf 3244397) (lf 2751537159) (lf 2751537159)) (lf 15906218125) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 696325) (lf 116558702215196) (lf 696325) (lf 696325)) (lf 11437260579116744491030) (lf 6107603027) (lf 139105067180221)) (node (node (lf 86441664369572614550798358) (lf 116560312827956) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211759) (lf 1135030266031145164) (lf 3490073)) (node (node (lf 1026919682631073957) (lf 15772221512) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 112713432342661) (lf 1603336999258325028) (lf 3195205))) (node (node (node (lf 9887797121271134789636) (lf 3252619) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452263) (lf 6376005711) (lf 2007267)) (node (node (lf 47832446984211) (lf 13087522846) (lf 47832446984211) (lf 47832446984211)) (lf 4228358203) (lf 52232641372183) (lf 1148553160883421374)) (node (node (lf 1318945) (lf 123157516910646) (lf 1318945) (lf 1318945)) (lf 140200686117047) (lf 69825364451415) (lf 3309863)) (node (node (lf 819750800968704134) (lf 14362173526) (lf 819750800968704134) (lf 819750800968704134)) (lf 56630151012359) (lf 1892581) (lf 3195211))))) (node (node (node (node (node (lf 286727) (lf 3391821) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 125359358771296) (lf 22542605918217) (lf 22542605918217)) (lf 118211393167559) (lf 15503794345)) (node (node (lf 112710479126669) (lf 3473785) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 5302181903) (lf 2023635)) (node (node (lf 118208171532435) (lf 125354929586206) (lf 118208171532435) (lf 118208171532435)) (lf 8254906427) (lf 122610110881991) (lf 8523817057)) (node (node (lf 2214846481) (lf 12214796342) (lf 2214846481) (lf 2214846481)) (lf 140200551866551) (lf 69825364418591) (lf 3522857))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 876591) (lf 138553901154406) (lf 876591) (lf 876591)) (lf 1477220814650114056) (lf 68726792429645)) (node (node (lf 113811198828687) (lf 3309953) (lf 113811198828687) (lf 113811198828687)) (lf 106114751733905) (lf 44535523123217) (lf 17114783975)) (node (node (lf 32437673631771) (lf 15301640227) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311901) (lf 123159866687688) (lf 3293443)) (node (node (lf 123708011454623) (lf 13422362691) (lf 123708011454623) (lf 123708011454623)) (lf 12953575585) (lf 122609976598687) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3457381) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 876635) (lf 13503516619794991923246)) (node (node (lf 221203) (lf 138548129792016) (lf 221203) (lf 221203)) (lf 1387141674136125476) (lf 114912724066449) (lf 16980599003)) (node (node (lf 4093878285) (lf 126455112319016) (lf 4093878285) (lf 4093878285)) (lf 139101174472877) (lf 16980336797) (lf 3457297)) (node (node (lf 55528088969221) (lf 1597560) (lf 55528088969221) (lf 55528088969221)) (lf 55530505183301) (lf 15101206689) (lf 3244351))) (node (node (node (lf 40134925950981) (lf 3244399) (lf 40134925950981) (lf 40134925950981)) (lf 3288719375) (lf 5167947789) (lf 1712305)) (node (node (lf 1237015) (lf 10469859356) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 14430150867) (lf 2089087)) (node (node (lf 122606352326807) (lf 12080472116) (lf 122606352326807) (lf 122606352326807)) (lf 34638307647519) (lf 1135030265628426396) (lf 3359007)) (node (node (lf 56628003282983) (lf 123159530176596) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 9003074083391570215076) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 1333088032240467976) (lf 15033368672) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 118211393151111) (lf 1646761)) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 14966989007) (lf 2056371)) (node (node (lf 118209782210711) (lf 10604183582) (lf 118209782210711) (lf 118209782210711)) (lf 12685107355) (lf 9076798002144061571270) (lf 8389599297)) (node (node (lf 4362346525) (lf 13087801408) (lf 4362346525) (lf 4362346525)) (lf 140200551833759) (lf 140202833862875) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 1532077) (lf 16912449643) (lf 1532077) (lf 1532077)) (lf 14564270279) (lf 16980484325)) (node (node (lf 44533509529617) (lf 98965710602256) (lf 44533509529617) (lf 44533509529617)) (lf 1466419) (lf 53331750395921) (lf 16577781943)) (node (node (lf 10404224882845128286226) (lf 16912449571) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 95507501207548606221221916) (lf 8255168603) (lf 3482023)) (node (node (lf 123708011454609) (lf 14362001475) (lf 123708011454609) (lf 123708011454609)) (lf 869299194305052832) (lf 9371954918371161129118) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 1794253) (lf 16040911023)) (node (node (lf 237587) (lf 92369446043676) (lf 237587) (lf 237587)) (lf 1499191) (lf 15101206729) (lf 16846119099)) (node (node (lf 846764701413228684) (lf 138549740404776) (lf 846764701413228684) (lf 846764701413228684)) (lf 139100905971869) (lf 16980385997) (lf 3211543)) (node (node (lf 88253503491431971867082756) (lf 17047249022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3375425))) (node (node (node (lf 4899282953) (lf 3342703) (lf 4899282953) (lf 4899282953)) (lf 7449600047) (lf 1679557) (lf 1007667)) (node (node (lf 2080563207) (lf 139648446742556) (lf 2080563207) (lf 2080563207)) (lf 12282405033) (lf 14430134419) (lf 69826438225983)) (node (node (lf 122608365592719) (lf 139650057355316) (lf 122608365592719) (lf 122608365592719)) (lf 96114251527134608856825886) (lf 53332690034719) (lf 3178789)) (node (node (lf 56628540203047) (lf 15772319828) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 1612349146651181094) (lf 3375433)))) (node (node (node (node (lf 106662426886276) (lf 3359063) (lf 106662426886276) (lf 106662426886276)) (node (lf 1384613) (lf 15301697636) (lf 1384613) (lf 1384613)) (lf 8486430125394151096454) (lf 909419)) (node (node (lf 9961593105863934074886) (lf 3416479) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702697) (lf 16040714439) (lf 9224480056518695862450)) (node (node (lf 963870385950048390) (lf 12080021539) (lf 963870385950048390) (lf 963870385950048390)) (lf 9224227824150620029082) (lf 9076798002144061472918) (lf 1729451534465105984)) (node (node (lf 6509830161) (lf 123158187999296) (lf 6509830161) (lf 6509830161)) (lf 1581121) (lf 123710025162911) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 128655344124076) (lf 16912449656) (lf 128655344124076) (lf 128655344124076)) (lf 647245) (lf 16980484269)) (node (node (lf 82209907429036952849055752) (lf 109960827043856) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691405331) (lf 123709085573321) (lf 8523849851)) (node (node (lf 102815008792731) (lf 105564391079976) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187741) (lf 1794259) (lf 3490055)) (node (node (lf 319523) (lf 15301640259) (lf 319523) (lf 319523)) (lf 680003) (lf 6510338081) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 1925327) (lf 140203773452495)) (node (node (lf 434205) (lf 10469531676) (lf 434205) (lf 434205)) (lf 1396149973036711958) (lf 8265082710607389065360) (lf 8389500989)) (node (node (lf 52231030431759) (lf 12080144436) (lf 52231030431759) (lf 52231030431759)) (lf 1564735) (lf 14295867549) (lf 3408153)) (node (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3522881))) (node (node (node (lf 900812293645844612) (lf 3473779) (lf 900812293645844612) (lf 900812293645844612)) (lf 16040468655) (lf 15906480269) (lf 1666398938913718322)) (node (node (lf 5838659591) (lf 100066161770526) (lf 5838659591) (lf 5838659591)) (lf 12886393000) (lf 1098997070630109380) (lf 1148555360443678910)) (node (node (lf 8191210140627843104910) (lf 109963377180726) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200686117051) (lf 69825498701903) (lf 3326245)) (node (node (lf 88859811120685952352403462) (lf 123159664394326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 47833655336967) (lf 16040911047) (lf 3490121)))) (node (node (node (node (lf 303109) (lf 3539287) (lf 303109) (lf 303109)) (node (lf 483373) (lf 139653278580836) (lf 483373) (lf 483373)) (lf 44535120453701) (lf 1958123)) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (lf 11879686313) (lf 16040714383) (lf 16443547861)) (node (node (lf 270345) (lf 13422362659) (lf 270345) (lf 270345)) (lf 68723570860085) (lf 123709622509769) (lf 3227907)) (node (node (lf 106113677910173) (lf 15772155968) (lf 106113677910173) (lf 106113677910173)) (lf 11806208975238779502624) (lf 140202699612375) (lf 3309873))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 647235) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 126453501706256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 123709085573265) (lf 8523833403)) (node (node (lf 981886983952621714) (lf 116559507521576) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557138605) (lf 16980386011) (lf 3244303)) (node (node (lf 29140078370853) (lf 876611) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 15101321377) (lf 3309885))) (node (node (node (lf 4899020807) (lf 3309933) (lf 4899020807) (lf 4899020807)) (lf 8707709976289488437388) (lf 1679437) (lf 1958125)) (node (node (lf 696373) (lf 117658213859356) (lf 696373) (lf 696373)) (lf 12819292339) (lf 5704933395) (lf 16980598973)) (node (node (lf 86441664369572614550798350) (lf 117659824472116) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356211743) (lf 1008926177527169180) (lf 3522841)) (node (node (lf 1026915284316102788) (lf 13422755912) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125908377215173) (lf 13134568224772871192612) (lf 3227973))) (node (node (node (lf 86321394720901) (lf 3375481) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 7449747535) (lf 2007251)) (node (node (lf 47832447049751) (lf 109961766567966) (lf 47832447049751) (lf 47832447049751)) (lf 4094124083) (lf 1540282755446358086) (lf 9408965512754617893054)) (node (node (lf 2214846493) (lf 125356540198966) (lf 2214846493) (lf 2214846493)) (lf 106115691307167) (lf 52232909938719) (lf 3375401)) (node (node (lf 1035923583082487942) (lf 15772336214) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630687883271) (lf 15504023753) (lf 3244363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663433) (lf 126458870415456) (lf 26940786663433) (lf 26940786663433)) (lf 127008023060679) (lf 1876169)) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (lf 26941189333009) (lf 7449862223) (lf 2023603)) (node (node (lf 118209782145171) (lf 126454441230366) (lf 118209782145171) (lf 118209782145171)) (lf 3959840795) (lf 122610110881943) (lf 8523817025)) (node (node (lf 4362346527) (lf 138550679928886) (lf 4362346527) (lf 4362346527)) (lf 140200551866527) (lf 105785658228184424664121374) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 876603) (lf 139653412798566) (lf 876603) (lf 876603)) (lf 1477224663142154248) (lf 68726792429613)) (node (node (lf 783713206245908614) (lf 85771570872336) (lf 783713206245908614) (lf 783713206245908614)) (lf 12953460905) (lf 53331750412305) (lf 17114783959)) (node (node (lf 50029859676187) (lf 15435874339) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810925) (lf 123159866671304) (lf 3326211)) (node (node (lf 106113677893777) (lf 13423370312) (lf 106113677893777) (lf 106113677893777)) (lf 12953559217) (lf 140202699579551) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3506533) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 12175328519692063703106) (lf 13503584176538449985582)) (node (node (lf 679955) (lf 139647641436176) (lf 679955) (lf 679955)) (lf 12685058213) (lf 15101206733) (lf 16980598971)) (node (node (lf 10478020867438799962124) (lf 11275165736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 139101174472861) (lf 15101239501) (lf 3522833)) (node (node (lf 55528894341157) (lf 16912449603) (lf 55528894341157) (lf 55528894341157)) (lf 55531042054213) (lf 1013431976446263456) (lf 3277119))) (node (node (node (lf 2751602697) (lf 3260783) (lf 2751602697) (lf 2751602697)) (lf 7449485359) (lf 7315496973) (lf 130857723101360)) (node (node (lf 2080563219) (lf 15771861020) (lf 2080563219) (lf 2080563219)) (lf 105015642742935) (lf 14698586323) (lf 8523735135)) (node (node (lf 87421577519247) (lf 15772057652) (lf 87421577519247) (lf 87421577519247)) (lf 69823216672815) (lf 1826911) (lf 3490079)) (node (node (lf 30239321546759) (lf 125358553464916) (lf 30239321546759) (lf 30239321546759)) (lf 7822338331541218279556) (lf 1892455) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508168) (lf 138553498501216) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127007486173319) (lf 126459139653800)) (node (node (lf 17043571204103) (lf 3244411) (lf 17043571204103) (lf 17043571204103)) (lf 11215908654132681343016) (lf 16040730831) (lf 1859795)) (node (node (lf 118209782145159) (lf 138549069316126) (lf 118209782145159) (lf 118209782145159)) (lf 16845873339) (lf 8191327264458147414166) (lf 8389402689)) (node (node (lf 6509830173) (lf 109964048269376) (lf 6509830173) (lf 6509830173)) (lf 140200551768223) (lf 123710025195679) (lf 3309867))) (node (node (node (lf 882795696314450053) (lf 3342687) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1532079) (lf 16913358972) (lf 1532079) (lf 1532079)) (lf 13490512009) (lf 15906676941)) (node (node (lf 82209907356971112272592904) (lf 100065222246416) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3691421747) (lf 53331750363153) (lf 16577650871)) (node (node (lf 10404369013426366930962) (lf 17046683683) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95509714830349899919622172) (lf 6376087579) (lf 3514795)) (node (node (lf 864779649745649808) (lf 14362894422) (lf 864779649745649808) (lf 864779649745649808)) (lf 1597507) (lf 1843297) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3424615) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 1925325) (lf 17114718415)) (node (node (lf 434195) (lf 98966515908636) (lf 434195) (lf 434195)) (lf 34638307680295) (lf 123709085524113) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 15101173917) (lf 3227927)) (node (node (lf 88255274414894044026257412) (lf 116561655005256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530505150469) (lf 1053968771944571074) (lf 3408193))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (lf 7449468943) (lf 13758931085) (lf 811091)) (node (node (lf 3691241495) (lf 10603487262) (lf 3691241495) (lf 3691241495)) (lf 12953510057) (lf 14698569875) (lf 14093884496544365527102)) (node (node (lf 7010483411371519295630) (lf 105565330604086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 96114251522628260181950494) (lf 53332690001999) (lf 3227941)) (node (node (lf 56628540137479) (lf 14228062292) (lf 56628540137479) (lf 56628540137479)) (lf 47834058006599) (lf 13208364209366475784230) (lf 3408201)))) (node (node (node (node (lf 73733) (lf 3408215) (lf 73733) (lf 73733)) (node (lf 1384585) (lf 15772450916) (lf 1384585) (lf 1384585)) (lf 8486466154191170060422) (lf 876643)) (node (node (lf 9961593105864873598982) (lf 3441021) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783057) (lf 13893165199) (lf 16980549861)) (node (node (lf 270359) (lf 12214255651) (lf 270359) (lf 270359)) (lf 1548349) (lf 9076798001593970114710) (lf 3162371)) (node (node (lf 6510092321) (lf 125357211287616) (lf 6510092321) (lf 6510092321)) (lf 35738356162593) (lf 140202833862863) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 17046683768) (lf 1417261) (lf 1417261)) (lf 630851) (lf 15906480301)) (node (node (lf 6493974569610265067656) (lf 116557896908816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 14027448521) (lf 8389615707)) (node (node (lf 120407194837147) (lf 11274838056) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472891) (lf 2056411) (lf 3178765)) (node (node (lf 417827) (lf 15302418532) (lf 417827) (lf 417827)) (lf 811075) (lf 6510223393) (lf 3440955))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 1794243) (lf 140203773452463)) (node (node (lf 696349) (lf 13087506460) (lf 696349) (lf 696349)) (lf 1396146124410372118) (lf 1728595) (lf 1711436586065690684)) (node (node (lf 86440483642843358226989070) (lf 13087703092) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738356244535) (lf 16980287645) (lf 3424537)) (node (node (lf 125905692565637) (lf 126457259802696) (lf 125905692565637) (lf 125905692565637)) (lf 97926681115943859833552900) (lf 1603340847750594628) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3506547) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 1695823) (lf 2023669)) (node (node (lf 5838921751) (lf 105563719991326) (lf 5838921751) (lf 5838921751)) (lf 12886376616) (lf 1761367) (lf 1148555360443547838)) (node (node (lf 8191210140627843072142) (lf 116560447045686) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372719) (lf 53332689936415) (lf 3162407)) (node (node (lf 127005875364007) (lf 125358687682646) (lf 127005875364007) (lf 127005875364007)) (lf 56629748359175) (lf 131407143297191) (lf 3539273)))) (node (node (node (node (lf 565253) (lf 3359067) (lf 565253) (lf 565253)) (node (lf 876589) (lf 15435915366) (lf 876589) (lf 876589)) (lf 40136939708425) (lf 1925347)) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 8781650092566125265038) (lf 16443547829)) (node (node (lf 153933775552520) (lf 14227767331) (lf 153933775552520) (lf 153933775552520)) (lf 35738221977645) (lf 123709622493385) (lf 3252619)) (node (node (lf 123705863954589) (lf 12885884992) (lf 123705863954589) (lf 123705863954589)) (lf 12953575613) (lf 122610245099679) (lf 3326257))) (node (node (node (lf 4765048839) (lf 3375461) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 745551) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 9664552976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 14027448465) (lf 8255135803)) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 15101288605) (lf 3260687)) (node (node (lf 55528357437477) (lf 1925187) (lf 55528357437477) (lf 55528357437477)) (lf 1859779) (lf 123710025179297) (lf 3326269))) (node (node (node (lf 40134925950983) (lf 3342701) (lf 40134925950983) (lf 40134925950983)) (lf 1433647) (lf 5436448837) (lf 16040960177)) (node (node (lf 3557007365) (lf 123155772080156) (lf 3557007365) (lf 3557007365)) (lf 12282388631) (lf 6107619411) (lf 16980549869)) (node (node (lf 86441664369572614550765582) (lf 123157382692916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823350956087) (lf 1135030266031145116) (lf 3244315)) (node (node (lf 1026919682362613892) (lf 138551887888456) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 117111478853765) (lf 1603340847750348836) (lf 3293509))) (node (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (lf 16040452239) (lf 5436465167) (lf 2007219)) (node (node (lf 47832446984199) (lf 116558836432926) (lf 47832446984199) (lf 47832446984199)) (lf 8254890043) (lf 1540282755446358038) (lf 8523849849)) (node (node (lf 18144022470673) (lf 126456051843126) (lf 18144022470673) (lf 18144022470673)) (lf 140200686117039) (lf 69825364451359) (lf 3408169)) (node (node (lf 1035927981128999046) (lf 14362280022) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 98530627489893313900199942) (lf 15504023721) (lf 3260747))))) (node (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 15033262176) (lf 26940786647049) (lf 26940786647049)) (lf 118210990497927) (lf 1876137)) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605737) (lf 6375989263) (lf 2056419)) (node (node (lf 100615985488007) (lf 10604077086) (lf 100615985488007) (lf 100615985488007)) (lf 94905178124558541550665754) (lf 119311441649815) (lf 8523620417)) (node (node (lf 6509830175) (lf 139650191573046) (lf 6509830175) (lf 6509830175)) (lf 105015642808479) (lf 105785658223678075989245982) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3244383) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380318609442) (lf 983147) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1477224663142137864) (lf 59930162339885)) (node (node (lf 927837190414786694) (lf 86871082516496) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 53331750395977) (lf 17114783927)) (node (node (lf 50029859659795) (lf 1925155) (lf 50029859659795) (lf 50029859659795)) (lf 68723570810909) (lf 1794139) (lf 3350935)) (node (node (lf 123705863938193) (lf 14227767363) (lf 123705863938193) (lf 123705863938193)) (lf 12953559201) (lf 140202699514015) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3539301) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 1695949) (lf 17114718439)) (node (node (lf 10403111059) (lf 86871887822876) (lf 10403111059) (lf 10403111059)) (lf 16443154597) (lf 123709085556881) (lf 17114816731)) (node (node (lf 10537361549) (lf 15771959336) (lf 10537361549) (lf 10537361549)) (lf 103915996946589) (lf 16980386005) (lf 3227925)) (node (node (lf 55528357404677) (lf 16913031292) (lf 55528357404677) (lf 55528357404677)) (lf 46734143692805) (lf 1859683) (lf 3309887))) (node (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (lf 4228243495) (lf 12249124497688531337228) (lf 1007715)) (node (node (lf 3691175955) (lf 10469965852) (lf 3691175955) (lf 3691175955)) (lf 9076653868811560468630) (lf 14295916691) (lf 8523735103)) (node (node (lf 122606218076303) (lf 12080578612) (lf 122606218076303) (lf 122606218076303)) (lf 69823216672799) (lf 53332690034775) (lf 3522847)) (node (node (lf 56628540153895) (lf 126458065109076) (lf 56628540153895) (lf 56628540153895)) (lf 8412634141899923931268) (lf 61029808136231) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 1333091880732491784) (lf 139653010145376) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 127008023044231) (lf 1925227)) (node (node (lf 25840603766799) (lf 3375485) (lf 25840603766799) (lf 25840603766799)) (lf 11215841098488869093392) (lf 14027448463) (lf 1859763)) (node (node (lf 819742003734659206) (lf 139648580960286) (lf 819742003734659206) (lf 819742003734659206)) (lf 12819325107) (lf 9076798002144061571222) (lf 8120967233)) (node (node (lf 53328528777233) (lf 116561118134336) (lf 53328528777233) (lf 53328528777233)) (lf 7084410014100092207262) (lf 123710025162959) (lf 3326251))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 1925295) (lf 17046683755) (lf 1925295) (lf 1925295)) (lf 14564270217) (lf 15906676909)) (node (node (lf 82209907429028706310520840) (lf 105562780467216) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3557187603) (lf 12396576851988690042896) (lf 3080313)) (node (node (lf 10404369013426501148690) (lf 98967321215016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 95509714816837451367415836) (lf 12765696389844703002650) (lf 3547567)) (node (node (lf 1008894837821505680) (lf 15033172035) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 565315) (lf 6510338129) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3457383) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 1695939) (lf 17114718383)) (node (node (lf 696339) (lf 100066027552796) (lf 696339) (lf 696339)) (lf 34638307581975) (lf 14027399313) (lf 2072701)) (node (node (lf 52231030448159) (lf 100067638165556) (lf 52231030448159) (lf 52231030448159)) (lf 9298023808194401632412) (lf 16980385949) (lf 3277079)) (node (node (lf 125906229469349) (lf 117661166649416) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021381) (lf 1876069) (lf 3440961))) (node (node (node (lf 110510650499205) (lf 3359091) (lf 110510650499205) (lf 110510650499205)) (lf 11879702695) (lf 1941709) (lf 811059)) (node (node (lf 5838725143) (lf 92369580261406) (lf 5838725143) (lf 5838725143)) (lf 12953493673) (lf 1744981) (lf 140203773386943)) (node (node (lf 8191075032088930599054) (lf 12214362166) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691405495) (lf 69825498701911) (lf 3260709)) (node (node (lf 88858040197222780681601030) (lf 138552693194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630151028807) (lf 1612345298024710182) (lf 3424585)))) (node (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 385069) (lf 15301804132) (lf 385069) (lf 385069)) (lf 8486466157489704943750) (lf 1007723)) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (lf 12953460911) (lf 16040845519) (lf 16980549845)) (node (node (lf 188425) (lf 12885426211) (lf 188425) (lf 188425)) (lf 35738222026781) (lf 123709622509781) (lf 3187075)) (node (node (lf 87046201075363972919820304) (lf 126456722931776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362575905) (lf 123710025097375) (lf 3244337))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 745549) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 117657408552976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282405043) (lf 114912858284177) (lf 8389615675)) (node (node (lf 981871590655615122) (lf 13087604776) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 1794203) (lf 3244301)) (node (node (lf 811043) (lf 15435874371) (lf 811043) (lf 811043)) (lf 1614019) (lf 1585320401457250336) (lf 3178813))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 1925339) (lf 140203773255855)) (node (node (lf 434181) (lf 109961632350236) (lf 434181) (lf 434181)) (lf 1396149973036613654) (lf 5839167571) (lf 16980599021)) (node (node (lf 86441664234464075638292494) (lf 109963242962996) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738356244511) (lf 16980222109) (lf 3473689)) (node (node (lf 125906229436549) (lf 13422649416) (lf 125906229436549) (lf 125906229436549)) (lf 117111747322053) (lf 1603340847750594596) (lf 3178821))) (node (node (node (lf 42333143965709) (lf 3539315) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 5436465223) (lf 2056437)) (node (node (lf 30238650327059) (lf 10603749406) (lf 30238650327059) (lf 30238650327059)) (lf 1531963) (lf 52232641470535) (lf 1148555359906676926)) (node (node (lf 8191210140077751713934) (lf 117659958689846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691372703) (lf 69825498701855) (lf 3211559)) (node (node (lf 127005875298439) (lf 126458199326806) (lf 127005875298439) (lf 127005875298439)) (lf 56630687948871) (lf 9076870067985174806694) (lf 3162443)))) (node (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 385059) (lf 15772467302) (lf 385059) (lf 385059)) (lf 44535120453641) (lf 2056427)) (node (node (lf 113810124972175) (lf 3178881) (lf 113810124972175) (lf 113810124972175)) (lf 12953460909) (lf 1712209) (lf 16443416757)) (node (node (lf 1269787) (lf 14362001443) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 123159866687700) (lf 3260675)) (node (node (lf 106113677910161) (lf 138551351017536) (lf 106113677910161) (lf 106113677910161)) (lf 106115691421857) (lf 140202699612319) (lf 3162419))) (node (node (node (lf 79187223900077411688054791) (lf 3391845) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094009381) (lf 876623) (lf 69826438291535)) (node (node (lf 7674638256168252833928) (lf 15771762704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 123709085556937) (lf 114248139091603012690067514)) (node (node (lf 4093878299) (lf 123156577386536) (lf 4093878299) (lf 4093878299)) (lf 139101174472885) (lf 16980336853) (lf 3293455)) (node (node (lf 29139809902597) (lf 1597547) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 15101272273) (lf 3162431))) (node (node (node (lf 2751537157) (lf 3162479) (lf 2751537157) (lf 2751537157)) (lf 3288719399) (lf 7315529805) (lf 1958065)) (node (node (lf 5704687645) (lf 125354795368476) (lf 5704687645) (lf 5704687645)) (lf 12819292327) (lf 5839151123) (lf 16980484285)) (node (node (lf 88521357582479) (lf 125356405981236) (lf 88521357582479) (lf 88521357582479)) (lf 34638576148511) (lf 1135030266031079580) (lf 3277083)) (node (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 15906676933) (lf 3342661))) (node (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959783715618958) (lf 6375989319) (lf 2056439)) (node (node (lf 84023517546408279781031942) (lf 117658348077086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228341811) (lf 1540278906820018198) (lf 8523849825)) (node (node (lf 35736342749213) (lf 12214689846) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117023) (lf 69825364418639) (lf 3424553)) (node (node (lf 1384489) (lf 138552827412566) (lf 1384489) (lf 1384489)) (lf 98531217785703672605851654) (lf 1892553) (lf 3293515))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea35fc6170d7d 0x135c27e4a3987e2 0xdcc1be82329477 0x28fe449883e947b) (w 0x290639888130a01 0x15c4521c11d0ea2 0x1a942d0850a948b 0x292644c8812948f)) (q (w 0x19bc16a4a4b8fd6 0x213c3d88a4d8bde 0x205c40c872b0e5a 0x1cae1f881e70a02) (w 0x1d44396c8990f51 0x22464498890949f 0x1164044809b0171 0x1a0c34486f094a3))) (q (q (w 0x2956524875094a7 0x295e033811d09fa 0xb4a52cc67109f9 0x297607d8a5b855a) (w 0x225a52fc6a50a1d 0x4c40a548979132 0x298e07d84fe94c3 0x143628686830a25)) (q (w 0x13ca289c58f0806 0x18ac4af4a6587ba 0x18ac4f24a6792d2 0x1a645194a6993de) (w 0x267c0d1890c94d7 0xdec1194a6d941a 0x17242f4437b86e2 0x204c44c880c94df)))) (q (q (q (w 0x242c0d1899c9027 0x193c13f4a719416 0x29d644587f894e7 0x21be398886f0ce5) (w 0x25ac27185a514bd 0x29de4ad88f112b2 0x1bd202ac40700a9 0x29ee2d28a7986fe)) (q (w 0x29f6427886d102d 0x1b041bc86470de5 0x2414486890f0d56 0x19b42ec4a7f91e6) (w 0x2a0e449880e9503 0x24cc4c686091329 0x20ce41a8832950b 0x1b82543c4050a21))) (q (q (w 0x101c2864a898d82 0x1c86390873c9517 0x1cf64f58a3d13e1 0x1b82546c7a905a1) (w 0x2562547c67d0d16 0x1ffa548c6990d2e 0x89c222878d1056 0x89c393878e9527)) (q (w 0x1e94449887c8f1f 0x2a5e1bf8174952b 0x8ca54cc66f0bb1 0x2a6e1c183890c66) (w 0x8ca3a6c8790e99 0x224c3d24a9d8496 0x270e4e180128f4b 0x20421c1c3830465))))) (q (q (q (q (w 0x220443f4a9f906a 0x2a8644c884890ff 0x19623c6c78d044d 0x166454b4aa38926) (w 0x23e40094a978346 0x2256440889491f3 0x1dfe3bf88810f9d 0x1fba365c6cb0d25)) (q (w 0x1b0437847ef9102 0x226c44087ac954b 0x2a9e43c871a8f5b 0x8ca554c0050f12) (w 0x1fea555c3390692 0x2a9e2228005154e 0x1fb2556c2ad0585 0xb42557c80f1126))) (q (q (w 0x20c05b4ab1855a 0x2ad60e085d89567 0x1752392c7270e49 0x203c41f84f10cda) (w 0xaf434947278e52 0x203e41a88188e53 0x70410448198f62 0x2ade3618692907f)) (q (w 0x2ae64ca83c51319 0xb5255dc6c90465 0xab42808abd9032 0x3bc5224abf81ea) (w 0x1fce41a87f2948b 0x13c23adc72f0eb5 0x3544664ac1878a 0x1c7438d80049587)))) (q (q (q (w 0x1c763988a8c8e37 0x5c2546caaf0845 0x19408e4ac58266 0x2b2627486ca958f) (w 0x257a565c06b0845 0x21aa566c957078a 0x1cbc3c14acf8f1e 0x1ece39787b28f07)) (q (w 0x89a397c72f0f4d 0x1e2411347a79552 0x2aa633782d08f13 0x8ca3fdc7fb0889) (w 0xcdc11943318662 0x266c4688ad1868e 0x2b5606a88d695a7 0x1ca56bca3f0ef9))) (q (q (w 0x21b43f84ad98046 0x2b0a56dc7570fe3 0xaac1644ac381b6 0x2b7e07682d695bb) (w 0x2b860ca818d11a1 0x12571ca4f0239 0x2b7a38ac7170e2a 0x21b43c0471786ce)) (q (w 0x13fa572c7570f03 0xde43794ae7957a 0x2bae071850095d3 0x22da55dc61f1575) (w 0x3c408e4aed80ca 0x29160c38a4495df 0xc4a3aac8810ea9 0xd6c16b4af1857a)))))) (q (q (q (q (q (w 0x2bd636086f295e7 0x23ca57bc35305ad 0x19c416a4af981de 0x1ac08e4afb89fe) (w 0x95c186834e95fb 0xd3e0e0820a861b 0x1cc639887a905a9 0x4723d4c0810175)) (q (w 0xa8405d4aff95b6 0x2c0e03589ce9603 0x2532582c06b069d 0x1772583c93d0ade) (w 0x1dea422c835108a 0x138c2874b099132 0x111453a88249617 0x9dc0534a758b0e))) (q (q (w 0xcc619d8330814f 0x13ca586c7830411 0x19bc2eb4b0f89c6 0x3b45718ade9623) (w 0x2c56035820c9627 0x2c5e27f866d0bd1 0x2f258cc0d5119d 0x4945494b1b813a)) (q (w 0x2abc2134b1d8246 0x210644a8840955f 0x144244ac58f0a15 0x2c7e356810509d6) (w 0x1bd2590c1051385 0x2c8e35683790b22 0x22ce03580651165 0x2c9619f8a2d0661)))) (q (q (q (w 0xcce19983410465 0x1f62593c5990de9 0x29f427f47d99116 0x2cae33685ee9653) (w 0x4e2525ca4b0845 0x19ac16c4b2d8a6e 0x21b444d87af0dda 0x17ac426884f1102)) (q (w 0x1b5442085d685b3 0x1b82420c625037a 0x21b4427484d8c42 0x220625c85c4909f) (w 0x210244dc5930b89 0x163c2e243298652 0x2c2442448418972 0x23404787a69093))) (q (q (w 0x5640ae81230242 0xfac2fb408f82fa 0x5f642288108243 0x9fa408c86d1085) (w 0x2cac27f4843813a 0x1404524887a908b 0x2cbe09983129613 0x7e2585c5171615)) (q (w 0x9d41728b31809e 0x2cd631586e09667 0x2a7259bc6fd13dd 0x1a1c3794a9d84e2) (w 0x17da59cc6a30bee 0x191c3784b3b8c8e 0x1c963928004967b 0x143259fc1e71441))))) (q (q (q (q (w 0x1a42134b418b22 0x2d1637e89869687 0x2d1e33b867515d1 0x2f25a4c09d02e9) (w 0xe241c14b4b812e 0x2d362e485ea8707 0x1bea5a7c59114bd 0x1f4a5a8c3530c7a)) (q (w 0x17242f747d38faa 0x1bca5aac3f116a7 0x12c05a4b579576 0xcd41194b59808a) (w 0x8b41a84b5b8686 0x1f543b343518452 0x1bd43278aba8ecf 0x3ec4c24b5d8df2))) (q (q (w 0x1a1c2f14b5f921a 0x8cc1c286f496c3 0x19fc37c4b639576 0x3ec4be46f78dee) (w 0xf1450c46f9920a 0x94c0ed4b6593ba 0x12c0534b67804e 0x1b3630f86cc814f)) (q (w 0x105a32cc61b0cb1 0xee420944178772 0x17361de85cc8827 0xfa2208c3b90821) (w 0xedc1f243e9876e 0xf9e1db83e687cb 0x1052289c51b0a25 0x186431d44158772)))) (q (q (q (w 0x2a8e30d8aa28c77 0x18a2186c6d90619 0x6cc0f746298c22 0x7ce0d981f283df) (w 0xad20f8c1b303e1 0xebc1ea42b5836a 0xf4e1d783d287ab 0x10021fec3b107f9)) (q (w 0xec41ff44018762 0x72e0d881ca87ff 0xf42322c6130c89 0x184c32143d1875e) (w 0x172e30a85ca8c87 0x2bca0e6c1b10399 0x3c52846d981f6 0x1c8e391800494a3))) (q (q (w 0x1238cc7190009 0x1ccc01f40058e3e 0x1c7e3c28226807f 0x89a399c787044d) (w 0x1e4412442278f16 0x1e163d082b48493 0xad23c3c7a30569 0x1ed418342b58f3e)) (q (w 0x1e2e3fb8444860f 0x11123c8c7f90889 0x1ffc222479f8ffa 0x111640084448f43) (w 0x14ba233c80308cd 0x207c29747a3903a 0x14be410852e8f6b 0x172a3fbc83b0b95))))))) (q (q (q (q (q (q (w 0x21c433945cb9072 0x1ff643b86728ff3 0x19ca3ffc8750ce5 0x223435f467390e6) (w 0x1d8e44c87628d7f 0x9223d1c8990f45 0x224c23342499126 0x1ed644987b488cf)) (q (w 0x1d0a3fcc8930ff1 0x20d43ac474390da 0x1d9641a87648eb3 0x14ba01fc835007d) (w 0x1f543b0452f906a 0x1d163ea87448ec3 0x1dd23dfc8890f7d 0x22243f047759112))) (q (q (w 0x1f8644488228fab 0x1c7a400c88910bd 0x222415a471f9112 0x1e2e444878a856b) (w 0x1c62401c88b10ad 0x222c39947199116 0x1e4644587908e67 0x1db23a3c8790e8d)) (q (w 0x21e43ed476d90f2 0x1f9643c87e48fb7 0x21923b7c8670edd 0x219c3cc481d90ce) (w 0x1f9e43387e68f33 0x89a002c8670009 0x219c3cf422790ce 0x1cfe415873e8f3f)))) (q (q (q (w 0x1c8a3eec82b0fb9 0x20ac3d047239056 0x1d063e487408f43 0x1ef23b9c7c90ee5) (w 0x1f243ce47bd8f92 0x113e22780128f3b 0x4a1ddc3bb0025 0x246400943b7876e)) (q (w 0x207e4df80128f93 0x4a1d6c3ad0025 0xef400943b98772 0x11262248012877b) (w 0x4a22ac4550025 0x26d40094821926e 0x20ae4d280129047 0x4a41ac9a90025))) (q (q (w 0x271c00948399316 0x215e4e580129077 0x4a42fc9ad0025 0x26e4009486592e2) (w 0x21b64d8801290cf 0x4a438c9550025 0x235400948739162 0x4600884588027)) (q (w 0x1162005c00b08b1 0x6dc3fb400f801e 0x172e0db85ca88b3 0xb0a3fbc00714a1) (w 0x1e9451f81c11532 0x3c00889c290eb 0x175a43bca290016 0x3ec1694879947e))))) (q (q (q (q (w 0x1654007488986b6 0x1184549488b8b16 0x175c2ec8611047a 0x255c1f88960911b) (w 0x1bd413d838e9127 0x119a44cc6c1154a 0x188c1e180770952 0x286c1e289de88cf)) (q (w 0x1c2c3828a368953 0x235615582d29163 0x2a9a48cc7d707a1 0xb4a49bc4db09b2) (w 0x1bfc51a49559622 0x78c0f487a692e3 0x269636086f49317 0xa5614e82950465))) (q (q (w 0x2d9c1078057017d 0x1c6a4d4c1ff0372 0xac444649ad81ce 0x79c5a649b18cde) (w 0x26e615c8b2e936b 0x26fe1d582950d8a 0xb3e08e82cf0419 0x271e31e85650de1)) (q (w 0x70c4e5c2b10f4d 0x822528c20b05a2 0x32254cc1b30362 0xaec064c4eb0206) (w 0x260414a4b118262 0x1d6c1674b69915a 0x143a742cf8f06 0x23541644b6b81fe)))) (q (q (q (w 0x3c439248d5822a 0x47406c80cf16db 0x17c02c872496df 0x2dce0678b6f16e3) (w 0x1c9415880e705a5 0x6f40f281e10f1e 0x2dd6107820d0386 0x39c5bbc2b305a5)) (q (w 0x2de45b88b7496f3 0x2dd6174898296e3 0x26925bdc7811105 0x18845444b7d8d4a) (w 0xed44d989c90baa 0xdfc4794b7f875e 0xde44874b81930e 0x21da5c0cb8106ee))) (q (q (w 0x2df424b8b838b36 0xb4a5c2c6a515ea 0x6e41644b878ce2 0x2e2e1bf8b7c9713) (w 0x143a44b8d8b4a 0x2e462368088971f 0xf425c9c0ed0239 0x2e562ea85d70386)) (q (w 0x2e5e457819911a1 0x17ba5ccc02b07cd 0x2e762e48b9b83ce 0x2e16544846f1709) (w 0x21da5cfc403148d 0x2a242378ba18a7e 0x168c2ce88769747 0x2e9e0658722974b)))))) (q (q (q (q (q (w 0x2e9428584031741 0x20e25d4c4e30aa2 0x2eae005800f0022 0x82a4d8c2011361) (w 0x6d40d882d50232 0x4663c187b30366 0x2eb603583c5084d 0x28c4005800f10ad)) (q (w 0x1ec03780be975f 0x2d2e0368b4a9763 0x233a5d9c37f0755 0x2ed60c68ae105d2) (w 0x2c261807f017d 0x13ac27483bb00de 0x17d428685150a4a 0x25c04f827703f6))) (q (q (w 0xe2c17381750df6 0x1fe352810b0b4a 0x17d602c80eb0239 0x6c40db85d71245) (w 0x26b607889ac976f 0x229a5dcc10b11e9 0x215a5ddc1a50336 0x3b41694bbd821a)) (q (w 0x2a2e0848a8a977f 0x32c08e80d116d9 0x2ea628c8ba896db 0x38c28a85511749) (w 0x2ea44ed806b023a 0x1edc1954bc189c6 0x2f160b2814a9787 0x2f1e06c80cf0e35)))) (q (q (q (w 0xbe41b582270f89 0x1f162e481f2844f 0x1dc25e4c3530755 0x270a5e5c1cd0e46) (w 0x21da5e6cbb11696 0x1a7c5324bcf8a82 0x40c08489c297a3 0x2c860868b2097a7)) (q (w 0x2f561d983af09e1 0x2f5e08c82e91229 0x42402a808116b1 0x215c1bd806d012e) (w 0x23142678bb1137e 0x2ecc588834b1462 0x18cc54440558696 0x874111829096b3))) (q (q (w 0x2f6e0758aa697b3 0x18cc5eeca3d16f9 0xadc1794bdf9512 0xe41054be18592) (w 0x1e0c3ad8059023a 0x2f963198a3c97c7 0x2df25f3c0d511a1 0x66c5d94be98716)) (q (w 0x18a4401879497d7 0x2fb611e845f0522 0x2fbe3c588550c51 0x97c5f8c05f0415) (w 0x1e743ee829107a2 0x1184314885d10b6 0x2fba5f9c23d0ba6 0x155447e4bef8c22))))) (q (q (q (q (w 0x2fde1bd83aa97eb 0x97c5fcc1b90415 0x8d4040829104b6 0x1c7c3c94bfb8502) (w 0x742ee4bfd8522 0x30063c5880497ff 0xed45ca4c03895e 0x12bc40387d90f22)) (q (w 0x19bc10082d0980b 0x221c3d985d50bba 0x142a603c87d147e 0x18a2604c6a9080a) (w 0x1c943ef4c0b847a 0x30361d7801d07a2 0x2db4607c55511d5 0x21744f889c9125a))) (q (q (w 0x1a6431086291512 0x18545ca4c11867e 0x1f644018c0b180a 0x143a609c4af100e) (w 0x210a60ac4e30a32 0x191c5524843870e 0x305e4be89870d52 0xb5260cc38b1349)) (q (w 0x1d6c3d9811d040a 0x2ffe0e18bfe9837 0x307607380f10e32 0x2edc5ca866f1836) (w 0x11043ec88031816 0x221c2578c13100e 0x2f7a609c87d147e 0x2b2a60fc9871302)))) (q (q (q (w 0x2f62610c3b1075e 0x161c53a88290f32 0x308e0dc8adc97b3 0x309651f85d70ff2) (w 0xa4411d82390289 0x3842e8820b04be 0x1c6400287950e92 0x309e3b087830792)) (q (w 0x175a614c25d0521 0x191c2e64c2b8c2a 0x1a9455282b70d26 0x25b44d084e30d82) (w 0x30b634c898f1336 0x18f432389b5132d 0x30be4d086a5154a 0x814618c66f0bdd))) (q (q (w 0x101408e8c1b1446 0x305428580e307d6 0x2a84443875b0a32 0x2eca202c4e310f6) (w 0xdfc0cf8b5d0676 0x47446180ed121a 0x10144ee806b095a 0x1d6c14082e9130a)) (q (w 0x29d2202c6a5110e 0x2ecc4794a7597b6 0x2f6e19e82e9130e 0x30ce130825f05ad) (w 0x30d60d981b10415 0x30de26c8ac1095d 0x30e631183cb0e4d 0x1c6a61dc19f1765)))))))) (q (q (q (q (q (q (q (w 0x82c07280eb0386 0x2014257806b023a 0x1992075c78b0ff6 0x17544db86210c8e) (w 0xebc1da89c90bda 0x2a8443e8a3f0762 0x2e3c07045ed90f6 0x23645f589f08f17)) (q (w 0x1aa460a480591fa 0x17625c7c9df144a 0x26823e2c20b0f8a 0x261261ec8f50b4a) (w 0xadc03f4c17982e 0x22bc4d08b970d82 0xba44cf899b11ea 0xec2f7407f982e))) (q (q (w 0x4740678b6b172f 0x3642eb82070402 0x21f443d8a3f1542 0x7fc03f86af0b92) (w 0x2f5406a84ef0502 0x200c6058759153e 0x2fa44d0407f8f2a 0x305c174899f11ea)) (q (w 0x10cc21b8586953f 0x22143c987e100fe 0x2d3203fc5650d5e 0xa445f4c26504be) (w 0x1abc43d8aa100fe 0x306a03fc565153e 0x1e54158871901e2 0x15261fc29117fa)))) (q (q (q (w 0x277c46288eb033e 0x191c5114055946e 0xdfc620cb7d0dee 0xcfc1644c4380aa) (w 0x3116621890d0d32 0x3112617cc2f133d 0xaac06a811717f2 0x97c4da82d105ae)) (q (w 0x36461f826104ca 0x33c5ea8bad185e 0x1e0c5418aa10fe6 0x21f443d88850f66) (w 0xa0403f86af110e 0x2044441407f8aca 0x20462e486af0bae 0x2434487890917b9))) (q (q (w 0xf1461780d51886 0x21f443d87271542 0x8dc4088a9f0d5e 0x2f761408235047a) (w 0x24b448b8b8b11d9 0x26ec5ec48ed9256 0x1fc21f84390886 0x1fe2b28bdd11da)) (q (w 0xa443ca80cf0e31 0x2df45fd83828873 0x3544688ad3040e 0x267c4cd88af1342) (w 0x19b431082e90bb2 0x1e541e584f10e4e 0x33c3928719088a 0x99412f8b4d182e))))) (q (q (q (q (w 0x28fc3c1843904ba 0x2f5406c887b1542 0x1d6c2fa887d1506 0xba44bf48ed910e) (w 0x1aba569c99912ff 0x2a9a476cad311da 0x2f5427883cb019e 0x1d6c54180d90bea)) (q (w 0x26225c5c88710fa 0x15944764bf985d2 0x2e2c111888c91db 0x19c41588bd5040e) (w 0x2a0c51f811d0cde 0x221c43e875b1836 0x22325fdc0ed0d5e 0x2e2c51f83b30cda))) (q (q (w 0x85c11b86af10fa 0x2fec56988ed0436 0x1a6419f8bde91db 0x249c495892d122e) (w 0x302c10088109717 0x161c3228437169a 0x1abc43d8aa117d2 0x2fee24285e897bf)) (q (w 0x2004621cbdf08fe 0x1e543c988030fc2 0x21ec5508be90522 0x17623f0c5c90d5e) (w 0x2f6438d81c3079a 0x301a5ecc587104e 0xebc21a8c479816 0xb44078866f17b2)))) (q (q (q (w 0x98412f8b7905ae 0x20a440187990522 0x221c3d98587104a 0x30723ccc87d147e) (w 0xac44018c1b1816 0x11041488bfd0f2a 0x10945ca4bd9886e 0x1fa442e84011816)) (q (w 0x81c0e187250fbe 0x82c0358bf2983b 0x3074624c5d70bb2 0xb5c16880f10cde) (w 0x1ecc130825f16f2 0x21f451f88870f06 0x307635788850fe6 0x10dc60e844317b1))) (q (q (w 0x221c3f087990882 0x1e66357887d147e 0x17c2ee84251819 0x3c407387190386) (w 0xac44018c1b1816 0x2f661488bfd0f2a 0x1c94606885d188d 0x1fcc10381c3084a)) (q (w 0x221c3d98b79110a 0xb44078866f1892 0x2f64130825f05ae 0x10cc21d843f08fe) (w 0x1e0c51f87f30f32 0x221c43e88850f66 0x2e2c3f08a9f0d5e 0x1ac1e8443f8aca)))))) (q (q (q (q (q (w 0x1f860a2878a8f33 0x1f825ecc01d0a5a 0x1c6c3ae8bd9025e 0xed460d80e7003a) (w 0x28fc2eb85dd0cde 0x221c43e876117c6 0x8e44088a9f0d5e 0x86c11e823b046e)) (q (w 0x2e2c160807f087e 0x304392407f8aca 0x8ee10381c3023a 0x1774105801d0f31) (w 0x1e74148825f0476 0x2fbc3fd84450fb6 0x1e66616899e887f 0x2fa43f0c2e9182d))) (q (q (w 0x1c6c3cb829117b3 0x81c0e1811d0182 0xcfc19e88e8982f 0x19142f887e0983b) (w 0x1e4c3ea880107fa 0x1ac1028bd90522 0x1f123eac5f5023a 0x1c643ba805f079a)) (q (w 0xf3614887950f26 0xf323bacb8f13e1 0x305c3ea80e517b2 0x28fc55085f5087e) (w 0x21f443d875b0f06 0x2b4c5c586af110e 0x10fe174896e879b 0x8f411b88110fc1)))) (q (q (q (w 0xf363cc843f079a 0x81c2ec8bf30bad 0x28fc08e866f00d6 0x21f43ad87831836) (w 0xf3407686af110e 0x1fc2b5857511da 0x2e2c2d785b30b5a 0x1c3c38487030aca)) (q (w 0xe601c8b9680ff 0x200c40e88271885 0x3fc3a5874f0e9a 0x2a8408e80c10072) (w 0x1abc443887b0eb6 0xf362b28a9f0b92 0x10dc3a5c0790159 0x1d2a3a6c587012a))) (q (q (w 0x1cec3a68433090e 0x2dcc38d882d0e6e 0x3c406c8bd501aa 0x1cde032811d01ce) (w 0x1c8400c80950159 0x1c8641288290e32 0xc1c1a98c410ee9 0x2b42008143084a)) (q (w 0x1fa404a8bdf0562 0x1cec42c88630f12 0x159438d87250f16 0x22143f9887f0512) (w 0x161c295852d0886 0x1abc44387450e42 0x1d0442e4143850a 0x17740568629012a))))) (q (q (q (q (w 0x50c0e1801d0032 0xa243908587086e 0x28fc4438745050a 0x17520a1c6af10fa) (w 0xed421a89c51822 0xd4c6204307875e 0x1c6c42c8c0b180e 0x2b460687750032)) (q (w 0x12142438425136a 0xc1c0a1843308fe 0x38c07880e70e6e 0x2a843f9811d185e) (w 0x1d6c3a28a83147e 0x221c43e887b110a 0x2e2c16083cd0d5e 0xa1414480650aca))) (q (q (w 0xf3643e86ae8287 0x2b423287218e4e 0x1aba232c3cb0e8a 0x29d42328737910e) (w 0x47406c815101ca 0x2214357446580ca 0x1196232873b8eb2 0x29d221fc43f1311)) (q (w 0x2b400c878b00ee 0x17d408e815101ca 0x1abc443875b0e8a 0xb04569843f08ca) (w 0x50c03285651716 0x4743ad88868033 0x54607680778d5e 0x50c2b585750032)))) (q (q (q (w 0x16cc2d7807f00ca 0x6638187090e1e 0xe2c35285a50de9 0x23d44d0896d0d82) (w 0x2f6c5da407f933e 0x2e5c08e414382f2 0x8dc1038201182e 0x2fa42db8bed0bae)) (q (w 0x1d6c51f8aa11066 0x221c43e887b110a 0x2a7c21f85c90d5e 0xa0403f81431716) (w 0x29fc2d2898688cb 0x3045b545b385d2 0x74103811d0072 0x2edc2ea85d7075e))) (q (q (w 0x20cc5f485b717da 0x22143ad8a3f1542 0x1abc443887d10f6 0x50c23285b30b92) (w 0x1762232c28100fe 0x3045b581c3003a 0x28fc550811d0072 0x221c43e887b0eb6)) (q (w 0x2a7c21f85c90d5e 0xff42f4443f9716 0x1d3c40e87e70c8a 0x30425684a501fe) (w 0x20cc08e85b70072 0x21ec442875b1542 0x16cc2e486af110e 0x11940328285087e))))))) (q (q (q (q (q (q (w 0x3fe140807f0286 0x50e5ee80d90871 0x243421ccbf5118d 0xdfc6078a36887f) (w 0x30741d5843f100a 0x8dc1b58954887f 0x1e5c148821b047a 0x263a232cc330f86)) (q (w 0x10fc4cf8ae10aaa 0x1e4a21fc18d02f2 0xac4148836b0f7e 0xb5c10582d5046e) (w 0x11945e3811b03ca 0x10fc08a8bd51866 0x1ecc14081930232 0x2fb42eb41198f06))) (q (q (w 0x306c61982070cde 0x10fe3ad87b3023a 0x6e427883c51889 0xb4410582ab0ce2) (w 0x50c130825f17d2 0x1e0c3d98281185e 0x2f5443d8aa1110e 0x354357887d1506)) (q (w 0x119602a890e8287 0x241451e864715e9 0x169448685b39212 0xf1440884650d4a) (w 0xa443938235046e 0x1d0661e828117da 0x11943a5c5a51219 0x13c416483c50d32)))) (q (q (q (w 0x82c15586710372 0x1d04130825f05a2 0x3540a18c3d183a 0x2f5438c8795022e) (w 0x1e0c3d9828101b2 0x10fc07380f11506 0x1abc443887d147e 0x119622e83d08287)) (q (w 0x17743a0c45f1815 0x1c9442c87df08ca 0x10d4609474d8e36 0x17c103874d0876) (w 0x1abc43e8a3f00d6 0x1a6419f8c248e9f 0x1e4e338866f0cd6 0x1c2451b840513dd))) (q (q (w 0x2b7416844058e06 0x1c6c3cb829104c2 0x6e411b82010386 0x67c1bd81708f33) (w 0x1efe51888c5121e 0xdcc1be89090465 0x8d43df8b7d06fe 0x18546138c3f023e)) (q (w 0x175c22e801d181a 0x82c12f8bed0bba 0x101434c833f0f32 0x1e0c3d982c1185e) (w 0x3c4071887b1542 0x21f451f843f01ce 0x1c3c38487030286 0x28da08fc6af110e))))) (q (q (q (q (w 0x67c5fb474b8e96 0x1efe51888c5121e 0x1efc35285a50b65 0x7430a8c3f046a) (w 0x79c5f685dd0bae 0xcfc3cc820b04be 0x47c61e874b0d32 0x1e0c3d987030502)) (q (w 0x28fc21f80e701e2 0x221c387870910fa 0x3084609411f8d5e 0x1d3c08f843b086a) (w 0x3c444287f30286 0x2a0c08c843f01ce 0x221c43e8a3f0e06 0x47e38787090d5e))) (q (q (w 0x50e10f8bed176d 0x28fc384870f023e 0x23a208fc6af10fa 0x28922d9c90d17d6) (w 0x1e664ef874f8bfe 0x1f16544861917c9 0x16cc3eac69916fa 0xa046178c1d0f32)) (q (w 0x23ec2ff89048b67 0x26d42d987990b4a 0x2dcc06a886b0c8a 0x16ce61a8a8317aa) (w 0x30443f0c5c90ba9 0x101419f87d50eea 0x1c0c384870f185e 0x21ec550887d147e)))) (q (q (q (w 0x1e0c61a8c0d01c6 0x1d6c08e80e701e2 0x1ed2202c6af110e 0x1c6c22287890602) (w 0x8ec333866d0c2a 0x177460385d50386 0x30f43a583071822 0x39c2d98c0d080a)) (q (w 0x12ac08e8c3501e2 0xa2414284ad094a 0x4642db811f00ca 0x2a0c51f8aa11066) (w 0x21ec442875b0f06 0x3fc357888710fa 0x3fe38187090e1e 0x11f41b4812d02b5))) (q (q (w 0xa44257821b087a 0x2fb4393845d078a 0x10f421b8c368233 0x984131815b025a) (w 0x1e5c40481190442 0x35438d87c30eba 0x2f5406c85f5019e 0x1ac10541199506)) (q (w 0x20443a681f3023f 0x1e5c3bb8291046e 0x4b65f6871b0e32 0x185422e87a301d5) (w 0x11f42eb85dd0cce 0x4740ab8207040a 0x4b406280c301ca 0x30e5f68bff0bea)))))) (q (q (q (q (q (w 0x10d42208c211809 0x2fb4061843b1376 0x1c5411d8bf08187 0x25ca075c85510ba) (w 0xb22096c97d0bfe 0x267c4cd86991556 0x1fea0abc2b705d2 0x55c09684a70942)) (q (w 0x1c6c10581250372 0x1d045ff81170f16 0x5740ad80e501d6 0x97c1318be90bda) (w 0x974111826104ca 0x127c0a181190186 0x1fcc41985f50b6e 0x1e0c3b38a3f1542))) (q (q (w 0x21f443d88850eb6 0xa0416086af110e 0xcfc5bf40c3830e 0x3964e289890d32) (w 0x3ae34c833f1511 0x12ba08cc7950521 0x2bd2092c43d086e 0x267c4d0864f0712)) (q (w 0x2192096c15705d2 0x1684005800f0022 0x2a2460f853108de 0x261c4c08699067e) (w 0x2a220a1c98512da 0x267c4cd89a11536 0xb9c17482c5058e 0x220c3574157856e)))) (q (q (q (w 0x77c105815b8f02 0x38c09681b902ae 0x1cec0a186ad023a 0x30e0618065030e) (w 0x10fa096c2e9122d 0x4742db815780ca 0x22143ad8a3f1066 0x3b4357888710fa)) (q (w 0x6407f81870186 0x6638787090e06 0x1844605878f10b9 0x50c174807e8187) (w 0x984131815c80ff 0x88e32386f681ff 0x8ee51b8a230e96 0x1bdc131c63d1369))) (q (q (w 0x24343a5837f0476 0x1a7c4f742c5946e 0xc060358424858f 0x1092183c6111855) (w 0x3043c543698942 0x10d601583b6880b 0x2f8a21dc63303b5 0x164577443f9712)) (q (w 0x11f600d820a8883 0x208a252c0d511bd 0x16ce0058011001e 0x2bd44d284970b36) (w 0x2a243188633147a 0x286c34c833f0d4a 0x285438487031432 0x6438789950bdb))))) (q (q (q (q (w 0x1d0632386fa8033 0x1d360e1805f041d 0x27743e1c5ff1445 0xb1e34c82c68fcf) (w 0x2212401c7031341 0xba40a148058fe6 0x8cc04c883a903b 0xb2451682b90576)) (q (w 0x26a405e80bf0102 0x69426782a91762 0x15c60e88e91186 0xa5c119409980ca) (w 0x21664cd8baa904f 0x1c9a43fc3931039 0x267a476c45d08be 0x1f5247dc70f0e12))) (q (q (w 0x1e643f387d5867e 0xdfc11d47e7936a 0x28f24aac90d146e 0x69405f83ab0102) (w 0x26a65168c1d11d2 0x28dc486874b14f1 0x133c15489a89377 0x15c03280d51186)) (q (w 0x56c10649a9823a 0x29e660789f094eb 0x23b4250803d154d 0x2eb421184d909b6) (w 0x2a0c3f9820d09e2 0x221c43e88850f06 0x231253fc3c500d6 0x184453f4a9b8552)))) (q (q (q (w 0x21f4541872717aa 0x2df411d4a7f878a 0x184430a85d48477 0x2b4e07682d4953f) (w 0x1a94552864d10b1 0x30f44d085510a7e 0x1c0c38788fb131e 0x2b8604c89dc95bb)) (q (w 0xb1c57087d514f1 0xd4c11d877495df 0x19bc16a82d101c6 0x8240de8629172a) (w 0x51211dc8550fae 0x86c1228247025e 0x8ec10185dd0c52 0x1c5438d88550eba))) (q (q (w 0x1ecc02c805f0196 0x28fc44387610f06 0x26d4097c6af10fa 0x10cc21e848507a2) (w 0x1f5c43d8aa10aca 0x16435780cb0e2a 0x2d4c11d475d80be 0x91412381448477)) (q (w 0x8ec10185dd0c52 0x161c21b852d07a2 0x1f5c42a875d07fa 0x1c6438a87e3104a) (w 0x2a8457780e50196 0x1ecc3c18761147e 0x1abc443887d10f6 0x17c2b28b8b103a))))))))) (q (q (q (q (q (q (q (q (w 0x169421c414580b2 0xb1c5708aef14f2 0x19bc08b82d48477 0x6f43148b95048f) (w 0x1e6221cc4330412 0x80c2ee86211512 0x4bc3a5833f0872 0x10cc21e847b136a)) (q (w 0x21f451f87b3058e 0x119442a887b1542 0x16406587150fae 0x1abc44387831532) (w 0x80c123412f80be 0x12bc22f85dd0baa 0x201c3eb8465025e 0x8ec06587190e2a))) (q (q (w 0x20cc54c80e50b6e 0x22143d98783147e 0x2074357888710fa 0x17c02c8065028a) (w 0x27bc60a89dc825f 0x5163ba86a50faa 0x1684005800f11f1 0x1e6430c846f0b4a)) (q (w 0xb2434582bb0dc2 0x514298874b067e 0x83407181b903ce 0x1d6c3c1811d041e) (w 0x4bc40e86af110e 0xb1c381870f15ba 0x2e7c42c412f8e12 0x138c2a8853f0a32)))) (q (q (q (w 0x23ec4c789a1131a 0x13ca0a2c7030e1e 0x1464352850b0852 0x27bc4ee8a3709c6) (w 0xd4c3c982d28477 0x1a9454489a50c42 0x308c5694247867e 0x79c3cc44298412)) (q (w 0xcfc12384290873 0x8ee07682c70476 0x14b6279846b0abd 0x2642718519027a) (w 0x26616389ef13ba 0x4441585ff10cd 0x1864237800b001e 0x157e2988a890b42))) (q (q (w 0xcfc21481e70f32 0x47411d85310132 0x21f43d9875b0f06 0x207407686af110e) (w 0x1c3c2d6812f028a 0x26638482c70e06 0x1684097c64d1549 0x154429f86a510b2)) (q (w 0x1c3c47d898f1342 0x10245d741458e06 0x14544f88a250a7e 0x2cec482423b8faa) (w 0x168c5d745878b4a 0x13cc2818587121e 0x12842008acb077e 0x159429885b70ab6))))) (q (q (q (q (w 0xaec370846f0476 0x1a14345868f0d22 0x1f8c4aa833f0592 0x77c0f38719027a) (w 0x39407184050372 0x1d34107820d16f2 0x20cc220811d1532 0x1e0c1678a3f0fe6)) (q (w 0x21f444287b30eb6 0x16b403f86af110e 0x39603582c70582 0x39417481510285) (w 0x1c0c04c806b028a 0x26600c870f0e12 0x1abc072c84f1105 0x1a641a48b588287))) (q (q (w 0x8ee2378a88828b 0x168432788591556 0x266c5ae8af50a62 0xb1e0a286a50d32) (w 0x514163838305e5 0x1c0c47d899b1342 0x23e2163c1ff0e1e 0x11bc005800f0022)) (q (w 0x14c42d085a50c32 0xcfc34c87d51512 0x18f40b587e6859f 0x18cc33283ab017a) (w 0x23143df84cf033e 0xcfc02b80651536 0x5ae48789df058a 0xb3c0b584390419)))) (q (q (q (w 0x2a844438783058a 0x28da0b5c6af10f6 0x91a202c9dd1352 0x79c3cc86990abe) (w 0x307420286990852 0x29fc0b580ed01aa 0x1d6c3c180d91532 0x1abc443887d0f66)) (q (w 0xb1c384870310fe 0x15204cc0190132 0x29e44878a9b14fe 0x2a843a682c5059e) (w 0x221c43d878317ae 0x64384807f0d5e 0x64c0c38195031a 0x2ea00cc2c70132))) (q (q (w 0x168c25e816f028e 0x1560848097001e 0x1fe04f84bd0175 0x12f432484090939) (w 0x6204cc5a3013e 0x441dc40198e06 0x643878994828f 0x2d7414f83aa82d7)) (q (w 0x96a123c37f0336 0x1fea162c0810c66 0x5aa163c4010fca 0x2aaa00cc0190bda) (w 0xa1c3c6416b8c9e 0x26d44fb42838506 0x18f43238977059f 0x27ec4d28aa50706)))))) (q (q (q (q (q (w 0x643878990880b 0x1a8c31e82ce8873 0x217a167c4050dee 0x27ec008800b001e) (w 0x3b40ab811c880b 0x16dc20285a711fe 0x20cc16785650a62 0x22143ad8a3f1542)) (q (w 0x1abc443887d10f6 0x28f41c982e912ee 0x2a2423789fb028a 0x55e4ff8699067e) (w 0xba44bb8143059d 0xb3e4fd8145147a 0x79c3d987830851 0x1abc4fb8977110e))) (q (q (w 0x23fc37986a30d4e 0x14c420285a70c9a 0x28f42378157059e 0xcfc36081451512) (w 0x27ec38489ff0d32 0x1c0c500415793ea 0x6421c8157059f 0xaa45f582ce82af)) (q (w 0x264447f88b7067a 0x6540c3819311b6 0x6600c8157031a 0x26720abc1991799) (w 0x1bd2167c0190e1a 0x10a636081450706 0x13c221cc4e30a29 0x143426a83eb151a)))) (q (q (q (w 0x27b429283c50a1e 0x5ac5c2450393b6 0x28a40a2838315ea 0x5ae3568a6b1466) (w 0x13c22afc1df0415 0x5ac179458789b2 0x155c2a1887682d7 0x17b639c80928bbb)) (q (w 0x5ac3aec7071469 0x26740ff89fd059e 0x2e94286416b8032 0x17dc59f42cf97a6) (w 0x1a1c1a98b3305ae 0x1d860ff86f10dee 0x1d8432389b51441 0x1e4428a88610c8a))) (q (q (w 0x109c21283c307d6 0x1cb455087f11866 0x15d408e87510eae 0x270451380ed0ad6) (w 0x159451a86a500d6 0x1bdc323860c8ec3 0x16bc3b0890b06fe 0x260c4ed8a1709c6)) (q (w 0x15940ff8a3505d2 0x47456d8bac8ec3 0x27b428180e30b5e 0x1ac50b85ad0ec2) (w 0x159451a86a513b6 0x1dd651e8b5c8ec3 0x79c0f283c3058d 0x1fc41068427084a))))) (q (q (q (q (w 0x15d408e87570f02 0xb1e03580ed0ad6 0x26d43ccc8490419 0x18f43238a2103ce) (w 0x242c2d782c68f7f 0x1d843df86f706fe 0x1ac50b89c1144e 0x1594174898313b6)) (q (w 0x640b58a3513fa 0x1d5c3f88426858f 0x175c33386d48ec3 0x28fc11e82370472) (w 0x4a43c846679122 0xa441af879502b2 0x1284253866717fa 0x20c407f85b7095a))) (q (q (w 0x1d4c3a887550ec6 0x16da07fc0ed023a 0x26d425688511066 0xeac510819f1182) (w 0x1bdc19d863d0c8e 0x242c2d2837f0eea 0x289c494828101fe 0x285c1c989c11452)) (q (w 0x260c35289db00d6 0x28f45ab40ff85d2 0x17da094c29f052e 0x1a1c36388770812) (w 0x28a43ba86f10c6a 0x11bc43b44a78d4a 0x1994253859b0b42 0x77c0f3849f1442)))) (q (q (q (w 0x1e04418820d0b6e 0x1efc09487570eaa 0x1bda253ca290d4a 0x3b448585a506fe) (w 0x3fc3df84a7023a 0x260c4ed806b142e 0x28f45c240ff85d2 0x28cc535833f028a)) (q (w 0x28a451a82c701fe 0x3fe0b5801913fa 0x82a163c3c90845 0x17240f385d915ae) (w 0x199e37f80fe894f 0x26d451084091741 0x11143f5845b1542 0x239c1f58b6d084a))) (q (q (w 0x140c27185550a2a 0x285c4e08a271252 0x82a3aac9db00d6 0x79c4da87bf9092) (w 0x1aa41648a210372 0x1ac50b87550d0a 0xf0c553475593b6 0x1d5c3f884270792)) (q (w 0x38c07380f10eaa 0x285c4e08a271252 0x26c23aac9db00d6 0xb5c3eac2d31866) (w 0x1d4c3a88a3f0e5a 0x1ba43728755023a 0x1ac4e089290b5a 0x3fc2b9856916ea))))))) (q (q (q (q (q (q (w 0x28cc535833f0aca 0x27f40b589db0cce 0x14923f3c019142e 0x17cc43b850b0aa2) (w 0x1a24361860d0c92 0x18cc37086650cfe 0x23040cf83ab06f6 0xa043f3849f095a)) (q (w 0x27f451481ff0b5a 0x28cc19f8a6b13b6 0x242c2b2816b0cce 0x17ce00c80ff0aee) (w 0x2dc421383c30889 0x1d5c39687810fe2 0x1b943aa811d0ea2 0x289c49485ad0dd2))) (q (q (w 0x276c0358a171382 0x16bc2b485730aca 0x3fc4fe8b750be6 0x199c519833f14d6) (w 0x82a2d7c01902d6 0x28840dc85f383ce 0x2f0434286a90592 0x3b41f589ed1216)) (q (w 0x1fbc08e8425175a 0x20dc418875b0f06 0x190a3aac06b0b6e 0x24c376873f10d2) (w 0xd40f381e10cd6 0x225c0ae871705a6 0x4743a887630e5a 0x239a01ac36701da)))) (q (q (q (w 0x1d8e4f6864381aa 0x192443b85510aae 0x1b8433286c30c1a 0x67c1d5837b0c66) (w 0x230415480351216 0x1d5424f84ad0942 0xcfc2d782e91306 0x3fc3338a3314d6)) (q (w 0x28a40ff89db00d6 0x5ac00c89fd142e 0x1b1c22d8876806b 0x1bdc37a8a930c9a) (w 0x24a41a9835f06c6 0x2fa07fc9c1144e 0x1bdc33282590746 0x1ebc42789b50c7a))) (q (q (w 0x15d407f82d70b5f 0x30ec48580ed0ad6 0x15c03288c1099e 0x1dd414f833b046a) (w 0x199e0f38a290aca 0x214c3c18b890415 0x19dc3458755936a 0xdfc37b86f50c7a)) (q (w 0x28a435287750676 0x28d42ff8a2103ce 0x1f9e4fe8b750aca 0x3fc3f5cae305ad) (w 0x242c076856b0aea 0x1dd411a86670fce 0x28840f38a290d4a 0x2dd42b28a350bfe))))) (q (q (q (q (w 0x1b0c43b40ff93fa 0xdec31980850dc2 0x28a45198a6b0756 0x1bfc042c19f0552) (w 0x2f404e809f0662 0xaa4267819f017e 0x28a402b80651182 0x1c6c06c89ec8ad7)) (q (w 0x38c07380f1182a 0x17ba2bac9c11252 0x1c941fe81c30f7e 0x79c2e480e701e2) (w 0xb5c3ea8b708ccf 0x1d5c51f872d0f02 0x15d45b987530ea2 0x289c49487fb088a))) (q (q (w 0x6e40be45759382 0x1b8416484f10c42 0x5f6344869109aa 0x2a0c3968b8709e1) (w 0x38c08e87530ea2 0x21dc201817d0a2a 0xf2c06a88e70a86 0x2ea44f6857508b6)) (q (w 0x2dd42b485730dd2 0x15942bb890b067e 0x11143f2866682fb 0x1e4c16845698ff6) (w 0x26d4429884b0f66 0x15ce0f386e90dca 0x15d6154819f0755 0x1b8451086210ae5)))) (q (q (q (w 0xcfc0be867f0d52 0x2dd437f8a3314d6 0x242c2b580ff13fa 0x6450b80ff0aee) (w 0x17ba07fc03502d6 0x79c2e489b50902 0xacc1b187a682fb 0x3b456982d70562)) (q (w 0x230426785af0ad7 0x15c02f805900ca 0x8d44e08a271252 0x28a43ba81e7053e) (w 0x1bd433b82c88ae7 0x82c15583530372 0x1ecc3c18ad305ae 0xd4c3f545af81da))) (q (q (w 0x214c4da863d0dee 0xcec07685730b5e 0x79c51486a50eea 0x1d522b9c5ff1442) (w 0x18f433b868b00ca 0x30ec37b86f51182 0x79c2b9890b06fe 0x1dd4510833b053e)) (q (w 0x15ce3528a290bfe 0x6f4104823d0bad 0x1ecc3c18a3f0ad6 0x1ffa2b5c8531096) (w 0x138435a81270a5e 0x1c643c88a330566 0xff433287e30c62 0x26d42f7817d0c7a)))))) (q (q (q (q (q (w 0x270451389290ad6 0x49e0f385c908b6 0x230415485ff1442 0x106402f805900ca) (w 0xfe401f452f8982 0xa040e181270122 0x21443c1820d0416 0x79c076817d10a6)) (q (w 0x19140de8ace8123 0x26d410582b106c6 0x2a843c08ad305ae 0x3b43a887570e5a) (w 0x288408e809103ce 0x3b4260852f0bfe 0x16942d0890b10ee 0xba44c185730b36))) (q (q (w 0x285c5138929146a 0x10640b5801913fa 0x3022048c0ff006a 0xb22093c51909c6) (w 0x19fc34286e10876 0x14fc43b84030a16 0x1bfc519833f0aa2 0x1a7c271851917a2)) (q (w 0x1fa41fe43f983fe 0x2a845b9817d0bde 0x172441b882f0eb6 0x212c2f7443b83ce) (w 0x172460183fd11da 0x49640581250fd2 0x242c0cf8085017d 0x24a423a817d0ad6)))) (q (q (q (w 0xcfc15489c1144e 0x2160f385c91466 0x21409280cf0e49 0x28840f3843b0b6e) (w 0x2164f686ff0bfe 0x2704513892907f2 0x3fc5ba8419142e 0x17c02b809113fa)) (q (w 0x2304267816b00b2 0xfe601a801900ca 0x14be07183eb0a19 0x15ae08e8a4f0e2d) (w 0x143416780e31216 0x154429f88770806 0x28840f386ff1466 0x138c28c8bd1024e))) (q (q (w 0x15ae076856a859f 0x1ed433982b10255 0x15a4425884f0d72 0xff425585ef126e) (w 0x155c43b8475024a 0x1fa4473875f0a86 0x3645b780d5000a 0x24a408e8441019e)) (q (w 0x15ac2e489c1144e 0x3c4528412583ce 0x1b9c0de8b7905ae 0x1e044da820b0c82) (w 0x1d443ab872d1542 0x289c49485b7024a 0x1102092c1e71382 0x49441b843b0eb6))))) (q (q (q (q (w 0x1bfc51985ff1442 0x270449482cf13da 0x2dd41fc841913fa 0xd40b58019142e) (w 0x222095c09101fe 0x126433280b90c66 0x2e9429f85ab092e 0x1bfc51985510aaa)) (q (w 0x16b4271851917a2 0x133c15486e313fa 0x27045138929010a 0x4ac5ba8419142e) (w 0x17c02b809101fe 0x2304267816b00b2 0x21601a801900ca 0xb3e25a84c110ed))) (q (q (w 0x15441fcc6ff1465 0x20dc21f843a8957 0x18c4370868b024a 0x1bfc5198a6b067e) (w 0x242c5d284ab13da 0x17fc51081e70ad6 0x285c4e08929010a 0x3fc0958b750832)) (q (w 0x644fe816b006a 0x154c5e740358122 0x113c03d80ba810b 0x150402a809f097a) (w 0x2c4451480850aa6 0x11a405d40558552 0x52c29b81650ab2 0x1b3c2818bd300f6)))) (q (q (q (w 0x24619e8a170b5a 0x26404885dd1465 0x26602a82a90d52 0x24433a86850591) (w 0xb141bd4091867a 0x6e40488a330756 0x28a404c8a21094e 0x27b41e282a9067a)) (q (w 0x15650b89db00aa 0x132405d81670295 0x1ac02a8ba50106 0x156154833d13b6) (w 0xaa402a84cf1799 0x242c5ba88c11622 0x61c0c988e7133a 0xd40bc818d032a))) (q (q (w 0xf9a00cc01913fa 0x2401ac4f308d6 0x24636286e080ab 0x2df4552827b16c5) (w 0x18cc3704099828a 0x43a07fc2331556 0x496287850b00a2 0x10d2095c5f5178d)) (q (w 0x2c1f34167801e 0xb16279846b02d7 0x2d7221ac7b310a5 0x1c743bd443b871a) (w 0x12ae3bf839a887f 0x140e5188011175d 0x2c4a2acc54310b1 0x1e642f7456986b6)))))))) (q (q (q (q (q (q (q (w 0x4722b9c5c903ce 0x16be10685ab95ca 0x28c22fac29f104d 0x199e30d861f0de2) (w 0x1bda339c1451479 0xfac28a471d8caa 0x17523afc0e30eab 0xaa445f477f947e)) (q (w 0x100c20381468f27 0xb245b3814a828f 0x1efe2718bd08f33 0x2ec23eac2b90591) (w 0x18742e647e78502 0xf6426184308b9b 0xc5442644c380de 0x1b3629a86cc8fff))) (q (q (w 0x101e203810d0a19 0x1bca40ec4eb0775 0x27405d48278c9e 0x3b447f48318532) (w 0x10063f484009097 0x1752426c3ef17f5 0x214e1e188518c46 0xb4a43fcbd5134d)) (q (w 0xb52441c0ed06b6 0x1c8c4d6889783da 0x17a24aac78d0f12 0x191223dc47b08ee) (w 0x8405d49a990c2 0x166c28549b1817a 0x294612181ca949f 0x104a535c0ed15e5)))) (q (q (q (w 0x112c2ae4a798926 0x84044455d8ac6 0x1712010c0bb017a 0x29fe2cb85638966) (w 0x2a3624c80490151 0x2bd220bc491082d 0x18ac0ed4acf8d4e 0x4a256bc6e104aa)) (q (w 0x108a56dc6a30c8e 0x18ac5444add878a 0x2b8e07d8a3a95c3 0x1f5e38a87d707a5) (w 0x28e2572c081017d 0x10c05c4aef9656 0x14140d78a8d0222 0x127c332450582c6))) (q (q (w 0x2bce1f88500951b 0x17a2589c24317dd 0x17ba595c50114fa 0x2a8458b4b3b94fa) (w 0x9bc0fd4b179492 0x2de40f589ca84df 0x17124e5c2d705a6 0x2d5e28d8b3f8996)) (q (w 0x21ea5b5c0f509fd 0xec45b54b6d8e5a 0x193c37b4b6f8766 0x2dce177893496e3) (w 0x29245bfc87b0d5d 0xecc1d88a62970b 0x1d06351874094c7 0x26ba59ec6a31679))))) (q (q (q (q (w 0x2a0c1e64b898e1e 0x1bda5c7cbd51717 0x2e5e3268b958b2a 0x298e531881317a9) (w 0x2e86008800b0759 0x2e964de84690972 0x4e259ac6951669 0x1aba185c30b067a)) (q (w 0x28fc1e64ba9900a 0x2eae32985f6879b 0x2e6a543c6a9150d 0x27225d7c3b50762) (w 0x2daa570c70315c2 0xf6c2794bb5970a 0x2ed65da89aa976f 0x21ec5508baf16e5))) (q (q (w 0x30845b94baf8d5e 0x2f0635788850fe6 0x1bda5e3c5990ded 0x1b825e6c64d0b4e) (w 0x1a543608bcf8686 0x19340054bd78c6e 0x2c36586884697b3 0x2efa5eec4bb0b89)) (q (w 0x1fe43d54bdf855a 0x2f9623584f297c7 0x17a25f6c64d0ded 0x29245b74bf18c7a) (w 0x2f7a5f9cbd5101a 0x6842e24bf586ce 0x142c028850e97ef 0x301629b813a9807)))) (q (q (q (w 0x2eda603c0670239 0x102c28a4bb78d36 0x304638189c89813 0x1bdc544865d0755) (w 0x26635280988cbb 0x304e33f86891805 0x2d5a60bc5931515 0x145c5da4c1b8b22)) (q (w 0x1c2c2a389c4976b 0x307c5c789a6983f 0x2e2c5da887e971f 0x2e2e4b783b30762) (w 0x26da5d2c00f1749 0x2f044d18baf024e 0x2dbc4d58b8f1312 0x21ec5418a4910fe))) (q (q (w 0x25bc2dd86af10fa 0x268e0078ba0824f 0x2e92048c62b0121 0x26de23484b9137a) (w 0x13ec4d588411345 0x15144db85c50aca 0x2a0c524887f0a72 0x49c357887d10f6)) (q (w 0x2e2c1d989bd0762 0x21fe4de89a2824f 0x2eda4d1c2710cc9 0x36c4a949b789ce) (w 0x2e2e2a489a7024e 0x234c09380d312a5 0x123437b41279716 0x16645fb4b8b8916)))))) (q (q (q (q (q (w 0x2e862748c02971f 0xb0a093c1271381 0x1b0459a431f863e 0x2ebe04180be974b) (w 0x2ed6360834b1669 0xcfc570801916e5 0x36c4a9869917e6 0x26bc4b78709138a)) (q (w 0x2e224b7c9c1024e 0x2622570c9c1024e 0x20524b7cae112de 0x15944d584fb0efe) (w 0x193457a86f70d4a 0x18cc4d9887f147a 0x2cd42a8853f0c42 0x26f41d886c11512))) (q (q (w 0x1a5c1da83af0766 0x26bc4b789a71822 0x234a3bfc9c1024e 0xcfc1a2895301a6) (w 0x1c244c489c50efe 0x1c3c4e08127135e 0x49e4e08127135e 0x142a3bfc1ff0c19)) (q (w 0x2e2c332487f8826 0x26ce274850e92df 0xecc1d88b8509fd 0x2dce134864495c3) (w 0x1bc25c4c6a71831 0x16540974bc18b22 0x1a9c1c582e6825f 0x2fde037843097e7)))) (q (q (q (w 0x20d2608ca5905a9 0x27ac007800b0022 0x26e61c289b89833 0xa641198abb15a2) (w 0x103c40e4c1f8542 0x2076354850d0a1e 0x2a4a394c6ab0e51 0x2342610c36106ca)) (q (w 0x9a40f74c258696 0x2eca0f7c5e90bde 0xc4409c4c278346 0x12cc25f800e8623) (w 0x2b3e1c18ace9857 0x3d4616ca5905a5 0x293a617ca490e5a 0x178a527c6a509d2))) (q (q (w 0xf427f4c378c72 0x21ec3d98a4905aa 0xffa61ec0fd110e 0x6d418f4c3f88ee) (w 0x29f4280431f8362 0x17ba53ec3f116aa 0xfc45224b299652 0x6cc08f4c4180d6)) (q (w 0x1bf4494411f8362 0x1efe28c87be9887 0x1474622c7091241 0x31261e285d8988f) (w 0x2482625c70b1251 0x159437b4c4d8e06 0x56e0ad811e989f 0x222c008800b0f91))))) (q (q (q (q (w 0x10a42a5853b0b2a 0x24b4490892b0d4e 0x249c382870f0e16 0x2692096c12d1252) (w 0x2dfa628c6a50b22 0x213c2f54b7f8e5a 0x2db416a4c538f5e 0x6d40d98c558d5e)) (q (w 0x3c00887c898af 0x35446447c98016 0x151c48e4c598a9e 0xbbc4884c5998b2) (w 0x1abc4438783023e 0x2af655e84fc98b7 0x313262bc0f518ad 0x2eda626c92918b2))) (q (q (w 0x244262ec4e30a32 0xcfc1778b350032 0x3164490870f122e 0x313449686c11252) (w 0x248407a8c549243 0x6cc09689151252 0x1a8c57a4921836a 0x313a62cc647189b)) (q (w 0x21e43be4c5f8c7a 0x2484625892a90f3 0x248417789169243 0x248462d891698c3) (w 0x17fc48d4c5b9252 0x315c48a4c5b98b6 0x24a2096c929025a 0x1e741484c638d5e)))) (q (q (q (w 0x19424083fd0fd2 0x2a6461a85eb0bde 0x221c43d87831542 0x6dc00181b318c6) (w 0x2484096821f0432 0x316c4928c611222 0x24a4630891102b6 0x175c31183d08007)) (q (w 0x6dc0d880010bb2 0xc18f89128003 0x248c6238bb6825b 0x28fc48e87d90002) (w 0x6d40db87f909aa 0x87c10c81191236 0x82c0328a99023e 0x24a435788870f06))) (q (q (w 0xbb448881b10366 0x63d2812d122e 0x448a8c571251 0x6d436882c28003) (w 0x400189130362 0x21f463140018f4a 0xc48980db0002 0xc06d89128003)) (q (w 0x34c2aa88c88233 0x46448e80031226 0x600081199256 0x1f2208fc64f16b5) (w 0xd1459a412d924e 0x6c6625811882b7 0x104a0d9cc430231 0x293c5d086f10c8e))))))) (q (q (q (q (q (w 0x2104262812d0d8e 0x16445ab86a50b8a 0x2472096c001123e 0x247c096851701b6) (w 0x244c0d9892d0002 0x24a408c8c450006 0x23240d48c448003 0xc489892901a6)) (q (w 0x6c448b81190002 0xe1da85ca8003 0x305a08cc3b508b1 0xaa461d412d8a36) (w 0x24634a80908363 0x2e8a02ac69f00a9 0x1a9c21441b38d2e 0x3fe34c80fe836b))) (q (q (w 0x14120dbc19b137d 0x139c02a42198b7a 0x6de1a281b680ab 0x2e9a10fc5c91569) (w 0x59a18fc00101a2 0x2ee44b641678022 0xf361e6821e876b 0x1bc21feca831581)) (q (w 0x19dc33a86530b2a 0x30401c87a68853 0x824161826105f2 0x1e0c3978ab105aa) (w 0x40f382ad0f66 0x82411c82c285f3 0xab43c1872f05f2 0x10fc104423983ce)))) (q (q (q (w 0x26d40f38be904d6 0xe4060872285f3 0x1cb42ec82d5003a 0xab43be877b147e) (w 0x7042e482cb024e 0x8e221fc00103ce 0x8e61658127002a 0xf4435a84db0ff9)) (q (w 0x10742308c0b0e46 0x17642eb888d002e 0x8240198239108e 0x1f7442a843f0416) (w 0xb2c093878d0e3e 0x17240f385ef02fa 0x184c0e082ad05f2 0x1ff217cc001136a))) (q (q (w 0x1ff221fc6bd09c2 0x1f6c35b83d1126e 0x423087fb17de 0x1c5426c891888b3) (w 0x116435e843f0ffa 0x1074230823d05f2 0x8e442385d90bae 0x184c0be82cb024e)) (q (w 0x82c0198209136a 0x42e481e70bde 0x10fe431864485f3 0x82a22ccaaf09e1) (w 0x1f5a26cc1e900b2 0x153c46844e18002 0x16f64c9850581aa 0x172e3968a491821))))) (w 0x1b4626f80e909fd 0x7a787e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35),(1,222108194734179),(2,14794586003383372529668),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(12,1026920227353051177),(16,515044718053547161499015979150),(26,73752887684684622807498884),(28,1612345298024325127),(31,129659876868988179732037639),(42,8412688192242479177875),(59,66522601144328),(63,7637744768021773295756),(66,117111814070392),(71,3189150858733221330172583010611119795462086660),(72,139103590383803),(76,77078356106898279945904287),(83,113260906021007),(97,307042075775525141743355133986),(100,968371787091099795),(114,3088743),(117,1148557009039663285),(127,9335178529859219923118),(140,224307217989731),(143,9408979019704940634301),(144,9076870067985174544455),(146,609133602681357536392912289938),(147,1491011),(148,9408947493957793226929),(149,983009019136208714960434626591),(150,1013428127148531847),(151,1148557009711014095),(161,2941049),(162,140204712566957),(163,70730204196258027646017668),(168,544965793629331464),(171,515043811359123902082040602744),(173,1139548160047718557),(179,8634058124478226407589),(181,70730573144651400432124101),(190,13208332683068297371689),(216,1148524020469325969),(217,9408979005409410383992),(218,9408979016955356176565),(219,626468389160148870803238396049),(229,10773132750418941878276),(230,10773348927599370608644),(247,886453927976544622506294968326),(248,10847144907794660253702),(249,10847144912193109417990),(268,37056632180424777868648959363538632844),(271,13134545706772720951337),(273,140203236507838),(275,2555846072693576652367855465283614),(284,71951726636971100703095590799884451849),(285,1148557009576632508),(291,77078097798422107753013405),(292,126034501461787381667758092),(305,13208945173718607781929),(311,1035925232349929606),(321,122105418783587037975224354),(330,1053948428160475281),(346,14351828127814722674706),(354,4949487368146208612756414021615816),(355,12101519016052702380037),(359,119860794826872),(364,2576138397605860767789380566040598),(380,59488956659663841706005026728650768388),(384,1477224663142154281),(387,195720251220004),(389,8043649714781443809426),(390,1130533811484336284),(392,981889732597473426),(399,222655534047238),(404,37783433323428588294578205),(408,1053948428361834670),(409,1053948428361777309),(423,10920927384338228887560),(424,1135011022027219100),(436,12101501004952929615880),(445,1053948428495978655),(449,1148546560659218604),(470,80273342496835),(474,7932964725840985636894),(475,108311694327940),(476,109411205955716),(477,116008275722372),(478,124804368744580),(486,4464575992129231691817),(488,11953868503918762827780),(489,11953940561512800755716),(490,11953940565911115702276),(498,954875284611965060),(499,1026932878649892996),(500,1026937276964839556),(508,138546988908641),(510,1878056575655624777),(511,12027736546106405347334),(512,15053002578593220976646),(514,981902380337037398),(515,8191327264457543311495),(520,963883583378350214),(521,1035941177416278150),(522,1035945575462789254),(523,1035950524204638342),(532,1148552610657870031),(538,2941239),(540,9076798001594171441302),(541,9408947485157740609695),(543,1783494729120989230),(544,1261038134985228295),(546,15053020595190753755202),(548,112709740839044),(551,113809252466820),(554,120406322233476),(556,3136315831685432770568),(562,11953868506667541897220),(563,126035128835749417312296977),(573,1612345298024800335),(574,1333088032240238597),(594,125354795368533),(595,31133566403654604560826376),(596,9371972920119111884869),(597,10957658747848140128288),(609,7969916788280344584325),(620,1333122117302255623),(624,247610980104290664207699984388),(641,1144034165945630846),(642,1139534413668458560),(646,999917878962077846),(649,1013428127551529110),(662,623995532539951399431013286044),(663,999917878961037335),(684,9334980354983343661120),(686,138553499222172),(687,1333157301674344456),(689,8302034751047723458720),(692,2398324448454615752712),(693,4685720713594600153096),(697,31133566412661804285370376),(698,869299194304913553),(707,186923084324932),(725,163279624388616),(727,1771072099553707737096),(729,8634103167071704154212),(734,1139516265284149312),(741,15237433991081509568534),(742,15436906723),(750,139102046625912),(758,14462598659849064669190),(761,10920936392636995239944),(762,128655813984433),(788,1639378441399271468),(797,1135037413527748780),(801,10469965909),(802,1648386740299874350),(812,1144045712428351662),(814,631425893596645578697015263392),(819,135255702618238),(825,9408979016953410085045),(863,14610388828108989612090),(869,74357940935341590908985522),(870,139654890217658),(872,188022327394323),(876,11437373174605322436639),(891,140203706269886),(892,8486322015906839584791),(906,14351864145614343290884),(907,1396185707164516383),(908,14499438098204019703812),(909,14647012050793696116740),(910,1148544913472209071),(911,14352044302795457003554),(912,544994935318421572),(913,14942159955973048942596),(914,15089733908562725355524),(915,1878060425020088388),(916,75566866777478066511241399),(917,31133308234815862091358230),(918,3383607),(919,3547445),(920,1860016886029533206),(921,14499618255385133416482),(923,3539065),(925,2302073),(926,7822288786995836600404),(927,3318031),(928,1148555359436914878),(929,3481873),(930,3547409),(931,3252501),(933,9298163434072474353694),(934,1333121018260430853),(935,139651466641510),(938,9076798001593969721415),(940,3514649),(941,3547417),(942,139646030585921),(943,9076798001593969074199),(944,1265555480655724552),(945,14228357240),(946,3514655),(947,3547423),(950,3252517),(951,3285285),(953,3350821),(954,9408947491757964665004),(959,126459139653673),(960,3481897),(961,3547433),(962,14757656497436332810258),(963,14905230450026009223186),(964,14610298719827390726178),(965,207993875794582049011930284036),(966,14905446625006743552034),(967,15089914065743839068194),(968,14499618272979467206722),(969,129205569724432),(972,4949472500775113761823840770695322),(974,3350833),(975,14794766178158820032578),(976,14942340130748496445506),(977,15237560095721782919194),(978,3416373),(979,1540287703248609299),(980,62870636653085369849487502),(982,3137847),(985,3547447),(986,15385134048311459332122),(990,3350845),(991,968391031363379333),(993,138551954997350),(994,9408979022450968223932),(1001,3547457),(1002,1098981675722252452),(1005,3252549),(1008,1603340847884836932),(1010,3252551),(1011,62871558931740610098405425),(1013,2287643984012358369288),(1015,3449161),(1016,3481929),(1017,3514697),(1019,38884340957047103400135936313234882695),(1020,1878068121400131634),(1021,14610298737421724516418),(1023,1139548161053663293),(1024,3187055),(1025,1144019866589339712),(1026,3088713),(1031,3514711),(1032,544994935452770340),(1033,2810197),(1036,2810167),(1038,8523395679932774531204),(1039,80273342496875),(1040,756685010740740136),(1041,1026900988382969956),(1043,1148555360443285679),(1045,900800198816596040),(1048,7674633752569565028492),(1049,3514721),(1050,954843394345042004),(1052,864771401797632064),(1053,1134987379439861884),(1055,10920927384338698674214),(1056,1013428677844263072),(1057,71937838568131166416920721),(1058,108211478892374323542409238),(1060,2941225),(1061,963857187447693335),(1062,13208332681420103868489),(1063,3481959),(1064,13134644785966536564804),(1065,13134644785966536564809),(1067,1143994578694602878),(1068,981897982156210240),(1071,963850593599782998),(1074,819735405523927094),(1075,1035908187637710950),(1078,1008886589873487968),(1079,1860053722890649650),(1080,810728206269186100),(1081,657604719426961424),(1082,15385039458423552778281),(1083,119860593524856),(1084,1337628469735735332),(1087,4990042282019735149658621567631494),(1088,1013431976446255264),(1089,1396151622304153631),(1092,11437373174605322534943),(1093,9408893443614701092999),(1094,484578873986762150476164635482004518109218),(1096,3416445),(1097,8486403092793753395252),(1098,74357239914028594649227462),(1099,11437445226701466550279),(1100,631425893670432554441829171358),(1101,8302007728900270194847),(1112,139654889152577),(1113,109960826789897),(1130,767596575768723276228574240801),(1142,1878056575655616589),(1148,711649014467035166),(1149,138551350992993),(1179,2150145892881844370974053398265860),(1194,3456759802610970293228846808983953707645419524),(1207,9408911464059450671280),(1208,139646366318689),(1215,106115019661366),(1221,17614360195764927671581866039235985412),(1233,1071986467646464175),(1234,1148557009710989502),(1236,1765480330611507246),(1238,14647012062339642089476),(1240,7674638256168252850309),(1241,9076798003793396162710),(1242,13208364209366676987945),(1243,1031443076219478163),(1244,77078245219249011094184093),(1245,623997346740324037168890609694),(1249,80273342496888),(1251,1148555360442638431),(1253,421967749342159460831587756573731900669956),(1308,12618036868861838114889),(1309,1540282755446382614),(1310,1148546560793501868),(1311,3416421),(1312,1860038328989564950),(1313,3468379737510031573000),(1314,436896997308620808),(1315,9408812373322977894598),(1316,3383639),(1317,1544774809060671496),(1318,108210298300744259275636758),(1319,1148538315999994054),(1320,10773389459995748507652),(1321,140203706269907),(1322,2810137),(1323,28412966863747914834034705),(1324,1540282755446104086),(1325,1396149973036736534),(1326,11437373172956055117855),(1327,9408839395470833500310),(1328,6936696435076882391180),(1329,391859901322158111),(1330,9002984002601856082053),(1331,1067452076055625780),(1332,1067469668241670228),(1333,1396151622304055327),(1334,9297884160865784561694),(1335,1612349146651205702),(1336,725145517147291678),(1337,9408695258289840373902),(1338,544961945942671368),(1339,534844504167757660019835174942),(1340,1076486768202145926),(1341,9408965512753074151583),(1342,31133566520765789206003734),(1343,8302007724501753921695),(1344,1603336998251692068),(1345,3416405),(1346,864746108868886568),(1347,8523368657784919367830),(1348,1148557009576886460),(1349,8191327264457543114887),(1350,130857722839121),(1351,139104060145843),(1352,139104663273524),(1353,2150158270771006118241827568320546),(1354,3088693),(1355,9408852893621573304462),(1357,1144020420103487504),(1358,1053947328648847525),(1359,195720251220036),(1360,3383655),(1361,1144045712428294318),(1362,1148557009711120606),(1363,2150158270771006118228631549427716),(1364,1396170314471628838),(1365,1139539361270243502),(1366,1387141674270367780),(1368,1396149973036736550),(1369,62871706505693199774892168),(1371,76473634987712128990462130),(1372,8412616123095850721344),(1373,140204578291884),(1374,28412966863738020437475350),(1375,3468379737511575330854),(1376,1531279404348096585),(1377,12080873557),(1378,67102393593621030745907350),(1379,1261030437799772177),(1380,74357940935341591244529842),(1381,1477220814650114089),(1382,8412616116498780954676),(1383,9408979019155184738476),(1384,1053946228801650845),(1385,1396146124410372127),(1386,109961632456776),(1387,76473782561643824523026564),(1388,900812295524917382),(1389,1148546563343655089),(1390,12101519022649973981192),(1391,1396149973036613663),(1392,66526292500502),(1393,12617996332616766644255),(1394,62870636653085369849487496),(1395,26297162157928486757777430),(1396,9408965512754617655479),(1397,1540314091997552710),(1398,963849490866184201),(1399,886468435086361993005006110758),(1400,9224227824150620070042),(1401,12618036868861838041110),(1402,1148557009711120574),(1403,1396220891536605206),(1404,819741999438938135),(1405,103374594950228148538884118),(1406,1261048030589878294),(1407,180871810433032),(1408,7674624745369370738828),(1409,963880277191761929),(1410,10920927395334150496294),(1411,9371909852130196578344),(1412,1697908742404227094),(1413,9076811516241478590614),(1414,1607811458002108452),(1415,1098997070764351684),(1416,968373436358566035),(1417,37480722203628425615786021),(1418,1333105625097642022),(1419,15237506057473788264470),(1420,100066027806774),(1421,62870636662092569238446216),(1422,17613853160286055090968586459025743899),(1423,972895730301067411),(1424,968374535333118072),(1425,9408965501208202059959),(1426,869298644079460476),(1427,9408965512753745215647),(1428,31133455808773400576704534),(1429,33249260510085932839911446),(1430,102265051635858),(1431,75564874335441879278280861),(1432,819750800968704151),(1433,105014636109975),(1434,139105000005820),(1435,1135023662853726292),(1436,9408911461310067622054),(1437,1544791303614152742),(1438,140204511650014),(1439,1013431976446206112),(1440,9408852906269715513494),(1441,12101424440460393652241),(1442,1144014369299832886),(1443,1148552611127369911),(1444,67102393539577835217404049),(1445,62871559003799854343397511),(1446,1612349146651205670),(1447,9408852906269715611798),(1448,9408965512753543241791),(1449,1612345298226036774),(1450,13208332683068834390054),(1451,1013431976379097248),(1452,1148557009576493229),(1453,1139539361538744494),(1454,1148553159809417388),(1455,9297978755151536250903),(1456,9261364533069014925476),(1457,77078097852481245260644511),(1458,9298185943824139460677),(1459,125355601207437),(1460,7121280982050014674960),(1461,1540278906820018231),(1462,3088695),(1463,188022327369783),(1464,140202632265903),(1465,1648386740299874343),(1466,106115019767862),(1467,1396149973036482579),(1468,170428463505427),(1469,3088681),(1470,1148557008100319422),(1471,2547833),(1472,869299739899117598),(1473,9408843898520101027960),(1474,2809977),(1475,1396161518378606614),(1476,1148557008100057247),(1477,140201759989950),(1478,1148557007630377119),(1479,9408852906269245431953),(1480,887303695062114436),(1481,1261038134381240328),(1482,1148548761964372158),(1483,140202833731774),(1484,1026932878649893029),(1485,13208332681418425950249),(1486,13208332683067693391913),(1487,9408812373322977894601),(1488,9076798003793396162695),(1490,140204712960188),(1492,2695289),(1493,77078097838972647616594086),(1494,12101519022650443767849),(1495,62871706577752443885592712),(1496,62871559003799854209179781),(1497,9408708775685859311775),(1498,1148557008569802909),(1501,869283249304879120),(1502,76774722469722402436710526),(1503,1396149973036711967),(1504,9408965512754617917655),(1505,117268165960611931365933084),(1506,56825417196149820817006732),(1507,1148548761964232863),(1508,869298093987987519),(1509,2028404384168011847711556643110916),(1510,140201625632927),(1511,9335178535360133603501),(1512,7969952822025367494789),(1513,968361341193584760),(1514,22817710147),(1515,1148557008569901229),(1516,9408915966560304726149),(1517,477899565551468924287477792798),(1518,8302034751047723122833),(1519,1396149973036736543),(1520,9002875902464957415588),(1521,1400686560898859058),(1522,1098997070630109389),(1523,105563585945664),(1524,1612345298225864751),(1525,9408708775685859303581),(1526,140202632405182),(1527,37480722203628425615786028),(1528,1612420065151172678),(1529,9408663734191356371094),(1530,1396185707164639263),(1531,65289669010057028514750597),(1532,100617461194816),(1533,13208332681420103868486),(1534,262462633281657466569179283472),(1535,1603340847750127621),(1536,12433582936723997425730),(1537,9076798002144061571207),(1538,102265185853586),(1539,1261048029985816593),(1540,74357129229057803783684231),(1541,1639378441399271473),(1542,25390246441303525124358150),(1543,1144053407868239900),(1545,1130525566757953671),(1546,9076798001594171465878),(1548,981901280825409620),(1549,1148541614467653792),(1550,869298644079050780),(1551,77077654891907955962388625),(1552,21103644591356310488466181658901839906),(1553,1098981675318534181),(1554,9334917296341484306460),(1555,9408852893623519674527),(1556,11216408561937858002960),(1557,8634089656273023344775),(1558,103374594981762692249214998),(1559,1860038328989499447),(1560,1612345296145506342),(1561,1396146124343336982),(1563,73752924623204367514050724),(1564,1878069770868924493),(1566,13909236889828251287559),(1567,12027736547755672788998),(1568,3800466176181677662239),(1572,13134536697925339783204),(1574,1148557009174192318),(1575,140203706007647),(1576,1148557008301646014),(1577,1400679964164767782),(1578,544965794837348374),(1580,140204712976574),(1582,125908511531209),(1583,140200484135007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755598,get4 s2755598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa3e4ca551475 0x99413087d79552 0xac2f083e684cb 0xfc42f443e797ca) (w 0x28144da893e8bd3 0x17242f447d992f2 0x1ff636087408fbb 0x1a4a2d9ca150b65)) (q (w 0x244636088c98d4e 0x4bc29d854b0b65 0x245607484fc9227 0x3b43578b6d05a5) (w 0x3a41fb8aa6922f 0x24660008a3b09f6 0x246e3c888250b09 0x145248ec3f109fd))) (q (q (w 0x13c248fc6a509d2 0xacc16a492189c2 0x8dc0e6492381f2 0x36c0678bca924b) (w 0x834105823701b2 0x21ea493c00100d6 0x3d4494c6af0b96 0x24b65c28a3a9257)) (q (w 0x28024dfc6fd0a05 0x243a2bbc5770ae2 0x15de2bb88ff0ade 0x28da52ac6fd121d) (w 0x283a54cc7090e06 0x90c3144aa78dfa 0x2aa633685d90baa 0x3c005801110e5)))) (q (q (q (w 0x164428a4aaf917e 0xdfc5934ab58d4a 0x13c029850c96db 0x10c023850c9747) (w 0xd9c07d82d6974f 0x2ee61ee8bf6976f 0x13f25e5c1a102dd 0xffa5fbc0ef0af6)) (q (w 0x3643928c118fd2 0x33c08e8033182f 0xf460b4c358002 0x30d40a782d716f2) (w 0x1ecc3ad8a4916d6 0x1abc496888710f6 0x305e00080ef09ae 0x42bc857f1525))) (q (q (w 0x3bc0c2811c986b 0x23e000808e9877 0x262a58ec0011639 0x4446498b8002) (w 0x1c560008714911b 0x1c62002c0010009 0x449b47198002 0x1c960008724926f)) (q (w 0x1c8a38dc0010e35 0x43c647238002 0x1e3e000878e8f1b 0x1c7a3c4c0010f11) (w 0x4399471f8002 0x2a4e0008a928e67 0x2ff2141c0010505 0x40954bfd8002))))) (q (q (q (q (w 0x1e2e000878a8257 0x30a606c0011819 0x411340c38002 0x26b600089ac844f) (w 0x272a4aac00112a9 0x461049cb8002 0x308629885a88003 0x310e391877903e1)) (q (w 0x218a622c7230f19 0x70449e48638e36 0x3c4364c4793ea 0x312e50480110016) (w 0xeaa62bc7250889 0x19bc2f54c5b834a 0x318e55082d518c3 0x3196443887b0f66))) (q (q (w 0x143a633c0e51369 0x31a627586ad020a 0x231a08fc11f15e9 0x2362635c1830312) (w 0x1432636c0db01a6 0xeaa40ec81d0826 0x1fea127c257049e 0x482637c56d0ace)) (q (w 0x3d4169412183be 0x1bf45164c71855a 0x31d60ef85f698e7 0x1b8263bc4ad0f25) (w 0x31e630c861f0d2e 0x114c22687091895 0x83a63dca2908ae 0x8440fc4c7d8382)))) (q (q (q (w 0x187c34c86e098ff 0x2b8c4844c818c32 0x320e0f38ab095c7 0x1e4a56fc1e715bd) (w 0x4723c9c20d00ca 0x36c4b24c858306 0x27ec5718980990f 0x1a9435385650b32)) (q (w 0x186c30f86f30dee 0x32260f3892a95c7 0x1a9c2b289fb1302 0x251c37986f70d4a) (w 0x187c30d83a11452 0x32360f3820c9917 0x151c6408c8713d5 0x7041748964990f))) (q (q (w 0x28c46438c72991f 0x312a1d2c3a51916 0x28c41d28c918e06 0x113422984571916) (w 0x2c3658685d6874b 0x23921d2c3a51451 0x2c946404c8b81a6 0xe92592c22f145a)) (q (w 0x1a8c37943a5854a 0x324e07a85ca9903 0x251c03382a3117d 0x2392151c301084a) (w 0x239608e81890a92 0x17fc4ec852100ce 0x11342298457155e 0x1d6c27a80f50552)))))) (q (q (q (q (q (w 0x287c4c086af110e 0x251a64aca29074a 0x27640ef8211162a 0x1014354851b0bee) (w 0x1e0c30e8281192a 0xe9450f86af110e 0x114c22b8a290c36 0x644b24c95889a)) (q (w 0x8443c98946992f 0x3042108c28103be 0x17fc29147938e4a 0x325410885f70d52) (w 0x1abc44387830c3a 0x28a430d83a5143e 0x304663b89d88423 0x47426f81890f15))) (q (q (w 0x145c4fd80f516d6 0xf140f281c113d6 0x1d34565820d041e 0x2abc4a385b300ce) (w 0xa0415482a50bf2 0x26f422b8453089a 0x304450483a5143e 0xfac21589d90546)) (q (w 0x221c3c1875b0422 0x22143f9887b1492 0x84651489810d5e 0xa8e4f5854718e5) (w 0x16cc565842b878a 0x276415285f9128e 0x28c435788850fe6 0xe841d28a1f1902)))) (q (q (q (w 0x115c514861f0c36 0xfac2ff844d08a6 0x1c5a608c3a5143e 0x164c2fb890903be) (w 0x31ce30e861b0d52 0x31de1d285ff143d 0x29242b28a3b0545 0x3d451886af10f6)) (q (w 0x4740338aae8547 0x114c22681790356 0xa8c2e24c9588ae 0x221c3ad80f5192a) (w 0x287c64086630d5e 0x187c30d83a1074a 0x260463b89d91452 0x17dc5d18c7e8547))) (q (q (w 0xa8c20286a918e6 0x1ecc30e822f1822 0x28c44c086af110e 0xe841d28a1f1902) (w 0x115c514861f0c36 0x3244108844d08a6 0xe9450f8c811462 0x28a430f861b0742)) (q (w 0x846226845308ae 0x17dc17383eb15d5 0x323c10742a38d56 0x17e42ff85b31166) (w 0x287c14089470552 0x11342298457074a 0x1abc5bd82a50422 0x3e427e42119452))))) (q (q (q (q (w 0x1a4c34f89ea874b 0x187430f84d509ae 0x198e3878a0888af 0x266a575c7051461) (w 0x2baa5bdc2110e1e 0x2bae108899b0b22 0x282457587050ccd 0x844514899b16f6)) (q (w 0x3a462b46678d56 0x11e41e18a310af2 0x1445f984fb09fe 0x115c1808acb005e) (w 0x25941f58411056e 0x24240ef81c10bee 0x1d3461d820d041e 0x183c229861b00d6))) (q (q (w 0x251c14089bd0c3a 0x1d6c35585ff13b2 0x21ec52488870f06 0x27ec35788850fe6) (w 0x266c2fc8a150cce 0x2b02208c2111452 0x1c2c516445789ae 0xe3c2cc8a088c1f)) (q (w 0x1a8c64086f10e1e 0x186c30f87051462 0x28a4208899b0462 0x8be300822f0422) (w 0x2daa118c70f1451 0x1ecc07a8411970e 0x199e43d8a49110e 0xb5a575c7051451)))) (q (q (q (w 0x175a5bdcb5309f2 0x2f025c3c23f048a 0x2e8e30d861f0d4a 0x2112577c3f115dd) (w 0x2bba422c3fb01fa 0x15944fd898103ce 0x1bcc37b86a50d4e 0x266a5e0c61b0c3e)) (q (w 0x2c9a118c2110462 0x2422608c6a70716 0x1a9c2cc898106b6 0x187c1a986f30dee) (w 0x3ec3954c738c36 0x15942cc89811212 0x187c37986f70d4e 0x31de5d189fb0c36))) (q (q (w 0x1ecc5508c3105a1 0x79c357888710f6 0x8bc50f89811863 0x31fe108899b18e6) (w 0x27ac34d82db0d25 0x187c27d84d509ae 0x1bc42b28b850c3a 0x186c30f8c7f0d4e)) (q (w 0x2e8c4fd8c7707e2 0x18144ec822f143e 0x8c45048607128e 0x266c2a3860e85b7) (w 0x2dec644460f8422 0x221c3d981e716f7 0x28ea63bc87b1542 0x1bc4484856501de))))))) (q (q (q (q (q (q (w 0x31dc4c086a70716 0x187c30789eb15c6 0x27ec1178a1f0c36 0x8444cd8c731746) (w 0x251c357887b1492 0x115c4ec422f942a 0x2a0c30789eb0c16 0x27ec11786af10fa)) (q (w 0x28541188a091746 0x83a117ca2905b6 0x2bac4cd423180d6 0x8461178a310422) (w 0x8be5248aa115dd 0x191416dc78f10d5 0xb7e16f86f28c1f 0x1e3e41f88491699))) (q (q (w 0x1de241fca491239 0xb0a0f7c1ef0e46 0x13420948498382 0x5ec00e878a95c7) (w 0x4745d6842703ca 0x1fcc5bc8bdf05ae 0x221c44287b30eb6 0x260448486af01da)) (q (w 0xd4c1bc837f00d6 0x32044a38a1513b2 0x187c30085f90bfe 0x199424f8a29137a) (w 0x26f610886190c36 0x27aa577c3451915 0x2bbc63c8c7f81b6 0x2bbe5168b2512ca)))) (q (q (q (w 0xfc40338ba90849 0x2e8c26889fb117e 0x2bbc4ec849f18f6 0x28a44de8a1f0c16) (w 0x84430c861b0cca 0x187c3538ae895df 0xfc44fd461f8c36 0x134c0338ba3084a)) (q (w 0x127c229844d117e 0x3d464b444d93b2 0x64c105811d0382 0x133c50a88bf00ca) (w 0x2b7c48444538c0a 0x27645e0835306fe 0x1e0c5248aa108a6 0x221c43d87b30eb6))) (q (q (w 0x186c10886650d5e 0x251c0f38a290c32 0x287c30f898115de 0x2ea42264453937a) (w 0x114c50484cb09a2 0x186c33289bd143e 0x113651482110c32 0x113451887031451)) (q (w 0x1432229ca091336 0x27ec48485930a2e 0x239407180f501da 0x2eb44f588870eb6) (w 0x1fcc18083eb142a 0x127c51486af110a 0x134445f894700d6 0x84430c861b0cca))))) (q (q (q (q (w 0x187e37e8b2489a7 0x17dc0ef834f12ca 0x114c26989810d56 0x1e0c3f9830107d6) (w 0x1ac3578887110a 0x180450a89d9128e 0x28c430e85f90bfe 0x127c4cd8a29089a)) (q (w 0x84430c861b0cca 0x1876066895489a7 0x28a4226861f1461 0x181c2158a148c3f) (w 0x199426589d91452 0x10ae10886190c36 0x239634d8517161d 0x27ec215860d18fe))) (q (q (w 0x109421383f1077e 0x259435788850fe6 0x276445f80670c3e 0x287c22984cb09a2) (w 0x186c332849f09a6 0x113451882110c32 0x1752215ca291336 0xb42226c5d914a2)) (q (w 0x1f7c1ea44538562 0x187e1e2858689a7 0x83a484c7230505 0x12c24b2c1bd050e) (w 0xf3c2ec49819802 0xfec5a943cf8386 0x134445f41e983d2 0x266e0ca81911412)))) (q (q (q (w 0x26f6514870b0855 0x221c18a87d30735 0x28c463986af190e 0x134445f828b15d6) (w 0x251c4de8a2d1452 0x186c332842b1336 0x10ac33182110c32 0x151c4f549479452)) (q (w 0x22fc0338427078a 0x1fcc331849f09a2 0x276450a86af110a 0x251c332860b0c0e) (w 0x186c21589bd145a 0x84651482110c32 0x1c6a215c06b084d 0x1c9230cc78903ca))) (q (q (w 0x2bea30dc0e901e6 0x198e07a80330062 0x199245fc03d0e49 0x2964444494789a2) (w 0x313a4cdc57101f6 0x7b442249bd86a6 0x99c13585ea908b 0x27ae28485f693b3)) (q (w 0x7042e482390415 0x27ee1e28a808473 0x2826019803d0419 0x186c27f8a1587fe) (w 0x287e3c884450fc6 0x1c9427f87e91429 0x2e22514c059022e 0x79438c4a2d8b32)))))) (q (q (q (q (q (w 0x285451487e3041a 0x3640678a3b08fe 0x2dbc26b80f516d6 0x1c941fd84fe8fc7) (w 0xf4c2c34a298c36 0x7ea518c7df088a 0xe2c0ba804b04ee 0x288a528c19d17e6)) (q (w 0x2814540c8e10a9e 0xc1618287a295d3 0x172448c86bd10de 0x1af626b8a4901b2) (w 0x262a3d1c3cb09e1 0x45c4b2820d0d7a 0x33c06c8a491476 0x22c4528890c8d7b))) (q (q (w 0x2bae38588e9130a 0x233c4758bf3118d 0x77c575854f15df 0xe6c0c2811b041a) (w 0xaac3c382ff05f6 0x2bae38287830fa6 0xfdc2428115162d 0xc0c17e87fb0736)) (q (w 0x283217ec52b0d7e 0x1f64242ca0f036a 0x83427f85e715d6 0xbec1cd811b022a) (w 0xbf4437878705fe 0x1e0c3e986bd0aca 0x1e8c1608a49110e 0x135c43e8a830b92)))) (q (q (q (w 0x7a406c871b0e46 0x2ba4357887b1542 0x33c06a870b0e0a 0x1e14437411b8422) (w 0x46c17ec617044a 0x36416084d7000a 0x2a840f485c9019e 0x1c2c57486af10f6)) (q (w 0x1a9c489411b81aa 0x25ec5018a191436 0x2d4c240864485ff 0x302c4088201169a) (w 0x1c145f4885d10d6 0x2a845248bd51452 0x1e8c06780d910f6 0x135c357887d1506))) (q (q (w 0x19bc32285ea8403 0x24641fb8bfa8bcf 0x1e162cc8a508d7f 0x1c6c17e86bf0ff5) (w 0x2a8452484d7000a 0x191c3518aa48d7f 0x121624289789227 0x20ea48cc70b1295)) (q (w 0x41c1c586f717b2 0x153c4c288b10202 0x2946108870b0a9a 0x233c4748b8911d5) (w 0x2946382870b14a2 0x2944463854f1219 0x159408d84850e16 0x179444387830d7a))))) (q (q (q (q (w 0x2fdc29384430e0a 0x3543858bd50d7e 0x36455081e9019e 0x172443e8a830f46) (w 0x1abc43d8a490582 0x80208dc21109ae 0x13fa08dc11b0e16 0x80630d87251412)) (q (w 0x884133832f0735 0x45c4b2820d03e6 0x11fc1ff4221822a 0x88451d832f89fe) (w 0x1c6c38c87b90eee 0x33c10087e901aa 0x2852110c4d701b2 0x135c51d84ff08fe))) (q (q (w 0x3cc38582208d7b 0x135c10087e90d7a 0x292444387830fa6 0x33c06c86af10f6) (w 0x77c5f988b08443 0x3bc10688f70a9e 0x234c15b80e3022e 0x1e0c0938ae1135e)) (q (w 0x1af606a86af110e 0x135c35e8ac10441 0x1abc43e8a830582 0x1af61c586f68443) (w 0x28dc3dcc6470b32 0x316247bc985121a 0x231c47589658716 0x2a0447b854f119e)))) (q (q (q (w 0x283c4b28a0491ef 0x23dc4bc8901141a 0x35449680ef0e0a 0x84447b848492cb) (w 0xbf630a82fc890b 0x1c1419780ef0909 0x1c943f489650aca 0x1abc43d8a4909ae)) (q (w 0xcbe06780d901aa 0x3cc02c83990239 0x1abc443875b065e 0x12c2197c70b0442) (w 0xfcc1f687251016 0x2eb41e288ed1596 0x22143f9887d065e 0xa2c06780d90d5e))) (q (q (w 0x21f45418bd50442 0x2a0c22b42218d5e 0x46c110432f90fa 0x187c1ff411b8e1e) (w 0x88639287e9088a 0xe6649f854f1231 0x1c3c08d80d51196 0xd641ae843e8237)) (q (w 0x7a463b89b50e36 0x1e4a21fc87b1542 0x33c06c847f065e 0xb5c1ca820c865f) (w 0xcbc22081e500b2 0x1ecc06c80cf087e 0x2dbc44387830eb6 0x28ec26b8b6b08fe)))))))) (q (q (q (q (q (q (q (w 0x1abc43d8a4901ea 0x1c6c6378398872b 0x2dac5b783fb0f46 0x36407a8a3b09ae) (w 0x251406a88cb019e 0x21f4541887b1492 0xe6608d83950d5e 0x11fc5b78ac10f25)) (q (w 0x3d451d84d716d6 0x21ec52480cf01b2 0x46c357887d1506 0x17fc49c443f8732) (w 0xe644a1843f07e6 0x292408d8b6b072a 0x46e26b86af10f6 0xe564c282e9133d))) (q (q (w 0x23421ccc2e9130d 0x309221fc8cf05d2 0xc143c34457867e 0x157c5f943058cd6) (w 0x2f844d082b70372 0xeaa242c96d11ea 0x261c0cd8a890cc2 0x12141748b8111e6)) (q (w 0xc1443786b9087e 0x1e0c160869908ae 0x135c49680e3110e 0x21ba242c6af10f6) (w 0x12141ca86b5060a 0x1c8c35f80d5022e 0x135c2e483cf0f46 0x2a0c43d811b0582)))) (q (q (q (w 0x3a4357887d147e 0x121649680ef01e6 0x25b447a8a2d1341 0x97c0f9455f9326) (w 0x16da335c20b041e 0x153c4bc8ac1187e 0x115c5f082e9119e 0x21f4541811b0d32)) (q (w 0x292427d88851066 0x186c3f4811501aa 0x19ac0dc84d710f6 0x3a406c87190eee) (w 0x24b40798485022e 0x1fa635788870f06 0x202e29e854d10b1 0x23de21f85b71326))) (q (q (w 0x23cc45681b1130d 0x23dc19e896585d2 0x120c05686fd087e 0x88403c847508ee) (w 0x6f43f483951872 0x1ddc39a82fd0cd6 0x45c38c8715000a 0x121406a80d9022a)) (q (w 0x13ec07480f301de 0x46c16084d7125a 0x2a0c44387450f06 0x20cc43d8a4910fa) (w 0x25e2242c6af110a 0x23de46787e98a9e 0x2a2afc55f05d2 0x1bdc41c864d0a9a))))) (q (q (q (q (w 0x1e141c58101020e 0x264c46888f51342 0x2826108852712da 0x2da450ac065041d) (w 0x1b541d585d30502 0x26144bc833d0352 0x28245c082e9119e 0x1e1c17d82f70abe)) (q (w 0x15e4278886f0556 0x1c8c2b38bf70a56 0x1e8c06a80cf0d7e 0x17942e481e9079e) (w 0x1e0c08d82c109ae 0x224451f8a83110e 0x21ec5508a4910fa 0xf3e24285650d5e))) (q (q (w 0x159c5fb85790abd 0x13fc01e820a8abf 0x19aa35fc0f300b2 0x1c6427f8777022e) (w 0x1e0c26b86bf065e 0x36443d8a49110e 0x115c5f04787819e 0xad45e14a098d32)) (q (w 0x174436a886f05f6 0x21ec29584f10ba6 0xad643e88911506 0x19dc33c82df0bed) (w 0x2b4435582b70592 0x2164329849d0142 0x22bc266854d0a7a 0x1bf44d085850306)))) (q (q (q (w 0x35446881b90aca 0x292427f83eb1326 0x81c08e84d710f6 0x84435788870eb6) (w 0x20a427f83f3131a 0x1e7c30d82010e4a 0x29244438783088a 0x25b44cc80d910f6)) (q (w 0xad443e8c39132e 0x3540678787037a 0xb7e26b82c10d5e 0x83426687e71071) (w 0x77c0fb80a70262 0xe2c173817502e2 0x38c08b898d033a 0x13fc18089a111ea))) (q (q (w 0x11fc23c857f0b02 0x135c4c982df08ea 0x21ec52488870f06 0x159435788850fe6) (w 0x1aac15b80d511a2 0x267c47d896d132e 0x1e1c0dc80d51412 0x1abc24283cf0236)) (q (w 0x2e0437a898685bf 0x153c4bc856f0ae2 0x233c16486850d16 0x159434c82e908ae) (w 0x115e174898485f7 0xaec00884290591 0x153429e8bb110ca 0x261c4b984cd067a)))))) (q (q (q (q (q (w 0x22b44be88cf12f2 0x4740c1817905d2 0xa04103802f0b0a 0x287c30d87251052) (w 0x8440dc84450f3e 0xeac0568b68840f 0x6a40b880790266 0x25e4479833d0e6a)) (q (w 0x45c174843f0e2a 0x2e0407180f3022a 0x11e4243858109fe 0x2b044bf820708fe) (w 0x1d143c1875b0dfa 0x21ec5248a83110e 0x21f461c80d90aca 0x6e417d8457056a))) (q (q (w 0x3540678787037a 0x1c2426b82c10d5e 0x6e416f82fb08ae 0x12141e780d50f0e) (w 0x49a03cc6af0236 0x2fdc1b5420797f2 0x1bac22282b10f82 0x1e8c16a871904d6)) (q (w 0x7a463b89b51452 0x2a0c44387b303ce 0x2dac23f8aa110fa 0x292407a8a3b09ae) (w 0x33c06c86af10f6 0xb7e3e0836a856b 0x9843d18733186a 0xac410681bd182e)))) (q (q (q (w 0x16435f83f305ae 0xad419781e5187a 0x2a0c44387830f66 0x135c5b5847f10fa) (w 0x21ec52480f51476 0x2f2416b42b58d5e 0x11040f2828102f2 0xf1419e832f0fc6)) (q (w 0x2a7c4cc88e3136a 0x28ec06a82b50c26 0x81c03c80f516d6 0x1e0c51f8a491542) (w 0x21f443d87b30eb6 0x46c26b86af110e 0x81e174893080f3 0xcbe03c811b1266))) (q (q (w 0x8d455d8b2f0465 0x18f45a681eb0f1a 0xdfc1d586f704e6 0x25340d482ab0562) (w 0x15e449f88ef10de 0x1c8c2b38bf70a56 0x28a41fd87a3088a 0x2a844a289350b92)) (q (w 0x159426b8b6b08fe 0x84452480f51476 0xf3e1bf87fc84e7 0x24fc2b88b0711de) (w 0x10a62b284f50a9e 0x2534242c6a3048d 0xfcc60b88ef0dfa 0x135c5b5847f0442))))) (q (q (q (q (w 0x250c214894b0aca 0x232c06c80cf04e6 0x251443e8a8301aa 0x292407a8a3b126a) (w 0x252c61c86af10f6 0xcf413989430852 0x35406c80cf1196 0x292419780f51476)) (q (w 0x1abc43e887b1506 0x1e608d80791266 0x283a08dc6fd133d 0x2ed44c342218a9e) (w 0x2fca139c97b119e 0x26144868a37056e 0x16dc2a78992865f 0xfc427884e108ba))) (q (q (w 0x1e0c50481b90cd6 0x20cc43e8a83110e 0xec438c8777110a 0x1abc43d8a4909f6) (w 0x2682214c8d109ae 0x16dc37e89930f0a 0xfc449084f108ba 0x20cc43e8a830bca)) (q (w 0x135c27d83b1110a 0x7ca243c87b1492 0x24940e6820d042e 0x121c4cf41f38cd6) (w 0x23d44688429056e 0x7cc49680e312da 0x1c643bb87230ee2 0x292426b84fb0762)))) (q (q (q (w 0x1abc443878310f6 0xdb41cd44298582 0x73410d8217047e 0x153c4804217924a) (w 0xadc577822117e6 0x1c2c197421b84e6 0x85c10581df0436 0x1dc4214870f0e0a)) (q (w 0x45c38c87230f82 0xb0406a80d9022a 0x221c3c187d300f2 0x3cc07480f501c6) (w 0x13ec1d8892d01de 0x1abc43d8a4909ae 0xcbe5ed843e8437 0x138422e85b70fd1))) (q (q (w 0x2a0c17488cf09e2 0xfc4442883310fa 0x1ddc391877103e6 0x221c3c183b10e32) (w 0x292426b84fb0582 0x25921b6c6af10f6 0x2ce16089250166 0x2540568bbb0755)) (q (w 0x82c107825f0502 0x10fc5c0833d0166 0x13c422e84630dfa 0xfdc1b683951242) (w 0x1ddc3b881f307e2 0x45c38c87230e72 0xe4c06a80d9022a 0x3cc07783b10436))))))) (q (q (q (q (q (q (w 0x24b427d80f501d2 0x1e0c03c82c109ae 0x21f454188870e8a 0x2b6357887b1492) (w 0xbf418084790889 0xebc30d800509c2 0x2ce27c80e901ea 0x1e12074c393065d)) (q (w 0x264c46889a1056e 0x12c210dc96d11ea 0x86c10b820f0516 0x138421e85790602) (w 0x3bc07180b318de 0x201c3e0871b09f2 0x7cc2f2800505fa 0x1c643bb87230ee2))) (q (q (w 0x85e16080f501e6 0x264c468854f133d 0x161437e87050437 0x3cc38c882501de) (w 0x23d45c489a084bf 0x15bc38788fb12da 0x85c219843704be 0x21ec03c84d709e2)) (q (w 0x2a0c44387830fa6 0x1abc44287f310fa 0x36406a80ad0aca 0x45407780f5019e) (w 0x6a44804217822e 0x8fc36a425f8336 0xa0410781cd0486 0x10fc1ca825f01d2)))) (q (q (q (w 0x2cc29585790abe 0xb0426b8c6f09e2 0x3bc07980f51492 0xa041d540e98726) (w 0x74c0cd820f06f6 0x25ec47988cf0372 0x30741ca82e905f6 0x161437e82110726)) (q (w 0x10cc35788870f06 0xba4139423f886e 0x8fc2b78709072a 0xbf410b839301d2) (w 0x1438d88250ee2 0xb0426b87190e46 0x221c3c1887b00f2 0x1fcc43e88911506))) (q (q (w 0x35405686af110a 0x3cc07a80cf01b2 0x2a0c5ea811701de 0x1afa074c6af10fa) (w 0x1dcc1008725124a 0x140e686be842f 0x292410e82fd0ede 0x8fe16582f2800b)) (q (w 0x7ca10dc6fd0435 0x1c6439187770ee2 0x28c403583f107e6 0x86c17dc585086e) (w 0x2b427f847f01aa 0x3a45708217105a 0x21ec52480d9019e 0x2a0c16088870f06))))) (q (q (q (q (w 0x1e426b86af10fa 0xbea10dc23f1332 0x21f454180050e0a 0x85c41684ff08fe) (w 0x292406c80cf15c2 0x1abc443878310f6 0x2b410d823f09ae 0x16160807901d2)) (q (w 0x86e1e086051319 0x11fc4ca8999088a 0x3a4570821709fe 0x21ec52480d9019e) (w 0xb0403c88870f06 0x1abc43e8a8309e2 0x14056856709ae 0x13c2002c0050e1e))) (q (q (w 0x1abc43e8a830436 0x26544cc844509ae 0x221c3c18ae1042e 0x21ec5248bf70582) (w 0x23aa10dc4d70d5e 0x6d2110ca370442 0x25cc4ee81b58422 0x1c2c17f82210c0a)) (q (w 0x1d6c61d806b01aa 0x1b62110c6af110e 0x1643c9822103ce 0x160c10d8c3b00d6) (w 0x1ecc03c80050ae2 0x3642b288870eb6 0x13fc23f8ae1019e 0x1abc43d8a4901d2)))) (q (q (q (w 0x2862002c0ad09ae 0x86e46f8a030a9e 0x1e0c61e8c230d7d 0x88643d8a49110e) (w 0xb5c16a86eb18c1 0xbee110879303ce 0xbec17488f71309 0x1bf460e821b0d3a)) (q (w 0x1ecc1e984370b0a 0x1f7c27f847f1542 0x29245708217105a 0xb04443878310f6) (w 0x1abc43e8a8309e2 0x153c515421b89ae 0x281c47186fd05f7 0x2ba17ec579088a))) (q (q (w 0x1e34144820f0482 0x110c295886f0562 0x78404a82fd0b0a 0x1ddc3b8819703e6) (w 0x1c8c49387390ed2 0xfcc08e81190e32 0x1ac1f883c10836 0x1d143ad84f10436)) (q (w 0x11fc06a887d1506 0x2b8410b882d09fe 0x21ec52480d9019e 0xb0435788870f06) (w 0x179a04ac39309ae 0x79c56f82d506c6 0xba44bd40af982e 0x82c492820c832f)))))) (q (q (q (q (q (w 0xba4302897283e7 0x2a843d980af032e 0x2924570821710d6 0xb04443878310f6) (w 0xbea057c4d70d5e 0x238c3dd832b0daa 0x185c112821d140e 0xfcc22287230c22)) (q (w 0x2fdc27880af0782 0x224454180950b06 0x13fc23f80d510fa 0x3640678ae1042e) (w 0x221c3c1887b1492 0xe4c26b82c10d5e 0xba41398984812b 0xdfc34c865c815f))) (q (q (w 0x240c50d8a190336 0xdaa0cbcc1d11be 0x19bc15885eb04d6 0x1f040f382d705aa) (w 0x1a7411087190f26 0x1ecc60e80af032e 0x292427f8aa1110e 0x2b84384839310f6)) (q (w 0x22f419e81b0815f 0x64c4718907145e 0x1ac1e0811d088a 0x159c2b884f1015e) (w 0x85c00280950ade 0x3a457084ff08fe 0x159406a80d9019e 0x1e0c5418a49015a)))) (q (q (q (w 0x221c43e887b0eb6 0x1e416084d70d5e 0x25607a8206800b 0x2b637e854f1295) (w 0x1e4c2f28785129a 0xadc49a83d30866 0x252c516894c815f 0xc1443786b50d72)) (q (w 0xf041f68119088a 0x251416080af07e2 0x1f7c49a87231262 0x21ec52484d709f6) (w 0x28b448c40af8d5e 0x2bc27840e9929a 0x1abc43e8a8309ae 0x1612057c8cb127e))) (q (q (w 0x24fc2198437015a 0x148424f85c4815b 0x2b42708419084a 0x22143f984f509de) (w 0x67449a882d0d5e 0x159446588ef127e 0x135c05784f909e2 0x38c357887d1506)) (q (w 0x186c499870f11de 0x3cc0778117012a 0x36403c893501ea 0x25600280d5019e) (w 0x2b61fd85fb1285 0x250449a893909c2 0x11142bc80e8815f 0x24c405783f30e4a))))) (q (q (q (q (w 0x8fc23f8945126a 0x1c142c240e99266 0x2b423f8719104a 0x3a421b83c11272) (w 0x28ec4a0893511de 0x24cc26b8a4909fe 0x181449c40ad927e 0x2b461d841d01d3)) (q (w 0x221c3ad80791282 0x25427f80cf01b2 0x135c357887b1492 0x2a0c27880051266) (w 0x1c3c26b86af10fa 0x23ba056c0051266 0xbf45fb894d090a 0xfcc4a18725088a))) (q (q (w 0x251449a80af07e2 0x11fc2b280cf01b2 0x25451d84d709fe 0xcf4357887b1492) (w 0x35446580ad00f2 0x21f454184f1000a 0x252a056c6af09ae 0xaa41d540af8dfa)) (q (w 0x25041e080e8822f 0x13c4056800500f2 0x1abc43e8a8309ae 0x3a6384894a815b) (w 0x28ec0568b07176a 0x292406a88cb012a 0x144a086af10f6 0x25aa002c4f500f2)))) (q (q (q (w 0x23c44b4895d145a 0x1c144754079929e 0x2b600282f4812b 0x25aa0cbc01110e1) (w 0x153c4b442078dfa 0x21c210ec95d0437 0x4c4110c00f0016 0x1bdc24d854d0a7a)) (q (w 0x25ac2cc8a9702e2 0x23c44a783770dfa 0x257412f821d0422 0x3d407180db1586) (w 0x14056892d01de 0x257410d8ac2815b 0x87638580db0437 0xeac1738295014d))) (q (q (w 0x1bdc0a4868b0936 0x15e44b586a7164e 0xddc0b8813302ea 0x52610885650352) (w 0x111423a854d0441 0x5c409a81310292 0x3bc30d88f106ee 0x258c4a9856501c6)) (q (w 0x2d72098c2110352 0x1a9c0a4c2470682 0x15e44788b8112d6 0x253c2b284d717ee) (w 0xeac32a83328443 0xa044b583790dee 0x28a410086fd12c2 0x13fc23f8221088a))))))))) (q (q (q (q (q (q (q (q (w 0x153c4b48c390262 0xad44a8894f0352 0x221c3c184d7043a 0x1abc43d8a4910fa) (w 0x254c0678ac30aca 0x84406d895d12c6 0x36c10e89508263 0x3c0cb4201800a)) (q (w 0x17142348b8b0016 0x28c44b584190a42 0x10f421b85270af2 0x254c2b284f509de) (w 0x8444ae81a912c6 0x3cc05984f0832f 0x135c222847f09fe 0x2ce4b189531492))) (q (q (w 0x65c05984330b09 0x18144ab40b3905a 0x2fdc22284f10782 0xde40598581032f) (w 0x25ac44287f31506 0x257c2a789690dfa 0x292409882171586 0x33c443878310f6)) (q (w 0x2b44a9896309ae 0x257410086af10fa 0x2ca10ec00501b6 0x65c4b588f106fe) (w 0x8744a78b6b08fe 0x8042a789690dfa 0x2574098895f042e 0x2b0c067895312c6)))) (q (q (q (w 0x221c3c184d701b6 0x21ec524887d1506 0x1435788850fe6 0x2eca056c0d9015a) (w 0xd143538af50cbe 0x1c24381896912d6 0x3d44a783770336 0x254456180ef11e2)) (q (w 0x1112059c92d0e1e 0x36c059413187da 0x65e5c482f08167 0x65c100c70912d1) (w 0x15c42b288f112d6 0x2b400280b30ade 0x36c49740ad81b6 0x2542002c005015a))) (q (q (w 0x9ac5a640b38e0a 0x85e158878c832f 0x8761e383ed18ad 0x11f2110c70f12a1) (w 0x6c1074225802a 0x1c1408d4241802a 0x91e14287888237 0x178a142c6fd13b9)) (q (w 0x1bf44b442b58c6e 0xbf635382e685f7 0xe0a17fc211159d 0xcbe17e83058422) (w 0x237a123c289048d 0x235a1b6ca030a9e 0x178a1bbc9d10a9e 0x26d21c1c6950dbe))))) (q (q (q (q (w 0xc0c43743958c8a 0x56c46643c785a2 0xe644b5415b92be 0xf4e02581fa8733) (w 0x8761e083f30439 0x24321e0c70f141d 0xde44d2441b8ae2 0x191c640441d8d4e)) (q (w 0x1a9c1bc86f48853 0xfcc02e8422887b 0x110e0f385f0887f 0x25ac4a7841d12a1) (w 0x3e607c8b7688c7 0x1c9400f80170415 0x79c1ff401f9246 0x11f61088a3c87ff))) (q (q (w 0x1fda119c2110465 0x8441bd44858422 0x121e1088ad086f7 0xcca198c2110661) (w 0x84454e43338422 0x13861088b5a8963 0x2d8a27cc2111555 0x844005455f8422)) (q (w 0x6de10881b68017 0x3a14ac2110529 0x844008400f8422 0x1616108888a8023) (w 0x4a204cc2110131 0x84407f41298422 0xb1610882c481ff 0x5aa2e8c2110ee9)))) (q (q (q (w 0x8442fa416b8422 0x179e10886728ba7 0x51a2fac21115b5 0x84460f41478422) (w 0x19761088c2a8c23 0x47a0b3c21102cd 0xac4437411f8422 0xf1e15883c68423)) (q (w 0x25444b583cf12c1 0xdfc11143cf91e2 0x84635b82108cbf 0x1e32335c00b10e1) (w 0x2e1c195467386b2 0x2a4c1af891a8657 0x118c4b446798002 0x2c008886488c7))) (q (q (w 0x1ae632389608d6f 0x140a35fc0111075 0x219a25fc4bf0966 0x1cd60058011001e) (w 0x1112056c1ff0159 0x2f5406783cb1452 0x1ce626b80d909e2 0x25b23a2c709146d)) (q (w 0xb340cb476985d6 0x1b5431289cb0f1a 0x1c8c15887b70656 0x17241fd87f90e2a) (w 0x28fc07a82cb024e 0x182c4c641979122 0x21f45418ac105de 0xb3600284d70d5e)))))) (q (q (q (q (q (w 0x21ec5418a490e71 0xbbc002432b90fa 0x2b0439c8c168edf 0x21f443d8a831492) (w 0x1dce26b8a630d5e 0x8023b4c76f0ed1 0x253a3bac2cd01b6 0x143bbc0db05da)) (q (w 0x1bdc0cb86b88f0f 0x23c448d837f0a56 0x33c1e5847f12d2 0x13c45b580db01aa) (w 0x2a0c5248aa101b2 0x221c43e887b0f66 0x1e1c16581270d5e 0x1dd4166856509ae))) (q (q (w 0x1ae606d8950832f 0x1dda3bac0db12d5 0x65c2c0857b0ee6 0x1416686b90eea) (w 0xb36409891c832f 0x97c46e81a3118d 0x44007866a8ee7 0x36c303895e8eef)) (q (w 0x1dbe3b78005032e 0x265405686071265 0x2d720cbc1970ede 0xf3a3b7c6a7060a) (w 0x1417786af0656 0x15c42b6856701b6 0x2b0a195c565032e 0x1e1e4ae83cf8a9e)))) (q (q (q (w 0xcac06d800505de 0xbbc3ba432b832e 0x36c177815a8eeb 0xcac360800501aa) (w 0x36c3c3415b832e 0x140ad87748657 0x2c008882082b7 0x1e1e177894c8eeb)) (q (w 0x180c5428739132d 0x13c45b5821d131a 0x21f443d8a831492 0x33c17586af12da) (w 0x24cc4c4856d0ace 0x16f426b86b9015a 0x2dc20adc19702b6 0x17242eb4197871a))) (q (q (w 0x1a1415c88988acf 0x1ae603d802c8c07 0x56a39cc2eb0009 0x22fc27f47b78e1e) (w 0xd6c07d86d901f2 0x1afa3ddc91b088a 0x148235fc00b001e 0x12e43e0c5c50c16)) (q (w 0x24340ce854d0d7e 0x11fc3dd85270af6 0x13bc06a8b6b11d2 0x28342b284d709ea) (w 0xf2c3038a188a4f 0x2924278801d0a4e 0x21f443d87b31506 0x252c4c286af110e))))) (q (q (q (q (w 0x56c05684d70e16 0x8ca1e5c1270f6e 0x1ede1c68527870a 0x25723f1c0db12d1) (w 0x1c2c0ad47e781b6 0x1f8c39c83ca8fd3 0x193c27c43cb8fd2 0x29bc5b98b528fd3)) (q (w 0xf457b8b268fef 0x1ff647087930d46 0x2292403c60b13a1 0x182c46b48138322) (w 0x2b0400288070a9e 0x1abc43e8a8301aa 0xf2c0ad870f09ae 0x280c30489d0900f))) (q (q (w 0xc15587f89043 0xfcc1f882c90e46 0x237441081cf0696 0x1ff2001c6991406) (w 0x135c5b58a311452 0x17f447047fd81ea 0x237c46387fd07e2 0x15ec29580030a9e)) (q (w 0x2dac3608a83086e 0x18141bb400389ae 0x2dac001821d06da 0x1c3c09383cb11ee) (w 0x21ec52488870f66 0x13c406780d5003a 0x56c357887d1506 0x24744ef400389ae)))) (q (q (q (w 0xd64304877903e2 0x30f416982d50e46 0x73c1a582c90556 0x261c50d88eb01ea) (w 0x221c3d981270d32 0x2daa0f8c87b1492 0x7c447b800308fe 0x13c400e80d5019e)) (q (w 0x21f443d8a831492 0x135c403870f0d5e 0x141e5815b015a 0x15ec3dd40038e72) (w 0x17242ec401d8b02 0xc387832a83e3 0x1bda001c3cb02b6 0x150c625415b8c7a))) (q (q (w 0x87646e864d0aae 0xcae149829b0465 0x8ca1b6c1a311e5 0x25421bbc3870702) (w 0x143b4894f05da 0x10de06d870f0797 0x2cba295c0f51259 0x14ac21b45fd8cfa)) (q (w 0x115c4b444378006 0x1de624986f08ed3 0x269457a84970b51 0x167c2d388588f77) (w 0xcac32786648ffb 0x1b84234833909f2 0x201e34c86c10c62 0x2c008800f0025))))))) (q (q (q (q (q (q (w 0xc29583ca9043 0x1a8c32a8af48797 0x3bc3858078904b 0x1ad635a87b480f3) (w 0x1c2c4c280d511ed 0xc49680790e72 0xc29583cb086e 0x167c2d38c4a8007)) (q (w 0x24fc176899280f3 0xe06d80028797 0xc7618e81c50585 0x1ada21bc00f0ee9) (w 0xdbc119452b801e 0x1ce638180028d6f 0x25e23bac6fd0005 0x16f44cf436d86da))) (q (q (w 0x143ba821b05de 0xdd435b40058e72 0x16f6381895c8437 0x1ade080810710d9) (w 0x1ce606780d90e49 0x123baca830f45 0x8ca001c0030e0a 0xa002c377158a)) (q (w 0x174c1d5400381b6 0x73c1838a128f47 0xd2c47141cf8372 0x28ac34c80d50592) (w 0x1fe415581cf0e16 0x1abc4cc887d147e 0x185430b84d705de 0xc4b180ad128a)))) (q (q (q (w 0x4044e1400381b6 0x35447540ad820e 0x185606a88dc839f 0x12e430bc53d10ed) (w 0x26e23dac5c50a9a 0x72414c2331576 0x30e43968a4901b2 0x295c61d87530ea2)) (q (w 0x61407a84d700ce 0x162c2a68876803b 0x21be3da882d8b2a 0x15c451d488b834e) (w 0x2cec5b548bd81f6 0x23ce2cb8876917f 0xa4c47bc6510cc9 0x190a483c4f90dbe))) (q (q (w 0x167c43b49198a9e 0x135c1668ac09237 0x24862a68010859b 0x6743da49278a7a) (w 0x230400e890b0b32 0x13bc4ed85211116 0x190c51a8a0b09ea 0x292c5b5401d8006)) (q (w 0x1ed626888aa833b 0x157a3b0c7610239 0x1c044ce443b8876 0xc17589829117) (w 0x20fe41f8750925b 0x25962b28b3d1441 0x28cc4b9c9191415 0x743038a1692ff))))) (q (q (q (q (w 0x7600182cb024e 0x21da30bc54d0c2d 0x724dcc58b0b2a 0xbbc4ce87010c16) (w 0xc496897f0006 0x25fe177899c803b 0x28ea4e5c0030e1a 0x203452482cd12ca)) (q (w 0x246a4b2c4d71582 0x182c4ed491b8b4e 0x3d43038a1712ca 0x28cc3838a350d82) (w 0xc496801d1396 0x156e298855a803b 0x259c001801d12fd 0x152c3bb401d8006))) (q (q (w 0x1c04519492d8a76 0x25fe25c887692cb 0xb9a4e5c70d1465 0x36c00e4387870e) (w 0x28260c188c0803b 0x287e1fd83f718ad 0x2f2516c1ed1889 0xd543394a31813e)) (q (w 0x15662ab85588ce7 0x52a51ecaa105f1 0x1e0c51e4027804e 0x7042eb8847107a) (w 0x1eea51ec2ad0b92 0x2f5c23e4a4b88fa 0xe761ce811e94a3 0x26921e3c72d078d)))) (q (q (q (w 0x298e36086f3092e 0x10da540c193158d 0x2b0a542c54b0a76 0x73a54bc345067e) (w 0x3544654a9d8a9e 0xbfa563c54f1557 0x68c4774acf8c9e 0x2b6e3e28c5895a3)) (q (w 0x2b861d58b2f0ba5 0x11bc574c53110ed 0x298c32a84e11512 0x2f5c23e89a5189a) (w 0x16da575c6a30d2a 0x17fc5104af7895a 0x276a583c9db15f7 0x3bc4854b258bfe))) (q (q (w 0x2d6e17789489677 0x13841a1847d1049 0x2d8e06d8966904b 0x8225b4c1b11181) (w 0x6e43c688c10512 0x190c1648723036e 0x1a644e08a2701b2 0xfec485835306ca)) (q (w 0x213c2f78bb705ae 0x19bc15882b30f66 0x206c40b877b0556 0x135c51d85cb157a) (w 0x25ca0dbc1e701ea 0x2dd45b181b70ade 0x15c21841b796c6 0x6e41f584b70416)))))) (q (q (q (q (q (w 0xb242f788c1077e 0x19bc4278a8109e2 0x1d443bd880d0556 0x28ec2e58abd102e) (w 0x282c28f80f503ce 0x150c2a7898310ee 0x13d4277864305d2 0x1a64544846f09ae)) (q (w 0x93c14b8828896f 0x242c1bf819b0756 0x190c48c8a0b0ae2 0x12dc28fc6991512) (w 0x6de5b181b7146a 0x252406d82ef12cd 0x2c1c4ed81b7096f 0x181450141b7952e))) (q (q (w 0x3c415497393a2 0xdb254bc0110016 0x277a1b6c0f501de 0x6da55eca1b0c0a) (w 0xc5b141b78006 0x15942e28a0a960f 0x28ec0bc849f0b62 0x1fb440a811d175a)) (q (w 0x148426b83fd0ea6 0x1ac27a84ef0832 0x17e451043fd81ea 0x205607a872b0b63) (w 0x152c2e2853b12fd 0x160c2b78a0b14e2 0xff450b88150aca 0x13d427784190a42)))) (q (q (q (w 0x2442e94815836e 0x2c1c40a8b7492ff 0x1caa25bc003096e 0x285c5758a210a3e) (w 0x2d8c19f80f507fa 0x2d8c174898316b6 0xc25b81b7146a 0x6dc001899c836f)) (q (w 0xff614c8b1a836f 0xbd60db839305e9 0xc143268ae90de9 0x2a24319863105fe) (w 0x237225bc6a70d82 0x206427e451f8316 0x206602c811c902b 0xe1a1a6c3090699))) (q (q (w 0x9442f1438783ea 0x2bae617875095d3 0xe1a0ddc1bb0585 0x17410643878d56) (w 0x2c6e0148b90960f 0x24da48fc59b123d 0x169404c43b38766 0x30e11e80c28133)) (q (w 0x1e4a49bc4dd17ed 0x121c41447938762 0x180e15b86029053 0x99250fc3b1143d) (w 0xdfc0a4426583d6 0xbe60e082f88293 0x2d6e33f868b05cd 0x282a2c6c58d11e5))))) (q (q (q (q (w 0x282a3aec1b70eba 0x2d2400248f38e0e 0x10d42f7400586ee 0x12dc3f482fe8bdf) (w 0x1d4225bc1450d32 0x4d40b847318e62 0x22fc3378ae6826b 0x12dc17947e981ea)) (q (w 0x1d7417a81b70726 0x3ec40a8bb6836f 0x37c46742f58b06 0x205606f88e08ebb) (w 0x6da45fc0df11bd 0x4433541b79232 0x19ae2ca858b0b0a 0x6da5a4c0d511c1))) (q (q (w 0x760018a27003a 0x23e20dbc7050781 0x2c1de43c18022 0x23625b1c00f0022) (w 0x2dce4f18b6f8a9e 0x2dde29f8551086d 0x5d25c4c37914c5 0x2e8e2cb8b91813e)) (q (w 0x2ea629d854b1831 0x2ec629f855110ed 0x20825d9c2710465 0x2dba5dac53f0aa2) (w 0xc843c64b6f8a8e 0x137c6214317862e 0x2eee25d8c18976f 0x172c27e8365176d)))) (q (q (q (w 0xb2c0938a49185e 0x209456d4bb781ea 0x2b6e01e8500904b 0xf7c0078011076d) (w 0xfcc5214bc187c6 0xcc3c94bc380b6 0x206607988188067 0x3d42e58adb176d)) (q (w 0x6446034adb9492 0x13fc2b68032976f 0x3d457c403389fa 0x14fc2a887768adb) (w 0xe9626f83a495f3 0x2e225eac2ad1091 0x76c1644b898d4e 0xabe1578c0c97af))) (q (q (w 0x118454483150586 0x70440881e90c42 0x221c397801d079a 0xb0e357887b1542) (w 0xbe25ecc1e70b95 0x1ebc3c0884f01ba 0x34c47340dd855a 0x19925f0c55517b7)) (q (w 0x14fc3dd4be98916 0x1f7423a864497ef 0x182c29f88d71042 0x35c066872310d2) (w 0xb2c09385510dc6 0x2a844ec8a49108a 0x1ecc2e48c7110f6 0x181c46f86af110e)))))))) (q (q (q (q (q (q (w 0x2745394bf98aaa 0xab40f38c5494e7 0x2fec5fc88ca97f7 0x155407a80d311c2) (w 0x21ec1f88a4097f3 0xdfc5e68b769483 0x2cd429f85b29803 0x23422d9c5510d82)) (q (w 0x233a60bc0d30aaa 0x47c60fc6a701a6 0x1eea08fc34308fa 0x14fc319847d183e) (w 0x1a5c27a811f1512 0x16da08fc5ad0aaa 0x1f82546c6df151a 0x16a260fc621077e))) (q (q (w 0x1bdc29f86df12de 0x47e5fc811e92df 0x2a9436f824d17d1 0x2fe616082f08dbf) (w 0x2f62607c0d3181d 0x1c0c6074bd981f6 0x309633684fa9847 0x2672615c0d311d5)) (q (w 0x200a383ca350e0e 0x25ba383c7070e1e 0x138423e88038c9e 0x174c1a185ad09ea) (w 0x174c4014c35866a 0xd0c19a84e108fa 0x1a5c412811e9007 0x30f60f3822e823f)))) (q (q (q (w 0x2f342aa80d31769 0x47e5f0811f06fe 0x2c2607d8b090d5d 0x47e5f0811f1845) (w 0x2f8408f870f182d 0x13d420c8522823f 0x9fc24281fc982f 0x133c24c860b085e)) (q (w 0xeac37b81af0b52 0x24ba13fc2970c9e 0x20440dc82c90c16 0xbbc5eb44859912) (w 0x299a5ebca890c66 0x4dc0048bd7090a 0x148c13f82330626 0x1b3c23e87bb0d0a))) (q (q (w 0x1b0459a84f5104a 0xb2c54486330c42 0x4dc18944858b5a 0x2f5c13f80090466) (w 0x305c242896113aa 0x1eec3538685104a 0x18cc3608b3508fa 0x9fe27a85ad1512)) (q (w 0x121616481b91021 0x1a144a7897d12f6 0x19340058bd692f7 0x15942b886f711e2) (w 0x1a14353897b04fe 0x1884319847d0f76 0x30d45448b350a7e 0x15442aa86c10b5a))))) (q (q (q (q (w 0x9fe27a8697104a 0x25f63578bd910f5 0x85405c8b1b09e5 0x24bc15283ab035e) (w 0x2e2c37b849912fa 0x155447887770c9a 0x11f43dd86830aa2 0x200c29f8a890c66)) (q (w 0x299e27a86970b5a 0x1cac4e98bd117ad 0xbbc2b684851282 0x1eec341868514ce) (w 0x14fc3608b3508fa 0x200c54486330c42 0xb2c34b84f50b5a 0x2ffc03587928d07))) (q (q (w 0x110408e8501074a 0x21ec3ad8a3f1492 0x250c357888710fa 0x1cd4177818108ea) (w 0x241447086f91422 0x15442aa868312c2 0x14fc3608b35104a 0x16b44018a890c42)) (q (w 0x1a0e165869709ea 0x1bdc357863d18cd 0x240c17785e711de 0x15942b888f1120a) (w 0x2cd434b88250d06 0x1b0427a85ad1006 0x2094353897a8d07 0x2a2431086c1166a)))) (q (q (q (w 0x14fc31986831496 0x13d413f88031512 0x9fe08f85ad0d2e 0x472341c97d0f0d) (w 0x16dc2ff89df083e 0x1d6c52488330a02 0x1abc443887b110a 0x60407d8683144a)) (q (w 0xe644b5855511d6 0x13d413f8577121e 0x25ba13fc703023e 0x24cc149864f09ea) (w 0x107e27c88f512fa 0x21ec3d98a491859 0x1c622bbc6af110e 0xd4c2bb46838792))) (q (q (w 0x15c42d6841f0df3 0x107e4a888f501f6 0x31623c3c6011265 0x107c3ddc9970df2) (w 0x107e47a80fb0ae2 0x2bd2242c6850909 0x188407d84850df2 0x2cd44ca86971512)) (q (w 0x14fc42c864d0d82 0x107c3dd855112a2 0x107e47a857101f6 0x25b4353830517ed) (w 0x25443838145083e 0x47c2d684f504fe 0x167c0cb427f8e1e 0xd0c19a87770466)))))) (q (q (q (q (w 0xd0e1bf8bcd067e 0x1bdc23285650b6d 0x2d5400f863d0fbe 0x20cc2ea8845136a) (w 0x1e0c51f8a491542 0x21ec44281c30f66 0x1abc408888710fa 0x1724165812703ce)) (q (w 0x7c1748864803f 0x2c0c782ef1802 0x3c39a87770022 0x14fc5da8621155e) (w 0xd0c54481b10b66 0x742a88825179a 0x7e1bf85550d2e 0x2a020c7cc650d5d))) (q (q (w 0x221c3ad834381ea 0x15d44a688c50d5e 0x107e4b5833f05de 0x21ec3d98aa116f5) (w 0x25340f386af110e 0x25ac20f835305de 0x1fd43ad8a80883f 0x12b4034842501ea)) (q (w 0xb22242c575118a 0x2534242837b03a6 0x2cd41f8868b0c0e 0x1a5c20f8a1b157a) (w 0x277a20fc96b067e 0x63408e85ff00d6 0x1abc443875b01ea 0x23ac20f8a25129a)))) (q (q (q (w 0x7c4b582ef0aaa 0x1c0c08f801f0732 0xe145e6401f84fe 0x14fc07f8859083f) (w 0x1b042a887fd032e 0x9fc00f89510e0e 0xc7a00fc11f0e1e 0x228c5ec87510882)) (q (w 0x209438889491442 0x1a5c367839305de 0x1b8c2aa88e71382 0xa0a13fc4b71306) (w 0x120c01b80930e7e 0x5640ae85010246 0xe6c3b2880f0516 0x2f6436c87cb0f62))) (w 0xde1ad80fb03ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,8120885333),(2,549700692145356836058130727057),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,1026920227353051177),(14,16979255381),(15,1139527811834060887),(16,515044718053547161499015979150),(19,6936718953624775114885),(25,56826565865771390820551685318968942596),(26,73752887684684622807498884),(27,1182079707477488134206960204477932825028583453),(28,1612345298024325127),(31,129659876868988179732037639),(42,8412688192242479177875),(59,66522601144328),(60,9408848406517640323168),(63,7637744768021773295756),(66,117111814070392),(71,389300641935207681905832873525591345864708),(72,139103590383803),(74,1144000075379777564),(76,1148557007630278815),(83,113260906021007),(86,824246153117728888),(87,1134999473597915176),(89,864790093025452084),(97,4575283464424686755886),(100,968371787091099795),(110,93997782959210404992327709),(114,3088743),(116,1134999473195065384),(117,1148557009039663285),(124,1396163717401862163),(127,1139548157161939118),(139,869299194304921745),(140,224307217989731),(141,138551351042169),(143,1139527810223366197),(144,9076870067985173766183),(146,609133602681357536392912289938),(147,1491011),(148,1148553160883183793),(149,119996218156275477900427295),(150,1013428127148531847),(151,1148557009711014095),(152,1010191111911895880212456988738),(154,67103463518288104782012566),(161,2941049),(162,140204712566957),(163,8043748802220925706372),(164,9408947485158948462749),(168,544965793629331464),(171,515043811359123902082040602744),(173,140202632265839),(179,981897982156251301),(181,8412697195593711812805),(190,13208332683068297371689),(199,4464607518425262374934),(203,140202632143007),(206,26297162171447533185196040),(216,1148524020469325969),(217,9408979005409410383992),(218,1148557008100057269),(219,139653010104385),(221,11363464594523139973161),(229,10773132750418941878276),(230,10773348927599370608644),(231,139648446742613),(244,13208332683068834127879),(247,59485042142221567771490256506192969732),(248,1603338098971279396),(249,732948758531360015135107252228),(256,1135006070264832052),(259,1144013269788205108),(264,15237573608719084118071),(267,14905446623357811671084),(268,37056632180424777868648959363538632844),(269,106115691372716),(270,9408979019704268750876),(271,13134545706772720951337),(272,864790092622602292),(273,140203236507838),(274,162730472685573),(275,311992928795602618697247981598),(279,15237474527328594370598),(280,1333105625097642020),(281,12483674284),(284,71951727107389222510579413653704220710),(285,1148557009576632508),(287,12886278199),(288,162730942472197),(291,14610298719827592028177),(292,126034501461787381667758092),(295,1067459227310989472),(303,869283249305419806),(305,13208945173718607781929),(306,13209264929289064030255),(311,1035925232349929606),(313,76471273520688934074892316),(319,42374274342694711406056349986745221151),(321,14905446628855839596585),(322,1135017065783959624),(330,106115355779217),(337,56829324605287432133439569433671221335),(343,25390246441303526399696902),(346,76473561133181838197891236),(353,42374274419425230299219215964438962217),(354,604183655986736918782690312392),(355,12101519016052702380037),(358,3800484190580992712726),(359,119860794826872),(364,2576138397605860767789380566040598),(365,1652879341253935148),(367,118479379190005248588890142),(378,4685864852973475381279),(380,7261835529744121302002566739337220),(381,1135006070667681844),(382,9408695262138332397718),(383,1148557009173799084),(384,1477224663142154281),(386,140200551833772),(387,195720251220004),(389,8043649714781443809426),(390,1130533811484336284),(392,981889732597473426),(395,14905446628856040898589),(398,11363649248705133297709),(399,222655534047238),(404,37783433323428588294578205),(405,12483698857),(407,9408663734191759081622),(408,106115557138606),(409,106115557081245),(417,10330613578273650974737),(422,7084410015749225414812),(423,10920927384338228887560),(424,1135011022027219100),(436,12101501004952929615880),(438,7121262956101197553687),(443,105015642783903),(445,106115691282591),(449,9335083949869669785764),(451,8523220018653901873302),(458,7424248318089603509487971923771433),(460,1144020416680345652),(462,1148557009710751933),(466,1540282755446136851),(470,80273342496835),(473,32039670540121858879045636),(474,7932964725840985636894),(475,108311694327940),(476,109411205955716),(477,116008275722372),(478,124804368744580),(480,65894058146376852752597022),(483,15237452002731508555814),(485,1008906928287907880),(486,4464575992129231691817),(487,139103321882709),(488,11953868503918762827780),(489,1035923583082487951),(490,11953940565911115702276),(498,954875284611965060),(499,73752444949314404957593765),(500,1026937276964839556),(508,138546988908641),(510,7674633752569565028488),(511,807160482324201356930176049158),(512,15053002578593220976646),(514,981902380337037398),(515,8191327264457543311495),(520,103374594950228149008785430),(521,1035941177416278150),(522,1035945575462789254),(523,1035950524204638342),(525,9297870650066969813079),(526,1148557008100139191),(527,140201625608351),(532,140204511649982),(533,1477224663142137897),(538,2941239),(539,981897982156013608),(540,9076798001594171441302),(541,1148553159809269919),(542,1148555358832697527),(543,12101455965657785245703),(544,1261038134985228295),(545,13208364209364596613161),(546,15053020595190753755202),(548,112709740839044),(550,881501563282706316697627066372),(551,113809252466820),(553,1396149973305188390),(554,120406322233476),(555,1135013221117165622),(556,3136315831685432770568),(561,67102024384000181699788852),(562,11953868506667541897220),(563,126035128835749417312296977),(573,1612345298024800335),(574,140200686117036),(579,103915996954781),(594,125354795368533),(595,31133566403654604560826376),(596,9371972920119111884869),(597,10957658747848140128288),(600,105015844151461),(603,1148557005482795128),(607,9371959419221405409406),(609,7969916788280344584325),(617,15052993570294320373764),(620,1333122117302255623),(624,139101174472878),(636,139100905971886),(641,1144034165945630846),(642,1139534413668458560),(646,999917878962077846),(649,1013428127551529110),(655,1008892084880941089),(659,1148522920018280607),(661,981897982156128310),(662,623995532539951399431013286044),(663,999917878961037335),(684,1139523968308584512),(685,1008928926306238620),(686,138553499222172),(687,9408947485157673500831),(689,8302034751047723458720),(691,1603340847884836900),(692,2398324448454615752712),(693,4685720713594600153096),(694,100066162040855),(697,31133566412661804285370376),(698,869299194304913553),(699,4464535452035601326102),(706,1148541615004549255),(707,186923084324932),(710,1013432525396369528),(725,163279624388616),(727,1771072099553707737096),(728,15368912998),(734,1008905281101307956),(741,15237433991081509568534),(742,15436906723),(744,1148553159809441964),(745,12953534641),(750,139102046625912),(755,1148557006153965749),(756,13208364209366475923529),(758,14462598659849064669190),(759,1400676115538296870),(761,10920936392636995239944),(762,140203236270257),(766,75566903486297736943493277),(769,77078356052838589461323934),(775,38085258972469627871150124),(776,9408654726441876037777),(778,123155772080213),(779,123708883837048),(780,17613609726801645310645872814238875652),(781,1842020080779714564),(782,421967749342159459622661977500297076244484),(783,1531279404750774345),(788,1639378441399271468),(797,1135037413527748780),(801,10469965909),(802,1648386740299874350),(812,1144045712428351662),(814,1013429776953188487),(815,1148544913472233631),(817,12618969110134265028615),(819,1697904892972613687),(821,9408852910117267865652),(825,14905446628856175190060),(828,144295676237479092629783422816950273032236),(833,118780688348240916122845190),(858,15385147559110341443610),(859,8264965591174996852832),(860,7231862353554427674757),(862,1148548761762848927),(863,1135026966690889852),(869,74357940935341590908985522),(870,139654890217658),(872,188022327394323),(876,11437373174605322436639),(879,77078356160950271030567085),(891,140203706269886),(899,17047224417),(906,1751936540138848260),(907,1396185707164516383),(908,1769950938648330244),(909,1787965337157812228),(910,1148544913472209071),(911,1751958533056086060),(912,544994935318421572),(913,1823994134176776196),(914,1842008532686258180),(915,1878060425020088388),(916,75566866777478066511241399),(917,31133308234815862091358230),(918,3383607),(919,3547445),(920,1265541735216627734),(921,1769972931565568044),(922,1035947774888738918),(923,3539065),(924,224855832674310),(925,2302073),(926,7822288786995836600404),(928,1148555359436914878),(929,3481873),(930,1144052852273913953),(931,3252501),(933,9298163434072474353694),(934,1333121018260430853),(935,139651466641510),(938,9076798001593969721415),(940,3514649),(941,3547417),(942,819740899793092661),(943,9076798001593969074199),(944,2951807851951869313032),(945,14228357240),(946,3514655),(947,3547423),(948,1135013217291386932),(950,3252517),(951,140202632208556),(953,869283245211238428),(954,1878056575655624781),(955,981897982156111924),(956,9408965512753544028359),(959,126459139653673),(960,3481897),(961,3547433),(962,5172583969358076896419974768468118),(963,127006478434344),(964,1783483730447679532),(965,25389877416327517323706372),(966,1819512527466643500),(967,33249260523574189116170278),(968,14499618272979467206722),(969,30830486416546749686530052),(972,4949472500775113761823840770695322),(974,3350833),(975,14794766178158820032578),(976,14942340130748496445506),(977,869299194305134752),(978,3416373),(979,1540287703248609299),(980,62870636653085369849487502),(982,3137847),(985,3547447),(986,1013424827203485712),(987,140200551743647),(988,1148544913673478303),(990,3350845),(991,968391031363379333),(992,68010268671578500567998624),(993,138551954997350),(994,9408979022450968223932),(996,1265563178176782358),(1001,3547457),(1002,1098981675722252452),(1003,108210298332287599078989862),(1004,886434589627921210525738639456),(1005,3252549),(1006,13208364209366677250121),(1008,1603340847884836932),(1009,138550545711189),(1010,3252551),(1011,123157382692949),(1012,3800421137436423675942),(1013,2287643984012358369288),(1015,3449161),(1016,3481929),(1017,3514697),(1019,110629920931005530200719430),(1020,1878068121400131634),(1021,14610298737421724516418),(1023,1139548161053663293),(1024,3187055),(1026,3088713),(1027,1148557006959190185),(1029,1013423178742210624),(1031,3514711),(1032,544994935452770340),(1033,702640711069343772),(1034,1035913683047981109),(1036,1261055727171272711),(1038,549710667369995835210221011076),(1039,80273342496875),(1040,981897982155915292),(1041,1026900988382969956),(1042,1148557009576845505),(1043,1148555360443285679),(1044,9408654724793481027741),(1045,900800198816596040),(1046,1148541615004164216),(1048,7674633752569565028492),(1049,3514721),(1050,954843394345042004),(1052,864771401797632064),(1053,1134987379439861884),(1055,10367534088020646502422),(1056,1013428677844263072),(1057,71937838568131166416920721),(1058,13209409044479287418887),(1060,11363649245956354228265),(1061,963857187447693335),(1062,13208332681420103868489),(1063,3481959),(1064,13134644785966536564804),(1065,13134644785966536564809),(1067,1143994578694602878),(1068,981897982156210240),(1071,963850593599782998),(1073,1652857348336697348),(1074,819735405523927094),(1075,1035908187637710950),(1078,1008886589873487968),(1079,9408852906266024190072),(1080,810728206269186100),(1081,657604719426961424),(1082,15385039458423552778281),(1083,119860593524856),(1084,1337628469735735332),(1087,4990042282019735149658621567631494),(1088,1013431976446255264),(1089,1396151622304153631),(1092,11437373174605322534943),(1093,105561640116344),(1094,59152694578462176571797440854736879652),(1096,3416445),(1097,8486403092793753395252),(1098,74357239914028594649227462),(1099,11437445226701466550279),(1100,631425893670432554441829171358),(1101,8302007728900270194847),(1112,139654889152577),(1113,109960826789897),(1118,12618009843415648755743),(1119,1026906483659022389),(1124,77078245471472032650027186),(1130,767596575768723276228574240801),(1138,1031448024156119236),(1142,1878056575655616589),(1145,123153826119745),(1147,1062963875161702575),(1148,711649014467035166),(1149,138551350992993),(1155,9334989363831664713897),(1156,2150098845719447346883892655210500),(1160,77078356151936474907336882),(1161,140204712976606),(1162,1540282755446358035),(1163,544969643463688223),(1164,139103321391189),(1165,1148540514217484408),(1166,12618036865013211799574),(1167,1148538315932745878),(1168,1013429776751501459),(1169,1396163716931960851),(1170,10773348927599706152964),(1171,123708883837075),(1172,4464535452035131424790),(1173,544987237797257254),(1174,1139534414608760884),(1179,188022595969055),(1187,1071986468787191953),(1194,421967749342159459622661963987299036446724),(1202,138546988908609),(1208,139646366318689),(1209,123152013983816),(1215,1139536612759666865),(1216,262472305868950137102397882384),(1221,2150190453584585897409895756611588),(1229,103374594995273491332653087),(1233,1071986467646464175),(1234,1148557009710989502),(1236,1765480330611507246),(1238,1787965339640979460),(1240,7674638256168252850309),(1241,9076798003793396162710),(1242,13208364209366676987945),(1243,1031443076219478163),(1244,1148541615004549240),(1245,623997346740324037168890609694),(1246,140203705229375),(1247,9371927887426607882361),(1249,80273342496888),(1251,1148555360442638431),(1253,138546518958145),(1260,1612345298024652847),(1269,609138438938087863865838977175),(1277,13134536690778379984932),(1284,79172890533919),(1290,1333091880732491793),(1295,262474421489161483201370275844),(1300,1012738319093439253098075930628),(1302,17614360195764928077432756408097587204),(1304,62871780364728738858016904),(1308,12618036868861838114889),(1309,1540282755446382614),(1310,32644797613767974375989252),(1311,3416421),(1312,13909308954021506654230),(1313,3468379737510031573000),(1314,436896997308620808),(1315,9408812373322977894598),(1316,3383639),(1318,108210298300744259275636758),(1319,1148538315999994054),(1320,1148557008569901247),(1321,140203706269907),(1322,1144001175160299550),(1323,28412966863747914834034705),(1324,1540282755446104086),(1325,1396149973036736534),(1326,11437373172956055117855),(1327,9408839395470833500310),(1328,6936696435076882391180),(1329,1148557009710866622),(1330,9002984002601856082053),(1332,1067469668241670228),(1333,1396151622304055327),(1334,9297884160865784561694),(1335,1612349146651205702),(1336,725145517147291678),(1337,77076031555910372343144593),(1338,544961945942671368),(1339,534844504167757660019835174942),(1340,1076486768202145926),(1341,9408965512753074151583),(1342,31133566520765789206003734),(1343,8302007724501753921695),(1344,1261061224729329681),(1345,3416405),(1346,1139534414608662568),(1347,8523368657784919367830),(1348,1148557009576886460),(1349,8191327264457543114887),(1350,871586260996499795003136786464),(1351,139104060145843),(1352,139104663273524),(1353,262470492037476332793191841836),(1354,3088693),(1355,981897982156275784),(1356,139654889152609),(1357,1144020420103487504),(1358,1144053408673546325),(1359,195720251220036),(1360,3383655),(1361,1144045712428294318),(1362,1148557009711120606),(1363,1144037459044016224),(1364,110025384225213620800815172),(1365,92369446412328),(1366,1387141674270367780),(1368,1396149973036736550),(1369,62871706505693199774892168),(1370,9408852905719624155286),(1371,76473634987712128990462130),(1372,8412616123095850721344),(1373,140204578291884),(1375,3468379737511575330854),(1376,1531279404348096585),(1377,12080873557),(1378,67102393593621030745907350),(1379,1139534412057845800),(1380,74357940935341591244529842),(1381,1477220814650114089),(1382,8412616116498780954676),(1383,1148557005482746028),(1384,8301904120267162320926),(1385,1396146124410372127),(1386,109961632456776),(1387,76473782561643824523026564),(1388,900812295524917382),(1389,1022576859608056048777142009860),(1390,12101519022649973981192),(1391,11437445230550092947487),(1392,619028357324096065914090545309),(1393,1035941177416278159),(1394,62870636653085369849487496),(1395,26297162157928486757777430),(1396,73753182891143743202107565),(1397,1265563178176593975),(1398,963849490866184201),(1399,440756830163169145189180882972),(1400,9224227824150620070042),(1401,12618036868861838041110),(1402,1148557009711120574),(1403,12986944728737324990481),(1404,1139527817538994228),(1405,13489864806),(1406,1261048030589878294),(1407,180871810433032),(1408,7674624745369370738828),(1409,963880277191761929),(1410,10920927395334150496294),(1411,10920801280799883444231),(1412,4464535452036138197023),(1413,9076811516241478590614),(1414,32644723813277031559643172),(1415,1098997070764351684),(1416,968373436358566035),(1417,37480722203628425615786021),(1418,1333105625097642022),(1419,15237506057473788264470),(1420,100066027806774),(1422,2150128559605231334346751075393563),(1423,972895730301067411),(1424,968374535333118072),(1425,9408965501208202059959),(1426,15503130696),(1427,9408965512753745215647),(1428,31133455808773400576704534),(1429,33249260510085932839911446),(1430,102265051635858),(1431,75564874335441879278280861),(1432,819750800968704151),(1433,105014636109975),(1434,139105000005820),(1435,1135023662853726292),(1436,9408911461310067622054),(1437,86869472370711),(1438,140204511650014),(1439,1013431976446206112),(1440,9408852906269715513494),(1441,12101424440460393652241),(1442,1144014369299832886),(1443,1148552611127369911),(1444,126454307012693),(1445,62871559003799854343397511),(1446,1612349146651205670),(1447,9408852906269715611798),(1448,9408965512753543241791),(1449,1612345298226036774),(1450,13208332683068834390054),(1451,1013431976379097248),(1452,1148557009576493229),(1453,1130507972356915350),(1454,1148553159809417388),(1455,9297978755151536250903),(1456,9261364533069014925476),(1457,124809201172684),(1458,9298185943824139460677),(1459,125355601207437),(1460,9408708775684718133264),(1461,1540278906820018231),(1462,9408965512753745240223),(1463,139103321096220),(1464,140202632265903),(1465,1139527260400418844),(1466,106115019767862),(1467,1139527817538895912),(1468,170428463505427),(1470,1148557008100319422),(1471,2547833),(1472,869299739899117598),(1473,9408843898520101027960),(1474,2809977),(1475,1603336999258267693),(1476,1148557007093506231),(1477,140201759989950),(1478,1148557007630377119),(1479,9408852906269245431953),(1480,67103020796430335752716433),(1481,1261038134381240328),(1482,1148548761964372158),(1483,140202833731774),(1484,1026932878649893029),(1485,13208332681418425950249),(1486,13208332683067693391913),(1487,9408812373322977894601),(1488,9076798003793396162695),(1489,68009715161141307633746065),(1490,140204712960188),(1491,999917878961578119),(1492,1139534415011627092),(1493,77078097838972647616594086),(1494,12101519022650443767849),(1495,62871706577752443885592712),(1496,139102516789368),(1497,105015844151468),(1499,1261048032200409105),(1500,65289853509024612403519621),(1501,68010121088617062100770900),(1502,76774722469722402436710526),(1503,1396149973036711967),(1504,1031444175731146949),(1505,3468379739159299014663),(1506,56825417196149820817006732),(1507,1148548761964232863),(1508,869298093987987519),(1509,68010268423848631332905102),(1510,140201625632927),(1511,9335178535360133603501),(1513,968361341193584760),(1514,11363649245956488470569),(1516,124825391327875843876003871),(1517,10469965877),(1518,8302034751047723122833),(1519,1396149973036736543),(1520,139102516084789),(1521,1400686560898859058),(1522,1098997070630109389),(1523,105563585945664),(1524,1071986468653228208),(1525,9408708775685859303581),(1526,140202632405182),(1527,37480722203628425615786028),(1528,1612420065151172678),(1529,9408663734191356371094),(1530,1396185707164639263),(1532,12215189557),(1533,4464575966839457521686),(1534,32038895664264827462058000),(1537,9076798002144061571207),(1538,102265185853586),(1539,1261048029985816593),(1540,74357129229057803783684231),(1541,1639378441399271473),(1542,3099395317541934088198),(1543,1144053407868239925),(1544,1148555359033942175),(1545,1130525566757953671),(1546,9076798001594171465878),(1548,981901280825409620),(1549,1148541614467653792),(1550,869298644079050780),(1551,1603411772693078117),(1552,1008928926440472734),(1554,1540285504695230534),(1555,9408852893623519674527),(1556,11216408561937858002960),(1557,139648446742581),(1559,1860038328989499447),(1560,4464575975086398824489),(1561,1396146124343336982),(1563,73752924623204367514050724),(1564,1878069770868924493),(1565,1261055728781877256),(1566,124825391327875845084078121),(1568,3800466176181677662239),(1569,252559716987521837668862312452),(1571,8412679160296561352741),(1572,13134536697925339783204),(1573,1008926177124515936),(1576,1148557008301646014),(1577,1400679964164767782),(1580,140204712976574),(1581,7121298999746992775313),(1582,125908511531209),(1583,140200484135007),(1585,124833028351988749761298454),(1588,999917878961954963),(1589,86871887847441),(1590,14228357173),(1592,1396163717401862197),(1594,9076870067985174806567),(1598,10920927384338698674184),(1600,1148555359906750654),(1601,11437445230550093045801),(1602,1261024939570503688),(1604,4464575988282216079401),(1606,10920936392637465042952),(1609,1860038328989442086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e3968a491335 0x288462c82711519 0x13e412e864f006e 0x6042b88a27062a) (w 0x24c417855511ce 0x12dc4c1899d1292 0xc8416d44839216 0x48c13680370c8a)) (q (w 0x1d944da815902ba 0x1b643d787b1109e 0xde1ad80fb03ce 0xae42fb8275071d) (w 0x198405c426d8d1e 0x8c4ed84ad1182 0xb245b381db0bfe 0x1264248826d093e))) (q (q (w 0x28843518c59167a 0x193450b85b7006e 0x6cc5448b3508ea 0x2524049882f0906) (w 0x6042b88a270d2e 0x1b8c2aa88e71216 0x12dc4c181450d82 0x276a01bc99d12ce)) (q (w 0x20bc25a8a4915e6 0x15c45d88a8d120e 0xcac2aa88e70302 0x19c4ed40938672) (w 0x3ec049426d9182 0xdc32784b71306 0x24e4b384f91216 0x24c16dc6011441)))) (q (q (q (w 0x21a43224093806e 0x2f0c59581eb063e 0x182c4ed83f114fa 0x6042b885c91382) (w 0x3ec371855511ce 0x6cc23a84b71306 0x1b0459a8a1712ce 0x9fc01b809305b6)) (q (w 0x239c48581810ae2 0x7c08f89670aaa 0x190431f85ec806f 0x2274376871902ba) (w 0x17c02c80650eca 0x1ec43d9866909be 0x79c56f82f50ad6 0x27045ba80ef06ce))) (q (q (w 0x2c92049c9491216 0x30bc3a8811d00d6 0x239c0c0857106ce 0x28845ba80ef0aaa) (w 0x6042b889490126 0x24e2aa88e71216 0x576114822b0721 0x1c1c51a82ef0125)) (q (w 0x47c00f8967006e 0x2ec420f8232806f 0x15440a2891b032e 0xdc08f801f12ce) (w 0x67c1548a308127 0x2a0408e88c100ae 0x172c4ed8751059e 0x114407a81e70e56))))) (q (q (q (q (w 0x1d6c41b85b68303 0x12d425e88b3023a 0x2bda0d9c0f5093e 0x474460875b106e) (w 0x2c941bd806b0aea 0x9fe0c686650c66 0x174c36286610dc1 0x288432481b304fe)) (q (w 0xba44c180f50302 0x2ec42b78949031a 0x1c1c51a82ef067e 0x155447380370126) (w 0x1a5c08f801f12ce 0x18cc1268664803f 0x8a4115838e806f 0x211c3c182248127))) (q (q (w 0x79c0e08a3d0ace 0x6063978848823f 0xab408f87ff1091 0x89657f84248367) (w 0x2b9c16a866d0bdd 0x26d213fc7e90ce2 0x151c50742cf886a 0xc8606988dc85b7)) (q (w 0x7c4ae83398aaa 0x1992242c5470907 0x174c47b45b3892e 0xbfa19ac33509c2) (w 0x175632686a70dbe 0x2cf22f6cb7f1561 0x1ac61d45ef8b16 0x3222330c9db0c7f)))) (q (q (q (w 0x1a3e37b86698aca 0x281462589790c9a 0x179c412853f05d2 0x1b7e2a8893f0d2e) (w 0x2d5237cc0fb0aed 0xbfc179472b83ce 0x1b7c29f8c4b0c9a 0x1b7e5058551028a)) (q (w 0x28143ec86e51911 0x15da39fc979127e 0x1eee2c180fb06ce 0x240445c837b0ae9) (w 0x27423ecc17b0312 0x47403587e98bfe 0x25e439f80f50fb2 0x155446e893f05d2))) (q (q (w 0x2a84443875b067e 0x1c144c986af10f6 0x4723fac01f1406 0x12f403588b90312) (w 0x19242ff866513a2 0xba44bc873f01ea 0x2a843fa829f0c66 0x1abc443887b0eb6)) (q (w 0x24fc29f85511896 0x264c501855511ba 0x121436f8a0f0e0a 0x89236fc01f1416) (w 0x17e424f8a0507e2 0x19444bc866501ea 0x74c3ec823305d2 0x1544625806b0592)))))) (q (q (q (q (q (w 0x25fc048868b0d86 0x1a5c19f8973166a 0x18ac2e7855511ba 0x1f662d381968e7f) (w 0xa2c33284bd1171 0x1cb43e5839b0502 0x24040bf835b0db2 0x28144bc81e70fb2)) (q (w 0x312c32785f90baa 0x2a2429f831509f2 0x264c3828a0f0aa2 0x237436f862b0e7e) (w 0x7c34b8a0b127e 0x17620bfc4850aaa 0x5fa1e4c1c30792 0xdfc5e6417f8a8e))) (q (q (w 0x1756069895c890b 0x120e0bf82ef0905 0xac444682370f19 0x220c49b839b0cde) (w 0x1f6418b890106b6 0x62c50389af04ba 0x84c164431788ea 0xc5c27c80ff0572)) (q (w 0x292408e8663063e 0x1f4c3d9875b147e 0x1abc443887d10f6 0x3d40c586c1135e) (w 0x19340a282ff12f2 0x14fc46e8c4b0baa 0x1c1450785510aaa 0x1a5c50184831326)))) (q (q (q (w 0x7e00f8a0b02fe 0xc5e29f85511895 0x7e0bf8607003d 0x1bda0bfc189180d) (w 0x198c39144838b16 0xd543c680cd01ae 0x31c418e811d06b2 0x1d6c3d982ad01ea)) (q (w 0x21ec52488870e5e 0x151c00f431d8d5e 0x28e433685e8803f 0xd662b2863d06ab) (w 0x79c13fc0f504fd 0x79c1f8827e8bab 0x2c5c1a9815a8dbf 0x1cfe07a887b0cce))) (q (q (w 0x1f4e61787511875 0x6cc1ce86a712e9 0x221c310872f0dc2 0x1b040e086af1022) (w 0x50c39541b39276 0x6cc4ac82e912ea 0x7449d882513ce 0x18f45a341b3803e)) (q (w 0x1fd639587dd12ea 0xdfc4ba8a5d11f9 0x191c62c8b4706a6 0x1ecc55087f513ce) (w 0x2a44357888710f6 0x7c00e893b0366 0x1cfc2b285008367 0x1cfe43d8a4901ea))))) (q (q (q (q (w 0x279c3fac3f10d5e 0x27c4387898f104a 0x1ff600f801d0e06 0x6cc3fe82ed12e9) (w 0x1c3c4c7870313e2 0x23f23fec01f003a 0x2bd42b2837f1612 0x2a843ee863d154a)) (q (w 0x7c00e86af10f6 0x18044f347ff87e2 0xbb44ba87ff1007 0x27c40d987fd0cea) (w 0x7c3878703131e 0x27944f189ed003a 0x1ff600e801f139a 0x17123ffc2e912b1))) (q (q (w 0x2ea4417c4b90b2e 0x1eec47e81a30a42 0x27b40d989f10ffa 0x744e689e509ea) (w 0x34c5b741b3803e 0x25d43ff801d108f 0x7c00e87fd0366 0xd4c37c88fc8367)) (q (w 0x31642b285990df3 0x24ec39589e7167a 0x21ec550801f003a 0x2ea2395c6c10d5e) (w 0x25d4441c6a7025e 0x263c38289f10e56 0x1ff44f289cd0366 0x6ce00f801d13da)))) (q (q (q (w 0x11ec1d286830841 0x21141348645109a 0xfc42e487dd16aa 0x292455087f31006) (w 0x1abc400887b110a 0xe4c38988a1113e 0x7400f89a70d9e 0x18cc33246838dc6)) (q (w 0xcac11984b90e57 0x65c37b83851752 0x19c448e432b8b32 0xcac47e80fb1112) (w 0x7c00e87dd0c7a 0xcac2b286f8870b 0x279c3238b3d18b2 0x1ecc5248aa1070a))) (q (q (w 0x263c357888710f6 0x7c00e86c10d06 0x1b9c58b432b8b5a 0x21ec07a83f10cce) (w 0x1ba406b8ada870b 0x21ec1c287b318e2 0xbbc4ac86af110e 0xcac4f88705131e)) (q (w 0xcae0ff801d003e 0x162c33284c51831 0xbfc55286330536 0x21ec55087dd0c7a) (w 0x180409789e70d5e 0x7419589750d4e 0xbb44c742ff803e 0x25d417f89f10e0a))))))) (q (q (q (q (q (q (w 0x6cc00e801f0656 0x7c4f289cd13da 0x2dca0d9c7fd003a 0x8ba17fc5ad01a6) (w 0x1bdc0f3887b0aca 0x1a9c32789750d5e 0x2cd44f3839d09c2 0x27c43608a51104a)) (q (w 0x1a543878703131e 0x7400f89cd0366 0x7c4f1893b13da 0x8be0d98607003a) (w 0x7449d86df1399 0x34c3ff432b803e 0x17e44f3832b12ea 0x8bc0d9854f11b2))) (q (q (w 0xd32195c01d003e 0xdc184827101fe 0x165432686f70cca 0x2a242a78ba90972) (w 0x1c144f88a690d82 0x1b3c4f6832b131e 0x1a542e7801d003e 0x6ca01bc22f0366)) (q (w 0x8e201bc0370c0e 0x1a3a0d9c78303ce 0x18f40d989590bce 0x221c43d8aa1136a) (w 0x24ec4f289e90d5e 0x7401b85ff13ce 0x38c540422f803e 0x6c40ef88b505fa)))) (q (q (q (w 0x1d6c5508c21169a 0x19f4357888710f6 0x2bd44ac863d0586 0x10741bc82e9073a) (w 0x8bc4ba86a71712 0x1c0c4f885ff13ce 0x278c01b841909ea 0x7400f89e51276)) (q (w 0x8e600f801d13da 0x8e611c8605006d 0x8e44c7870f13d9 0x8e600f801d13c6) (w 0x8e4138c60b006d 0x7411789ec8473 0x2e245d4422f803e 0x7400f822f12ea))) (q (q (w 0x1b944da422f8472 0x17fc4f342c39912 0x1abc43d8aa10586 0x27c44f280371276) (w 0x27b400f801d045e 0x8e2117c01f003a 0x1ffc00f801d05fe 0x7c00e822f12ea)) (q (w 0x221a117c0370c0a 0xc7435783970302 0x263c4f489a7055a 0x7c00e893b045e) (w 0x79c5bf86d88303 0x2ea420f80fe8587 0xb0c47e8599032e 0x6044ac85ff13ce))))) (q (q (q (q (w 0xdc38289f10d82 0x8bc4c782391276 0x27b400e801f13ca 0x27c20c0c01d003e) (w 0x8bc4c787051106 0x7c11c818112ea 0x7c00e89ed003a 0x7e13880370c0a)) (q (w 0xde5e687d90a4d 0x6ca0c0c35318bd 0x312a0d9c1c1060e 0xa64119422f87ae) (w 0x9c604f81728473 0x21d214cc2811791 0x2872157c849055e 0x26a2161c6130fba))) (q (q (w 0x1f745aa879104d2 0xfc439f42698586 0x35c06687248587 0xc1e1f88aca85ff) (w 0x1f7a18ecad11265 0x34408e83d50c36 0x41c173432b8316 0xe16449873e869b)) (q (w 0xb1a1cbc45f17dd 0xfec28042c780c2 0x137c48a43d781e6 0xfc43d381ee883f) (w 0x3bc0bd811c83df 0xdbe1b78af088bf 0x178a1a6c1f70699 0x7ba293c1d707c6)))) (q (q (q (w 0x142a0f7ca491542 0x142a309c5910a36 0x2a7a341c4e30a2e 0x19ec285468f878a) (w 0x1b6626a85148d2b 0x309230cc1e10c31 0xb52373c47b08f2 0x33406b8619135a)) (q (w 0x19dc2fe46f9855a 0x19fc3428b2e8bfb 0x1f6633a850e8f23 0x27823fecc030825) (w 0x1d7c21247ff803e 0x22143ad87f3023a 0x1a945b6475f910e 0x6440c288a69003))) (q (q (w 0x211602982e69007 0x142a43ac58b0879 0x211c4ac48838806 0x1f82423c2e90a8e) (w 0x124c3324889878a 0x163c28d8882911b 0x211c17483ce9107 0x22761748ac2908f)) (q (w 0x158e28d858f0ac5 0x10da44fc0651909 0x7460c48f78a96 0x1a945524903880a) (w 0x12240078412920f 0x246e5bf82d6922b 0x2f724b7c4c50eed 0x19d434a497b8b1e)))))) (q (q (q (q (q (w 0x184e35286128d2b 0x164c4bec1a316ad 0x21945fa88f91337 0x164c08749d3908e) (w 0x146c3548a870a16 0x2b7c17784369423 0x14ec2c988f906ce 0x43a51ec84710ca)) (q (w 0x21c451e850d12fa 0x2844433851b13a6 0x113c43b8b7f108e 0x21c629d814710ae) (w 0x2e9c218860507d1 0x3c2c7854712fb 0x14ec0a388710cba 0x163c4be48718a36))) (q (q (w 0x138c1dd865d001e 0x146c29d814710e2 0x44005865d8a96 0x25f6003810e90e3) (w 0x4721fcc01f07f1 0xfec13f49d3802a 0x71c2eb4a1183da 0x133c15080be838f)) (q (w 0x292e0d580bc947b 0xc420ddc3250375 0x142a533c5370a92 0x142a348c6850d22) (w 0x215a534c3b90776 0x1c3c41c4a7d8e0a 0x1a4255820e950f 0x271c28040698516)))) (q (q (q (w 0x9a2255ca49162e 0x2a84429891d0a52 0x1d4423c8a3f1492 0x290c08e82250ea6) (w 0x8961f885c90bca 0x14a626e85791471 0x2b344ab842b125d 0x166c3bb491d92b2)) (q (w 0x7c4ad49c78b42 0x159c11e82089473 0x28fc4438783037a 0x294c3094a8d90fa) (w 0x16444834a918b22 0x2abe3858838953f 0x108623d83ef0841 0x2ac60f683f50be1))) (q (q (w 0x193455ec4130a29 0x1a9437a86f70d12 0x2b9e244841295a3 0xf42578c7031385) (w 0x16445854af38fbe 0x2bfe0d1889a95ef 0x143c285810f15ce 0x2c6e0858bf29613)) (q (w 0x2c2424983790ded 0x2c262c886a50826 0x2442002c10b0009 0x1c8a488c2b70d32) (w 0x2322595c0cf01b2 0x162460148c9856e 0x2db600f8a3296ab 0x1c625b9c0ed1501))))) (q (q (q (q (w 0x31c43c54b7b819a 0x2e9e165812701f2 0x2a0c51f89fb09e1 0x18402d81ee93f7) (w 0x79c2e48b0c80c3 0xf9e1f384f283df 0x178601585e103b9 0x29fa586c5491855)) (q (w 0x123c05a4bb18346 0x1cc408e4bb5817e 0x283a5e1c05b03da 0x151448a4bc98a92) (w 0x143248ac5c50a72 0xf9a24bc493092e 0x18144f8869b09c6 0x17ce03585f2979b))) (q (q (w 0x1e0c2f986071299 0x1abc51a4bd1910e 0x28dc607839897af 0x2f5c5e887070e12) (w 0x28d430289df0372 0x27c45e68517141e 0x1da5e6c5f9144a 0x4145de4bd180d6)) (q (w 0x1ac2d5834e977b 0x13cc34b8744869f 0x154c2a0800a8b57 0x16ae27185aa8e8b) (w 0x2d44758bc5121d 0x1dc0bc818d030e 0x2f1603580e3118a 0x2f14035819300ed)))) (q (q (q (w 0x9442d5851913be 0x7642f080230496 0x253427a801903ba 0x2252128c0e316ce) (w 0x2a2d5c6a90812 0x22562a285e18a72 0x2f162a285390a05 0x94450785170b56)) (q (w 0x6ac05f4bd789c6 0xbcc02b8065118a 0x13cc25f83bf094e 0x1a7c1258539006a) (w 0x2ef40ee81db130e 0x2d9c50d84e30372 0x145c5eb8a25129a 0x19d4441860c8497))) (q (q (w 0x92c015889509e6 0x92e5eb84e30a2e 0x283a253c4f50031 0x28da125c24b04a2) (w 0x129c4b58709181e 0x27c451a8bcd129a 0x13cc2c787d884a3 0x129e28b84e3112a)) (q (w 0x77425fc69f09e5 0x129e28b84e3094e 0xd429c851302cd 0xac0ee869f17ca) (w 0x9445078517094e 0x27c42718a350496 0x18045124167979a 0x21f451f85d90b92)))))))) (q (q (q (q (q (q (q (w 0x286c0dc83bf0d5e 0x92e51a8bcd02ce 0x23ac06984bf12d5 0x21045e242518352) (w 0x1c244d08a0f04a2 0x28d412584e30e16 0x1a5c279425193e2 0x92c2718251146e)) (q (w 0x22c44d0424b93e2 0x16c078807684a3 0x23ac069896a894f 0x1c1c51b855505de) (w 0x92c28b8a0f0e12 0x59e4f88a3502ce 0x25aa125c0c70295 0x28dc3848a0f161a))) (q (q (w 0x27c41748a01003e 0x12fa3ecc167146a 0x53c28044bf89ce 0x310c331803d00ee) (w 0xc9418d822712aa 0x2ab413380cd01ae 0x1cbc5248c7105aa 0x1abc443887b0f66)) (q (w 0x7fc177896b055a 0x28dc0dc89c9145e 0x280407a8393003e 0x28d43ec898702ce) (w 0x35c18d8618829f 0xb5455681bb019a 0x1cdc15687b30e5e 0x6e44e48a2f12d6)))) (q (q (q (w 0x253407a801f146e 0x17c4318644844f 0x824105818f1866 0x17540f383f71246) (w 0x17fc51281e901ea 0x6e44e486051436 0x221c3c187b3129a 0x2804357887b1542)) (q (w 0x2a045e488ea89cf 0x198e4ef894d02fe 0x148c28184e509e5 0x2fc24784d10992) (w 0x139401a448f816a 0x134426485230a06 0x2b6402080bb097a 0x2e62011cb670046))) (q (q (w 0x8c05f848f0992 0x1a7c5b38663118a 0x1dc14081790bf2 0x1b7c0358231144a) (w 0x3d40dc84e713be 0x221c3c1875b129a 0x53c50082270d5e 0x59c4f887d9130e)) (q (w 0x280400f8251146a 0xf52011ca3502ce 0x16244d9404188ba 0x51c201800a829f) (w 0x122c2348776828f 0x14e43bb41678a62 0x248c26f8be2844f 0x150c3bb43d58566))))) (q (q (q (q (w 0x12f65618958891f 0x24b2247c557091d 0x12e44b744e59082 0x198e0bd856a89cf) (w 0x2b7a39bc17b1725 0x2b7c47842cf859e 0x2bfa3ecc35306fe 0x42c585486389a2)) (q (w 0x151411348958d5a 0x25be1fa8422844f 0x209a4d9c1a91585 0xac430c4a8186fa) (w 0x70c43c874c95b3 0x2e4e2d2814890f3 0x110407881e50e61 0x3b453b47318ce2))) (q (q (w 0x8d456c4a7781c6 0xd4c1bd82d305ae 0x2ef6384895c9733 0x22725e2c00312cd) (w 0x257438489690aae 0x2f144ad8591138e 0x259a44ec96b12ce 0x2ba43064bc98e12)) (q (w 0x2d5c1d58ae988d6 0x18d45e4895d1366 0x1a1c363864d0eee 0x10f423186f70cee) (w 0xb2c1bc889d0ede 0x25ac5e2895b0726 0x118e0ff82f103fe 0x22740328c8d129d)))) (q (q (q (w 0xa7c15485d11156 0x221c3c184630502 0x25ac35289610d5e 0x118e4b38bc512b6) (w 0x35446685570401 0x259c2c889c712ba 0x22765e2895b12d6 0x271e37b837905e1)) (q (w 0x25ac2318647113a 0x13844bf446383fe 0x1c0c4b5489d852e 0x293c5d0841292ff) (w 0x42c356851496af 0x25ac48389689743 0x13925e2c7030e12 0x2f125e6c5bf0b86))) (q (q (w 0x2f160b38a39091a 0x28e45e28bcd12b9 0x2be42a184bc978b 0x1dde2348bc50eee) (w 0x139a5e2c70b12d1 0x1a9c2e84bcd8a72 0x14d459e820697af 0x1ddc4b4816709ce)) (q (w 0x59e3bb8969177a 0x1ddc4b484cb1779 0x14cc5aa8ae6840f 0x16fc27386a5149e) (w 0x1c2437e895d12d6 0x81c0b3877712d2 0x81e5298a4682cf 0x1ddc4b48bcd1779)))))) (q (q (q (q (q (w 0x59c4ad800312b2 0x23c41c5894e82cf 0x81a273c0ef01ea 0x259a246c48d0912) (w 0xe444b416782ce 0x14ce38789668073 0x14d63528a5114c5 0x2ca3bbc92d12b9)) (q (w 0x13942a389591366 0x259c51c895d0a36 0x1a94097877689cb 0x28e44ae84e512d6) (w 0x123c57c84bc89cb 0x12f61548c5a891f 0x28e44bf864d120d 0x1dde24784e512ce))) (q (q (w 0x28e43bb85a112fd 0x139624784e512ce 0x1dde32685a1120d 0x664002489792fe) (w 0x66651c8200800b 0x662100c1670b89 0xecc278419989ea 0x1a942e844f181b2)) (q (w 0x251e1548946920f 0xbea4bfc6fd12cd 0x164410049b38a8e 0x293e44b8af8948f) (w 0x259c4d985bd12cd 0x109c03387b48b7b 0x29460c98c068f6b 0x2ea257cc6a51725)))) (q (q (q (w 0x278c00f89e10eee 0x1c1438789ef13e2 0x11b41f24bcd8e16 0x35c5bd446d8052) (w 0x1b9e23b86e696f7 0x2ece184824d1765 0x4cc17380a702d9 0x34c46d40a7857a)) (q (w 0x22aa5eec95b02db 0x22ae069895702fe 0xf42134c5e504d1 0x13b43654017802e) (w 0x1b2e37e89f089db 0x282a5f1c6fd10ad 0x13a455b4bf58dfe 0x74c1a482c8956f))) (q (q (w 0x1aac1a64bf78d3a 0x1a740e98c36869b 0x30060c288c697ff 0x301e49d801d1279) (w 0xad634e81d30569 0x305e04f84bb0171 0x25644b3800312b5 0x27b400e89fc9847)) (q (w 0x1aac2068baa984b 0x151421b440d83ee 0x1c345054bab8a72 0x25ee0d5897a985b) (w 0x30d606888190e35 0xb5c4e9803d174d 0x1d6c3d980f50cce 0x1a9457b4ba7910e))))) (q (q (q (q (w 0x16c595877095ef 0x14e42a288768ee3 0x30fe0998172986f 0xc5a5d4c5471751) (w 0x166403c43178a8e 0x22562c9889480f3 0x149a5d1c1a11745 0x1b1c43a45278d3a)) (q (w 0x2d562748b5490eb 0x81a246c5a10919 0xab417c42078b42 0x27ee1e289fa85f3) (w 0x2f0a621c69d0591 0x1ac0304bc381e2 0xabe3d282ae80c3 0xcaa20acb090829))) (q (q (w 0x1bf44c2432b875e 0x17be36385ee875f 0x1272584c6fd1449 0x87c50d4c458972) (w 0x1ce2626ca25129a 0x1ce2627c11d01e2 0x175a02dcc4f00b6 0x41455e4c4f846e)) (q (w 0x1ca55ec6ad001a 0x1f5262ac009001a 0x1a7c29c81390616 0x263c00189908617) (w 0x2d8459a47d5933a 0x1a942c88c0298af 0x4ac49b87fa9807 0x1ec461c8759101e)))) (q (q (q (w 0x11a444d412b8f56 0x316e00f88e8926f 0x108a62fc01f1295 0x1afa630c4250082) (w 0x319623485390972 0x1712633c0d311d1 0x354474448d891a 0x31ce4f7854d18df)) (q (w 0x1f4a3fec7fd0d29 0x1afa3e9c35b00d6 0x16542c58c778a8a 0x31ee29c8c7698f3) (w 0x16ba63fc68718e9 0xbe2642c0650322 0x1ebc427878101ae 0xf8c47242f985aa))) (q (q (w 0x1ecc5508a4c91cb 0x79c357888710f6 0x2de418187f8949b 0x1c7c38a82b1018a) (w 0x6c121844d0ed6 0x28fc2e481f10fc2 0x1bac39f8a368037 0x2924062cb170a02)) (q (w 0xfac357887b0cce 0xc0e4ff8a3301ea 0x292407a80c50ccd 0x31651986af10f6) (w 0x1e32226c3671219 0x13dc16b83c704d6 0x32240f389b5037a 0x182c1df894b0bb2))))))) (q (q (q (q (q (q (w 0x1dc18f80570862 0x17142a4817911d2 0x147407a89c51456 0x28642e4800313de) (w 0x28fc44387b31422 0x1abc43d8aa110fa 0x31626580c51466 0x1594644860b1295)) (q (w 0xc0c3028a33018a 0x3d448d40c593fe 0xf1e0f3878e8607 0x28ca38fc0811479) (w 0x6f40f7478f8006 0xfec07e8b2883df 0x1b1c2cf86f481fb 0x14941ef8bfe8fc3))) (q (q (w 0x1a24483850f0d7e 0x1d2c24287e10d0e 0x28dc352890d1376 0x2ca62a788da947b) (w 0x8dc61980ab0521 0x16c0f2820d0416 0x111438d89ad0f3a 0x2eb456584770ff6)) (q (w 0x2a0c61c87f30c3e 0x22143d9875b0f06 0x25dc357888710fa 0x153c4ff89fd05d2) (w 0x27e44d5801913e6 0x36403583c50b9e 0x236c06d895b019e 0x27f202dc99101aa)))) (q (q (q (w 0x35459442918e16 0x27cc14889ff0f3b 0x173c06d895b0032 0x1ce4200405b80b6) (w 0x964239863a8523 0x2f24527896884b3 0x19ac100440192ce 0x28e45e242018a8a)) (q (w 0x19ae385896688e7 0x25824d5c8191819 0x26b631e86470fba 0x82a1b4c3ed06d1) (w 0xf240e185c718ea 0x1284113895c93f3 0x13ec26e87fb08ea 0x1bda250c95312c6))) (q (q (w 0x25ac27f89ad09ce 0x11e43fd857909ba 0x254c4b184a10aca 0x21ec5508a491846) (w 0x2b2c1e1806b084a 0x13d435788850fe6 0x11e426e89808943 0x140427f818d0312)) (q (w 0x1c6c40c80f301c2 0x10941e184a10e8e 0x1fcc3688acb058e 0x21ec442875b1492) (w 0x258c3578003110e 0x1042079c06b12a6 0xc1a1e1c72d1492 0xa8411c4411877e))))) (q (q (q (q (w 0x11e633b86f08473 0x1e32250c67b0ff9 0x20458044e79656 0x259c17680b289f7) (w 0x17e44af40b392d6 0x216c5548ac08cf7 0x28fc54185870f42 0x1abc43e88ed08ee)) (q (w 0x255c566891d1596 0x1fcc4bf896909ca 0x19ec2e786af110a 0x16f44ac80b3125e) (w 0x259c4b5895312c6 0x28e433589688167 0x16f64a9878a89cb 0x23c42cc85230a59))) (q (q (w 0x107c2de813d08be 0x1e0c51f8a4913f2 0x221c43e887b0eb6 0x3cc35783eb07e6) (w 0x1a24363895700d6 0x2d1c37985ff0aca 0x191c27289510446 0x2cc3558c230006)) (q (w 0x28e44ad8601125e 0x2aec39440f392ce 0x3cc33d44e58466 0x1bdc2c88bbc81e7) (w 0x191c62c896912ce 0x19ae37184628b7b 0x3ce07985bd0165 0x16443418409044d)))) (q (q (q (w 0x2564239853312ba 0xde4110447392ce 0x8864b380b301e6 0x1644385891312d1) (w 0x8844ae800312b6 0x3cc1bc895108e6 0x2ce4b386ab0166 0x257451c87771259)) (q (w 0x1c14387896912d6 0x8864b380f38e16 0x256a239c46d04b5 0x14ce1f588930d06) (w 0x16f615484cf1695 0x1402041c0830175 0x16e45f6467b81de 0x19ac4ac8201044e))) (q (q (w 0x25ac1bc82ed125e 0x259c42389690dfa 0x1052100c22112a2 0x304c285892f0c16) (w 0x2564611866b18d2 0x10f43268689044e 0x8042dd85c10dee 0x25ac1bc86a70166)) (q (w 0x254442389690dfa 0x2562059c9670442 0x28e449784010cd6 0x1c244b5896905da) (w 0x2544059895d0e06 0x259a059c9670442 0x123a0ccc95d0332 0x259c3848969112e)))))) (q (q (q (q (q (w 0x6660cc895b12ba 0x3ce4b380f312a1 0x1ed2100c3eb1569 0x22243108665093e) (w 0x255c0cc895f159a 0x2cc1c2894e8443 0x2b34278438592c2 0x29bc29983ef12b2)) (q (w 0x258c4af85c910a6 0x2cc4a78ab10332 0x22aa200c96112ae 0x221c46688830eb6) (w 0x29dc0d481ab044e 0x145c52384e30d5e 0x259c0cc84f50d4a 0x13bc4b580b3129e))) (q (q (w 0x22c09f8154882b 0x1d9c4488c450daa 0x199c443887d07d6 0xd4c310817b0d5e) (w 0x1bdc33288f10d62 0x165446681290de2 0x89c2a4864d090a 0x259c0cc80f302ce)) (q (w 0x256c059894f01ea 0x25ac20a8a3912d2 0x1f64497408b81e6 0x221c1c287b30c16) (w 0x19342ca86f70d5e 0x22c3518961044e 0x664079841512b6 0x25ac059894f12ce)))) (q (q (q (w 0x25a430384008117 0x1a9431e864d125a 0x182c43e8a3f1506 0x1804357887b1542) (w 0x259c001895b0b22 0x2564231892f12d6 0x2ce045819901e6 0x182c05986070441)) (q (w 0x21f44428a3f0fe6 0x18044b082a50d5e 0x2564231892f12ce 0x662045c0f30116) (w 0x22c17d8959079e 0x259c04589b312ce 0x60c03b408b8332 0x125457140b380ce))) (q (q (w 0x1bf42428a0081e7 0x151c2a289ff080a 0x5562ca8880827f 0x236a0b3c3350dc1) (w 0x1e744f0419981aa 0x193420242218a8e 0x1bdc5d98664844f 0x10142ca864d0972)) (q (w 0x18ac59a853b0a96 0xd7c30e42fb8d82 0x1abc4028b42866b 0x37c0454385927a) (w 0x236c1e2838505de 0x22dc29c853d13c2 0x11a426889cf080a 0xe1624f84cb0972))))) (q (q (q (q (w 0x1f020b6c54902d9 0x153429e84050b2a 0x5b44f080df11b6 0xf3e1c282ef0116) (w 0x10142ca864d138d 0x236a200c54d0a7a 0x1006160840101be 0xf3c200816d13c1)) (q (w 0x27fc385899113ea 0x1474581416d8442 0x5ec07685c5023a 0x101446d88ff0b2a) (w 0x151429c8549027e 0x1abc443875b070a 0x5b404582e912ee 0x1c2c4c883cf127a))) (q (q (w 0x4fe4fa822113fe 0x27da1c2c19913c1 0x23fc2ff835315be 0x165432684850dee) (w 0xe142a6853d080a 0x4fc4f0805b139e 0x25dc35788870f66 0x24f40b6808b05d2)) (q (w 0x1c2c4c889f5079e 0x22a09fc22113fe 0xe16177816d81b6 0xd4c1bf8adf11fd) (w 0xbc419e8198879f 0x323414083cf0756 0x1ecc3c185f913ee 0x24f403586af110e)))) (q (q (q (w 0xb2c30289cf070a 0x1006174816c879f 0x2f721e7c3cf12ee 0x323220ac2e90a92) (w 0x118e14082a915da 0xeac198c3310115 0x221c3c1846317f2 0x24f420a86af12ee)) (q (w 0x17e44fb83cf13c2 0x10563278607079f 0x181c3328297079d 0x165420284c50c5a) (w 0xf3e20a86f70b16 0x27dc20acb7f15bd 0x181c4bb893d0bf2 0xd4c1bc837f11fe))) (q (q (w 0x1c2c4c8813f079e 0x245a09fc22113fe 0xab41bf88ff06a6 0xde44bb85e70116) (w 0xcfc59a8018879f 0x2e2c5e089e088c7 0x199406f83830a62 0x236c34081b90dee)) (q (w 0xd141ce8aad0c9e 0x227459a831509c2 0x2a840d989f50c56 0x21f443d872f147e) (w 0x118c04586af110e 0x6ce62c89f70d82 0x221c45b87831429 0x1abc62382810552))))))))) (q (q (q (q (q (q (q (q (w 0xe740458b350756 0x6cc4bb86a705d2 0xe0e1e786c1127a 0xa941d5834517b9) (w 0x27fc1e7838305de 0x27cc38787091322 0x14ec202413f827e 0xf3e2a389e08707)) (q (w 0x1bf44f9822113fd 0x4fe09f8a010e06 0xf3c09f81a90331 0x1b745f48c208333) (w 0x191c2fa8b3d06fe 0x8863608c59104a 0x28044f080eb02d9 0x5b60cc89f30e06))) (q (q (w 0x11f40d983851279 0x1c0c500816d0c66 0x5b60cc89e113e6 0xbbc0d9c0d30115) (w 0xe160b6855511b6 0x24f408f84630115 0x188431589f5070a 0x27dc3608b8b02ce)) (q (w 0x27cc3818a010442 0x14fc20286970332 0x1f12110c16d0aa2 0x5b434b8221073e) (w 0x27cc3818a01027e 0xba45ee416d8332 0x2e2420e8c210336 0x1c0c500816d12ee)))) (q (q (q (w 0x5b609f819913e6 0x89a0ccc3a3027d 0x16ec2a286f70a72 0x1bf450080d513c2) (w 0x27cc0cc81a911b6 0x4fc0b689ff0e12 0x886177808a8333 0x6f414480750491)) (q (w 0x1d651f8625170e 0x27cc385854b13fd 0x89e0cc89910e1e 0x6b2124cb970705) (w 0x153c5ac87b7054e 0x14ec202812f0cea 0x27fc11382491766 0x27cc3828a010e16))) (q (q (w 0x4fc0cc89910e1e 0x101409786a705e6 0x1c1450082270a76 0x1c2c4ff870f13e6) (w 0x8fa113c1991322 0x151c4f9423f8332 0x264438589ff0e1e 0xf1439042498332)) (q (w 0x182c33289cf0c42 0x14ec2e184050c9a 0x8fc403824913c2 0x89c09f82fb13ea) (w 0x1c2c4ff870f13e6 0x6644c887051402 0x16ec3b742278116 0x22c0a2822712ee))))) (q (q (q (q (w 0x280438789f3027e 0x264438589ff0e0a 0x27cc1e780db0332 0x264438589ff0e1e) (w 0xcfc045413f8332 0x162c2ca8404844f 0x67c20d8a0c847f 0x11844d542498356)) (q (w 0xb52144c5d90bae 0x79c181836b0562 0x13f4019856f0ae2 0x1f1c27b805f01ea) (w 0xc7c3d98a491926 0x1a9460a8a3c85df 0x28343818a370e96 0xcfe07a8bd085f7))) (q (q (w 0x221c43d80cb05dd 0x63c357807704d6 0x27140f385d50606 0x28340c6833f01ea) (w 0xb54101828885df 0x19403b42898cda 0xdae46180ed0607 0x5e40cd81a5121a)) (q (w 0x3b417d89fe8707 0x19403b80e301ea 0x1da17dca0d0326 0x19400c838581ea) (w 0x283446182fb0326 0x1f7c21983d085f7 0x19b439287930bb2 0x13f41d285010406)))) (q (q (q (w 0x1ac07a892b1912 0xbea101c05f00b2 0x23a41c18c1d022e 0x230a08bc94b08ae) (w 0x2dcc02b89dd0e3e 0x61c39d811d15fa 0x11f41bf890d01da 0x23a41c18703146e)) (q (w 0x252c22b8a0d022e 0x63a08bc8e90a92 0x1eec51b42fb83ce 0x151442086be8707) (w 0x621cfc5170a72 0x80a1d2c4f518ba 0x21f443d8a3f1492 0x27742fd8a190d5e))) (q (q (w 0x27142b8833f00ee 0xbba1e7c0ed1296 0x1b7c50889dd018a 0xe944ee40c593fe) (w 0x2832177c73b15fa 0x243407682ef073e 0x133428e85c4873f 0x1ac4618c7913ba)) (q (w 0xf3c22f889f141a 0x3141c18a230e76 0x3b40bd839f13fe 0x252c1c984ef121a) (w 0x31ea1c1c11708ae 0x15942e2439f94fe 0x29244618203099a 0x21f443d8065147e)))))) (q (q (q (q (q (w 0x17ec50c86af00ee 0x252c4e284ef0a3a 0x2f444ee43cf81ea 0x288c4ff80f5079e) (w 0x252c22b8117018a 0x10c05b43cf8726 0x31c185811316ce 0x3445cc8ba302e6)) (q (w 0x1abc44387b30196 0x252c16589c51456 0x27fc22b80f5027a 0xe0c04f84bb0b2e) (w 0x45c1e781891186 0x115c0628a230bf2 0x10e08b83931296 0x2de19d829d0755))) (q (q (w 0xa22021c04318f5 0x28fc52480330ce2 0x17c06587b30eb6 0x1dc443887d10f6) (w 0x27742fd8a190d5e 0x10c506818d067e 0x27fc06280f51446 0x115c4a5839309de)) (q (w 0xe945064033822e 0x145411180f28087 0x1d2c5e880e302ea 0x1c0c51b837f0d4a) (w 0x28340c6804313ba 0x3ca02fc4e3029a 0x26dc48a411398ba 0x44c0ba816f14ce)))) (q (q (q (w 0x145c585850d0d52 0x239441d41138b26 0x44e08981030212 0x32344618281182d) (w 0x1dc3c18a230312 0x5ac03588870b56 0x1abc29c80250052 0x1efc5878be513ba)) (q (w 0x38c08181091076 0x9628b84e30d3e 0x288c0f3814316a5 0x2c2c28686a907d6) (w 0x164c0898a19004a 0xe0c019805f0a2e 0x9608b84571296 0x283453681ab06d5))) (q (q (w 0x5e41c984f50032 0x230c12482028053 0x21ec0328a3f1492 0x3d4357807710fa) (w 0xce50c8179138a 0x13bc019802913fd 0x940bc83028053 0xbbc50640339296)) (q (w 0x5e401988c30356 0x28f2019c94b004a 0x29b40d180430e06 0xcc07180ed121a) (w 0x9401483a30726 0x2772019c94b08ae 0x31451185fb067e 0x5e4014803313fe))))) (q (q (q (q (w 0x115c1c98117004a 0x297a012ca331296 0xa62cc81710b82 0x2b62019c5a11705) (w 0x1e3c4f740438566 0x79c17c405f93fe 0x19f433b8ae0818b 0x45e06d89cc8227)) (q (w 0x28b2062c2ad0189 0xab452d82d504ce 0x11f455d83128287 0xba4045416b8466) (w 0x5c62c8876e82df 0x1582101c46f0c75 0x1144124c58f0d06 0x99e32c8aa3088e))) (q (q (w 0xa26201858f0939 0x2c14ec46f0cc9 0xe84289814f0cb2 0x17fc35682e106ea) (w 0x1a4a177c4cb0a36 0x53c29c82dd0d42 0x294144800b09d2 0x8ac12786cd0356)) (q (w 0x1c423820308de 0xba428d8aff0d5a 0x18142e682ef0cb6 0x2102052c4cb0bfe) (w 0x199413386590352 0x17fc3568847014a 0x2a052c4cb0a36 0x14f442082678a9a)))) (q (q (q (w 0x38c03b42dd8352 0xb402b842d0a1a 0x18141ec847103b2 0x2b0c46c41d98a36) (w 0x14e417cc08b01a6 0xbb42dd81d90016 0x8a40bc851b05ba 0x146c16e83510756)) (q (w 0xbbc1748847014a 0x11442018248814b 0x36c4f741d9888e 0x1bf406d89f08493) (w 0x2c2a2824905df 0x2941d485c50b12 0xb740ec82e90116 0x211c35684cb0a36))) (q (q (w 0x2c2a282f8814b 0xb740ec80a510ea 0x211c28d86ad05d2 0xb762a68c6c814b) (w 0xbe609f80030d95 0xc2e2a282dd02dd 0xde443a8b970015 0xcfe37e890c8627)) (q (w 0x96431d82550059 0xea43328605085a 0x132c20b84930b8a 0x17842ff8847000e) (w 0x2292016c51d07ba 0x3bc22f811d18d6 0xd4419f890e86a3 0x15c35788870eb6))))))) (q (q (q (q (q (q (w 0x10c45d88847027e 0xf742f0802d1772 0xc4c265851d0a92 0xcfe29885c4805b) (w 0x211c02f831305f1 0x280400189f08627 0xc2c016831286a3 0xc46c402d814a)) (q (w 0xbe402f40a591b6 0x3062189c84705f3 0x21d45cb84050006 0x6ca189c31306f2) (w 0x21d45cb882105d2 0x26fc35f436b86f2 0xdd62a4836b108e 0x23aa1d2c45f14a9))) (q (q (w 0x221c3ad83a50dfa 0x6cc47443a58d5e 0x182c02b83a50706 0x147426588470862) (w 0xf3404541b38a92 0xe0c4a58a231432 0x5bc37e8c4c8707 0x1abc43e8a3f0706)) (q (w 0xefc1ed860b0bfe 0x171453f84910366 0x6ce28e84cb108e 0x2294077889f1195) (w 0xba404580d30ee6 0x182c35788870eb6 0x6cc2d685490356 0xc4c1ba854906d6)))) (q (q (q (w 0x6ce09f83130a72 0x29a441d859117c5 0x53c0a342e98a36 0x1ab428d8105163e) (w 0x2d54289800e8627 0xdae356851b021a 0x1ab4423831305d1 0xb601681b306d6)) (q (w 0x6ce4fb800313cd 0xb2174c2a91495 0x1bf44ef402d8616 0x2a5a1b5c3790617) (w 0xc2c1bac875172e 0x151442389dd06d6 0x15341ba436b805a 0x211c4ee830b06f2))) (q (q (w 0xdac4e68ad5005a 0x3fc045402d805a 0xc2e16087e681ff 0x7c0b6436b93c6) (w 0xdd600f89f282db 0x20440f88461002d 0xe0e2768010802f 0x81a09ac59f0269)) (q (w 0x4c21d2c6530812 0x4c621f8acb0e72 0x2bf200cc0190115 0xf3e4ee890d030e) (w 0x99a1e8cc050295 0x95c31d42678a7a 0xf6e15d82c887b3 0xb5a1eec7450069))))) (q (q (q (q (w 0xb2c09382d30086 0x105e3298b94880b 0x5ce04e838d02e5 0x5cc0a580811051) (w 0x106e4058be6871b 0x212a216c0d90809 0x2c1dd443381ea 0x115e2d386f0887f)) (q (w 0x294c34583e70591 0x19245d444638de2 0x127607683ce891f 0xe0e1c1800f087d) (w 0x1e2221fc54d1831 0x78416581270df2 0xab407a872d05aa 0x12820ddc2ad0376))) (q (q (w 0x164433b86950ef2 0x13360c588128943 0x22a276c2391361 0x20bc21b44f7867a) (w 0x23bc18e85390a8a 0x4f455545338726 0x252c3bb8b768ac3 0x317a2b7c9490e12)) (q (w 0x25242b7893d0e12 0x15864a685611276 0x155c2a18777086d 0x18322b7c555180e) (w 0x122420486650c5e 0x6941548bae8b13 0x232c2b780e88b3f 0x3a64a685611292)))) (q (q (q (w 0x2e422b0c5d317d5 0xcf4178456f8b4e 0x16545d5433d8756 0x3bc05945c38b8a) (w 0x23bc2428baa8bc3 0x145c49e894d0bc2 0x3a44548949127e 0x52c22f88ca8bf7)) (q (w 0xdfc12b813b11de 0x2eaa09dc47d06e6 0x315409d8373972e 0x17e412c80bf00ae) (w 0x7c2f78647128e 0x17ec15481ab09a2 0x1abc443875b1272 0x24fc28b893d129a))) (q (q (w 0xdca09dc94901d2 0xfc439f893106f2 0x24f4357813b1286 0x3a449f89490a2e) (w 0x170a09dc939129a 0x3a449f84d10356 0x3b40594373929a 0x14cc2f0893c8bf7)) (q (w 0x24fc09d83731152 0x17864a4893901d2 0x178457b80e30165 0x4ec29983731152) (w 0x2534074893f1292 0x1004498413b9272 0x252449d89390bf6 0x2ba421b43738276)))))) (q (q (q (q (q (w 0xeac12786770d0e 0xde45918b970446 0x1644483829f10ea 0x4ec49d8003127a) (w 0x3a449f81ab1292 0x2dc178424f929a 0x7ac0f684e6816f 0x25042fc8942886f)) (q (w 0x19c41588ac1086e 0x2dc1a98bbf05ae 0x221c43e87b31506 0x93c49880ed0d5e) (w 0x24d41b988a90356 0x241c11a8939128a 0x24ec001893d0b22 0x24fc09d894d1292))) (q (q (w 0x4e401440b781d2 0xcec178810b157a 0x52411187e10d12 0xdfc4008485184e) (w 0x8ac35280b711de 0x24f42c88907053e 0x252409d893b0006 0xa64a680e9127e)) (q (w 0x24f205bc51d0b85 0x2dc49d80031836 0x6a455540b78996 0x25244a68029016e) (w 0x2e5a09dc0e9127e 0x24ec5d5824f8746 0x24fc01480b70276 0xa64a4894d01d2)))) (q (q (q (w 0xa449e86fd18bd 0x2a1405740b79292 0x2ba074c9490052 0xa4555893b0a8e) (w 0x3a442081a91292 0x1ca057c0b70a36 0x2b9a05bc0bd1362 0x2043d480b5008e)) (q (w 0x210447b404781e6 0x14ec3bb88f6816b 0x1c2c382894b129a 0x1cec0bf40e99292) (w 0x232c45480f381da 0x24e40d481ab063a 0x14ec0578931016a 0xa437e894b108e))) (q (q (w 0x2be4a480e91266 0x2bc28b8ac71275 0xa60148932815f 0x24f205ac70b0dfa) (w 0x2d44a5801f015e 0x1c0c01440af9292 0xa6057893f0e1e 0x2be32789a30de5)) (q (w 0x10ea05ac0291291 0x166c5ab40e98b4a 0xaec045413b88a2 0xbc633b8b608577) (w 0x2eea18ec38b0fc1 0xd1c0454373898e 0x7460e8808a868f 0x22a19dc33b0115))))) (q (q (q (q (w 0x1a6404542c98592 0x10ee34f808a886f 0x22a228c69d0115 0xadc04542eb85d6) (w 0xae615c808a856f 0x22a19bc3370115 0x75c04541d383a6 0x77616081dc83af)) (q (w 0x22a1a5c34b0115 0x121c04543498692 0x13e627c808a890f 0x22a299cb750115) (w 0x235404545c39622 0x6d60da808a8bc3 0x22a0a2c1450115 0x15404540998132))) (q (q (w 0x187660e808a80ab 0x22a32cc7990115 0x1efc04545e78bce 0x1846308808a8cb7) (w 0x22a139c2730115 0x20a404546038c06 0x12de25b808a8cd7 0x22a34ccc430115)) (q (w 0x232404545278a4e 0x12fe25f808a8d3b 0x1f8a34fc9110115 0x2ffc04542c18582) (w 0x1aae5fb808a8d43 0x22a15ac2b50115 0x3ac04543db87b6 0x96012808a81d7)))) (q (q (q (w 0x22a1c6c38d0115 0x4fc4fe408b88c6 0x2ec12983da88c7 0x2f2c1d0837b0622) (w 0xf0205dcba3013e 0x1a4a129c00f0016 0xb22188c6c90572 0xf0636a81b9062a)) (q (w 0xcde15c83370591 0x10e2365c5630c2d 0x5cc24344398d4a 0x2c1c391438d871a) (w 0x163c61b46cd8c32 0x14c423488768df3 0x138c28c8b9e8a63 0x1c8e00f89ca8e43))) (q (q (w 0xa2394cb451309 0x237a014c0c50c16 0x2f6c394802901a6 0x28fc1e085da8053) (w 0x8844a443c19122 0x230404786e5136a 0x344380899d12f6 0x1ebc3d8884f0eca)) (q (w 0x289c28d851301c6 0x1ad2047c62506ce 0x7ac58e8a930afa 0xb4c38b86710562) (w 0xf043128623011e 0xa43488475024e 0x38c34a84f3077e 0x146c0a3858f09c6)))))))) (q (q (q (q (q (q (w 0x17242a488e7144e 0x28cc3598c5d142e 0x40c48583670a8e 0x260c3908a350a26) (w 0x151418985390022 0x2b7c3058948811f 0x242c1b3808f0f56 0x1c8451a85130206)) (q (w 0xc4c29c80111306 0x1bf4011408f8a8a 0x942e283a707b6 0xa4277860b05e6) (w 0x12cc2c780e30d2a 0x152418981470e42 0x144c62e808f0a36 0x151c2a285390022))) (q (q (w 0x23e1d385c48053 0xc4e5118b091441 0x16ac39085470052 0x151429c80110a36) (w 0x1bf450c402989c6 0x1c842a383128afb 0xc4e271851b0b56 0x252c06280250235)) (q (w 0x961d7857d0dfa 0x314164808f05e5 0x261c50d8023129a 0xd9c167408f8996) (w 0x260c50b890b1292 0x182c277808f004a 0x38c30287210a8e 0x100c2c786950a26)))) (q (q (q (w 0x220c35686850a36 0x113a012c31309c6 0x100c34a84e314ca 0x146c012812d011f) (w 0x23a012c58f0052 0x9431e8c450092 0x146c2c785130052 0x184c4df40258806)) (q (w 0x3c00586bf0772 0x15140148025186e 0x9627185470a72 0x2a84168866f1735) (w 0xa6443887b0f66 0x294a024c53d087d 0x2d045a783eb17e2 0x313a047c51b0b22))) (q (q (w 0xbdc061412d847a 0x374641811f04c2 0x3ac4f283c70466 0x279c46c863d0c9e) (w 0x155c57a8631166a 0x27bc3608c59073a 0x2a545ea40c388b6 0x306438480c281bb)) (q (w 0x16442cd85a113c6 0x27c435289070e7a 0x1b1c2cd86f08187 0x1a2c16440eb8d4a) (w 0x47e2288227166a 0x6b211ec01d0f1d 0x19942e2823904ce 0x102442c8635098a))))) (q (q (q (q (w 0x8ac34385f70a0e 0x5c459e86f71666 0x164432385ef0c02 0x41408688390216) (w 0xb3e2fc801884c3 0xc4e2a2853910b1 0xa21d7c5910919 0x56c221402983ce)) (q (w 0x21ec0148aa106a6 0x63c5a882d68053 0x2d0430980e30d12 0x56e28d86a50b22) (w 0x226c20d815f0511 0x38c0c7863d0996 0x1c5c47a85930a1a 0x146c0f3815b1342))) (q (q (w 0x263c35788870f66 0x100c20d415b804a 0x56e012898f02b6 0xf42052c0a511cd) (w 0x21720afc22b0682 0xa26314832d0f7a 0x2832128c11b04a1 0x25da196ca99154e)) (q (w 0x4fa1e3c56d0866 0x144422441b803e 0x10fe0b7899c8867 0x27f2221c1e70b61) (w 0x26e42e2448d803e 0xbfe40c82fe8a0f 0xd1c2b6c1d10591 0x176e0e982c88afb)))) (q (q (q (w 0x184e308807b00fd 0x81a314c1d302e1 0x2b72103c1470c9a 0xe0a35ac42708ee) (w 0x17341888ac90a96 0x10dc30186471132 0x4bc54f81b50132 0x315a097c5910d4a)) (q (w 0xdec21b863703a6 0x89c44e83ab044e 0x158c2a585028707 0x6a40e745038a76) (w 0x140e01289f10a06 0x44007800b14d1 0x1a942c887770a96 0x140e28d853b0a06))) (q (q (w 0x662372c5471849 0x5b4372401d803a 0x16ec285416d8a06 0x666370867f0d12) (w 0x1c2281c53b10e1 0xfa400684310c16 0x12cc201897b0cba 0xfa6012851b0a06)) (q (w 0x10c22ddc00912f9 0x3430480710bbe 0x2bfc2dd865d07d2 0x100c259851312f6) (w 0x1b8c16586310a06 0x59a038c51b02da 0x158c34a81990db6 0x146c20184b30b1e)))))) (q (q (q (q (q (w 0x152c281407180e2 0x1c60b686e300e2 0x1c6038801f08c5 0x59e35484090a29) (w 0x2d20b6c52f0be1 0x36c4f641998c02 0x151c2a78c6c87d3 0x275c3478a128863)) (q (w 0x140e11080b48967 0x47447e817b16dd 0x144e4e680b500d6 0x2ec08482a9016d) (w 0x5fc45a8373013e 0x152c60c854f16de 0x5e428985930a76 0x10dc05a806b023a))) (q (q (w 0x1cec1108227139a 0x1c421887ff13da 0xe0c0eb83e4816f 0x1cac1bd40bb823e) (w 0xa044f383ab091e 0x88405a82310be6 0x273435788870f06 0x152c60c84b900e2)) (q (w 0x23f429d82270346 0x10c44f680b701da 0x1994247860c86e7 0x8841bd83a10c66) (w 0xbdc30c820c8707 0xe0c1d587a30502 0x27941b981c3037a 0xb2c09384b90176)))) (q (q (q (w 0x14ec60c80e713d2 0x1e0c11080b500d6 0x89c2a586af110e 0x2dc07688fd0346) (w 0x1c421889ed139a 0x35441040b78a8e 0x14ec05b858f01cf 0x20721b9c54b0a9e)) (q (w 0x3c0058011021e 0x1b5c446850a8707 0x8841d48ad70cfe 0x13ac21b82270592) (w 0x210425c84310576 0x14ec2a583730706 0x2b5a1f2c2cb00e2 0x102c34882c90442))) (q (q (w 0x89c1f2844f1826 0xdcc1c18431086e 0xb2c038853b0a96 0x18ac110860c87cb) (w 0x125c20483a90cca 0x21041f285bb0a1a 0xb2c1b983830972 0x152c29d843100e2)) (q (w 0x68c42080e686e7 0x153c29d80b706e6 0x10c411043738a96 0xe0e48c80b68443) (w 0x111c01080a10465 0x74c23982b48043 0x1a1c36282950042 0x28621b82270dc2))))) (q (q (q (w 0x1c9c2c38397084d 0x129215aca83078a 0x59c5a443979582 0xb4c16880e303ce) (w 0x59e1cb867109aa 0x153c05a835315aa 0x221c3d983730b72 0x884357887d1506)) (q (w 0xea603880b70706 0xb2c09386cd0f19 0x12940de89fa87cb 0x9041b2836107ca) (w 0xe5c0b384db039e 0x31441d5828115aa 0x2a0c51f84b30752 0x221c43e87b30f06))) (q (q (w 0x1c421882270d5e 0x2dc1c18221016a 0xdcc2dc85c10a9e 0xe42120c89d02cf) (w 0x18ac048866504f6 0x90413dc3ab06f6 0xdcc2df85c10596 0x10c411381670a6a)) (w 0x241846a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,8120885333),(2,67103315912816914783772817),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,7221340040619258124874819477733385),(12,1026874047126208553),(13,4650127341642977171128645392187717407325093894),(14,1139528366421909589),(15,2072663),(16,515045625116864774940935815313),(17,139649050722388),(18,123709488275657),(19,6936718953624775114885),(20,113950667338012138410532905),(22,1013416031312355400),(25,1148540514956050552),(26,73752887684684622807498884),(27,140201625485471),(28,108210298300759652438523911),(31,129659876868988179732037639),(32,11953940565911451246596),(33,262463237633895815541051154436),(35,569512871704852527901645709457),(36,1013426478216618068),(42,8412688192242478899252),(45,7895661374394757357609),(47,138552828133500),(48,1022569605905532875519182684169),(52,180758893067900761519392292881),(56,1139534414273323063),(58,1032479775422553786822154231825),(59,66522601144328),(60,1148540514217484384),(63,7637744768021773295756),(65,62871706577752443885592718),(66,117111814070392),(69,42374132442593370208593049014884597812),(71,886442145451335927037829111906),(72,139103590383803),(73,864796144030818462),(74,1144000075379777564),(76,1148557007630098484),(80,2821365532221948958538594436570950838625902644),(82,117661972529180),(83,40877939517238254298639882952757133456),(86,824246153117728888),(87,9408965512754483560623),(89,544975689166798865),(90,1376296),(91,1139534413735559223),(93,5132016670342460933408017215643700),(97,4361243009698783186272509160251433),(98,3800484172986658922518),(100,968371787091099795),(110,13909299928128406593577),(114,3088743),(115,981897982155915349),(116,1148553159339507871),(117,140203706245335),(121,4464440858849159913489),(124,1396163717401862163),(126,31133455808773399570071559),(127,1139548157161881652),(137,74053827750395782869803165),(139,116561654906933),(140,224307217989731),(141,138551351042169),(143,1139536612759470132),(144,9076870067985173766183),(146,609133602681357536392912289938),(147,1491011),(148,1148553160883183793),(149,423332035787267096031237719812147538821151),(150,1603336999258169389),(151,77078356079878331449212980),(152,54500497985455042210354901785564954665),(154,77077101530108795473338518),(157,77078097834465200302645448),(159,14362288214),(161,421967749342159459622661977496996930535428),(162,140204712501300),(163,981902929958609095),(164,9408947485158948462749),(167,9076811514592278274198),(168,544965793629331464),(170,1148541614534811808),(171,515043811359123902082040602744),(173,4564074535794125089257942715654185),(174,1144019320927789214),(175,58337054090518173519593612),(179,76472970819351034407166007),(181,77076142290419659933319322),(182,886432171481282662989432143895),(183,12953509940),(184,1148541614467506348),(185,77077212143019243320066193),(190,13208332683068297371689),(191,1261048029784490001),(192,140195182403647),(199,4464607518425262374934),(203,140202632143007),(204,1892392),(206,26297162171447533185196040),(216,1148524020469325969),(217,1035945576267456614),(218,1148557008100057140),(219,139653010104385),(221,8377397775155182643885397886017577),(227,13134568224772871004165),(229,10773132750418941878276),(230,10773348927599370608644),(231,139648446742613),(232,95118829854772),(233,125905692565556),(235,125905155432500),(236,76171403447234030657413276),(238,1026913085091250229),(244,13208332683068834127879),(247,32644797613767974040477737),(248,1603338098971279396),(249,732948758531360015135107252228),(256,9408852905719623761991),(257,138554371768492),(259,77077064753744478157242569),(264,15237573608719084118071),(267,14905446623357811671084),(268,37056632180424777868648959363538632844),(269,106115691372716),(270,9408979019704268750876),(271,13134545706772720951337),(272,139103321989289),(273,140203236507838),(274,20937876489859058136833828505998508040),(275,139101174472756),(279,67707889638215354966122592),(280,1333105625097642020),(281,12483674284),(284,12483698833),(285,1148557009576632508),(286,8322211925),(287,9408852910117939150934),(288,76472860093846196888985645),(291,14610298719827592028177),(292,138552693194805),(293,6936696433976968110220),(295,1148541613930717345),(296,139654889734265),(297,981897982155931678),(300,138554371768461),(303,869283249305419806),(304,5172623585254272451159288867643456),(305,13208945173718607781929),(306,13209264929289064030255),(307,123708883837061),(308,59485508650031222213458178638443257922),(310,109960827437065),(311,1035925232349929606),(312,67103020796430335752749201),(313,76471273272976657831329820),(317,42208120882840212093927248688563191968),(319,463918595073040422),(321,14905446628855839596585),(322,1135017065783959624),(324,307042075775552169938994429980),(328,30830781623002576043130886),(330,106115355779217),(332,869298092913451057),(334,130855844028592),(337,56829324605287432133439569433671221335),(343,8458014894000928654900112006651910),(346,69292662217678395879027388715341545480),(347,12282388532),(348,12550823988),(349,12013690932),(352,138546787295285),(353,13909993506112669294647),(354,604183655986736918782690312392),(355,1477236208014245893),(356,1098981675118133300),(358,3800484190580992712726),(359,1040384846008320041),(364,2576138397605860767789380566040598),(365,1144053407868239968),(366,123709286883381),(367,118479379190005248588890142),(372,8301971688004395319432),(373,12282306612),(375,1144030861974249525),(376,1130533264211607716),(378,4685864852973475381279),(380,1144052858180239481),(381,4464607518425262399510),(382,9408695262138332397718),(383,123622995624126565484666912),(384,1477224663142154281),(385,544958097047863313),(386,140200551833772),(387,12101528030948740333609),(389,123151745458229),(390,1130533811484336284),(392,77078097897519442973646900),(393,1013427027972718656),(395,139102516789344),(398,1148553159608033439),(399,222655534047238),(400,123155772080181),(404,37783433323428588294578205),(405,5679322303327560766694287133089800),(406,139654889996409),(407,9408663734191759081622),(408,106115557081140),(409,106115557081245),(410,3456759802610970305608247312536236397586276356),(411,1098981124422737972),(412,1139533865322020917),(413,106115557072948),(414,58337681378905767789461661),(415,1013430327178821792),(417,10330613578273650974737),(419,103915459944500),(420,139100905906228),(421,139100905775156),(422,8523251546600273862791),(423,30528070408617471045271574),(424,1144031967324389497),(426,108211478923908318638039113),(428,108211479504938641870479433),(436,12101501009351378804744),(437,123159530176565),(438,7121262956101197553687),(439,9224241334949502181530),(441,9335065929974877265975),(442,139103255052384),(443,105015642783903),(445,106115691282591),(449,1139534413735854135),(450,544983387358887944),(451,8523220018653901873302),(454,631416521322206814367556706356),(458,7424248318089603509487971923771433),(460,1144020416680345652),(462,1148557009710751933),(463,623989789847137798515049357436),(466,1148544913069760719),(470,80273342496835),(471,9408852906269715587232),(473,32039670540121858879045636),(474,7932964725840985636894),(475,108311694327940),(476,109411205955716),(477,116008275722372),(478,124804368744580),(480,69290958628976468301644719449025577012),(481,15237402456538739040278),(483,117659959279639),(484,13134536697924534214661),(485,1008906928287907880),(486,4464575992129231691817),(487,693322591705857941982692057110),(488,56826376431345803499552908),(489,1035923583082487951),(490,4501446954581060010003),(491,1540287703718486023),(492,1135037413527748797),(493,1098981674178469940),(494,604183655912936430039434068125),(499,9002984002601856073893),(500,14228062261),(508,69827042222167),(510,7674633752569565028488),(511,807160482324201356930176049158),(512,12953509973),(514,767554863178799545422083964932),(515,8191327264457543311495),(518,9408879933364500881543),(520,12101951378110745747497),(521,1035941177416278150),(522,4464575970687882436639),(523,1148544913673674942),(525,16980295801),(526,1148557008100139191),(527,188022797295635),(528,108210962383546307593183300),(532,140204511649982),(533,1477224663142137897),(534,767554864027381304057630367766),(536,16980385845),(537,9076694405056833142919),(538,2941239),(539,16980549684),(540,9408839394920943370390),(541,16443416628),(542,1148555358832697527),(543,100613367529524),(544,1261038134985228295),(545,1031390289056833575),(546,15053020595190753755202),(548,112709740839044),(550,9297870651718048931895),(551,113809252466820),(552,16443547700),(553,1396149973305188390),(554,120406322233476),(555,9408965512754617770143),(556,3136315831685432770568),(559,1261055726500159496),(561,1753174),(562,11953868506667541897220),(563,126035128835749417312296977),(566,116561655931021),(572,1148553161353314526),(573,1612345298024800335),(574,140200686117036),(577,1148548761964470462),(578,140201625657503),(579,103915527053364),(582,16980295800),(590,5679698671254388260722214271524895),(592,631423778013390787634328690888),(595,544975690777493511),(596,9371972920119111884869),(597,1022615550695204518670360952854),(600,105015844151461),(603,1148557005482295348),(606,869299194304897169),(607,972894630654926900),(609,7969916788280344584325),(614,85771571175457),(617,15052993570294320373764),(620,1333122117302255623),(624,139101174472878),(626,631423173033954123608812273836),(627,32039670463549668084514822),(630,7674683292164526555269),(632,102762605759835960655773702),(635,106115556941876),(636,139100905914420),(637,7674624745370176069774),(641,12952436776),(642,1139534413668458560),(643,77077323008157661598580856),(646,999917878962077846),(655,1008892084880941089),(659,8707894651364685422644),(660,12618144960200965808201),(661,981897982156128310),(662,623995532539951399431013286044),(664,122609573937272),(665,106110925586484),(666,9408979014206107541697),(684,1139523968308584512),(685,1008928926306238620),(686,138553499222172),(687,9408947485157673500831),(688,9408708775686530392221),(689,1013428127551529120),(691,1603340847884836900),(692,2398324448454615752712),(693,4685720713594600153096),(694,9002857882568352636980),(695,77076658808251026444042385),(697,31133566412661804285370376),(698,869299194304913553),(699,4464535452035601326102),(702,9002812843822226120756),(706,1148541615004549255),(707,186923084324932),(708,589324446100498173024571596968),(710,1013432525396369528),(719,7674768878700193783944),(725,8523409190731657134287),(727,1771072099553707737096),(728,15368912998),(729,1062972121566273712),(734,7416460400330923974791),(737,968361341596360756),(741,15237433991081509568534),(742,15436906723),(744,1148553159809441964),(745,12953534641),(746,463918595073040425),(749,9003042535650968838196),(750,139102046625912),(752,767596575768646658959346139169),(755,1148557006153965620),(756,13208364209366475923529),(758,544969643463712806),(759,140203236532443),(761,10920936402533539455012),(762,140203236270257),(765,544975690777485329),(766,9039760383413524357277),(769,77078356052838589326934068),(775,38085258972469627871150124),(776,9408636702147627589684),(777,631411987850383259507547480116),(778,123155772080213),(779,123708883837048),(780,2150098843603716459575852614696964),(781,1842020080779714564),(782,869298640253255708),(783,1531279404750774345),(788,77077470622646494802780212),(797,1135037413527748780),(799,10330568534581466963999),(801,10469965909),(802,1648386740299874350),(812,4949472500775003036319003991818292),(813,968391031362986036),(815,1148544913472233631),(816,84632186611133314452758559),(817,4685720713594533027848),(819,1697904892972613687),(820,8227792849060059602985),(821,9408623198495705374772),(825,14905446628856175190060),(828,144295676237479092629783422816950273032236),(829,1540282755446259743),(833,9076811516241478590662),(844,1031427680707575860),(846,77078245471472032650027060),(847,9408979012556504358964),(848,8449626711987856973876),(853,1139536611752910900),(858,99135643833551885590626312),(859,8264965591174996852832),(860,7231862353554427674757),(862,1148548761762848927),(863,1135026966690889852),(869,8302003217600840179832),(872,188022327394323),(876,9076798001593164415059),(879,463918595274367017),(882,139103322161272),(883,13209409044479287631951),(891,140203706269886),(892,1013432526135009400),(899,17047224417),(906,1751936540138848260),(907,1396185707164516383),(908,1769950938648330244),(909,1787965337157812228),(910,1148544913472209071),(911,7416370328338242347144),(912,1148536116775346377),(913,65977207939137),(914,1842008532686258180),(915,1878060425020088388),(916,1144052856032010294),(918,3383607),(919,3547445),(920,373829008393240583),(921,1769972931565568044),(922,1035947774888738918),(923,1261038134314115080),(925,2302073),(927,13909993506112669270071),(928,1148555359436914878),(929,3481873),(930,117111814070405),(933,9298163434072474353694),(934,1333121018260430853),(935,139651466641510),(938,9076798001593969721415),(940,3514649),(941,3547417),(942,819740899793092661),(943,7647077554179324191286885519458312),(944,2951807851951869313032),(945,14228357240),(946,3514655),(948,1135013217291386932),(950,3252517),(951,140202632208556),(952,1319601424963223561),(953,869283245211238428),(954,1878056575655624781),(955,140204712845519),(959,126459139653673),(960,3481897),(961,3547433),(962,5172583969358076896419974768468118),(963,127006478434344),(964,1783483730447679532),(966,1819512527466643500),(968,9113547359708362563741),(975,14794766178158820032578),(976,14942340130748496445506),(977,869299194305134752),(978,3416373),(979,1540287703248609299),(982,3137847),(985,3547447),(988,1148544913673478303),(989,572023678968455199),(993,138551954997350),(996,1265563178176782358),(1001,28412966823211121684848671),(1002,117661972824128),(1003,108210298332287599078989862),(1005,3252549),(1006,13208364209366677250121),(1008,1148553159608090783),(1010,3252551),(1012,127008626180168),(1013,2287643984012358369288),(1015,3449161),(1016,3481929),(1017,3514697),(1018,9408384469777471053879),(1019,110629920931005530200719430),(1020,1878068121400131634),(1021,14610298737421724516418),(1025,86871082803233),(1029,1013423178742210624),(1031,3514711),(1032,544994935452770340),(1034,1035913683047981109),(1036,1261055727171272711),(1039,80273342496875),(1040,981897982155915292),(1041,1026900988382969956),(1043,1148555360443285679),(1045,900800198816596040),(1046,1148541615004164216),(1048,7674633752569565028492),(1049,3514721),(1050,954843394345042004),(1052,864771401797632064),(1053,1134987379439861884),(1055,10367534088020646502422),(1056,1013428677844263072),(1057,71937838568131166416920721),(1059,139103321989303),(1060,11363649245956354228265),(1062,13208332681420103868489),(1063,3481959),(1064,13134644785966536564804),(1065,13134644785966536564809),(1067,1143994578694602878),(1068,981897982156210240),(1071,963850593599782998),(1073,8302007728899263553681),(1074,819735405523927094),(1075,1035908187637710950),(1078,1008886589873487968),(1079,9408852906266024190072),(1081,657604719426961424),(1082,1148541614736023735),(1083,119860593524856),(1084,3984951637362918891525),(1087,4990042282019735149658621567631494),(1092,13134568225872584286281),(1093,105561640116344),(1094,1062963875161890992),(1098,1013428127954034847),(1100,631425893670432554441829171358),(1102,139103590424753),(1103,1261030437732663313),(1112,139654889152577),(1113,109960826789897),(1118,12618009843415648755743),(1119,1026906483659022389),(1142,1878056575655616589),(1145,123153826119745),(1148,711649014467035166),(1149,138551350992993),(1153,9335034403677772824780),(1155,1148539965200146604),(1156,2150098845719447346883892655210500),(1162,569520428339955512702639071392),(1164,139103321391189),(1165,544969643463589910),(1167,1148538315932745878),(1168,1013429776751501459),(1169,1396163716931960851),(1170,10773348927599706152964),(1171,123708883837075),(1172,4464535452035131424790),(1179,8302007728900068868255),(1187,1071986468787331217),(1194,421967749342159459622661963987299036446724),(1202,138546988908609),(1207,12101528023251822903303),(1208,139646366318689),(1209,123152013983816),(1213,8302007728900203356305),(1216,262472305868950137102397882384),(1221,2150190453584585897409895756611588),(1229,1013428127148810399),(1234,1148557009710989502),(1236,1765480330611507246),(1242,13208364209366676987945),(1244,1148541615004549240),(1245,623997346740324037168890609694),(1246,140203705229375),(1249,80273342496888),(1253,138546518958145),(1257,153933775552517),(1260,1612345298024652847),(1269,609138438938087863865838977175),(1277,1878056575655551012),(1284,79172890533919),(1288,56630687752199),(1295,262474421489161483201370275844),(1300,1012738319093439253098075930628),(1304,62871780364728738858016904),(1309,1540282755446382614),(1311,3416421),(1312,13909308954021506654230),(1313,3468379737510031573000),(1314,436896997308620808),(1316,3383639),(1318,4464575975085928947734),(1320,1261061226876813329),(1321,140203706269907),(1323,28412966863747914834034705),(1324,1540282755446104086),(1325,1396149973036736534),(1326,11437373172956055117855),(1328,6936696435076882391180),(1329,1148557009710866622),(1332,74357129233564148096352388),(1333,1396151622304055327),(1334,9297884160865784561694),(1335,1612349146651205702),(1336,725145517147291678),(1337,77076031555910372343144593),(1338,544961945942671368),(1340,1076486768202145926),(1341,9408965512753074151583),(1342,9371603588666186735681),(1344,1148555360443310255),(1345,3416405),(1347,7084207323526202335329),(1348,1148557009576886460),(1349,8191327264457543114887),(1350,13909308957866978517030),(1351,139104060145843),(1352,9408911458012673679558),(1353,262470492037476332793191841836),(1355,981897982156275784),(1357,1144020420103487504),(1358,1144053408673546325),(1360,3383655),(1362,1148557009711120606),(1366,1387141674270367780),(1367,7084207323526202368121),(1369,62871706505693199774892168),(1370,9408852905719624155286),(1371,76473634987712128990503090),(1372,8412616123095850721344),(1373,140204578291884),(1374,569519521387309359252769267859),(1375,3468379737511575330854),(1376,1531279404348096585),(1378,67102393593621030745907350),(1380,74357940935341591244529842),(1383,1148557005482746028),(1384,631418941461494533986939224198),(1385,1396146124410372127),(1386,109961632456776),(1389,1022576859608056048777142009860),(1390,12101519022649973981192),(1391,11437445230550092947487),(1394,62870636653085369849487496),(1397,1265563178176593975),(1399,440756830163169145189180882972),(1400,657599221734563937),(1401,15052921508301967499268),(1403,1148541614467752086),(1404,1148536115432775837),(1405,13489864806),(1406,1261048030589878294),(1408,7674624745369370738828),(1410,10920927395334150496294),(1411,10920801280799883444231),(1413,9076811516241478590614),(1414,1144038014705451061),(1415,1098997070764351684),(1417,37480722203628425615786021),(1418,1333105625097642022),(1419,15237506057473788264470),(1420,100066027806774),(1421,9408807852129016660127),(1424,968374535333118072),(1425,9408965501208202059959),(1426,15503130696),(1427,9408965512753745215647),(1429,222656809418758),(1430,102265051635858),(1431,75564874335441879278280861),(1432,819750800968704151),(1434,139105000005820),(1435,1135023662853726292),(1436,9408911461310067622054),(1437,86869472370711),(1438,140204511650014),(1439,1013431976446206112),(1443,1148552611127369911),(1444,126454307012693),(1446,1612349146651205670),(1447,9408852906269715611798),(1449,1612345298226036774),(1453,1130507972356915350),(1454,1148553159809417388),(1455,9297978755151536250903),(1457,124809201172684),(1458,9298185943824139460677),(1460,9408708775684718133264),(1461,1540278906820018231),(1462,8322482263),(1464,140202632265903),(1468,170428463505427),(1469,216058464477190),(1470,1148557008100319422),(1471,2547833),(1472,869299739899117598),(1474,2809977),(1476,1148557007093506231),(1478,1148557007630377119),(1479,9408852906269245431953),(1481,9408947481310657765533),(1483,140202833731774),(1485,13208332681418425950249),(1486,13208332683067693391913),(1488,8191322758108935544991),(1489,8301967182756440096913),(1490,140204712960188),(1491,113944468610484082428870684),(1494,12101519022650443767849),(1497,12819341489),(1498,7637744768020833730696),(1499,1261048032200409105),(1503,1396149973036711967),(1504,1031444175731146949),(1505,3800358072196891148295),(1507,1148548761964232863),(1510,116556353404993),(1511,9335178535360133603501),(1513,968361341193584760),(1515,1148539963723669676),(1516,124825391327875843876003871),(1517,10469965877),(1519,1396149973036736543),(1520,139102516084789),(1521,9371603588666186768505),(1523,105563585945664),(1525,9408708775685859303581),(1527,37480722203628425615786028),(1529,9408663734191356371094),(1530,123153826160760),(1532,12215189557),(1533,4464575966839457521686),(1534,32038895664264827462058000),(1536,711654507393851420),(1537,9408852906269715611783),(1538,102265185853586),(1540,74357129229057803783684231),(1541,1639378441399271473),(1542,3099395317541934088198),(1543,1144053407868239925),(1544,1148555359033942175),(1545,1130525566757953671),(1546,9076798001594171465878),(1549,1148541614467653792),(1551,1603411772693078117),(1554,139102583947384),(1555,9408852893623519674527),(1556,11216408561937858002960),(1557,139648446742581),(1558,123153691902017),(1559,1860038328989499447),(1560,4464575975086398824489),(1562,983009019209995691255138590738),(1563,123709354000504),(1564,1878069770868924493),(1565,1261055728781877256),(1566,124825391327875845084078121),(1567,67102393593621030745907342),(1568,3800466176181677662239),(1570,8781663611061588770958),(1572,13134536697925339783204),(1573,1008926177124515936),(1576,1148557008301646014),(1577,1400679964164767782),(1580,140204712976574),(1581,85770229178396),(1584,812186592452325402544458235908),(1585,124833028351988749761298454),(1586,1135030815451390076),(1587,138548935098421),(1588,999917878961954963),(1590,14228357173),(1591,138548935098453),(1592,1396163717401862197),(1593,1135030815384248444),(1595,9298172442926835679356),(1596,9408974508407993835644),(1598,10920927384338698674184),(1599,9261373541367915528231),(1600,1148555359906750654),(1602,2398292924906894180369),(1604,4464575988282216079401),(1606,10920936392637465042952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ea1b0c1e5160d 0x16fc2e082cb0502 0x89c0b3853506e6 0x8213dc2350862) (w 0x28417b8637052a 0x83c10488b30c32 0x1c52010c2cb024e 0x840e6876b06c2)) (q (w 0x13bc16581270482 0x173c1b985bf0b82 0x33c443878302ce 0x153c11080b50d5e) (w 0x2dc03884310706 0x15c05f88b28043 0x6e40eb820b0112 0xb4415582c90d56))) (q (q (w 0x1b643fc4089886e 0x1aec20486a90232 0x18640218b490e4a 0x73c04481e703ca) (w 0x38c2e782cb024e 0x9ec1d58353080a 0x17042a580210502 0x14d41b985bf0b72)) (q (w 0x1e0c3d9822702ce 0x1abc43e80cf110e 0xe0c2a78221016a 0x36405b80710862) (w 0x3544714021816e 0x8605b854f0042 0x1c4010854f15a9 0x152c29d80e7016e)))) (q (q (q (w 0x3092010c0b70a9e 0x2dc2778021003a 0x8620d8c24803b 0xf6018803d15b9) (w 0x2972021c72515e5 0x122c2d9407186be 0x28617580b48113 0x2de4ba800312ed)) (q (w 0x39e21b82270475 0x2e6a08cc2a50169 0x2b943354167886a 0x21b20e6c3fd0c22) (w 0x18bc332420f8e12 0x154429f800e8443 0x9ee23486648483 0x2cc42fb42958c6a))) (q (q (w 0xdf41bc86870a2a 0x10241118b3d14a6 0xa9635186470b42 0x199426485fb1171) (w 0x18d44bc890106c3 0x88c2e8837906fe 0x274450585f50d46 0x18041528c4b0bfe)) (q (w 0x23721b2c64701d6 0x1dc0bc817b067a 0x2d44bc806b01da 0x27ac17e433d9416) (w 0x1a2c14a84e503ea 0xcf433b86870d12 0x27442fa86a30de6 0x18041528c4b0bfe))))) (q (q (q (q (w 0x1694480864701d6 0xd844bc433d86ca 0xcf423e83790c6a 0x27441b285a51202) (w 0x3ac1528c4b0bfe 0x17d450586470c02 0x2cf463f82d6854b 0x199c2b287b307d6)) (q (w 0x191c3578577110e 0x3ec1a98a0b0d46 0xa944f9837f1202 0x172a19ec37912f2) (w 0x2c140b740fb81f6 0x1e0c07d897906c3 0x77c357888710f6 0x121424889011672))) (q (q (w 0x191c19e82230aca 0x27cc2ff89d11406 0x282c2fc80b5054a 0xd9429182c486cb) (w 0x1a2433b800313c6 0x1a8c19e86f30d8e 0x27cc2ff85f90c8e 0xb163008a0b054a)) (q (w 0xcf62d1859d1895 0x298c1b2c6311895 0x283c4d28a890b36 0x264c270867d0d0a) (w 0x96e14f825a86e7 0x2f3a1c1c47d0755 0x25c0fd43978c66 0x169400281750452)))) (q (q (q (w 0x195c3a240058716 0x169c3a240979086 0x20e26380828753 0x2e5c2688ab3001d) (w 0x20412583d087cb 0xf4a1e8c22b068e 0xe2c0ba82eb013a 0x13344638aef0b32)) (q (w 0x1b8c0bc82b70596 0x94a04ec18b030a 0x1bdc2c585950106 0x9bc1c4827704f2) (w 0x20e15b878503f6 0x162c2ca854d04a5 0x294c55a4175830a 0x13ec24d849504df))) (q (q (w 0x23f425d800311fe 0x14f42a6854904a6 0xbf4182890b02ea 0x1e1440181790106) (w 0x20e0c282b7013a 0x3c25d809b1601 0xc14040853d0a9a 0x23fc48f83e48137)) (q (w 0x242c2a488fd0006 0xb9c21980450096 0x1e1440180830136 0x6143538179056e) (w 0x278a022c2eb013a 0x27cc00180838aa6 0xbac0028a0b1896 0xe2c5f981350ade)))))) (q (q (q (q (q (w 0x11446e88b91202 0x6540c88179056e 0x25a002c18b030a 0x121c2b640458c22) (w 0x278c21d80450cd6 0xadc1718a0b0006 0x240408589f30d6e 0x55a022c8dd1172)) (q (w 0x12430880730006 0x2e5c2688549039a 0xbac1c5887310be 0x15343f0800a8093) (w 0x16c4e74097972e 0x40404b804880b7 0x1a9c1c5810b020e 0x6140c58005008a))) (q (q (w 0x1260bc8191032a 0x152447e80031215 0x2e5c133409791fe 0x43447c83d1060a) (w 0x1244018097020a 0x6140c58005008a 0x1260bc8191032a 0x25e2cc86a70abd)) (q (w 0x14e4410813904e1 0x26e11580a50a8a 0x2761168b2d02e5 0x166404e809b012d) (w 0x231c08581010716 0x140228049099a 0x6440ca81850316 0x1163dc800582f2)))) (q (q (q (w 0x1a1c378854d0b09 0x44402780510bee 0x11400286a70c8e 0x194c2ca86fa8093) (w 0x14632c8677124e 0x1bdc2c585951241 0xb8402884870caa 0xadc02480c705d6)) (q (w 0x142fc86a702f2 0x1460c58c008093 0x1bea024c0450092 0x99c60286530d92) (w 0x121a03dc07b0296 0xf44182807b0e3a 0x1440c288f91006 0x1242c88105021a))) (q (q (w 0x143538179008a 0x6540c28900808b 0x312a03dc10b0093 0x59430984ed0992) (w 0xea43a0838d0d92 0x1adc00189e30a82 0x65445c8a0b13e6 0xe2c03d81790322)) (q (w 0x1ee00280450092 0x1ec04bc1950a3d 0x1ee404b4045808a 0x94a028c00500a2) (w 0x15341508ab50b12 0x16440b885ff14a6 0x23f203dc5ef0c8e 0x1ec47f80030a92))))) (q (q (q (q (w 0xbac0c288031216 0x14400280450f72 0x1d042d2805a80f7 0x278c33b806f0006) (w 0x154c23582c90d72 0x312c530886d03a2 0x282c501856f0102 0x121c0c881951172)) (q (w 0xd341c381350cd6 0x14403d80490716 0x2d42fc8179056e 0x16002804505d6) (w 0x22dc46080031169 0x14382890e808b 0x1c145074049830a 0x16e0c2890a80a3))) (q (q (w 0x25203dc18b11cd 0x25603d80050316 0x1fc30b40978a9e 0x26e1bb80810542) (w 0x27c0568c3f09d9 0x153430b858d1746 0x22c4460809b09a2 0x64404a800502f2)) (q (w 0x140284095812e 0x160ca80951416 0x16002804900b5 0x27c2024c70f05b5) (w 0x1c14475804901aa 0x2b3c27c40498696 0xd92024c3490092 0x31442cd80518032)))) (q (q (q (w 0xc145be8ba51512 0x13d421b81450eee 0x1b8459a8050812b 0x2540db4051886e) (w 0xbac02480b50836 0x2565bf8bde8093 0x25e0698549119d 0x26e41c812f14f9)) (q (w 0x276423801d10c9 0x209c11980d30621 0x11f400f885f0d4a 0x1b042aa83970026) (w 0x20ec34b83bb077a 0x274381886c813f 0x21dc04f88571076 0x27e224844f08aa))) (q (q (w 0x151c436870f1385 0x27e41d809f1072 0x20d2056c60b0169 0x41e04f810181b6) (w 0xf6a088c70307f1 0x164411f412f8876 0x52e2458530826b 0xcf20abc6a70639)) (q (w 0x67c2de41658b26 0x5d626882e882e7 0x167a09dc6a50275 0x13ac55e41b78992) (w 0x3a635280e8839b 0x3f20e8c3b10521 0x1a9425040fd83da 0x8fe1228288845b))))))) (q (q (q (q (q (q (w 0x29a122c43b0591 0x66c08940a78702 0x66e14d80b48227 0x2d2129c6070169) (w 0xa9c05a426785da 0x9de14980b484e3 0x2d210ac2150169 0x7fc0fe40b58426)) (q (w 0x7e60ff81f883fb 0x76a0fdc1ff03f5 0x7fc0ee41db83fe 0x84e0ff82f283bb) (w 0x2fe2039c1ff00e5 0x10ec04541ff83fe 0x3fc5408a868117 0x215c35286c10622))) (q (q (w 0x41c21b83bd15e2 0x113c22a89030776 0x270c41d8449013e 0x21b400e809a84f3) (w 0x1154481810704f2 0x27c41d8449089e 0x1a7c53e409b9386 0xef404d827990ca)) (q (w 0x270c41d81070776 0xa460b788388513 0x41c04d88650512 0x43c0b180ba8137) (w 0x19fc2888a6902de 0x89c04e8b350a4a 0x115448183bb0772 0x1814224809f089e)))) (q (q (q (w 0x242204ec1071076 0xb5c16880f70562 0x26453e40bb86b6 0x18c02e80bb11f2) (w 0x207c0f382090416 0x113c22a8903075a 0x6e4302882b0892 0x221c3c187b30bc6)) (q (w 0x94c04e88390d5e 0x270c04f85f910ce 0x10dc1de83b70c56 0x9e404d81071076) (w 0x26c4e1809d1072 0x20ec1dd8107077a 0x2f8a04dc70900c7 0x11240318a69026a))) (q (q (w 0x26c625409d89ea 0x1bf442b86a5013a 0x113c22a844900c6 0x2ee3848164813f) (w 0xa4207bc1b90591 0x1ac06d8077000a 0x20ac4e1883501c6 0x149455a8be2820f)) (q (w 0x18c1dd83b9020e 0x181412989c3013e 0x1c5c55a8856820f 0xeec1dc8525021e) (w 0x221c3d9886511f2 0x41c43281e70d5e 0x17e44e1809f10ce 0x18a04fc60504a6))))) (q (q (q (q (w 0x3a45f141078e16 0x17cc0dc85e30c5e 0x41e08389c2826b 0x21940ff84510269) (w 0x27c12983b7077a 0x219c35788870f06 0x20ac4e180630bf2 0x2ec5d041358c0a)) (q (w 0x11241dd83b9026a 0x27e04f89c300c6 0x27437e86a510ad 0x18c04d886d0a2e) (w 0x2ff204ec09f1386 0x17ec5358ad30562 0x27e35788870f66 0x20aa05dc6fd00c5))) (q (q (w 0x26c4364135815a 0x27604e88228137 0x4a05dc0bb1385 0x270c04d854901a6) (w 0x146c534409b8202 0x58e03b89c28203 0x18c2f28ad117c5 0x164c41c899b1386)) (q (w 0x88c5f1420986a6 0x270c031820910ce 0x3b447c859301c6 0x2d3a104c35302c6) (w 0x191c3448ad10a36 0x215c35286f7164e 0x23e42c9820906ba 0xd4c0b180e301da)))) (q (q (q (w 0xdfc1118ad082c7 0x20e44cd8be30413 0x3b447c8593020e 0x270c03187eb01c6) (w 0xf1441a410782c6 0x38c3d98af70036 0x1dc411888710fa 0x7ac0f682530d5e)) (q (w 0x26c40f83ad03ce 0x2ec42b81071386 0x191c1dc85f68037 0x215c352801b10ce) (w 0x41c0ef83bd0176 0x219c0f381348037 0x41c00d882b0bfe 0x18c38582908037))) (q (q (w 0x219405dc9c30136 0x20aa00dc01b020f 0x215c2c886a50202 0x4064e180630dfa) (w 0x4040b1c06b0a05 0x18c00d870b1072 0x13c200dc9c30136 0x2604055820d03ca)) (q (w 0x30e430f8bad0d6a 0x1e0c03585ad078a 0x1fcc43e8a83110e 0x274080c6af110a) (w 0x6c031881f075a 0x26c0b788650a06 0x306c5f1409d9386 0x270c031809d1056)))))) (q (q (q (q (q (w 0x270c557801b02f2 0x218c439409d80c6 0x5ec0c4883911f2 0x145c2a480130316) (w 0x4e00d809d106a 0x6e03189c3041e 0x6c42f80031385 0x13744268268813b)) (q (w 0xf0c5b585010dd6 0x17a41f88a4901ea 0x21aa0c5c5c91542 0x9a43fb84dd1452) (w 0x29243d383f11542 0x186c0bf80e08417 0x26043cf84450e92 0x11ec10587030a52))) (q (q (w 0xb1c0c58061084a 0xeb41f887a710a6 0x1d6c04e809b103e 0x292443e8a3f110e) (w 0x172444287f31542 0x1abc43d819910ce 0x270c00d885f00c6 0x96433240e1826a)) (q (w 0x1dfc05f8647026b 0x1bf442b86cf00e6 0x1c2c41c81ab09a2 0x270c031870910da) (w 0x1714334886680e7 0x6ac039851d0bfe 0x174c384886d09a2 0x20d421d83bb0622)))) (q (q (q (w 0xef437e8857013a 0x41c38588390136 0x217c031882301c2 0x2d72039c9c30036) (w 0xdfc2cc8c270676 0x1cc439889f11f2 0xef41dd83110ba6 0x26c04e88350876)) (q (w 0x38435788870eb6 0x217c08380f51046 0x21b438588390036 0x18c37e88570e12) (w 0x60416b40739386 0x79c4da8c89013b 0x1cc35188670303 0x221c3d986fd10ae))) (q (q (w 0x18c357887b1542 0x3d441180e11386 0x18e00d885f020e 0x219a039c0f50301) (w 0x2ec43286df0bf2 0x18c30282531056 0x1fa00dc01b10be 0x230c32482a9026a)) (q (w 0x14e40bf86bf0bf2 0x5e42a488e90a8a 0x24344cf8a0d18ca 0x2d32031cb371446) (w 0x2ee50c86af01ca 0x2b403981c10ed1 0x1c943ef88fb002e 0x1dc00a83d7083e))))) (q (q (q (q (w 0x8f44e281870ae2 0x221c3d98a1901de 0x2a84524887d147e 0x277430286af10f6) (w 0x171424c86be802b 0x6ac0ba8545067e 0x147402b80651186 0x29b41cf40178996)) (q (w 0x1d6c00b845f121a 0x152447486af110e 0xe4c27a805f0a3a 0x1da00bca0d1466) (w 0x277403580f502f2 0x27fc0b78985002e 0x2432070ca330a06 0x165c474807702f6))) (q (q (w 0x12e407085c50a92 0x1ac50680f500be 0x5bc4c2801713ba 0x5e519850313fe) (w 0x14e402f8c771419 0x5e506805f002e 0x8f42c1873b00c5 0x3864ff80f51466)) (q (w 0x4444ff823d00c5 0x21ec617836706ba 0x27fc39d86df0d5e 0x35c56d887a80c7) (w 0x140c3578a410d5e 0x18e4ff80630236 0x94447d81711419 0x17dc0fc819881cb)))) (q (q (q (w 0x41e59e86470d0e 0x15f20bac3470591 0x28820c0c68b0cee 0x9dc119418b8332) (w 0xfc433d419b8336 0x290a0fcc9db13fa 0x83e2b285991676 0x10e118874d0085)) (q (w 0x21b2134c70b0795 0x312a13bc65b097e 0x154c6254279896a 0xf8c58742898b42) (w 0x199413180ac8523 0x1434081886c8527 0x14dc117429b9516 0x9dc20182bb0192))) (q (q (w 0x196c545829b10da 0x8be39982de8193 0x9de27f847f09f9 0xa1c141867308a5) (w 0x264c1528a048507 0xbec2814287941e 0x2a944bc863d01da 0x39c62585a11712)) (q (w 0xdd45c689010d4a 0xab401c8b7a8537 0x2a8444387b30b92 0x2b2201cc6af10f6) (w 0x179c07f829b06e6 0x280c2e68039086e 0x2a041ce88a1166a 0x1b0435282870e26)))))))) (q (q (q (q (q (q (q (w 0xe4c4d786e3058a 0x140a01cc3750d9e 0x1abc44387b315be 0x175c3138042850f) (w 0x6e420282050bb2 0x1dc01882c90a06 0x155446e817b13a6 0x10dc50389af09de)) (q (w 0x28fc3c1873b044e 0x19bc1558b7910fa 0x1abc44387b305a6 0x3dc624403181da) (w 0x280c01889e30fd2 0xb4c155866f0bf2 0x28143d98a3f0e2e 0x1abc143888710fa))) (q (q (w 0x89c21b836701da 0x174c1498a048063 0x10dc37086c50bfe 0x3de113841912e6) (w 0x188440885ff1409 0x6e462584b501ee 0x185416485570a86 0x89c20c8973086e)) (q (w 0x816357887b1542 0x3dc36184c104f1 0x3de11384370dc2 0xae43d180d50ee5) (w 0x3dc319837b040a 0x2404357887b1542 0x322102c2270062 0x59410289e30a32)))) (q (q (q (w 0x21ec55080f70c62 0xc448083750d5e 0x4e405181768193 0xaec07f853f062e) (w 0x28e2aa868b0572 0x171c36b86a90d25 0x6e42f985d7140a 0x38c05182c90a06)) (q (w 0xdec2ba88b902fe 0x188431586331406 0xdd42718227086e 0x1e0c3ad855511ba) (w 0x1abc43e8a3f110e 0x127c44685148147 0x1ac0bf875f01c6 0x1e8c28188b902f2))) (q (q (w 0x155446e84e30aea 0xc5c33f88870eb6 0x89c37086c50ba6 0x122444640f7886e) (w 0x40c2b6886c81ff 0xdec07f85150212 0x1b1418b85d301ee 0x28c370867f0d16)) (q (w 0x138c11384370d5e 0x2744018890106ea 0x15440b240a38192 0xc448083750146) (w 0x3de2ab86148147 0x142c62585d301fd 0x19fc34486c30d8a 0xf1439341038dc2))))) (q (q (q (q (w 0x40c310862b1406 0x1abc43e80f702ca 0x274405189e30a4a 0x89c01889010192) (w 0x2742018c375086e 0x36c01840a3815a 0x32419c89e28193 0xc601c8a0f0062)) (q (w 0xdaa01cc777062d 0xc44bc816f0672 0x326352839c8063 0x2a045b886c70511) (w 0x278c06988dd0666 0x5bc1bc86a501b6 0x14640b189d081ef 0x1dc30a89e30a5a))) (q (q (w 0x5ec33b868901da 0x237454089010b36 0x13dc19880e9120e 0x3dc4bc86a50676) (w 0x25540e28a028207 0x2f7c5fd835f04a6 0x974074890101da 0x35c46e83330682)) (q (w 0xab40698aad019a 0x221c3d9872f0206 0xc5407b89790d5e 0xb145028a07135e) (w 0x97c05980a281ef 0x46425e83ab1172 0x1ecc52d8bfb06a6 0x1abc44380d311ba)))) (q (q (q (w 0x3b45c989008147 0x281406988dd0146 0x1c62059c6a5058a 0x21840bc89d30882) (w 0xd4c09486450756 0x18f4240826b0566 0x293417d82d505ae 0x1abc443875b0f66)) (q (w 0x1a243aa410383ce 0x16941bf86f50052 0x40c07180ed1202 0x26bc05986af0a06) (w 0x2ce35282c5140a 0x20a0b1c4bd1171 0xc84041cc4b0616 0x2a045b886c70b42))) (q (q (w 0x59616286a503f6 0xafc2d087450035 0x1a945ad82e7087a 0x38c44f420586f2) (w 0xc2c4f182051202 0x237457c84bd1172 0x1abc443875b01a6 0xde40b7826702ca)) (q (w 0x10f42cd828882cb 0x816086837916b6 0x10e448f85a10105 0xc2c4f1820500a6) (w 0x5bc08680d311ba 0x3dc059897902ca 0x1214053856080a7 0x1dc07789010ee6)))))) (q (q (q (q (q (w 0x237425e88b900ca 0x99c0b7837901a6 0x2cbc46e40838d4e 0xaf40c181891202) (w 0x174c14f88b91576 0x5e41d582a9052e 0x1940b140a786f2 0x38c069807711ba)) (q (w 0x5bc13380a70106 0x2742e5408386f2 0x79c17d809d8f66 0x1abc281888710f6) (w 0x20c4bc80f50146 0x2b2041c2c5140a 0x27443028a0300e6 0x1cfc3d98aa107e2))) (q (q (w 0x2814357888710f6 0x9a44bc40a3858a 0x1bf402989f30146 0x29e018832d141a) (w 0x2ce04183410641 0x140442483f112e5 0x154c46e40f794b2 0x3bc48080d300f2)) (q (w 0x2cc5eb856501ee 0x20c18a800313c6 0x21ec52488870e5e 0x27cc1628a050d5e) (w 0x28c4bc80a702de 0xcb437e805313e6 0x278a018c031141a 0x1442a8834b0c2a)))) (q (q (q (w 0x1ddc360801f1896 0xbec4bc405186ea 0x166c075876f0c7a 0x14e0a2837500a2) (w 0x281432380eb00a1 0x25e2028c37500a6 0x240402880ed0092 0x12650683750132)) (q (w 0x8ec27c8469015d 0x14621b86c10c62 0x278a024c0491325 0x3ac10e80df0a7e) (w 0x37c4f1405386ea 0x1ddc0298c4b0aa2 0x155c46e407986ea 0x1240298c4b00f2))) (q (q (w 0x12650683750eee 0x155c625821d01d5 0x28341ba88dd0eee 0xdd401c89e301be) (w 0x2e942e64039941a 0x180c44c86930612 0x13a42cd8b7d036a 0x26421b80511896)) (q (w 0x1a9402481990072 0x283c1ba86c10eee 0x264c3858705141a 0x193c07540318062) (w 0x1a9402884f910b2 0x263a01cc0c90eee 0x234429f804981be 0xe406487770ab2))))) (q (q (q (q (w 0x15440244053974a 0x1564468805310b2 0x2e9401c80c90eee 0x1e6292813a80a7) (w 0x234429f80d5131d 0x12402840838ab2 0x1a9404188590aa2 0x1263bb855911a2)) (q (w 0x263c06f855711a1 0x372041c55100a2 0x204435788cf047e 0x31c0fd88e1065e) (w 0x8cc0b58c5905ee 0x7740e0825b08fa 0x2fba051c8df0036 0x1fcc2c381c50842))) (q (q (w 0x2a0c4fd87271542 0x172443e887b110a 0x238446b86af078a 0x4643328647015a) (w 0x2a0446f88d30146 0x39c2ab845b0d82 0x18c42388469151e 0x2e40d783828147)) (q (w 0x46405a821504b6 0x39c06f80a2814f 0x28c06189748147 0x316406381fb065e) (w 0x77412d847d02d6 0x2a3c2348471014e 0x1544318855701ce 0x2a4064801b00a6)))) (q (q (q (w 0x2e3435286c11502 0x25d2051c7770092 0x2b2057c9e705f6 0x179c29f807903fe) (w 0x166c5be8b3d087a 0x6c02480a30022 0x296a024c7770d82 0x38c5be835316fe)) (q (w 0x1e42d2810e80f3 0x1e600f813f0012 0x29a051c55718d9 0x3242ab846908e2) (w 0x154405140a78c62 0x28e3bb859b0016 0x104c21c85250a19 0x79c06d89e68167))) (q (q (w 0x2cc60a80ad0bda 0x1a940518b7d06a6 0x2a405340a38eee 0x1ddc35286c11502) (w 0x7c42108b12814f 0x28a059c5c91112 0x7c09f804900f2 0xc4381870f0e12)) (q (w 0x28e3ae897480f3 0x28a061c5510aae 0x30c00585430a7e 0x4fc024877700f2) (w 0x1c0c3878709003e 0x14fc4c740798062 0x1b042cd843d01b6 0x30e06f88d08147))))))) (q (q (q (q (q (q (w 0x2c2ab8551131e 0x1dfa063c7770146 0x6bc10c85090986 0x11c42e987a305ce) (w 0x2a3c1b781fb08d2 0x10741bc80a7026e 0x31c5c68a810192 0x28c00586310aae)) (q (w 0x1ddc35286c100f2 0x4fc024800900a6 0x1c0c3878709003e 0x241c30140098062) (w 0x144005859b156e 0x2404c8437028a 0x14c3bb86a50b9a 0x1c2400f813f0092))) (q (q (w 0x2601887030e1e 0x9ea03cc6a50105 0x1e631880790bea 0x2432380eb0016) (w 0x4fc3bb87030092 0xc43878709003e 0x3ac03c800e8013 0x2d2024c7770c8e)) (q (w 0x11c40b5825b03ba 0x1442ab8a8f026e 0x2e34029844b0c62 0x32435286c11502) (w 0x25d404a88fc80f3 0xfac53788148107 0x2a8416980e3123e 0x1abc443887b0f66)))) (q (q (q (w 0x10f4024875d055a 0xd4c075863d0d82 0x166c2a18b7d0bce 0x10f45c68083117e) (w 0x2df42f383530d82 0x3c2cd853f0a86 0x1c006877700f2 0x7c09f80530012)) (q (w 0x226203cc0310e1e 0x2adc5be876f061e 0x1b74074800f0ab6 0x1ddc35286330c62) (w 0x1ddc2ac80c28107 0x28e3bb8240812b 0xe454485590105 0x28c4c78095086e))) (q (q (w 0x2402485cd00f2 0x7c09f877700a6 0x288a004c0310e1e 0x642fc80398206) (w 0x13dc4c280ed0a06 0x1a9411e89c502de 0x13bc02f8af9121a 0x23ec277855d0582)) (q (w 0xc438187090012 0x14e2b880fa8093 0x2f7c46183530979 0x23a45f5890d0bf6) (w 0x1ecc55680d3062a 0x1e635788870e5e 0x10e409c804d02ed 0x2be43f081090d92))))) (q (q (q (q (w 0x24344dd874b06fe 0xcd2006c6a5001a 0x7140068bdf06c6 0x1e43d9813f0392) (w 0x261444382ad0586 0x271428182670d5e 0x2b44ee81191456 0x136384870311f6)) (q (w 0x3341af81c50285 0x28ac4e28bdf00f2 0x13450c408381da 0x13638489ef04a6) (w 0x1c2402681991445 0x26145af8576809b 0x24a204ac35306f2 0x2ce44c28b5f03be))) (q (q (w 0x1b1c2d48491081a 0x25464082230d0e 0x53432384630ae2 0x61c076834e812b) (w 0x77c0fb89850032 0x2d8a051c4f51432 0x11f459e85a1052a 0x28c2fb8b390d0e)) (q (w 0x191c04a840f01d6 0x27742fc85f50d46 0x148c01a40958bfe 0xdfc64086770d12) (w 0x17fc04a890d001a 0x27bc00386470bf2 0x1ecc5508072800f 0x256357888710f6)))) (q (q (q (w 0x302c42a80d70e29 0x1e0c021c0cd0086 0x1abc408845b110e 0x55c0e083cd001e) (w 0x271404a898502de 0x35c26940a3805e 0xc0418385b505fe 0x1d6c3f980a787e2)) (q (w 0x3c443888508b6 0x12140b781570d5e 0xa42b28c3c816b 0x2d44c286af10f6) (w 0x286430289dd07e2 0x3424284630146 0x271447d8703121a 0x36026870913de))) (q (q (w 0x3a051cc4108c5 0x247c21c85a10aa6 0x23a43ef8c6107d6 0x34c07187f30e4a) (w 0x1dc44280c101ae 0x27bc01789c50d5e 0x5444c240b580d6 0x61c03580b502de)) (q (w 0x18144ee80a313ba 0x2d60038a231432 0x20443c184610085 0xf3435781c1110e) (w 0xbc4e284f50032 0x28c00a402f8b9e 0x3405a802f08c6 0x12402680071446)))))) (q (q (q (q (q (w 0x2447d87090e06 0x77c1b040078062 0xf74296400d8546 0x261407a83cf090a) (w 0x1a2c3638565001a 0x88c33b86870d12 0x286432384191902 0xdfc5af83ce801b)) (q (w 0x1e0c524800d06f2 0x1abc443887b0eb6 0x3620c85230bf2 0x1fcc1e483690415) (w 0x21f443d8885147e 0x271450c86af0b92 0x29c0b7402f80d6 0x221c442875b0fe6))) (q (q (w 0x116c01785cf0d5e 0x1a9c24287e10d7e 0x31044c2890d1702 0x27140068a230dbe) (w 0x1c0c47d846313de 0x3601887090012 0x116c017c0cd1819 0x55c0b786bf079a)) (q (w 0x7a44868985090a 0x21ec5508015012a 0x27743028a190d5e 0x118c00689dd0f86) (w 0xc4384800911f6 0x1e0c26c802e801b 0xf34408888708c2 0x13d400c81c10d5e)))) (q (q (q (w 0x18142ff8a231432 0x1d2c104401593ba 0x27c071802f921a 0x79c20c8a2b17f6) (w 0x323413285f3046e 0x21ec550806b0f06 0x1272021c8870f66 0xcec1224049829a)) (q (w 0x24344dd80e90d16 0x17cc0dc80430092 0x1064443875b0f06 0x10e35786a51446) (w 0x166c47485530d7d 0x5bc56880d30b42 0x1261bc83cf01c6 0x1240a6810b005d))) (q (q (w 0x261435788870eb6 0x2aea021c4190086 0x17d45ad81f5052a 0x12632383791902) (w 0x61c026c1df069d 0x38c2848b39059e 0x16843a586bf0092 0xde42fc82231432)) (q (w 0x12632380eb09ea 0x197a051c18700ed 0x28a053c90d0e96 0x29c051c0ed00d6) (w 0x540218049130a 0x1c24381800d13de 0x1c018800911f6 0x3b4302802e801b))))) (q (q (q (q (w 0x79c0c780bb01c6 0x5631e86471446 0x277430282c10031 0x5437b874b0146) (w 0x56277805f047a 0x36c19885ff0071 0x243405180ed13ba 0x271400a837f06fa)) (q (w 0x56277805f0d4a 0x3400a84011309 0x2447d87090e06 0x2612003c0070062) (w 0x1ecc041400d84ce 0x1e40e486af110e 0x243457c8c66802b 0x23ec161813f002a))) (q (q (w 0x3438489dd0d5e 0x6640568a191446 0x23ec08c870904a6 0x140c0188009000e) (w 0xc400488fb000e 0x1c2aa832c800f 0x1c0c00389f11856 0x1a2c34c40098062)) (q (w 0x241138019166a 0xcb400f870f1342 0xc438180070046 0x2460785028013) (w 0x1c4d0832d13e2 0x2601887030e1e 0x3621b82270dc1 0x3542f9816f04e5)))) (q (q (q (w 0x173c08f89df0372 0x221c3c180190c0a 0x268406d8a250d5e 0x56381801f0e1e) (w 0xcb400f80db0031 0xbe0048031000e 0xc401785f90029 0x560048007065a)) (q (w 0x5400480db0a05 0x1c0c38780071342 0x79c3eb40078062 0x21ec55088870f66) (w 0x3c00880128013 0x1ddc2a5853b0016 0x7c09f80070027 0x1c1454e8006802b))) (q (q (w 0x56382801513e2 0x263c00e884712e9 0x1c00a8505005f 0xe607f850a8063) (w 0xc400e88471631 0x1c00a802f0a9e 0x5d200ac0070a8e 0x54160402f8c52)) (q (w 0x2cac14140318e16 0x79c0148c8d07ea 0x1abc44387830f66 0x121c474404380d6) (w 0x18a411480d50592 0x10c4c280e5056e 0x9442c8845104a6 0x1c2c51589c5000e))))))))) (q (q (q (q (q (q (q (q (w 0x1dc40e54043802a 0x2cc476842b084e 0x1c9c06c85870486 0x271450c8b6513f6) (w 0x10c51f8a8313ba 0x221455087f30062 0x2774357887d10f6 0x543858bcd1446)) (q (w 0x1644601887e8063 0xbc3b740438d4a 0x1934378868b0426 0x94435285911016) (w 0x1c00a80db08a2 0x2d4a017c25317ce 0x1084278803d07ea 0x2ae44ca85c91872))) (q (q (w 0xbc541898d1332 0x21ec4428aa10fe6 0x267c4cb86af10fa 0xbe00a8031131e) (w 0x1afc0a3864d1521 0x944637854d0a7a 0x1c2c5e68015000e 0x69c4684031805e)) (q (w 0xed444f80d5115e 0x1d6c550808f01c6 0x56c357888710f6 0x18144ca85c9015a) (w 0x5412880071836 0xbc0188997131e 0x17c38587d4805f 0x912017c015005e)))) (q (q (q (w 0x34c07f83e7061a 0x8b447481ad0472 0xebc57b8b9702c2 0x1bc4364868b0a92) (w 0x138c02186830926 0x1a9401780250a2e 0x5412880070b22 0x3fc186808a8063)) (q (w 0x23440d6823901a6 0x152436480310e16 0x124c5cb86f102c2 0x2bdc3418043075e) (w 0x1a942718517004a 0x5412880070b22 0x19d423c4031805e 0x11741958c5a807b))) (q (q (w 0x1ac18083070a92 0x22143ad87f304a6 0x13bc00386af110e 0xc409f83f1005e) (w 0x173c00a870b1446 0x4fc3fa82508093 0x543858a230062 0x18f435e890c80f3)) (q (w 0x2a8403087dd1876 0x1724443887b0eb6 0x9440248a190d5e 0x288c4e28031027e) (w 0x1c2c00a8079130a 0x1e65c2867a8093 0x1242b28599121a 0x1c2c51189dd07e2))))) (q (q (q (q (w 0x4fc00a8251000e 0x1fd44b640498062 0x1a2c06986988107 0x88437884b1049a) (w 0x12e45cb864d11a2 0xbc00383130a92 0x20c3b7822b0d4e 0xc409f898d132e)) (q (w 0x23e00a82510092 0xb1c21286e70415 0x2a8403087f310a6 0x21ec4428a3f1492) (w 0x1862e483f110fa 0x46c04789950d5e 0x267c04182cb1312 0x4fc024898d132e))) (q (q (w 0x20e00a82510062 0x15942cc807911e9 0x26344cb83f10106 0x5412880070092) (w 0x1992024c031027e 0x6b415084f3183e 0x21f43b7838b147e 0x4fc04a86af130a)) (q (w 0x171450c8a230062 0x2e5c2a4851d0996 0x2b4326803d14a6 0x151438585390d7e) (w 0x124017860504a2 0x1c2c63c8007002a 0x54017800704a2 0xabc311881080f3)))) (q (q (q (w 0xf02041c3270382 0x19942798621077e 0x1a740d686b10542 0x25b43b7838b056e) (w 0x2a840f4808300e6 0x221c43e887b0f66 0xc409f84ef0d5e 0x17244cf85cd0832)) (q (w 0x132c2e28997132a 0x15244688b970a3a 0x2b4326803d14a6 0x181412880790626) (w 0x1c00a8049005e 0x165403c83128063 0x54128802f0062 0x1c2c639402f800e))) (q (q (w 0xe3a018c015000e 0x145413a82e502d2 0x1afc20485f7188a 0x1bdc34386c90062) (w 0x17c2c88b3d14a6 0x1a8c32380070bde 0x1c2c00a8251005e 0xc42f78c768063)) (q (w 0x1c128802f0e16 0x145c1d24049802a 0x1e63dc821280e7 0x1d6c0358c3b121a) (w 0x1cc09f86af110e 0xc44ee80490332 0x1c128802f0e16 0xc601785ff002a)))))) (q (q (q (q (q (w 0x37c5d984b10591 0x202c23788d10cca 0x263c2f78859098a 0x1a2c323803d0dee) (w 0x1f542c88b3d0d92 0x94401780070062 0x984083403d802a 0x311428a82750096)) (q (w 0x1a1c01e84090bee 0x164459e8a530dee 0x1a8c32380070faa 0xc400a8251005e) (w 0xc40038313007b 0x117c03c88f48093 0x1d6c2a488d100d6 0x1cc09f86af110e))) (q (q (w 0x94400387870092 0xc44c68015005e 0xbe01785ff007a 0x802018c0150491) (w 0xf617d802901c6 0x288c4c284151219 0x12e076842c8093 0x18e40ea83e105e1)) (q (w 0x288c36f898480f3 0x1bdc24980428107 0x164427185170d06 0x44007809a811f) (w 0x36c4ba40958016 0x1b1c16e80948147 0x2e5c2c886a50dea 0x1fd405b40a7800e)))) (q (q (q (w 0x45c053813f0366 0x2efc06d88fc814f 0xab435788870f66 0x29c1bf83530146) (w 0x1a2401e40a3805e 0x1bdc31e86a50dea 0xd4c01ec0070b22 0x2ce281802e814f)) (q (w 0xf435740a38146 0x1bd436387350a56 0x1c3528591172e 0x1934110877e816b) (w 0x14f458c40bb8972 0xa7c05d89750a56 0x28c01780b508fa 0x38c13740c1800e))) (q (q (w 0x2416b83eb0c7a 0x1ecc2c881e70052 0x12c4824029910e 0x1ecc0148a1d13ce) (w 0xdfc11a86af110e 0x2d4060835308fa 0x12e0518007005e 0x153405acb1912e9)) (q (w 0x279a060c0070096 0x1abc01e80c39692 0xd4c01480c2807b 0x153406086af007a) (w 0xf600380a30096 0x2dc00187f51399 0xf601e813f0366 0x1a0c04783a31229))))) (q (q (q (q (w 0x1c2c886a50a2e 0x252025c03d005e 0x15140038b970a72 0x25a047c007007a) (w 0x1abc44387b318e2 0x12c09f803d000e 0xbc281808f06a6 0x25603881ba811f)) (q (w 0xf429c85450a55 0x18f42414097800e 0x2e5c36f82fb152e 0x1cd2051c0f5000e) (w 0x1c5cb80a30a72 0xf45cb80970a8a 0x12c09f808f000e 0x3060f3891a8147))) (q (q (w 0x14e4470854d0e69 0x2754482806b08be 0x25c07a873b0182 0x11f41bf829f0176) (w 0x4fc04780a306a6 0xbc003803d0096 0x3c005801a807b 0x3e25c800b8022)) (q (w 0x41c2fb804f1569 0x1a1c3238a530d46 0x1992008c591167a 0x2c025c4c50c6a) (w 0x23e0088409009f 0x2c2e984c50539 0x17bc21484170d92 0xbc003803d0c8e)))) (q (q (q (w 0x14842048010812f 0x12e42ca83a30b8a 0x11f414f804f06fa 0x1c2f7802f012e) (w 0x2a008c03d0c8e 0x17bc20b804f8a8a 0xf40ff8198812f 0x95434582448147)) (q (w 0x165419d8665167a 0x12c00580a30972 0x4404b847d053e 0x1c01e85ef0c8e) (w 0xbc1338011805e 0x4342198ab4807b 0x5c43bf80790136 0x2c8c0e686890d16))) (q (q (w 0x2e5c00586a70b22 0x10f203cc87506f2 0x38c2b281df16b6 0x18f458b83550be2) (w 0x2a844f2862d0cca 0x269c43d80611492 0x6cc00186af07e2 0xf403c813f00be)) (q (w 0xb416586e3002a 0xde45cb800b098a 0x1c017801110ea 0x29245508358807b) (w 0x1abc43d81290ede 0xa7c0b8813f0366 0x44353802d007a 0x5bc2a28007005e))))))) (q (q (q (q (q (q (w 0x21d41bc8b970016 0xf6003802f0022 0x21ec0fa8a490545 0x17d402586af09ca) (w 0x1a1c344868b027e 0x10a45a385650b22 0x2c01e86470446 0x441bc8875172e)) (q (w 0x30aa008c02f000e 0xbbc018403d8dfa 0x5417c40318022 0x5459b89f080c3) (w 0x5414289de80f3 0x54633409b8022 0x1c2a48011007a 0x14e4005403d8062))) (q (q (w 0x14e4420800a8147 0x30628b81a3126e 0x230a063c0150e51 0x73a064c90d0bf6) (w 0x35430e40dd8dfa 0x1c5c1408a6d0756 0x28dc51181e7191a 0x1e41c980070b5a)) (q (w 0x1abc44387830f66 0x31c059806b002a 0x44017803d0136 0xeac27b81ce81bf) (w 0x8dc04f890f0346 0x17cc646828104ca 0x1bf45178a2503ce 0x1c059806b01be)))) (q (q (q (w 0x221c3c187b300f2 0x26c357887b1542 0x44063802f007a 0xbc01e85028167) (w 0x8dc15884e681bf 0xb4416b803b0c82 0x17cc6188009191a 0x28dc5158a2303ce)) (q (w 0x1abc44387b30f06 0xac4307403b80d6 0xfbc132823701cb 0x30c40048c8d05a2) (w 0x28bc51281e70be6 0x37c035803b0dfa 0x1e409380b306a6 0x2a8444387830f66))) (q (q (w 0x26c00a86af10f6 0x122004c011018e 0x243201dca37089a 0x152406088e90cc6) (w 0x288c04181e7027e 0x31c00a8007146e 0xbc04d806b0012 0x27c48740498022)) (q (w 0x17cc0608265046e 0x1e0c550813f14ea 0x21ec36f81e70f66 0x1abc5178a25110e) (w 0x1c03580490dfa 0x44063802f0136 0xbc01e85030012 0x210429c804e8013))))) (q (q (q (q (w 0x6a463340498a2e 0x20e0178015000e 0x8c463e81bf0081 0x260417f87db0156) (w 0x117437384450ff6 0xfc429483070602 0x1ac0418049027e 0x292455087f304ce)) (q (w 0x21ec442875b0f06 0x28ac51186af110e 0x1c2d68a37138a 0x4404d802f002a) (w 0x10601884ef0012 0x1bf40188b0d000d 0x240b780110082 0x165c0054009805e))) (q (q (w 0x6f420240318a72 0x19bc03c8c490792 0xd9c09f8bbf0092 0x31c51587bb01da) (w 0x221c3d98a1902de 0x28dc357887d147e 0xf400380df002a 0x10604d8011005e)) (q (w 0x1e45b286b50569 0x28644e2806b0182 0x1abc44287f310fa 0x26c008800701be) (w 0x54486837b046a 0x3846174083805e 0xd4c041813f070a 0x242f283930b5a)))) (q (q (q (w 0x28dc357887b00d6 0xbc00380df002a 0x18a041c09b0022 0x4fc07a838501c2) (w 0x242f283930b5a 0x26c06f806b000e 0x4400a8a37005e 0x20c30e83aa80c7)) (q (w 0x12403c804101aa 0x1c0b780c700c6 0x17e4008802f007a 0x44c19b40418012) (w 0xdc40dc80d511d2 0x174c11883310192 0x10414082970552 0x1e435788870f06))) (q (q (w 0x5bc06380630092 0xf404d80df000e 0x1060088015005e 0x18e017803d02dd) (w 0x230c03180f3018d 0x6a40d58a6d11d2 0xe4c00a85ad0082 0x26c0038011005e)) (q (w 0x1ad425381d08083 0x286c2548add0202 0x13d402480790bf2 0x272403580090bca) (w 0x22143f980c7145e 0x10437e816f0d5e 0xbc01e800701be 0x2e9a031c09b0022)))))) (q (q (q (q (q (w 0xc21d80230bc2 0xd4c031813f06a2 0x31c47584f70756 0x5bc35788870f66) (w 0xbc01e80410dfa 0x37402040638022 0x1782041c13d0022 0x251a04fc3ab06a6)) (q (w 0xcc4325883104b2 0x231426885f9013e 0x117c0bf811d121e 0x10ec024813f01ea) (w 0x18c04189f10046 0x31c0358009002a 0x1abc443875b0f66 0x37c02086fd02de))) (q (q (w 0x44017803d000e 0x17f419b40098136 0x6e414b83310ba6 0x221c3c182810462) (w 0x17ec487837b0d5e 0x31c04d80df1536 0x2414f803d02de 0x4402086fd005e)) (q (w 0x35412289f08047 0xae40dc802311d6 0xa5c2e982310662 0x221c3c180090502) (w 0xf404d80df0d5e 0x4402086fd005e 0x23142fd83988013 0x240d181ab121e)))) (q (q (q (w 0x26c01e80410dfa 0x2601780070022 0x14e42e285950015 0x4628e85450996) (w 0x2cfa011c0ad0011 0x11bc005403d8a3a 0x10628d8563067e 0x2420c802d03fd)) (q (w 0x18e01780070046 0x1c35780a70051 0x306c0d480b50186 0x2420c802d0bfe) (w 0xa60178023000e 0x21ea041c9bd05ad 0x1abc0578887013a 0x3d42ff89e703ce))) (q (q (w 0xa409f80b70006 0x10640038023005a 0x1e2014c02f0012 0x6a4014801518de) (w 0x1e406e802f000e 0xbc00381a90052 0x251c44f88c480f3 0x221c31e80410eb6)) (q (w 0x79c357818f00f2 0x1bf44878a2501da 0x1844cd84cb0076 0x1c00a802d018e) (w 0xbc01480090832 0xa600485ff0046 0x16b4456836d0605 0x5e40118025027e))))) (q (q (q (q (w 0x1064003802d0356 0xee0048029005e 0x18f43d9808301f5 0x1abc0c7888710f6) (w 0x79c012813f01ea 0x2401480110076 0x22ec4538023000e 0xec07a807700ca)) (q (w 0x5e40118025027e 0x4401781ab0346 0x17fc0048029000e 0x9ac072403b8012) (w 0x5f454682d705aa 0x3d451781e705f6 0x21ec55088870f66 0x5c37e8a1b0d5e))) (q (q (w 0x31c30285ad0a3a 0xec20c8015005a 0x9409f802f00c6 0x8c00380090052) (w 0xec00b86fd0e9e 0x18c01480250a3a 0x16b400a802f0012 0x29e42854007800e)) (q (w 0x1bd437b86891826 0x1f8400540098d4a 0x81c0054015972e 0x5e28d854d0a7a) (w 0x2a011c59b0015 0xa63bb805101d6 0x10141af83630f11 0x11441a385da805b)))) (q (q (q (w 0xb54158822e805f 0x144011403b85ae 0x8e3528b7d0eee 0x2e5c37a86c70015) (w 0x13e2020c5910d4a 0x1a945d280290c9e 0x191c2f7808e80c3 0x1bdc1bc89070452)) (q (w 0x2a031c5910c8e 0x5c29e854d0176 0x42460440778542 0x20e29f800a80f3) (w 0x285a047c69b0521 0x99c4c1409b84a6 0x744238982813b 0x36c2aa89ec803b))) (q (q (w 0x1504005409f97b6 0x8540db40a78aa6 0x2f6c57c8970815f 0x2ce04f8a331416) (w 0x2d618d83250f11 0x12b405881530b6d 0x23040c389db04da 0x2de2a9800a8163)) (q (w 0x2ab2061c721014d 0xd8c1468237016a 0x1d0c41b8bdf0162 0x1d5c3ad87a50e5a) (w 0x230452887530ea2 0x2c64ed80ed144e 0xccc5b880af0065 0x92c21c40af897a)))))))) (q (q (q (w 0x11c2a9815f0066 0x2bc23e83410102 0x1c6c3ca80b1034a 0x30c4ed8bc316f6) (w 0x36c06b80cd13da 0xab408c83931382 0x28d40cc8a21030e 0x282c059890b0dfe)) (q (w 0x27404f8a3317b6 0x28cc3bb85dc808f 0x2f6c057c70d0e0e 0x11e023899d1416) (w 0x2da058c6a514f5 0x10f437b86c70c9a 0x2f6c02381ff06f2 0x11c2a98032808f))) (q (q (w 0x282c37f8a3517b6 0xce4ce8be11466 0x1a2407f80890a15 0x227459a85dd0cfe) (w 0xfa2023c3450c56 0xe4c05740338066 0xce5ed8a0b0066 0x22628b897b186d)) (q (w 0xca057c1a90d95 0xce5ed83e90a92 0x13a059c2a10171 0x1524473404f8b1e) (w 0x44405aca0b01a6 0x2de01989fd146a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,8120885333),(2,100609676443681),(3,121),(4,77077507502624395243356350),(5,14631420108),(6,1139548160517480500),(7,123709689569484),(8,1148541614333436064),(9,140204712927447),(10,9408947486808954355871),(11,1148541614467653789),(12,1026874047126208553),(13,9798992004),(14,139103321989240),(15,2072663),(16,16980295892),(17,1148557007630352436),(18,123709488275657),(19,6936718953624775114885),(20,9408979023553499947060),(22,8032601757908981983470255819898884),(23,1031422182813835316),(24,1013432526000717983),(25,14429388853),(26,73752887684684622807498884),(27,140201625485471),(28,609137834143091622829824270512),(29,51510140682738183356459431167650938902),(30,1013431976244879520),(31,129659876868988179732037639),(32,1148541614467678398),(33,631418941572179510276503748808),(34,117661972430864),(35,76473007672306784240115832),(36,123709488275616),(37,1071980420131061933),(38,50476379540005569981317142),(39,1013432526336352469),(40,1148557009710850100),(41,15237447501880391680031),(42,8412688192242478899252),(45,86869472190497),(47,138552828133500),(48,1148557008570081332),(49,9408879932815282020528),(52,180758893067900761519392292881),(56,11437373171306787676191),(57,9408879932815282184399),(58,1032479775422553786822154231825),(59,631418941572174983583574925353),(60,74357129229057803783757959),(61,85769960562721),(63,7637744768021773295756),(65,139102516789452),(66,117111814070392),(68,8302003224200124440696),(69,5172623587369781959535593306685492),(71,1031443076353794181),(72,139103590383803),(73,864796144030818462),(74,68627683591982260999249256668574588959),(75,1148544913673724094),(76,1148557007630098484),(77,8053882920),(78,106110925586472),(79,16979525685),(80,12281348136),(81,123709354000588),(82,117661972529180),(83,14295875741),(86,1646632),(87,8302003217603054772344),(88,1148555358362935455),(89,7674624737122832187528),(90,117106042208309),(91,139652271898677),(93,631418941572138969631238234153),(96,1013428127954116767),(98,3800484172986658922518),(116,140202162356383),(124,1396163717401862163),(126,3800470679781909127175),(127,129756265242800),(136,8523620439),(137,9039773895311985205405),(144,9076870067985173766183),(146,609133602681357536392912289938),(147,1491011),(148,1148553160883183793),(149,423332035787267096031237719812147538821151),(150,1603336999258169389),(151,959370085729984564),(152,54500497985455042210354901785564954665),(154,9298230995219213844621),(157,9408875425917187055816),(162,140204712501300),(164,9408947485158948462749),(165,14966988920),(167,9076811514592278274198),(170,1148541614534811808),(171,140202430881951),(174,1144019320927789214),(179,11474338738489728098345),(182,886432171481282662989432143895),(183,12953509940),(184,1148541614467506348),(185,905329638645047431),(191,1261048029784490001),(192,1130498624762978356),(197,8053899304),(203,140202632143007),(204,1892392),(205,12483698728),(206,26297162171447533185196040),(216,1148524020469325969),(227,13134568224772871004165),(232,3763523147339181645830),(233,125905692565556),(235,125905155432500),(236,76171403447234030657413276),(237,1026915284114505769),(247,32644797613767974040477737),(249,732948758531360015135107252228),(252,103371053684300245210218527),(253,1035923583015108649),(254,1035927981061619753),(257,138554371768492),(263,631417430340685599752828747784),(264,15237573608719084118071),(265,12886392873),(267,14905446623357811671084),(269,106115691372716),(271,13134545706772720951337),(273,140203236507838),(274,20937876489859058136833828505998508040),(275,139101174472756),(281,12483674284),(286,8322211925),(290,959370086669647924),(291,14610298719827592028177),(295,1148541613930717345),(297,1876008),(300,138554371768461),(301,8707732500884695056524),(305,13208945173718607781929),(312,11879456808),(315,1540278906820091926),(319,463918595073040422),(332,869298092913451057),(337,56829324605287432133439569433671221335),(347,12282388532),(348,12550823988),(356,1098981675118133300),(358,3800484190580992712726),(364,2576138397605860767789380566040598),(376,1130533264211607716),(378,4685864852973475381279),(386,140200551833772),(392,77078097897519442973646900),(399,222655534047238),(404,37783433323428588294578205),(408,106115557081140),(409,106115557081245),(411,1098981124422737972),(413,106115557072948),(417,10330613578273650974737),(445,106115691282591),(449,9408708775685859410080),(458,7424248318089603509487971923771433),(473,32039670540121858879045636),(481,15237402456538739040278),(483,117659959279639),(490,4501446954581060010003),(491,1540287703718486023),(492,1135037413527748797),(500,14228062261),(510,7674633752569565028488),(511,807160482324201356930176049158),(514,767554863178799545422083964932),(515,8191327264457543311495),(520,12101951378110745747497),(532,140204511649982),(539,16980549684),(541,16443416628),(543,100613367529524),(545,1031390289056833575),(546,15053020595190753755202),(552,16443547700),(555,9408965512754617770143),(556,3136315831685432770568),(559,1261055726500159496),(561,1753174),(562,11953868506667541897220),(563,126035128835749417312296977),(566,116561655931021),(573,1612345298024800335),(574,140200686117036),(578,140201625657503),(582,16980295800),(597,1022615550695204518670360952854),(603,1148557005482295348),(606,869299194304897169),(626,631423173033954123608812273836),(632,102762605759835960655773702),(635,106115556941876),(641,12952436776),(643,77077323008157661598580856),(659,8707894651364685422644),(662,623995532539951399431013286044),(665,106110925586484),(688,9408708775686530392221),(691,1603340847884836900),(692,2398324448454615752712),(693,4685720713594600153096),(697,31133566412661804285370376),(698,869299194304913553),(707,186923084324932),(725,8523409190731657134287),(727,1771072099553707737096),(728,15368912998),(737,968361341596360756),(742,15436906723),(745,12953534641),(746,463918595073040425),(759,140203236532443),(761,10920936402533539455012),(769,77078356052838589326934068),(779,123708883837048),(783,1531279404750774345),(797,1135037413527748780),(799,10330568534581466963999),(801,10469965909),(816,84632186611133314452758559),(821,9408623198495705374772),(828,144295676237479092629783422816950273032236),(829,1540282755446259743),(833,9076811516241478590662),(844,1031427680707575860),(848,8449626711987856973876),(872,188022327394323),(879,463918595274367017),(882,139103322161272),(891,140203706269886),(892,1013432526135009400),(899,17047224417),(906,1751936540138848260),(907,1396185707164516383),(909,1787965337157812228),(911,7416370328338242347144),(913,65977207939137),(914,1842008532686258180),(915,1878060425020088388),(918,3383607),(919,3547445),(920,373829008393240583),(921,1769972931565568044),(923,1261038134314115080),(940,3514649),(941,3547417),(944,2951807851951869313032),(945,14228357240),(946,3514655),(950,3252517),(951,140202632208556),(954,1878056575655624781),(955,140204712845519),(959,126459139653673),(960,3481897),(966,1819512527466643500),(968,9113547359708362563741),(976,14942340130748496445506),(978,3416373),(982,3137847),(985,3547447),(988,1148544913673478303),(996,1265563178176782358),(1001,28412966823211121684848671),(1002,117661972824128),(1008,1148553159608090783),(1010,3252551),(1013,2287643984012358369288),(1015,3449161),(1016,3481929),(1031,3514711),(1036,1261055727171272711),(1046,1148541615004164216),(1048,7674633752569565028492),(1049,3514721),(1055,10367534088020646502422),(1063,3481959),(1064,13134644785966536564804),(1079,9408852906266024190072),(1083,119860593524856),(1084,3984951637362918891525),(1093,105561640116344),(1098,1013428127954034847),(1102,139103590424753),(1103,1261030437732663313),(1118,12618009843415648755743),(1142,1878056575655616589),(1145,123153826119745),(1155,1148539965200146604),(1164,139103321391189),(1169,1396163716931960851),(1170,10773348927599706152964),(1187,1071986468787331217),(1194,421967749342159459622661963987299036446724),(1202,138546988908609),(1207,12101528023251822903303),(1216,262472305868950137102397882384),(1221,2150190453584585897409895756611588),(1236,1765480330611507246),(1244,1148541615004549240),(1253,138546518958145),(1257,153933775552517),(1260,1612345298024652847),(1284,79172890533919),(1288,56630687752199),(1295,262474421489161483201370275844),(1304,62871780364728738858016904),(1309,1540282755446382614),(1311,3416421),(1313,3468379737510031573000),(1314,436896997308620808),(1316,3383639),(1321,140203706269907),(1323,28412966863747914834034705),(1333,1396151622304055327),(1336,725145517147291678),(1337,77076031555910372343144593),(1345,3416405),(1351,139104060145843),(1352,9408911458012673679558),(1353,262470492037476332793191841836),(1360,3383655),(1366,1387141674270367780),(1371,76473634987712128990503090),(1375,3468379737511575330854),(1376,1531279404348096585),(1378,67102393593621030745907350),(1391,11437445230550092947487),(1397,1265563178176593975),(1403,1148541614467752086),(1404,1148536115432775837),(1405,13489864806),(1406,1261048030589878294),(1413,9076811516241478590614),(1415,1098997070764351684),(1418,1333105625097642022),(1421,9408807852129016660127),(1424,968374535333118072),(1426,15503130696),(1429,222656809418758),(1436,9408911461310067622054),(1438,140204511650014),(1460,9408708775684718133264),(1462,8322482263),(1479,9408852906269245431953),(1483,140202833731774),(1485,13208332681418425950249),(1486,13208332683067693391913),(1494,12101519022650443767849),(1498,7637744768020833730696),(1499,1261048032200409105),(1504,1031444175731146949),(1507,1148548761964232863),(1513,968361341193584760),(1516,124825391327875843876003871),(1517,10469965877),(1530,123153826160760),(1537,9408852906269715611783),(1542,3099395317541934088198),(1544,1148555359033942175),(1549,1148541614467653792),(1554,139102583947384),(1555,9408852893623519674527),(1556,11216408561937858002960),(1558,123153691902017),(1559,1860038328989499447),(1562,983009019209995691255138590738),(1563,123709354000504),(1564,1878069770868924493),(1565,1261055728781877256),(1568,3800466176181677662239),(1577,1400679964164767782),(1585,124833028351988749761298454),(1588,999917878961954963),(1602,2398292924906894180369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755598 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1214069808511cd 0x2161f4899d016e 0x26a05bc485014d 0x28cc1928aad038a) (w 0x7ac066855512aa 0xab40388abf01ae 0x242c2b88a271382 0xcc4fe83f1010a)) (q (w 0x267406988e7013a 0x1cbc06d8c4113da 0x28840fc881b0f66 0x27f4042890b0ae2) (w 0x664038c03313b6 0x25639680948137 0xde459c804d142d 0x44451a85f90c8e))) (q (q (w 0xfac3d280951306 0x2bf452287530ea2 0x7c519809b00d6 0x267451389db00e2) (w 0x214485818701de 0x2b4026c03313fa 0xf5c3118c0c80e3 0x28fc524821f0ace)) (q (w 0x2560e087530ea2 0x12f4332827d0665 0x20412c821b0552 0xaa40d280bf017a) (w 0x227c02b88c1099e 0x15545198095023a 0x260c06680d311ce 0x27b43028a17018a)))) (q (q (q (w 0x3bc4ce8a2101b6 0x2144858571030e 0x13420c803313fa 0x13420c8b2500e2) (w 0x141a019c3e9016a 0x27c4e5404d8a9a 0x153400a40338066 0xbc2038c6a70716)) (q (w 0x152450540858822 0x36c4f68033012b 0x1e440a4403397b6 0x15c4485837f0ac2) (w 0xe84562409b8aca 0x1c045b6409d8ba6 0x744ce409f933a 0x25944ce40b59466))) (q (q (w 0x1eb437640b98dca 0x15140aa80a2817b 0x2fe2d180788147 0xca061c37f178d) (w 0x13140074033800e 0x2ae055820c801f 0x2c1ec858f0071 0x20e2a880828073)) (q (w 0xc601e85450061 0xe2c2a28b970015 0x1744b7403d82ae 0xa845da80a680bb) (w 0xcc28140818102 0x3160038a32814f 0xcc063c0610e0d 0x33605380c9818a))))) (q (q (q (q (w 0x334069c5471415 0x34a066c0c5000e 0x32606280070192 0x15ac28a8bd31215) (w 0x260c33281e70296 0x74c119816f0ca2 0x3fc0c685270d32 0x20c473867f0d0e)) (q (w 0x2440068a8f1442 0x17e444e8a350aaa 0x89c271862b00c2 0x7450589db00d6) (w 0x31400380330c0a 0x28cc24680c9019a 0x246380800d800e 0x31615581b90489))) (q (q (w 0x3261e1812105ad 0xb5c16981e1042d 0x34e386800c819b 0x29c4ce40d79416) (w 0x1b4413b83fe81b7 0x1f9438d84df1246 0x37607a82cb024e 0x145c585814f009d)) (q (w 0x1c2a480d6809f 0x239c2a48bf481af 0xb5406285f281bf 0x1d443ab872d0f02) (w 0x61c08e803303ce 0x28d457c890b01da 0x1524505806b01be 0x16c401988e709ee)))) (q (q (q (w 0x94c00680d7133a 0x1c30288e713b6 0x2f0434386a0818b 0x2c407487e10016) (w 0xcc352837f090a 0x1ccc1f789a88163 0x19bc11b8b9b0bd6 0x2a843c082d50be6)) (q (w 0x1d5c1b1835f0e5a 0x1cdc3f585af0ea2 0x28d4058890b01da 0x34386899d0dfe) (w 0x3140c6806b144e 0x1c30289db03ce 0x1c4fe85b104a6 0x2341fa803e8163))) (q (q (w 0x3440f9876b0e2a 0x1ebc3d887810196 0x242c46080ed0e2e 0xb2c09380c10112) (w 0x267401981e700d6 0x84a01fc9db0e02 0x17cc0dc812f074e 0xd4c16b87af0f02)) (q (w 0x79c16580a3172e 0x38c5e9810f0066 0x28d457b8c030086 0x342e785e5007e) (w 0x18144ed82530596 0x145c04780c509c6 0x1c4fe80b11416 0x28842d58c36807f)))))) (q (q (q (q (q (w 0x2c45058517007e 0xfe00389fd09c6 0x94c044c6df0b61 0x1c302803f13b6) (w 0x160c5758736807f 0x19e4066408d86ce 0x28e16581270f42 0x23c082810d0035)) (q (w 0x13e3568517009e 0x1c01f80a11305 0x13c616408f8066 0x1c01f898313fa) (w 0x1c4c1843f001a 0x212006c033007e 0x1d443ab84ab0fe2 0x13e1f880ef0c7e))) (q (q (w 0xe2c17883df0029 0x18bc027890b1822 0x1a9c107876f03a6 0x23c0358091146a) (w 0x18144ed800d07e2 0x260c00285f91442 0x1c0698a0b007e 0xcc0b7400d8066)) (q (w 0x260c006843e802b 0x360198007007e 0x27f201fc72d18c5 0x1c3411e8a33018e) (w 0x27b4053899d009f 0x13a042c033001a 0x1c00689ed0726 0x6c4485404f8066)))) (q (q (q (w 0x23e0c981871182 0x30943028525008d 0x88c0044047801a 0x230425685b70aca) (w 0x1d6c1a98837097a 0x242c0768afd0fd6 0x1ac27b808f15f2 0x27f2004c03313b6)) (q (w 0x276c29280090112 0x1bfc51a84430c0a 0x13c4ce80471466 0x260c00685ad010a) (w 0x344f68643000e 0x193422b4009800e 0x1b4037801a808f 0x1b600389ec809f))) (q (q (w 0xb22037c0330675 0xcc21b40858066 0x246019843a8113 0xada058c03308a1) (w 0xcc15c40c58066 0x33601981d2818f 0xcc2069c03303ad 0xcc29940d78066)) (q (w 0x38601985c281bf 0x262072c0330289 0xcc02a40998066 0x66019801880ab) (w 0x180a073c0331249 0xcc33540e98066 0x3ce01984b681d7 0x13da045c0330115))))) (q (q (q (q (w 0xcc19b40f78066 0x3fe019831081f7 0x12080c0330489 0xcc05040058066) (w 0x14601980508143 0x8a081c0330301 0xcc03040238066 0xa6019802880c3)) (q (w 0x282a017c033005d 0x1c51a4033800e 0x41e4378a34820b 0x94a084c0090065) (w 0x3aa085c3930426 0x1c06d40eb832e 0x30a2086c10b01b7 0x3ec3b683910f2e))) (q (q (w 0x6e40738237097a 0x17cc10680d901ee 0x60c3c088e71182 0x1c5c2b587af02f6) (w 0x1b8c05885cf029a 0x79c035800d13da 0x42c4ce860513b6 0xdea073c10d000e)) (q (w 0xaac04e83ab005e 0x3dc16b82d101c6 0x1e443b410f8b26 0x6c340868d0a7a) (w 0x96c23680870bc6 0xa041d5837b0c5e 0x2c42f9820d0372 0x276c0f3806b001a)))) (q (q (q (w 0x164c2a680e101ee 0x2f4c069808480f3 0xeac2e9809d018e 0x1dec396810f06a6) (w 0x181405880f700f2 0x29c4321859303ce 0x267400480e71216 0x1c4f6810d0216)) (q (w 0x1c2d88109001a 0x18f46298ade8013 0x171c37a86f106a6 0x11b448585e305e2) (w 0x96c5108605184e 0x17e414f862f00de 0x110c2c88907019a 0x26740048a350d4a))) (q (q (w 0x34058810d000e 0x1f52004c10b0212 0x1b7c4ed406f801a 0x29c302807993fa) (w 0x42c004800700de 0x260a004c0070b62 0xfa004c009000e 0x17a01fcaa102da)) (q (w 0x34036406f984a 0x2c600388f2810f 0x1c51980611469 0x246451940618162) (w 0x18404380070163 0x182066c70100c3 0x190a030c007185a 0x5c400480c5005e))))))) (q (q (q (q (q (q (w 0x28d4004808700c2 0x28d2017c007019a 0x3403680038006 0x34010805e80c3) (w 0xbc2314021805e 0x86380802080bf 0x3bc4ed883f0cc1 0x135c0038a210c0a)) (q (w 0x17e4006806d08c6 0x8f2006c253005e 0x17c0038087185a 0xbc0388642805f) (w 0x8403080071216 0x17c0068009010e 0x8600a899c801b 0x34004802f800e))) (q (q (w 0xcc37187068013 0x17e324877e801b 0x18608180bf0035 0x282c00c80a70019) (w 0xa3a006c009000e 0x2400c4087825a 0xfac0b382d6817f 0x79c287850b01c6)) (q (w 0x34e0f3856a819b 0x76a006c1110019 0x3401940e3804e 0x240038a16801b) (w 0x138c02a812481cf 0x2c44f640558012 0x340038a330a8e 0x27b405786428163)))) (q (q (q (w 0x34380899d004a 0x2be38080b0804b 0x15434283a70201 0x2c3c01a86f90056) (w 0x24427185170092 0xae004800d0596 0x1fc4211847703a1 0x34c3b081e50eae)) (q (w 0x3b4035856b023a 0x17c4a34035878a 0x12f40ae86170406 0x2400686e301ee) (w 0xd40c188c10c86 0x1b3c485802b13da 0x2bc4ce80a70596 0x39c058802513b6))) (q (q (w 0x30e4278402b800e 0x17943bf40359506 0xd43f6842303a2 0x289c078861708ea) (w 0x244ed83c500d6 0x2b04398803480bf 0x2a0c3f8842308ee 0x4743b087530eae)) (q (w 0x17c069c3c500d6 0x17e3218a2713b6 0x4cc07d802717a5 0xeac08985d3013a) (w 0x2ac4c0402781ee 0x1fc42c381e5175a 0x2a0c61c80350f02 0x8d420287ab0f5e))))) (q (q (q (q (w 0x454013835306f6 0x16b430b847501b2 0x1ac51382cb024e 0x276c02f83c50346) (w 0x190c2c980c113da 0x29c01580c113da 0x3401280af133a 0x96058800701ce)) (q (w 0x260c05880151115 0x962318007004a 0x13d400680a70171 0x84a013c007004a) (w 0x17e013802b8726 0xfec091831f0f19 0x213c3b28b9d02b2 0xb643d787b10c82))) (q (q (w 0x17240f38adf0652 0x289c07385ff1442 0x28cc35980f51382 0xd9c0128583003a) (w 0x1524473817b1306 0x1c013805f133a 0x276003890b001a 0x2744ed806b0119)) (q (w 0x94006854911ce 0x1c4858983004e 0x28845608b24811b 0xbd461781e7101a) (w 0xd9c04689ed09ae 0x94073890b0b06 0x2360038983004e 0x251c202863d0179)))) (q (q (q (w 0x50436a86210c4a 0x5fc08e88c101a2 0x289c617888f0ea2 0x28cc359898301ea) (w 0x239c01280e7003a 0xc44ed806b0a92 0x17c4ce808d0346 0x2760138007001a)) (q (w 0x1c943378625038d 0x111407c82d30146 0x79451f84670e5a 0x1fac3a9875103c2) (w 0x1ac07a818902fe 0x1fc32481348147 0x230426882a9186e 0x2742bf85790146))) (q (q (w 0x270451380e70b5a 0x239c4ed801d1466 0xc403c8a210a92 0x17c4ce808d0346) (w 0x13d40138983001a 0x1fe0048007004a 0xfb423380750001 0x290c3a9866d09ba)) (q (w 0x3d40c4817f14ae 0x603580e7004a 0x35c32581351061 0x68c26882a90aea) (w 0x1ba400040758012 0x1fc1a980751182 0x276c03c88e71442 0x9c27a80310a92)))))) (q (q (q (q (q (w 0x944c189c1144e 0x2340d1801d1466 0x34003805f133a 0xb5c0f38afa8003) (w 0x3d451d881b0f66 0x1dd406c8a1e8063 0x79c1ea82d70f56 0x135c07a85c90baa)) (q (w 0x94018857915f6 0x1acc4c18a27004e 0x17c4ce801d1466 0x1c00089ed01ce) (w 0x38c0424031801a 0xa7c06381330012 0x68c08983ab0ba6 0xd43d5407581ee))) (q (q (w 0x67420283ed07e6 0x276c03583c501b2 0xd4c1bd8031046a 0x289c01380e700ea) (w 0x74519898301ea 0x3402f899d011a 0x1c00089ed09ae 0x44f68643004a)) (q (w 0x5404f4001800e 0x601280070002 0x2caa006c7c90239 0x2ada00ac00d00b2) (w 0x144377800b01d2 0x22401480230eee 0x17942e683930d4a 0xdc041401d946a)))) (q (q (q (w 0x74519402381ca 0x264004800113fa 0x1c4fe8a33146a 0x1c519801f0002) (w 0x22a012c70d003b 0x124c223819b0072 0x138c35285910d06 0x10c09d80090a2e)) (q (w 0x244271851701fe 0x7436785e50b9a 0x9401980ad0d4a 0x40038a3513fa) (w 0x128c01a40278012 0x15a43b0875303da 0x3b41e28067176e 0x18ec3324029830a))) (q (q (w 0x185c020864d0126 0x230426882710a9a 0x39c1c9814d0052 0x744c18a270d9e) (w 0x1b405689db13fa 0xcc0038a35004e 0xa60008009004a 0x19340238a5300c1)) (q (w 0x14f42a680eb0016 0x1a94014890b01c2 0x27f401280330b22 0x1d8c0008007146a) (w 0x21a012c007004e 0xc8c18f839b0f36 0x20f45db854911ce 0xf0c50587cb0ea2))))) (q (q (q (q (w 0x49c0c2835b0e1a 0x1b4508801d0b92 0x9fc0f580f5059a 0x2b44ed802507e2) (w 0x9e003898301ce 0x40c880670449 0x65404a807a8053 0x30dc02b8a308063)) (q (w 0x134413882250342 0x230401887231416 0x1b4013890b0052 0x3d405689db059a) (w 0x7401280071306 0x284000812701ce 0x41200ec0070316 0x7406d40258002))) (q (q (w 0xb5c4ec803a803b 0x9e00e800103ce 0xa600e828b1909 0x6c40cf83fd01ad) (w 0xd605f801c8063 0x2041c140378e46 0x230402b81a50552 0x23c07a8343023a)) (q (w 0x2bea01cc01d01ee 0xe43a8803b97b2 0x3dc05b809b1216 0x43884039803a) (w 0x159c5ec883c8087 0x18940de85ff1442 0x11e004801d142e 0x119423b8851095d)))) (q (q (q (w 0x19ec27e85b70cda 0x1ec451f880f1066 0x15c4023802d0f56 0x285c40480f5144e) (w 0x242a016c009003a 0x1f7c021802d0062 0x133c61a87251146 0x2304065831f00ae)) (q (w 0xd0c40c89d3023a 0xe4473818d01ea 0xb600e8025133a 0xc600e85710075) (w 0x9c096862503dd 0xc42ff8a210b92 0x1cb4550801f1466 0xb43a98751147e))) (q (q (w 0xd409380f5006e 0x2400e8a17144e 0x1c50580071306 0x1c340798a32803f) (w 0x282c00f8007004a 0x7e00f80070042 0x7c010c00713b5 0x9e015801c803f)) (q (w 0x2674008824f186d 0x7c0128027000e 0x95412b8084804f 0xa84326802b8cca) (w 0x15144dc876f186e 0x1c26580c50122 0x442a4803d035a 0xe4c00f8025004e)))))))) (q (q (q (q (q (q (w 0x1b40108027005e 0x7e01b8a0a8023 0x7a010c2130039 0xd4c59c401f800e) (w 0x1d440298c2f03be 0x2914323811d07d6 0x242c51081870ae2 0x13d41e3898300f2)) (q (w 0x10640358027803a 0x1a24296402d803a 0x2dc35184290fc2 0x26742918a2106fe) (w 0x13d4048898300f2 0xb400e8023006a 0x282c0038419006a 0x7c0128011000e))) (q (q (w 0x7e036801f005e 0x1bdc34383530191 0x8e32386a3167a 0x1542a281610081) (w 0x145c2c886a50092 0x10644fe802d95ee 0x8e39680228063 0x4743e987510aca)) (q (w 0x1ac510805b1216 0xd600e86df01ea 0x1d441a9872d0191 0x2cf408e8bc70d0e) (w 0x288403d86a30c8e 0xd42a4859901ea 0x260c00e806b0dbe 0x4403680070062)))) (q (q (q (w 0x12a018c01f004a 0x1cc05d40358502 0x1240d68c370542 0x742a48171112a) (w 0x7420c877e806f 0xd427240398012 0xa8c0ef81f50b5e 0x2c2b286870d12)) (q (w 0x3145cb86f70852 0x2e00e85ef0c8e 0xc8c1cd82810055 0x14062854911ce) (w 0x191c2a38a330122 0xd4c18285ef001e 0x1d6452487d10016 0x242c0778c3b0ea2))) (q (q (w 0xdc4fe80390f72 0x1ac20c8091000e 0x7c01283930022 0x1b400e8031000a) (w 0x260c03c8a208017 0x1d42015c01d0832 0x18d422f89b90046 0x242c33288e708fa)) (q (w 0x3c07a8549012e 0x260c4ce80c30252 0xac35186470bde 0x10640168463000e) (w 0x94036801d00d6 0xbc005801f0022 0x64019400b8016 0x2a007c01d0012))))) (q (q (q (q (w 0x1c8c007401189de 0x7e0038a0b133a 0x2a403e804f0165 0x306c0fd8b1b035a) (w 0x5c0b881d90452 0x1c26580f30bfe 0x31a400d80c50d4a 0x146c0128591080e)) (q (w 0x13200dc01d003e 0x1c7a011c007034e 0x69c3b7802b885e 0x28ca011c4cb0046) (w 0x102009c0070026 0x18f401f402d8a9a 0x294c4278262805f 0xd6c53580cd0f5e))) (q (q (w 0x740f385c90d4a 0x1dec0178a908063 0xa2c2b9820d07d6 0x242c5c788c100ca) (w 0x260c51081e70062 0x2674265801b0bfe 0x7c28d8591142e 0x2400e8025000e)) (q (w 0x1df44c58b148037 0x1b4c3938879019e 0x742e483c50632 0x11ec1d9402f8016) (w 0x1fbc5608bad00ba 0x70c5508a831872 0x1a43e587cd0f9e 0x2304145802f0736)))) (q (q (q (w 0x289c51080770b92 0x1d8c11a83c51382 0x2c0098007142e 0x4e0048011003a) (w 0x2c8428a84090c2d 0x191c59e8a530206 0x1d8c01683530026 0x267401080050ede)) (q (w 0x276c00f85910d4a 0x4401280070036 0x2b7c1fb812a8027 0x6e00e800b0baa) (w 0x2a4c18c83570735 0x16042bd8c390fa2 0x340f187530eb2 0x1941458029113e))) (q (q (w 0x1dbc0118235008a 0x1403789c1144e 0x3bc50b85ff1442 0x118c00380711216) (w 0x24008801d0016 0x276c3218007105a 0x26740108013003e 0x360058025000e)) (q (w 0x2a0c3f8861f0261 0x1d843a9875711da 0x1c448580ef0cc2 0x10641e2806b0ec6) (w 0x118c0108005001a 0x285c4e0801f0026 0x94003899d144e 0x2c00e80110012)))))) (q (q (q (q (w 0x213c4348394800b 0x6c40b801506c6 0x3d445e8571030e 0x7400085d507ee) (w 0x36406e400d8016 0x1cb45248211048e 0x1940c987510b5e 0x7407a84d70686)) (q (w 0xe4c00240138016 0x3c00b8642802b 0x2c0038a3513fa 0x29cc06b40178002) (w 0xdfc0d882a903fa 0x4c48588c102e6 0x17941658127001a 0x1c5138a3503ce))) (q (q (w 0x172426b80fd047a 0x1420c801701ce 0x36000800b003a 0x400281a9020d) (w 0xaa401583828027 0x6e00280f70352 0x60c2d782990fd5 0x242c00d804500ca)) (q (w 0x3d427a8a3503ce 0x4c07b81a9002e 0x14003800d1416 0x6e0008011003a) (w 0x28d400d837f00e9 0x14003800d1416 0x292006c001003a 0x5c27a800d01aa)))) (q (q (q (w 0x2bea006c00b0022 0x62006c00d000e 0x2c0008a0f0006 0x9a000c009003a) (w 0x116407b84ad16d2 0x1ac06a84d711ce 0x276c505800f078a 0x1c00682cb01ce)) (q (w 0x7400580050002 0x34c03b8a088003 0x242c14f80ed00c6 0x289c05a8af9120e) (w 0x39c006800713b6 0x7400080250b22 0x1d8c00a80050016 0x190a001c011000e))) (q (w 0x1c00185210026 0x2c0088001001a 0x1400380de8003 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h116 h120 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755598 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z990,Z4132,Z990,Z990⟩,Z1791,(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,Z1182,(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨⟨Z550,Z3972,Z550,Z550⟩,(R u21 Z1461 21),(R (R Z2195 u44 44) u59 59),(R u64 Z3268 64)⟩,⟨⟨Z781,Z4060,Z781,Z781⟩,Z1591,Z2400,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1050 21),(R Z4151 u124 124),(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R (R Z1839 u44 44) u52 52),Z2753⟩,⟨⟨Z336,Z3888,Z336,Z336⟩,(R u120 Z1224 120),Z2016,(R Z2998 u124 124)⟩,⟨⟨Z619,Z3999,Z619,Z619⟩,Z1514,(R (R Z2273 u76 76) u124 124),Z3324⟩,⟨⟨Z812,Z4078,Z812,Z812⟩,(R u92 Z1637 92),Z2425,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3778,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1082 21),(R u37 Z1882 37),Z2824⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z3915 u124 124),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1288,(R u120 Z2049 120),(R u121 Z3132 121)⟩,⟨⟨(R u10 Z683 10),Z4026,(R u10 Z683 10),(R u10 Z683 10)⟩,Z1540,(R u110 Z2362 110),Z3390⟩,⟨⟨Z898,(R Z4097 u124 124),Z898,Z898⟩,Z1723,(R u110 Z2474 110),Z3608⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3820,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u10 Z484 10),Z3954,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u92 Z1373 92),(R u57 Z2083 57),(R Z3206 u128 128)⟩,⟨⟨Z756,Z4043,Z756,Z756⟩,Z1566,(R u110 Z2380 110),Z3458⟩,⟨⟨Z941,Z4114,Z941,Z941⟩,Z1757,(R u116 Z2583 116),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1011 u28 28) u52 52),Z4136,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,Z1808,(R u116 Z2689 116)⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1194,(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z556,Z3976,Z556,Z556⟩,(R u85 Z1475 85),Z2214,(R u64 Z3276 64)⟩,⟨⟨(R u12 Z788 12),Z4065,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1597,Z2409,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1060 85),(R Z4157 u124 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u116 Z1847 116),(R Z2777 u56 56)⟩,⟨⟨(R Z352 u69 69),Z3900,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1228 120),Z2024,(R u121 Z3039 121)⟩,⟨⟨Z634,(R Z4011 u124 124),Z634,Z634⟩,Z1520,(R u37 Z2287 37),Z3331⟩,⟨⟨Z819,Z4082,Z819,Z819⟩,(R u92 Z1649 92),Z2430,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3784,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1102,(R u101 Z1890 101),(R u120 Z2838 120)⟩,⟨⟨(R Z455 u74 74),Z3941,(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1339 u74 74),(R u120 Z2053 120),(R u121 Z3144 121)⟩,⟨⟨(R u110 Z707 110),(R Z4031 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,Z1544,(R u110 Z2368 110),Z3417⟩,⟨⟨Z903,Z4101,Z903,Z903⟩,Z1728,(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨Z160,Z3824,Z160,Z160⟩,(R u21 Z1142 21),(R u110 (R u101 Z1933 101) 110),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z516 12),Z3959,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u92 Z1421 92),(R u121 Z2102 121),(R u64 Z3221 64)⟩,⟨⟨Z767,Z4048,Z767,Z767⟩,Z1575,Z2385,Z3470⟩,⟨⟨Z946,Z4118,Z946,Z946⟩,Z1763,(R (R Z2615 u52 52) u59 59),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1022 116),Z4141,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1813,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z318,Z3874,Z318,Z318⟩,(R Z1206 u56 56),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨(R Z560 u76 76),Z3981,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u85 Z1487 85),Z2220,(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨(R u12 Z794 12),Z4069,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1605,Z2414,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1073 85),Z4161,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1866,(R u120 Z2793 120)⟩,⟨⟨Z378,Z3905,Z378,Z378⟩,(R u57 Z1248 57),(R Z2035 u56 56),Z3105⟩,⟨⟨Z645,Z4018,Z645,Z645⟩,Z1527,(R u110 (R u101 Z2304 101) 110),Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4086,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2444,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3791,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u101 Z1895 101),(R u120 Z2842 120)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z3946,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R (R Z1363 u28 28) u59 59),(R u120 Z2057 120),(R u64 Z3162 64)⟩,⟨⟨Z742,Z4035,Z742,Z742⟩,Z1551,(R u110 Z2372 110),Z3432⟩,⟨⟨Z926,Z4105,Z926,Z926⟩,Z1734,Z2551,Z3618⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3835,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1157 85),(R u110 (R u101 Z1940 101) 110),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z520 12),Z3964,(R u12 Z520 12),(R u12 Z520 12)⟩,(R (R u92 (R Z1444 u76 76) 92) u124 124),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3258 u128 128)⟩,⟨⟨Z773,Z4052,Z773,Z773⟩,Z1582,Z2389,Z3495⟩,⟨⟨Z959,Z4123,Z959,Z959⟩,Z1773,(R (R Z2619 u52 52) u59 59),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3722,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1045 21),Z4146,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,(R u120 Z1218 120),(R u101 Z1999 101),(R u121 Z2979 121)⟩,⟨⟨(R u12 Z570 12),Z3990,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1504,Z2251,Z3319⟩,⟨⟨Z805,Z4073,Z805,Z805⟩,(R u64 Z1626 64),Z2418,Z3548⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u37 Z1876 37),Z2798⟩,⟨⟨Z402,Z3909,Z402,Z402⟩,(R u121 Z1268 121),(R u120 Z2045 120),(R u57 Z3117 57)⟩,⟨⟨(R Z669 u69 69),Z4022,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1533,(R u110 Z2356 110),Z3384⟩,⟨⟨Z883,Z4090,Z883,Z883⟩,(R u101 (R u65 Z1698 65) 101),(R u110 Z2462 110),Z3601⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3813,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z3950,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R Z1367 u59 59),(R u57 Z2070 57),Z3193⟩,⟨⟨Z747,Z4039,Z747,Z747⟩,Z1558,(R u110 Z2376 110),Z3437⟩,⟨⟨(R Z931 u81 81),Z4109,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1751,(R (R Z2565 u52 52) u58 58),Z3633⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3854,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1168 85),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨⟨Z528,Z3968,Z528,Z528⟩,(R u21 Z1449 21),Z2188,(R Z3262 u128 128)⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,Z1586,Z2394,Z3505⟩,⟨⟨(R Z983 u81 81),Z4127,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1784,(R u120 (R u116 Z2674 116) 120),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3672,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,Z4133,Z992,Z992⟩,Z1796,(R u116 Z2683 116)⟩,⟨⟨Z288,Z3862,Z288,Z288⟩,Z1187,(R u37 Z1971 37),(R u121 Z2937 121)⟩,⟨⟨Z551,Z3973,Z551,Z551⟩,(R u21 Z1462 21),Z2201,(R u64 Z3270 64)⟩,⟨⟨(R u12 Z782 12),(R Z4062 u124 124),(R u12 Z782 12),(R u12 Z782 12)⟩,Z1592,Z2401,Z3515⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1052 21),Z4152,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R (R Z1842 u44 44) u52 52),Z2770⟩,⟨⟨Z346,Z3891,Z346,Z346⟩,Z1225,Z2018,(R u121 Z3036 121)⟩,⟨⟨Z621,Z4001,Z621,Z621⟩,Z1516,(R (R Z2274 u76 76) u124 124),Z3325⟩,⟨⟨Z813,Z4079,Z813,Z813⟩,(R u92 Z1638 92),Z2426,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3780,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u37 Z1885 37),(R Z2829 u56 56)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3916,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R (R Z1310 u28 28) u58 58),Z2050,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z688 10),Z4027,(R u10 Z688 10),(R u10 Z688 10)⟩,Z1541,(R u110 Z2365 110),Z3395⟩,⟨⟨Z899,(R Z4098 u124 124),Z899,Z899⟩,Z1724,(R u110 Z2476 110),Z3609⟩⟩,⟨⟨⟨Z157,Z3821,Z157,Z157⟩,(R u21 Z1132 21),(R u37 Z1912 37),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨Z512,Z3955,Z512,Z512⟩,(R u92 Z1375 92),(R u121 Z2093 121),Z3211⟩,⟨⟨Z757,Z4044,Z757,Z757⟩,Z1570,(R u110 Z2381 110),Z3460⟩,⟨⟨Z943,Z4115,Z943,Z943⟩,Z1758,Z2592,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z4138 u124 124),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,Z1809,(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,Z1199,(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z557,(R Z3978 u124 124),Z557,Z557⟩,(R u85 Z1481 85),Z2217,(R u64 Z3277 64)⟩,⟨⟨(R u12 Z789 12),Z4066,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1598,Z2411,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1062 85),Z4158,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u116 Z1852 116),(R u120 Z2790 120)⟩,⟨⟨Z373,Z3901,Z373,Z373⟩,Z1235,Z2026,(R u121 Z3040 121)⟩,⟨⟨(R Z639 u5 5),Z4013,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1521,(R u37 Z2290 37),Z3335⟩,⟨⟨Z823,Z4083,Z823,Z823⟩,(R Z1656 u128 128),Z2432,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R u120 Z2839 120)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z3943,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,Z1341,(R u120 Z2054 120),(R u121 Z3150 121)⟩,⟨⟨(R Z718 u74 74),Z4032,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1545,(R u110 Z2369 110),Z3424⟩,⟨⟨Z904,Z4102,Z904,Z904⟩,Z1729,Z2511,Z3614⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3825,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1144 21),(R u110 (R u101 Z1936 101) 110),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z517 12),Z3960,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u92 Z1422 92),(R u121 Z2106 121),Z3231⟩,⟨⟨Z770,Z4049,Z770,Z770⟩,Z1577,Z2386,Z3488⟩,⟨⟨Z954,Z4119,Z954,Z954⟩,Z1765,(R (R Z2616 u52 52) u59 59),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3716,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u116 (R u92 Z1030 92) 116),Z4142,(R u116 (R u92 Z1030 92) 116),(R u116 (R u92 Z1030 92) 116)⟩,Z1814,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z323 u5 5),Z3875,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1215 120),(R u101 Z1996 101),(R u121 Z2945 121)⟩,⟨⟨(R Z562 u76 76),Z3983,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1496,Z2221,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨(R u12 Z795 12),Z4070,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1606,Z2415,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z4165 u124 124),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R u37 Z1873 37),(R u120 Z2794 120)⟩,⟨⟨Z379,Z3906,Z379,Z379⟩,(R u57 Z1251 57),Z2042,(R u57 Z3106 57)⟩,⟨⟨Z647,Z4019,Z647,Z647⟩,Z1529,(R u110 (R u101 Z2307 101) 110),Z3347⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4087,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),(R u64 Z2445 64),Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u101 Z1896 101),Z2849⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z3947,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R (R Z1364 u28 28) u59 59),Z2059,(R u64 Z3173 64)⟩,⟨⟨Z744,Z4036,Z744,Z744⟩,Z1553,(R u110 Z2373 110),Z3433⟩,⟨⟨Z927,Z4106,Z927,Z927⟩,Z1735,Z2560,Z3619⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3839,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1159 85),(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u12 Z521 12),Z3965,(R u12 Z521 12),(R u12 Z521 12)⟩,(R (R u92 (R Z1445 u76 76) 92) u124 124),(R Z2167 u74 74),(R Z3259 u128 128)⟩,⟨⟨Z774,Z4053,Z774,Z774⟩,Z1583,Z2390,Z3496⟩,⟨⟨Z962,Z4124,Z962,Z962⟩,Z1774,(R u116 Z2626 116),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3724,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1046 21),Z4147,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1819,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,(R u120 Z1221 120),(R u101 Z2000 101),(R u121 Z2980 121)⟩,⟨⟨(R u12 (R u10 Z576 10) 12),Z3993,(R u12 (R u10 Z576 10) 12),(R u12 (R u10 Z576 10) 12)⟩,Z1507,Z2254,Z3321⟩,⟨⟨Z806,Z4074,Z806,Z806⟩,(R Z1627 u28 28),Z2420,Z3550⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1079 21),(R u37 Z1878 37),Z2804⟩,⟨⟨Z403,Z3911,Z403,Z403⟩,(R u121 Z1271 121),Z2046,(R u57 Z3118 57)⟩,⟨⟨(R Z670 u69 69),Z4023,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1537,(R u110 Z2358 110),Z3385⟩,⟨⟨Z894,Z4091,Z894,Z894⟩,(R u101 (R u65 Z1703 65) 101),(R u110 Z2465 110),Z3603⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3816,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1128,Z1905,(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z3951,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u92 Z1368 92),(R u57 Z2074 57),(R u110 Z3194 110)⟩,⟨⟨Z748,Z4040,Z748,Z748⟩,Z1559,(R u110 Z2377 110),Z3439⟩,⟨⟨(R Z932 u81 81),(R Z4111 u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1752,(R Z2566 u58 58),Z3635⟩⟩,⟨⟨⟨Z284,Z3858,Z284,Z284⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨⟨Z531,Z3969,Z531,Z531⟩,(R u21 Z1452 21),(R (R Z2191 u44 44) u59 59),Z3263⟩,⟨⟨(R u12 Z778 12),Z4057,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1587,Z2395,Z3508⟩,⟨⟨(R Z985 u81 81),Z4128,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1785,(R u116 Z2676 116),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z995,Z4134,Z995,Z995⟩,Z1799,(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,Z1188,(R u37 Z1972 37),(R u121 Z2938 121)⟩,⟨⟨Z554,Z3974,Z554,Z554⟩,(R u21 Z1464 21),Z2203,(R u64 Z3271 64)⟩,⟨⟨(R u12 Z783 12),Z4063,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1595,Z2406,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1057 21),Z4153,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R (R Z1843 u44 44) u52 52),Z2771⟩,⟨⟨(R Z347 u69 69),Z3896,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u120 Z1226 120),Z2020,(R u121 Z3037 121)⟩,⟨⟨Z622,Z4003,Z622,Z622⟩,Z1518,(R (R Z2275 u76 76) u124 124),Z3327⟩,⟨⟨Z817,Z4080,Z817,Z817⟩,(R u92 Z1643 92),Z2427,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3782,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),(R Z2830 u56 56)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3917,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u92 Z1325 92),(R u120 Z2051 120),(R u121 Z3138 121)⟩,⟨⟨(R Z695 u46 46),Z4028,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1542,(R u110 Z2366 110),Z3399⟩,⟨⟨Z901,Z4099,Z901,Z901⟩,Z1726,(R Z2486 u128 128),Z3610⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3822,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1133 21),(R u37 Z1915 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u12 Z513 12),Z3956,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1384,(R u121 Z2096 121),(R u64 Z3219 64)⟩,⟨⟨Z761,Z4045,Z761,Z761⟩,Z1571,Z2382,Z3465⟩,⟨⟨Z944,Z4116,Z944,Z944⟩,Z1760,Z2594,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1014 u28 28) u52 52),Z4139,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,Z1810,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨Z305,Z3869,Z305,Z305⟩,(R Z1204 u56 56),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z558,Z3979,Z558,Z558⟩,(R u85 Z1482 85),Z2218,(R u64 Z3280 64)⟩,⟨⟨(R u12 Z790 12),Z4067,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1599,Z2412,Z3524⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3757,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1066 85),Z4159,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u116 Z1854 116),(R u120 Z2791 120)⟩,⟨⟨Z375,Z3902,Z375,Z375⟩,(R u57 Z1239 57),Z2029,(R u121 Z3041 121)⟩,⟨⟨(R Z643 u5 5),Z4015,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1524,(R u37 Z2291 37),Z3337⟩,⟨⟨(R Z824 u76 76),Z4084,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1659,Z2435,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3787,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u101 Z1892 101),(R u120 Z2840 120)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z3944,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,Z1352,Z2055,Z3155⟩,⟨⟨Z724,Z4033,Z724,Z724⟩,Z1547,(R u110 Z2370 110),Z3425⟩,⟨⟨Z908,Z4103,Z908,Z908⟩,Z1731,(R Z2537 u81 81),Z3615⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,(R u21 Z1145 21),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z518 12),Z3961,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u92 Z1425 92),(R u121 Z2109 121),(R Z3237 u59 59)⟩,⟨⟨Z771,Z4050,Z771,Z771⟩,Z1579,Z2387,Z3491⟩,⟨⟨Z956,(R Z4121 u124 124),Z956,Z956⟩,Z1770,(R Z2617 u52 52),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3718,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u116 (R u92 Z1035 92) 116),Z4143,(R u116 (R u92 Z1035 92) 116),(R u116 (R u92 Z1035 92) 116)⟩,Z1815,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z326 u5 5),Z3876,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1216,(R u101 Z1997 101),(R u121 Z2977 121)⟩,⟨⟨(R u12 (R u10 Z566 10) 12),Z3985,(R u12 (R u10 Z566 10) 12),(R u12 (R u10 Z566 10) 12)⟩,Z1500,Z2222,Z3317⟩,⟨⟨(R u12 Z796 12),Z4071,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1614,Z2416,Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1076,(R Z4166 u124 124),Z1076,Z1076⟩,(R u37 Z1874 37),(R u120 Z2795 120)⟩,⟨⟨Z400,Z3907,Z400,Z400⟩,Z1256,(R u120 Z2043 120),(R u57 Z3111 57)⟩,⟨⟨Z648,Z4020,Z648,Z648⟩,Z1530,(R u110 (R u101 Z2310 101) 110),Z3372⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4088,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),(R u64 Z2455 64),Z3593⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,(R u85 Z1109 85),(R u101 Z1898 101),Z2850⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z3948,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R (R Z1365 u28 28) u59 59),Z2064,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z745,Z4037,Z745,Z745⟩,Z1554,(R u110 Z2374 110),Z3434⟩,⟨⟨Z928,Z4107,Z928,Z928⟩,Z1737,(R (R Z2562 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨Z261,Z3840,Z261,Z261⟩,(R u85 Z1166 85),Z1958,(R u121 Z2930 121)⟩,⟨⟨(R u12 Z522 12),Z3966,(R u12 Z522 12),(R u12 Z522 12)⟩,(R (R u92 (R Z1446 u76 76) 92) u124 124),Z2170,(R Z3260 u128 128)⟩,⟨⟨Z775,Z4054,Z775,Z775⟩,Z1584,Z2391,Z3498⟩,⟨⟨Z980,Z4125,Z980,Z980⟩,Z1775,Z2639,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3733,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u21 Z1048 21),Z4148,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1822,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,Z1222,Z2009,(R u121 Z2981 121)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z3995,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,Z1511,Z2260,Z3322⟩,⟨⟨Z807,(R Z4076 u124 124),Z807,Z807⟩,(R u92 Z1633 92),Z2421,Z3551⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3775,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u37 Z1879 37),Z2806⟩,⟨⟨Z404,Z3912,Z404,Z404⟩,(R u121 Z1274 121),(R u120 Z2047 120),(R u57 Z3124 57)⟩,⟨⟨Z671,Z4024,Z671,Z671⟩,Z1538,(R u110 Z2359 110),Z3386⟩,⟨⟨Z896,Z4092,Z896,Z896⟩,(R u101 (R u65 Z1704 65) 101),Z2468,Z3604⟩⟩,⟨⟨⟨Z151,Z3817,Z151,Z151⟩,Z1129,(R u37 Z1906 37),(R u120 Z2889 120)⟩,⟨⟨(R u10 Z476 10),Z3952,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u92 Z1370 92),(R u57 Z2076 57),(R u110 Z3201 110)⟩,⟨⟨Z749,Z4041,Z749,Z749⟩,Z1560,(R u110 Z2378 110),Z3445⟩,⟨⟨(R Z933 u81 81),Z4112,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1753,(R (R Z2567 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨Z285,Z3859,Z285,Z285⟩,(R u85 Z1171 85),(R u37 Z1962 37),(R u121 Z2934 121)⟩,⟨⟨Z532,Z3970,Z532,Z532⟩,(R u21 Z1456 21),(R (R Z2193 u44 44) u59 59),(R u64 Z3265 64)⟩,⟨⟨Z779,Z4058,Z779,Z779⟩,Z1588,Z2398,Z3509⟩,⟨⟨(R Z986 u81 81),(R Z4130 u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1787,(R u116 Z2677 116),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,Z4135,Z1001,Z1001⟩,Z1800,(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,Z1193,(R u37 Z1973 37),(R u121 Z2939 121)⟩,⟨⟨Z555,Z3975,Z555,Z555⟩,Z1470,Z2205,(R u64 Z3274 64)⟩,⟨⟨(R u12 Z784 12),Z4064,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1596,Z2408,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4156 u124 124),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R (R Z1844 u44 44) u52 52),Z2772⟩,⟨⟨(R Z349 u69 69),Z3897,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1227 120),Z2022,(R u121 Z3038 121)⟩,⟨⟨Z631,Z4006,Z631,Z631⟩,Z1519,Z2276,Z3328⟩,⟨⟨Z818,Z4081,Z818,Z818⟩,(R u92 Z1644 92),Z2428,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3783,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1086 21),(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z443 65),Z3940,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1329 92),Z2052,(R u121 Z3143 121)⟩,⟨⟨(R u110 Z706 110),Z4029,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1543,(R u110 Z2367 110),Z3415⟩,⟨⟨Z902,Z4100,Z902,Z902⟩,Z1727,Z2488,Z3611⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3823,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1140 21),(R Z1931 u46 46),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z515 12),(R Z3958 u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,Z1393,(R u121 Z2100 121),(R u64 Z3220 64)⟩,⟨⟨Z765,(R Z4047 u124 124),Z765,Z765⟩,Z1572,Z2383,Z3467⟩,⟨⟨Z945,Z4117,Z945,Z945⟩,Z1761,Z2613,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1015 u28 28) u52 52),Z4140,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,Z1811,Z2700⟩,⟨⟨Z308,Z3873,Z308,Z308⟩,(R Z1205 u56 56),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨(R Z559 u76 76),Z3980,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u85 Z1484 85),Z2219,(R u64 Z3283 64)⟩,⟨⟨Z792,Z4068,Z792,Z792⟩,Z1600,Z2413,Z3525⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u85 Z1068 85),Z4160,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u116 Z1864 116),(R u120 Z2792 120)⟩,⟨⟨Z376,Z3903,Z376,Z376⟩,(R u57 Z1245 57),(R Z2034 u56 56),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z644 u5 5),Z4017,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1525,(R Z2299 u46 46),Z3339⟩,⟨⟨(R Z825 u76 76),Z4085,(R Z825 u76 76),(R Z825 u76 76)⟩,(R u37 (R u1 Z1666 1) 37),(R u64 Z2443 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3789,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u101 Z1894 101),(R u120 Z2841 120)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z3945,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,Z1358,(R u120 Z2056 120),Z3158⟩,⟨⟨Z734,Z4034,Z734,Z734⟩,Z1550,(R u110 Z2371 110),Z3427⟩,⟨⟨Z924,Z4104,Z924,Z924⟩,Z1732,Z2541,Z3616⟩⟩,⟨⟨⟨Z180,Z3833,Z180,Z180⟩,(R u85 Z1156 85),(R u110 (R u101 Z1939 101) 110),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z519 12),Z3963,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 Z1431 92),Z2117,Z3257⟩,⟨⟨Z772,Z4051,Z772,Z772⟩,Z1580,Z2388,Z3493⟩,⟨⟨Z957,Z4122,Z957,Z957⟩,Z1771,(R (R Z2618 u52 52) u59 59),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1044 21),(R Z4145 u124 124),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1817,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,(R u120 Z1217 120),(R u101 Z1998 101),(R u121 Z2978 121)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),Z3987,(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,Z1503,Z2250,Z3318⟩,⟨⟨Z801,Z4072,Z801,Z801⟩,(R u64 Z1622 64),Z2417,Z3547⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1077 21),Z4167,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1875 37),Z2797⟩,⟨⟨Z401,Z3908,Z401,Z401⟩,(R u121 Z1265 121),Z2044,(R u57 Z3112 57)⟩,⟨⟨(R Z666 u69 69),Z4021,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1532,(R u110 (R u101 Z2311 101) 110),Z3375⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4089,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2457 u44 44) u46 46),Z3598⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,(R u85 Z1111 85),(R u101 Z1901 101),Z2852⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z3949,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R (R Z1366 u28 28) u59 59),(R u57 Z2067 57),(R u110 Z3192 110)⟩,⟨⟨Z746,Z4038,Z746,Z746⟩,Z1556,(R u110 Z2375 110),Z3436⟩,⟨⟨Z929,Z4108,Z929,Z929⟩,Z1749,(R (R Z2563 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨Z262,Z3841,Z262,Z262⟩,(R u85 Z1167 85),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨⟨Z524,Z3967,Z524,Z524⟩,Z1447,Z2181,(R Z3261 u128 128)⟩,⟨⟨Z776,Z4055,Z776,Z776⟩,Z1585,Z2392,Z3500⟩,⟨⟨Z982,Z4126,Z982,Z982⟩,Z1782,Z2646,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1049 21),Z4149,(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1825,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z335,Z3887,Z335,Z335⟩,(R u120 Z1223 120),Z2011,(R u121 Z2982 121)⟩,⟨⟨Z618,Z3997,Z618,Z618⟩,Z1513,(R (R Z2272 u76 76) u124 124),Z3323⟩,⟨⟨Z811,Z4077,Z811,Z811⟩,Z1635,Z2424,Z3553⟩⟩,⟨⟨⟨Z113,Z3776,Z113,Z113⟩,(R u21 Z1081 21),(R u37 Z1880 37),Z2823⟩,⟨⟨Z405,Z3913,Z405,Z405⟩,(R u121 Z1277 121),Z2048,Z3129⟩,⟨⟨(R u10 Z677 10),Z4025,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1539,(R u110 Z2361 110),Z3388⟩,⟨⟨Z897,Z4093,Z897,Z897⟩,Z1712,(R u110 Z2472 110),Z3606⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3818,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1130 21),(R u37 Z1908 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u10 Z478 10),Z3953,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u92 Z1372 92),(R u57 Z2080 57),(R u110 Z3204 110)⟩,⟨⟨Z755,Z4042,Z755,Z755⟩,Z1565,(R u110 Z2379 110),Z3446⟩,⟨⟨Z936,Z4113,Z936,Z936⟩,Z1755,(R u116 Z2579 116),Z3641⟩⟩,⟨⟨⟨Z286,Z3860,Z286,Z286⟩,Z1180,(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,(R u21 Z1458 21),(R (R Z2194 u44 44) u59 59),(R u64 Z3267 64)⟩,⟨⟨Z780,Z4059,Z780,Z780⟩,Z1589,Z2399,Z3510⟩,⟨⟨Z989,Z4131,Z989,Z989⟩,Z1788,(R u120 (R u116 Z2679 116) 120),Z3668⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
