import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2596370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (lf 26941055115281) (lf 114912724066449) (lf 2040053)) (node (node (lf 26940249612297) (lf 126457259802696) (lf 26940249612297) (lf 26940249612297)) (lf 4228341787) (lf 14832853203) (lf 141304358887615)) (node (lf 85837127663781805736280076) (lf 516143) (lf 140202699612375) (lf 3522857)) (node (lf 26940786663461) (lf 12101532530700077006856) (lf 16712016041) (lf 3539285))) (node (node (node (lf 9463472261) (lf 1277980) (lf 9463472261) (lf 9463472261)) (lf 797232803100295312) (lf 14430134419) (lf 25233924200)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 33539064504349) (lf 68725987057693) (lf 141304224751809)) (node (lf 4228046863) (lf 106115691389105) (lf 17248821457) (lf 3522869)) (node (lf 385069) (lf 7315529805) (lf 7449927759) (lf 3408225))) (node (node (node (lf 9597689991) (lf 116558702215196) (lf 9597689991) (lf 9597689991)) (lf 1387137825643986964) (lf 1761367) (lf 8255135803)) (node (lf 117110136283283) (lf 106115557187765) (lf 123709890863261) (lf 3449251)) (node (lf 106113677893777) (lf 13758931077) (lf 13208364209916567371846) (lf 3440961)) (node (lf 12684992677) (lf 6376005711) (lf 7315726385) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 109963242962996) (lf 110510650499207) (lf 110510650499207)) (lf 170427658059798) (lf 16711950551) (lf 139105067180253)) (node (lf 1269787) (lf 7084401006900703232156) (lf 69825498701911) (lf 3522845)) (node (lf 1368103) (lf 127007083520135) (lf 7047274569) (lf 3457353)) (node (lf 11879702695) (lf 8781650092566125265038) (lf 2056437) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (lf 35737416572945) (lf 1008921229322158224) (lf 16980549845)) (node (node (lf 6493974569610265067656) (lf 117661971955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685107379) (lf 1810525) (lf 9445881521099734106302)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 53332690051153) (lf 3260715)) (node (lf 10920940892388331929636) (lf 8560226109437932765320) (lf 1941613) (lf 3473751))) (node (node (node (lf 11074117765) (lf 1638472) (lf 11074117765) (lf 11074117765)) (lf 3557187603) (lf 51132995625029) (lf 25233924200)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 35738221977629) (lf 68725718491165) (lf 1157564758855778496)) (node (lf 10551960982613844508686) (lf 9445602264933595480224) (lf 1892579) (lf 3473719)) (node (lf 1532077) (lf 7315628109) (lf 69826438291535) (lf 3514795))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 103916265447589) (lf 1540282755446358038) (lf 16980598971)) (node (lf 117110136283269) (lf 139100906021045) (lf 139103053717661) (lf 3383707)) (node (lf 1351717) (lf 47834058006599) (lf 131407277777095) (lf 3547567)) (node (lf 8707709976289488437388) (lf 7449731143) (lf 13577299093589848621104) (lf 3211631))) (node (node (node (lf 900812293645844612) (lf 139650057355316) (lf 900812293645844612) (lf 900812293645844612)) (lf 136902151184565) (lf 16711852233) (lf 9445872513900345131196)) (node (lf 102814874558611) (lf 4362592315) (lf 8523620447) (lf 3195173)) (node (lf 6912548903) (lf 127008023044231) (lf 57731273269289) (lf 3195211)) (node (lf 12819226791) (lf 6510223439) (lf 2056439) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 91880723694654925561987088) (lf 6107603027) (lf 16443416757)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325083) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 2214813719) (lf 35738356260897) (lf 1585320401457348688) (lf 3457327)) (node (lf 97318121824421) (lf 181425459019852) (lf 1639378441399271468) (lf 3391835))) (node (node (node (lf 13221798021) (lf 1884262) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 1531274456545771540) (lf 16712016057)) (node (lf 29139004465157) (lf 68723839311901) (lf 139103322218715) (lf 3195139)) (node (lf 6509830173) (lf 46734412161093) (lf 1062977070576468132) (lf 3391803)) (node (lf 3288703013) (lf 14832738501) (lf 140203773452463) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 105564391079976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9002857885867424759956) (lf 14430134471) (lf 68727732019293)) (node (lf 188435) (lf 139101174472885) (lf 9298167940976811344028) (lf 3522833)) (node (lf 1315079681447600132) (lf 56629748359175) (lf 9076870068535266394310) (lf 3293509)) (node (lf 7449485359) (lf 100949364644900102929432590) (lf 1007715) (lf 3375473))) (node (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (lf 136352328261812) (lf 136354475966664) (lf 9445872510601273245884)) (node (lf 18143888236565) (lf 532543) (lf 69825364418639) (lf 3211559)) (node (lf 10847144907794660253702) (lf 44535120453701) (lf 66527500509225) (lf 3342667)) (node (lf 16040452239) (lf 6510223433) (lf 2056419) (lf 3473785)))) (node (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (lf 97318390276241) (lf 14430150867) (lf 17114783975)) (node (node (lf 3422724115) (lf 136353804124246) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 68725987057749) (lf 141304358969569)) (node (lf 6375612439) (lf 1441187619047702560) (lf 15101321437) (lf 3391797)) (node (lf 8560118009301034123428) (lf 14631420108) (lf 139104127393965) (lf 3293533))) (node (node (node (lf 1543626759) (lf 92369446043676) (lf 1543626759) (lf 1543626759)) (lf 33538661720085) (lf 117112149942421) (lf 8389615707)) (node (lf 10182836931262867980292) (lf 68723570745373) (lf 123709890928845) (lf 3293443)) (node (lf 35736342732817) (lf 13758963909) (lf 1892455) (lf 3326269)) (node (lf 7315234853) (lf 15906480269) (lf 131407076245678) (lf 3424615))) (node (node (node (lf 40134926016521) (lf 126455112319016) (lf 40134926016521) (lf 40134926016521)) (lf 3422871575) (lf 15101255893) (lf 1711436586065690716)) (node (lf 5838659591) (lf 103915996946589) (lf 53332690034775) (lf 3178773)) (node (lf 11342749829) (lf 12027736546106405347334) (lf 9076870068535266164902) (lf 3342663)) (node (lf 4228243471) (lf 16040714439) (lf 811059) (lf 3482023))) (node (node (node (lf 96216999387271) (lf 139650862661696) (lf 96216999387271) (lf 96216999387271)) (lf 4228358203) (lf 6376087635) (lf 1720444884832075838)) (node (lf 33537319477269) (lf 8523358271) (lf 140202833862875) (lf 3408169)) (node (lf 127005338427527) (lf 12101532530700077023300) (lf 136904835915977) (lf 3391829)) (node (lf 3288719401) (lf 101553310987325458780586000) (lf 1859763) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (lf 3288703017) (lf 123709085556881) (lf 16712114389)) (node (node (lf 44532435656713) (lf 136352864600136) (lf 44532435656713) (lf 44532435656713)) (lf 8254906427) (lf 14832853147) (lf 140204578824415)) (node (lf 86322065875085) (lf 8523341871) (lf 140202699579599) (lf 3162411)) (node (lf 22542605918217) (lf 13490512069) (lf 15638012073) (lf 3359063))) (node (node (node (lf 10000343173) (lf 1376296) (lf 10000343173) (lf 10000343173)) (lf 1466419) (lf 14698569875) (lf 25233924200)) (node (node (lf 12013756563) (lf 139653010145376) (lf 12013756563) (lf 12013756563)) (lf 68723570860085) (lf 68725718556749) (lf 141304224555201)) (node (lf 6375858199) (lf 7121298999747529801888) (lf 9445746397716005126304) (lf 3359031)) (node (lf 483373) (lf 6241755205) (lf 7449927727) (lf 3440993))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 1387141674136010772) (lf 47834326425623) (lf 13946306041455445753914)) (node (lf 99516339626117) (lf 106115557187741) (lf 139103322218653) (lf 3482023)) (node (lf 123705863938193) (lf 14295801989) (lf 13208364209916567371814) (lf 3473729)) (node (lf 15906218149) (lf 7449747535) (lf 7315529777) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 126455917625396) (lf 110512261111943) (lf 110512261111943)) (lf 170428463366166) (lf 16711868617) (lf 141304224653533)) (node (lf 1946378259) (lf 9298023808194401697964) (lf 6510338135) (lf 3359007)) (node (lf 3154452519) (lf 127008023109831) (lf 7047274537) (lf 3490121)) (node (lf 12819243183) (lf 1712209) (lf 2007267) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (lf 4362477609) (lf 1008921229187940496) (lf 16980549813)) (node (node (lf 7674566190327676371080) (lf 123159530176596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685107355) (lf 53332555817045) (lf 9445881521099733975230)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 53332690051105) (lf 3309867)) (node (lf 10920940888539839889416) (lf 647245) (lf 8389501005) (lf 3490135))) (node (node (node (lf 13221601413) (lf 1736788) (lf 13221601413) (lf 13221601413)) (lf 483379) (lf 51132995624981) (lf 25233924200)) (node (node (lf 29139004465171) (lf 138555109113976) (lf 29139004465171) (lf 29139004465171)) (lf 68723839311925) (lf 105180088500219139439820828) (lf 1157563659344150720)) (node (lf 10551960982613844475918) (lf 9445602264933327044768) (lf 15906414757) (lf 3506487)) (node (lf 1532079) (lf 14027432133) (lf 69826438291503) (lf 3539297))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 101716973625493) (lf 1540278906820018198) (lf 17114816731)) (node (lf 954848892909928580) (lf 139100906021021) (lf 139103053652125) (lf 3178761)) (node (lf 29140078370853) (lf 56630151028807) (lf 128108608413863) (lf 3178821)) (node (lf 1433647) (lf 5302181903) (lf 1657385143260282928) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 109964048269376) (lf 86321394720901) (lf 86321394720901)) (lf 136901614280873) (lf 16711950537) (lf 9445872513900345000124)) (node (lf 120407060603027) (lf 4362592315) (lf 69825364451415) (lf 3227941)) (node (lf 56627600613383) (lf 963883583378350214) (lf 8121032777) (lf 3244363)) (node (lf 11745419407) (lf 53331750395977) (lf 2023651) (lf 3408249)))) (node (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (lf 106114751783081) (lf 5704933395) (lf 17114800375)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845889723) (lf 51133398294557) (lf 141304359002361)) (node (lf 4228128795) (lf 35738356162593) (lf 1585320401457348640) (lf 3178801)) (node (lf 101716168335525) (lf 1695949) (lf 16980484301) (lf 3440987))) (node (node (node (lf 1105927) (lf 2031736) (lf 1105927) (lf 1105927)) (lf 12550824083) (lf 1531270608053633044) (lf 9445854497302812360888)) (node (lf 46731190509573) (lf 33538661785629) (lf 123709890977949) (lf 3227907)) (node (lf 4362346513) (lf 46734143692805) (lf 1099005867595432100) (lf 3178813)) (node (lf 4094042157) (lf 15906480325) (lf 131407143362735) (lf 3342691))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 9002839869819446395028) (lf 14967038151) (lf 68727732019261)) (node (lf 5838659603) (lf 106115557073053) (lf 9298167940976811278492) (lf 3358995)) (node (lf 11611218085) (lf 56630687948871) (lf 9076870068535266394278) (lf 3342661)) (node (lf 4228243495) (lf 14027448519) (lf 1007699) (lf 3408241))) (node (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 136351858458792) (lf 1794139) (lf 2089087)) (node (lf 33537319477275) (lf 8523358271) (lf 6376054863) (lf 3227943)) (node (lf 96218610196615) (lf 40136939708425) (lf 16712016103) (lf 3359055)) (node (lf 1450033) (lf 53331750363153) (lf 2056403) (lf 3506553)))) (node (node (node (node (lf 2483200005) (lf 1179664) (lf 2483200005) (lf 2483200005)) (lf 106114751766673) (lf 14698586323) (lf 17114783959)) (node (node (lf 82814444134824463330082835) (lf 139652339056726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738222026805) (lf 53332555767837) (lf 141304358969537)) (node (lf 6375858209) (lf 1441187619047604256) (lf 17248821471) (lf 3424565)) (node (lf 8560081976655523119240) (lf 1679437) (lf 138554371571884) (lf 3342685))) (node (node (node (lf 2617434119) (lf 98966515908636) (lf 2617434119) (lf 2617434119)) (lf 11363464594523139899412) (lf 14832804037) (lf 8389615675)) (node (lf 10182981046450943836164) (lf 95507501207548606221221916) (lf 139103322218709) (lf 3326211)) (node (lf 53328528777233) (lf 14295834821) (lf 61029808365639) (lf 3350935)) (node (lf 7315365933) (lf 8707854109071898083468) (lf 139654017433774) (lf 3457383))) (node (node (node (lf 9740061023700435124228) (lf 136350717116456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228177943) (lf 14430150857) (lf 1711436586065690684)) (node (lf 712727) (lf 139100905971885) (lf 69825498701915) (lf 3227925)) (node (lf 12148121765) (lf 12027736550504854511622) (lf 9076870067985174806694) (lf 3375433)) (node (lf 7449600047) (lf 13893165199) (lf 679987) (lf 3506545))) (node (node (node (lf 113809185431687) (lf 116561655005256) (lf 113809185431687) (lf 113809185431687)) (lf 4094124083) (lf 8255168603) (lf 1720444884831944766)) (node (lf 51129505521685) (lf 516155) (lf 123710025162959) (lf 3424553)) (node (lf 95668787273862) (lf 12101424440460528091144) (lf 136904835915945) (lf 3424597)) (node (lf 35737416622097) (lf 123709085573321) (lf 1728691) (lf 3277179))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (lf 35737416605713) (lf 123709085524113) (lf 16712114357)) (node (node (lf 82209907429036952849072140) (lf 138551887888456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 94905178124558541550665754) (lf 14698569883) (lf 140204578824383)) (node (lf 6936696433977169445004) (lf 1040447) (lf 1008928926708973774) (lf 3195179)) (node (lf 26940786663433) (lf 13490495625) (lf 136904835670185) (lf 3408215))) (node (node (node (lf 11074084997) (lf 1474612) (lf 11074084997) (lf 11074084997)) (lf 434227) (lf 981902380739747986) (lf 3080313)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 68723570860061) (lf 51132995575837) (lf 141303956119745)) (node (lf 6375858191) (lf 9445602264933595545776) (lf 1859683) (lf 3408183)) (node (lf 163831125229612) (lf 7315497029) (lf 8523735119) (lf 3473761))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 101716973740181) (lf 52232641372183) (lf 17114833147)) (node (lf 117108525670533) (lf 139101174472891) (lf 139103053717709) (lf 3514795)) (node (lf 123708011454621) (lf 954875284611965060) (lf 13208337187768711561254) (lf 3506497)) (node (lf 15906349229) (lf 5436465167) (lf 1657385143260479568) (lf 3309933))) (node (node (node (lf 110512261111941) (lf 136351522422836) (lf 110512261111941) (lf 110512261111941)) (lf 1396149972701069334) (lf 15101239497) (lf 141304224653501)) (node (lf 6107144219) (lf 9298023808194401632412) (lf 69825498701903) (lf 3522847)) (node (lf 56628003282983) (lf 118211393151111) (lf 66527500755017) (lf 3539273)) (node (lf 11879702671) (lf 53331750412361) (lf 2007251) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 3288670225) (lf 1728595) (lf 2007253)) (node (node (lf 7674638247921714299016) (lf 126458065109076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16845873339) (lf 68725987057755) (lf 9445881521099197104318)) (node (lf 8117414155484147122316) (lf 105565935583406) (lf 53332689952801) (lf 3326251)) (node (lf 10920940892388331929608) (lf 745549) (lf 8389500973) (lf 3539287))) (node (node (node (lf 11074183301) (lf 1753174) (lf 11074183301) (lf 11074183301)) (lf 417811) (lf 51132995510293) (lf 17249018101)) (node (node (lf 46731190509587) (lf 139654620758136) (lf 46731190509587) (lf 46731190509587)) (lf 35738221912093) (lf 105181121531399715726917660) (lf 3162371)) (node (lf 1318945) (lf 9445602263833815416992) (lf 1099008067021586628) (lf 3522871)) (node (lf 12483674284) (lf 15906513101) (lf 13503584176538181550126) (lf 3162467))) (node (node (node (lf 11208417415) (lf 139648446742556) (lf 11208417415) (lf 11208417415)) (lf 6936804533563976614036) (lf 1540282755446259734) (lf 17114816699)) (node (lf 954862087049461892) (lf 106115557138605) (lf 9298167940976811344076) (lf 3211529)) (node (lf 29139809902597) (lf 56630687899719) (lf 127008828350631) (lf 3227973)) (node (lf 3288719399) (lf 7449862223) (lf 1657385142991847472) (lf 3309935))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 136902151184553) (lf 123159665344712) (lf 9445872513899808129212)) (node (lf 119859250946194) (lf 69823350956091) (lf 6376087639) (lf 3309861)) (node (lf 6912598055) (lf 1035941177416278150) (lf 8121032745) (lf 3260747)) (node (lf 16040452263) (lf 5436448841) (lf 2023635) (lf 3424633)))) (node (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (lf 106114751783057) (lf 6107619411) (lf 16712130791)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 12550824091) (lf 68725718605853) (lf 141304359002337)) (node (lf 2214780943) (lf 11806208975238779502624) (lf 1585320401457250336) (lf 3326257)) (node (lf 92919941079177) (lf 1794253) (lf 16980484269) (lf 3178845))) (node (node (node (lf 1543577607) (lf 2064508) (lf 1543577607) (lf 1543577607)) (lf 102266662445202) (lf 1531274456545656852) (lf 2056315)) (node (lf 46732801187861) (lf 68723570810925) (lf 139103053766869) (lf 3252619)) (node (lf 6509830161) (lf 1459208065542299652) (lf 1099008066618687652) (lf 3244349)) (node (lf 7315267629) (lf 13758931085) (lf 140203773255855) (lf 3359079))) (node (node (node (lf 40134925950983) (lf 117659019165736) (lf 40134925950983) (lf 40134925950983)) (lf 9002857884217955877012) (lf 14430036119) (lf 68727731888189)) (node (lf 5838659603) (lf 139101174472877) (lf 9298167940976408625308) (lf 3490067)) (node (lf 99517145063557) (lf 56630687883271) (lf 8781695141208057757862) (lf 3211591)) (node (lf 3154436111) (lf 16040730831) (lf 1007667) (lf 3441009))) (node (node (node (lf 918828892453707908) (lf 136352327729216) (lf 918828892453707908) (lf 918828892453707908)) (lf 136352328261800) (lf 6376104027) (lf 69827243532351)) (node (lf 51129237069845) (lf 4362592303) (lf 8523604055) (lf 3309863)) (node (lf 127005338443943) (lf 44535120453641) (lf 15638257865) (lf 3211601)) (node (lf 35737416622121) (lf 5436416017) (lf 2056371) (lf 3539321)))) (node (node (node (node (lf 4630683653) (lf 92368640737296) (lf 4630683653) (lf 4630683653)) (lf 106114751733905) (lf 14295916691) (lf 16577781975)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 35738222026781) (lf 68725987057741) (lf 141304358772929)) (node (lf 4228079639) (lf 1441187618913386528) (lf 15101305041) (lf 3473717)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 1957999) (lf 3318163))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (lf 1387141674136125476) (lf 14295802005) (lf 8523833435)) (node (lf 99516339626131) (lf 95509714830349899919622172) (lf 123709890928797) (lf 3350935)) (node (lf 53330676293661) (lf 13490495621) (lf 56631493189671) (lf 3375425)) (node (lf 11879686309) (lf 1695823) (lf 7449976913) (lf 3506535))) (node (node (node (lf 9740205138888510980100) (lf 139649252048936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 170428463464486) (lf 16711868629) (lf 1711436586065559612)) (node (lf 5838659591) (lf 139100905971869) (lf 6510338139) (lf 3326229)) (node (lf 12148056197) (lf 127007486189767) (lf 1908841) (lf 3408201)) (node (lf 7449468943) (lf 16040845519) (lf 1666398938913718322) (lf 3539313))) (node (node (node (lf 113811198713999) (lf 117661166649416) (lf 113811198713999) (lf 113811198713999)) (lf 4094124059) (lf 104576584825608357357961242) (lf 1720444884026638398)) (node (lf 51131384602653) (lf 8523341883) (lf 140202833862871) (lf 3457321)) (node (lf 126455515504774) (lf 12101532526851584983048) (lf 128108608430249) (lf 3473749)) (node (lf 4362477615) (lf 123709085573265) (lf 9224480056518695862450) (lf 3309947))))) (node (node (node (node (node (lf 141838207991812) (lf 3441021) (lf 141838207991812) (lf 141838207991812)) (lf 4362477613) (lf 1008921229322191048) (lf 2072821)) (node (node (lf 82209907429036952849055752) (lf 139651399532616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819341499) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (lf 8117288054694580748428) (lf 8523341871) (lf 1843297) (lf 3244331)) (node (lf 26940786647049) (lf 15638077641) (lf 1117020816129196200) (lf 3424599))) (node (node (node (lf 13221568645) (lf 1572928) (lf 13221568645) (lf 13221568645)) (lf 3959857203) (lf 1744981) (lf 25233924200)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738221977645) (lf 68725718556701) (lf 1157564759124213952)) (node (lf 10551960982613844508694) (lf 9445602264933595545760) (lf 23757373539) (lf 3424567)) (node (lf 1433773) (lf 5167947789) (lf 8523735087) (lf 3490145))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 99517816152213) (lf 1540282755446358086) (lf 16980599003)) (node (lf 117110136348821) (lf 103916399665309) (lf 121510330736797) (lf 3547567)) (node (lf 123708011454609) (lf 1630279) (lf 13208364209916567142438) (lf 3522881)) (node (lf 15906218125) (lf 6375989319) (lf 1657385143260479536) (lf 3342701))) (node (node (node (lf 110512261177481) (lf 138550545711156) (lf 110512261177481) (lf 110512261177481)) (lf 106115288703145) (lf 16711950549) (lf 9445872513900345131228)) (node (lf 10404369013426366930962) (lf 1564735) (lf 6510338127) (lf 3178789)) (node (lf 2751782919) (lf 127007486173319) (lf 66527500754985) (lf 3162443)) (node (lf 16040468655) (lf 5436465225) (lf 2007219) (lf 3252619)))) (node (node (node (node (lf 9798992004) (lf 3383707) (lf 9798992004) (lf 9798992004)) (lf 4362477585) (lf 5839167571) (lf 2007221)) (node (node (lf 7674638256168252850316) (lf 136353669906516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819325107) (lf 53332555816989) (lf 9445881518900173848766)) (node (lf 8117414157133615890572) (lf 1581121) (lf 53332555735073) (lf 3440943)) (node (lf 10920940892388331913224) (lf 745551) (lf 7315497005) (lf 3359067))) (node (node (node (lf 13221666949) (lf 1835104) (lf 13221666949) (lf 13221666949)) (lf 12550840499) (lf 1531274456545771588) (lf 17249018041)) (node (node (lf 46732801122323) (lf 139654889193596) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311917) (lf 105181121517887267174711324) (lf 3187075)) (node (lf 4362346525) (lf 1613893) (lf 1099008067021586596) (lf 3359035)) (node (lf 1417261) (lf 14027432077) (lf 140203773452495) (lf 3228003))) (node (node (node (lf 13356032135) (lf 98967321215016) (lf 13356032135) (lf 13356032135)) (lf 9002857885867424759972) (lf 14967038163) (lf 2072701)) (node (lf 1237015) (lf 106115557138589) (lf 8265136760400524181660) (lf 3326217)) (node (lf 1315075283132653572) (lf 47833655336967) (lf 131407143297191) (lf 3260741)) (node (lf 4228259887) (lf 7449731087) (lf 1657384043480219696) (lf 3342703))) (node (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 105565532881064) (lf 136353804878024) (lf 9335178535360133824700)) (node (lf 1286173) (lf 4362592303) (lf 8523604059) (lf 3326245)) (node (lf 6912532487) (lf 1646665) (lf 7047028777) (lf 3293515)) (node (lf 16040583343) (lf 6510223437) (lf 2023603) (lf 3449251)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (lf 106114751766697) (lf 5839151123) (lf 16712130775)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 16845856923) (lf 53332555767885) (lf 141304359002305)) (node (lf 4228128791) (lf 1441187619047702576) (lf 1585320401323032608) (lf 3375413)) (node (lf 6789194545579406164104) (lf 1794255) (lf 15906480301) (lf 3277149))) (node (node (node (lf 4764803079) (lf 2080894) (lf 4764803079) (lf 4764803079)) (lf 1482805) (lf 14295916741) (lf 8523849851)) (node (lf 46732801122309) (lf 68723570810909) (lf 139103053766813) (lf 3260675)) (node (lf 6510092321) (lf 1459212463857246212) (lf 1099008067021340836) (lf 3277117)) (node (lf 4094009381) (lf 15906611405) (lf 139654017630414) (lf 3408231))) (node (node (node (lf 40134925950981) (lf 123156577386536) (lf 40134925950981) (lf 40134925950981)) (lf 9002857885867424645268) (lf 9076798001593970114710) (lf 68726792364093)) (node (lf 188423) (lf 139101174472861) (lf 1826911) (lf 3522835)) (node (lf 12148088997) (lf 12027664488512367419398) (lf 9076843046387410583718) (lf 3227975)) (node (lf 7449468967) (lf 14966972615) (lf 811091) (lf 3457393))) (node (node (node (lf 5301739535) (lf 138551351017536) (lf 5301739535) (lf 5301739535)) (lf 1531963) (lf 8255152219) (lf 1720444884832075870)) (node (lf 51131384569883) (lf 69823350956079) (lf 8523604047) (lf 3326247)) (node (lf 127004935774343) (lf 44535120437257) (lf 15638257833) (lf 3375445)) (node (lf 26941189333009) (lf 6510223377) (lf 1859795) (lf 3187075)))) (node (node (node (node (lf 4630814725) (lf 109960827043856) (lf 4630814725) (lf 4630814725)) (lf 864788446912544936) (lf 14698602707) (lf 2039929)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 68723839311931) (lf 53332555702301) (lf 141304224751841)) (node (lf 6375858203) (lf 106115691421881) (lf 15101304993) (lf 3506485)) (node (lf 8560118009301034107016) (lf 6241787981) (lf 8523735143) (lf 3375457))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (lf 1387141674136125460) (lf 9003002017000365523092) (lf 8523833403)) (node (lf 117108525670547) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3416479)) (node (lf 53330676293649) (lf 14295867589) (lf 61029808136231) (lf 3408193)) (node (lf 15906250925) (lf 5436465223) (lf 7315726417) (lf 3539303))) (node (node (node (lf 92918464454791) (lf 105565196386356) (lf 92918464454791) (lf 92918464454791)) (lf 170428463464470) (lf 15101255881) (lf 1711436585126035516)) (node (lf 10134634630) (lf 139100905906333) (lf 53332690001999) (lf 3326235)) (node (lf 810742502202318980) (lf 127008023060679) (lf 8121032807) (lf 3424585)) (node (lf 91277957943850287122137102) (lf 16040714383) (lf 2023669) (lf 3359091))) (node (node (node (lf 113261375774854) (lf 123158724870216) (lf 113261375774854) (lf 113261375774854)) (lf 8254890043) (lf 14967087323) (lf 14093884496544365527102)) (node (lf 51131384569877) (lf 8523341883) (lf 140202833862863) (lf 3506473)) (node (lf 1384489) (lf 12101532530700077023240) (lf 16712016073) (lf 3490133)) (node (lf 35737416605737) (lf 123709085556937) (lf 16980582645) (lf 3342715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c609782f10631 0x111a459c34d088d 0x95a45ac35309be 0x19ea126c24d0bce) (w 0x22e618288b78c6e 0x10ba45dc40f0891 0x6b245ec6590ba6 0x19ea45fc3090616)) (q (w 0xed403948c18ba6 0x19c42f0866c80e7 0x19c640787828cdb 0x176413048c38eb6) (w 0x203c39148c58a8a 0x232627488b8918f 0x1e84465c8051005 0x14da467c659119b))) (q (q (w 0x972298c5310bc6 0x53c0d2830302c6 0x1abc35a86e70e0e 0x14de00386ad0d66) (w 0x952468c59f0cf1 0x10e62fd843902ae 0x234e2f685f30d0d 0x41c087828b01d9)) (q (w 0x235e2ea825e91ab 0x204c39588d98cf6 0x1e1c3c586c10d8a 0x23762ed844891b7) (w 0x36c46fc22504bd 0x238e322866691c3 0x103c21848e58c12 0x23a6407880c91cf)))) (q (q (q (w 0x36c22548eb9002 0x1122477c40f11db 0x103c06d84f511b6 0x196446587d291e3) (w 0x1a4c47148f38b8a 0x1a7c43848e38bfe 0x1a9443b48f58d42 0x20aa47bc8f51142)) (q (w 0x23e6419882908d2 0x20a447dc46b105d 0x1fa247fc83311fb 0x1894480c80d101e) (w 0x191434b866a9207 0x1e0c4078776920b 0x2426402873e920f 0x242e34d869310ed))) (q (q (w 0x242c45786a110f1 0x2436322866a9217 0x20dc30882d11209 0x243e4158827106a) (w 0x2446168860b1209 0x2034489c80f0f3d 0x177248bc515122b 0x17223efc6c90fbe)) (q (w 0x1f643c449198b12 0x231c38b491b8f76 0x247e4028778923b 0x160443a49218f42) (w 0x244c3c1492390a2 0x249e1af8556924b 0x1d14494c7a90f4d 0x1c62496c5151257))))) (q (q (q (q (w 0x9b4419492f9212 0x1dea498c823104e 0x174c33b49338fde 0x99c4134935888e) (w 0x191433449379046 0x24ee179867a9273 0x243249ec80f0e79 0x231c39e493f8d2a)) (q (w 0x250e10b81ac9283 0x7560ec81d504b9 0x9020ecc72304b9 0x16243374945844a) (w 0x89411d49478912 0x252640787d08477 0x1e9c31286c50fe5 0x1c2c3ce876e9297))) (q (q (w 0x9424a6c1a50722 0x24d24a7c0c10462 0x19aa1e5c3cb079e 0x24d630583cf85a2) (w 0x1c360d286bd0e19 0x254638c88050fd5 0x25564a289538c4a 0x145a4abc8c1088d)) (q (w 0x182c33549598f42 0x19240d6495b85ba 0x257e173831a92bb 0x1c7a4b0c8050e31) (w 0x9044b1c77f0f52 0x259e490851692cb 0x10d24b4c93d1019 0x1ea43bf496792ce)))) (q (q (q (w 0x184c349863292d7 0x25be24c883492db 0x1fb24b8c26b0c65 0x25d63a089738fde) (w 0x25e618d89778c46 0x10cc4bdc91f0fd5 0x1ed24bec40f0c4a 0x18f433d47b5901e)) (q (w 0x2606323848692ff 0x10ca4c1c4b70731 0x1c2c0d249858bb6 0x182425d893e8e17) (w 0x25264a4880c930f 0x121a4c4c4c312b5 0x1882075c42301d6 0x2304224442392f6))) (q (q (w 0x26364a083189317 0xc724c7c7ef100d 0x162429749918416 0xc724cac1491327) (w 0x23ac32d4997825a 0x974463880091d7 0x266631b82f30cba 0xeac4cdc3ad0a59)) (q (w 0x26542e7499d880e 0xbcc12e49958312 0xbcc4c6825c933f 0x268639f88b0931b) (w 0x1d02484c9091005 0x166a4d1c6fb0fde 0xcec29949a58766 0x26a6363880a934f)))))) (q (q (q (q (q (w 0x26ae2708691106d 0x26aa4d6c5db047d 0x1e0c12e844705ce 0x15bc4ca49ab8e46) (w 0x144a4cac3f10416 0x1e2c4ab49af826e 0x1cac36086c51026 0xbcc270825d0e4e)) (q (w 0x4b4048881a92af 0x1bec3eb89949363 0x1d0c361c6c10d86 0x1fbc3c349958e82) (w 0x111c4dac8131367 0x176c4dcc93b136f 0x255e27089570baa 0x26ee09b82f90635))) (q (q (w 0x1e8c4dec7ef0ebd 0x255a4e0c37f137f 0x26a432d49c382c2 0x89412e89930e5a) (w 0x64c4d4c8250556 0x7a441a817b04d6 0x1a3c31a864505ce 0x18544e188370d0e)) (q (w 0x191434349c382c2 0x204c3f78726938b 0x14c02c89b08e4f 0x1d6c3cf837f0a2a) (w 0x271e06d82609363 0x15bc4d886c90e46 0x1a3c41b84e107e2 0x20940f481e1044a)))) (q (q (q (w 0x209c0bf826902f6 0x187c31789c31262 0x2322317c1610c2a 0x26c4406c6c9101a) (w 0x7840ba88230ade 0x206a4d8c3f109c2 0x1f9c35949c380b2 0x272e00387071393)) (q (w 0x5ea4e6c32f0a59 0x274602789cf82fe 0xcda4e6c5891399 0xe443b386af0e96) (w 0x14cc0e1859a93a7 0x70c0cf49d58a5a 0x4324ebc59b037e 0x6b403982c301d2))) (q (q (w 0x14bc0c881530122 0x20841bd805313ae 0x144409684890942 0xfc43ad879f0a2a) (w 0x20344ea832f106a 0x275421e8343001e 0x20d44d889d11046 0x18cc1c988270d42)) (q (w 0xf6c1e983d70c5e 0x1534234882906d6 0x18541a3804f0a9e 0x20b427086030a96) (w 0xb6c0d6407388ba 0x26c61a3895681d3 0x1fbc37d49d182c2 0x27660c487d50df7))))) (q (q (q (q (w 0x1ca074c2c901d1 0x1ce22e882d13a2 0x1daa4e8c2f9116d 0x27261c880071392) (w 0x19624edc01f0315 0x14424eec6c91002 0x200c32e48cf919e 0x233432e49df8d7e)) (q (w 0x244e489872293c3 0xbc427182650a2a 0x176c4138161026e 0x278e1f8882d01b6) (w 0xaac4f2c2250479 0x14bc0a48157104a 0x15bc029882313ae 0x1c5c3ad837906f6))) (q (q (w 0x279e4ea832f106a 0x6b4112864d1355 0x27a60ab8153104a 0x1afc31a88030cb5) (w 0xaac112875d1356 0x95c029882506f6 0x14bc2cd81c513ae 0x5840ba89e91326)) (q (w 0x1b244ea832f106a 0x62212bc3f113ce 0x14bc36281490dfe 0x69c1bc859b0ec6) (w 0x208c0bd856f0416 0x2754197843d04ae 0x152c0278161068e 0x278c1f8854d0a9e)))) (q (q (q (w 0x20dc349869b104e 0xf5c317863300e6 0xdac1c983db07a6 0x11a4414845d105a) (w 0x13c30a83470c06 0x1ce2a6854f0a96 0x14b212bc4e1088d 0x273432c462f8b12)) (q (w 0x1b243bb8801085e 0x138431b84470f06 0x145a4d5c499081e 0x2343d0881b027e) (w 0x1de42cd81bf0d7e 0x9c018842f0a5e 0x275419783450056 0xfc441588350932))) (q (q (w 0x26ac41b869b104e 0x1804207836f106a 0x20da046c3471056 0x1a84349882712ae) (w 0xe4c1ed83d3011a 0x5841a3844106d6 0x1cc2a6854b009e 0x1b240ec408d86de)) (q (w 0xf6e274851483b3 0x4dc1ed81d90f3d 0x191c2fe822305e6 0x58430a8399083e) (w 0x23441683630a9a 0x20dc35088270bfe 0x14b20ecc3f10d26 0x26ae19783db8b26))))))) (q (q (q (q (q (q (w 0x17f24e6c5930a5d 0x6b44f1c2330c92 0x14bc1a08153001e 0x9721a0c5930a5a) (w 0x5d41a049e7844a 0x15342ff804f0c2a 0x1bc04543418a96 0x4f4029881b1042)) (q (w 0xc6c0c6812d027e 0x1b143a086ff05f2 0xde43af87630d82 0xd04411856f0416) (w 0xd1c0ec89ab08a2 0x20b42a6854b02c2 0x1a8441385ff011a 0x26741f88693106e))) (q (q (w 0xdbc2a6854b0a0e 0x17fc046882d06c6 0xb2c16f81ac83b3 0xb7e26589828597) (w 0x13c0ec81eb00fd 0x766046882d06c6 0x13a428a89150cf5 0x1aea1a0c2f9026e)) (q (w 0x6fc4d246bb8d7a 0x55c297819f0a66 0x192c2fe46bd84d6 0x9b40d486a7046a) (w 0xd1400589d70b36 0x1af41cc89d5083e 0x2a409689668dff 0xa3435380a70646)))) (q (q (q (w 0x17f43268293052e 0x3c22884550466 0x64c0c88159014f 0x165c1d981ad0a66) (w 0x115602785070dfe 0x54c0ac80a70359 0x115429781930322 0x20d424c804f0a0e)) (q (w 0x1962053c36f1056 0x200c21785d31326 0xdec3ae86bf0ef2 0xd1c0538053032a) (w 0x29e41588350932 0xc8c35f812d12b1 0xa3432c86a71006 0x17f431a864d0526))) (q (q (w 0x6b400784510466 0x6440a981590b12 0xcbc299852d0326 0x13c2838601014e) (w 0xfc441588350932 0x15342a5861502ea 0x29e039882d06c6 0xc6a0c8c04f02f5)) (q (w 0x1b0c3d24195826e 0x1d741bf428d8f46 0x200c04486bf00a6 0x206c410865d00de) (w 0x4b409f813d0622 0xe640ca828d0a2e 0x265434886350c96 0xd1c187820b0d4e))))) (q (q (q (q (w 0x15bc1f888350a0e 0x205c4948510851b 0xdee46484e90527 0x209c34d8451906e) (w 0x7ac0f481e1051a 0x153c2a581610c2a 0x126441683630a9a 0xfc4039882b106a)) (q (w 0x2340ec80a71046 0x764053804f02f6 0x19da046c601011a 0x204c28886590b7a) (w 0x1b24360879f1002 0x126422387830f0e 0x20dc41a84e10c6e 0x29e207869b0d42))) (q (q (w 0x1cac0ecc7a90f15 0xc4412e844703d7 0x18bc32c865f0baa 0x20042178513065e) (w 0x103c1a387770f3e 0x1e0c223428d8932 0x103c146c28d0d92 0xd1c05388270c02)) (q (w 0x1abc3a5833488ab 0x1bfe1c887670d87 0x58441a84e308a9 0xd7c416854d0a96) (w 0x1cc415808d1052 0x1a4c4d8883688ab 0x29c41384550ebf 0x20a41af882d02c2)))) (q (q (q (w 0xd1c039882b011a 0x115631b8658811b 0xdaa3c3c2f313cd 0xf5c027836f08a6) (w 0x5843af4959811a 0xd7c41680a7104e 0x1cc41589591052 0x524299475f868e)) (q (w 0xa3441a4983847a 0x15342a581610ebe 0x209c207808d09ae 0x20a41af882d014e) (w 0xd1c039882b12b2 0x191c2fe408d8c02 0x126c05a8430814f 0xe642cc81ac851b))) (q (q (w 0x19b433586470c92 0x9723afc2df0596 0x1cac0b08225060a 0x1384223878b0d8a) (w 0x1cc415840f068e 0x9a44ab882692b3 0x256441286050c66 0x152c0b08615068e)) (q (w 0x26540ca4957811a 0x256617988290416 0x264e217832f0a65 0x9ac41389591045) (w 0x15340b0882504d2 0x18cc4ab882d06be 0x2566046854b0c2a 0xaa441a875f1041)))))) (q (q (q (q (q (w 0x12644cc49958556 0x4f4410875f106a 0x9bc0ba8995131a 0x89411b8161061e) (w 0x263631b865c8ebf 0x1b2441a88010932 0x974410872305ae 0xca414c83050262)) (q (w 0xfc428a4995825a 0x97439186c90f3e 0x7844ca84e9060a 0x209c136817b03d2) (w 0x13c0b082250ebe 0x20b41af882906c6 0x152c30a863312ae 0x20ac41b8959011a))) (q (q (w 0x233428b475f80e6 0x1d7e300875e919b 0x255e2f084530d0d 0x1b2415588010cb9) (w 0x9ac3918931104a 0x7a40bd825d02fe 0x18cc229868f05ce 0x176c207882d12ae)) (q (w 0x13c0b0861f0ba6 0x1dec4c946c98932 0x18d432e88070d82 0x14ca391c4530d0e) (w 0xaac391846d0706 0x9ac0c98931104a 0x1534283861f02fe 0x20ac3af86c90932)))) (q (q (q (w 0x1854319854f00e6 0x2772391c08d0a96 0xe0c22387830c5e 0x114c31a836b105a) (w 0x1a3c34484d707ae 0x13c1a3817b03d2 0x1b2424c854d0e46 0x153c039882b0ebe)) (q (w 0xe0e046854b0c2a 0x1e2c362872b13cd 0xe0a317c2e7088e 0x24ac18c43838c02) (w 0x9ac41246c98a26 0x5ec207862f0e47 0x114c26b81e9105a 0x191431986870d12))) (q (q (w 0x13c0b083470bfe 0x18bc1c188348c5f 0x1cc415808d0ebe 0x1ce2a7854b0c2a) (w 0x1dec36088070cb1 0x103c223408d8862 0x18be49783188707 0x2784289475f847e)) (q (w 0x255e30086329003 0x6b24acc4530d1d 0x7ac13049938c9a 0x1d8e3d48762932b) (w 0x201a4b8c60512e1 0x196421a89999266 0x14bc2998589065e 0x19742e984309357))))) (q (q (q (q (w 0x1b0436288070efe 0x1a362c71b0e3e 0x10c2359c6b50d66 0x201c2ed86c10ef6) (w 0x1ad6362865d047e 0x14c2360c6010a59 0xca238dc5890292 0x144a3bdc1e903c2)) (q (w 0xe9432c49b189d2 0x1c06363870093bb 0x974396c6c70e59 0x27a60ba81ac93c3) (w 0x27ae1f8856f06fd 0x692390c6c70e41 0x26fc28b49cb9396 0x1b16362823e937f))) (q (q (w 0xfc41bc49ed8baa 0x1c1e38381a493df 0x19624f8c5d904b9 0xe424f9c4310ba6) (w 0xb040d6476b8ed6 0xb6416381ac93eb 0x2426484865e93ef 0x10bc4fcc5d30cb9)) (q (w 0x27ee35f87791006 0x1e943ebc7d90fad 0x27fe28b85cf13fb 0x902500c5970a5d) (w 0x1afc38c8779130a 0x173c36387dc8ef3 0x1f643b046c78e8e 0x28e05182348ec3)))) (q (q (q (w 0x14ba501c5d51275 0x175433d4a058b2a 0x1abc3568006940f 0x1bf63ec86fc8d5f) (w 0x1ab600386c30d59 0x10ba361c9950895 0xbc41314a09865e 0x283632286889417)) (q (w 0x1e0a507c2e704c5 0x8941304783927a 0x284617c8318927b 0x14ca44dc4e31135) (w 0x176c2254a138686 0x285e178831a942b 0x286635f88030cb1 0x145250dc06d011d))) (q (q (w 0x175432e4a1d89c6 0x1c644018a1f847e 0x33c13046bf8d7e 0x113449285148e33) (w 0x2886054843e9007 0x215642a84e110b9 0x288e404871f143d 0x200a495c92b0a2d)) (q (w 0xebc203480387e2 0x23c21d7c0910112 0xbc44f34407860a 0xadc05a86c4944b) (w 0x18be317823c8d8b 0xa5e14b82950bf9 0x289e2c682b50cb5 0x288a514c9250a21)))))))) (q (q (q (q (q (q (q (w 0xb8a3bfc77f0f52 0x1d1418e428b8516 0xb8e28b87a70f52 0x7ae13281eb0895) (w 0xdaa3d3c2cd13e9 0x256434783d711f6 0x2566027817b03d2 0x1a3c17389a9104d)) (q (w 0x20bc235836b07ae 0x178431a8645106a 0x8fa4d4c04f02c2 0x2504131491d923a) (w 0x11ac1b549f58636 0x64c4d4868707ae 0x1cc4ac897104da 0x153c30a854b0a9a))) (q (q (w 0x64e039882f009e 0x64c1ebc461105d 0x152c30a895700e6 0xbc418b4193906e) (w 0x20dc34c882e8a97 0x1b120c9c0730326 0x13d449d454d894e 0xc1406d81ea8d8b)) (q (w 0x15042e8867e92b3 0x26a62eb85408cff 0x8543d34a238896 0x239a195c32b064e) (w 0x86c45f47a7894e 0x19da515c327065a 0x129c2184a2d8b3e 0x25264a485cc945f)))) (q (q (q (w 0x155a518c7ef1025 0x28ce30a85730a52 0x6b251ac06d021d 0x241c2184a378b62) (w 0x15cc3194a399176 0xb0c16981ac9477 0x151c48d844a8587 0x28ee30a8a3a947b)) (q (w 0x151251fc3d90b75 0x1fbc3ea4a418bae 0x29163e885cc9487 0xd3447389070895) (w 0x13d445c4907881e 0x1ea43de8544948f 0x15023c5c78b0bb2 0x1e2c0f547bd8ba2))) (q (q (w 0x28c43dc41eb8896 0x1eee3ec87ba8f17 0x1a1a518c3470ab5 0x263c3f64a498b3a) (w 0x1884525c65d131f 0x2906520844a949b 0x1134527c6710fd1 0x294e1a68a518c42)) (q (w 0x1122480c9010c41 0x103c52ac621149e 0x29664da88ba94af 0x93252dc901116d) (w 0x10c2012c023004a 0x22024bdc62112f6 0x14d252ec5710ace 0x167c4464a5f8b12))))) (q (q (q (q (w 0x13d452c8a4694c3 0x11c2ab4a4781b6 0x298e2118a2e94b3 0x93a532c55b0b0d) (w 0xe02533c5e30bf2 0x17e41294a6987ea 0x1aec0034a6b8bc6 0x29b602c83808d77)) (q (w 0x29be14c82e7064d 0xb92538c34d03d5 0x25a433e42e58356 0x29ce3f4862092d3) (w 0x171a3f6ca430fd9 0x1d243a34a438b3e 0xa6014810e8e8f 0x29d62c486350cdd))) (q (q (w 0x1b144dac9b50891 0x206a53bc63709ea 0xd3451e4a79841a 0x12c0444a3d8b3e) (w 0x83440f404b808a 0x3400480ca8113 0x1e2e3c5867c903f 0x206a3dcc7ef0f71)) (q (w 0xb140d64a7b87ea 0x2d45174a7d85aa 0x28e62078a3894ff 0x22da372c7490dc9) (w 0x25d418d48eb91d6 0x162c37f4a818c4a 0x2a162f885349507 0x1a3634685e90d1d)))) (q (q (q (w 0x2732051c2950145 0x18344d342958c0e 0x269e3038a048d1f 0x282a4e6c60d1425) (w 0x13c41e54a0581b6 0x282e2b08a3c8797 0x1a35ec6050d79 0x1ac400346b98d72)) (q (w 0x1e35b80068d63 0x26a35bc6d30135 0x1b5c04d46d38daa 0x1b5638181a48137) (w 0x69236bc7050349 0x1c440ef41a58e12 0x77e38781de8e07 0xa12382c72f0509))) (q (q (w 0x1d9c1c842858e62 0x1c3e3b483908e13 0xe42388c76d0721 0x1dc41c8472f8ede) (w 0xf463b983d08723 0x11f2398c78f08f9 0x1e4c23e47678f22 0x1da63d7852688fb)) (q (w 0x149a3b6c7b30a4d 0x1eb4293476f8f62 0x1dc63f085dc8a4f 0x17723b9c7e30bb9) (w 0x1fec32145dd8fca 0x1e463ff86428f1f 0x1b8a321c7fd0c85 0x203c35b46e3901e)))))) (q (q (q (q (q (w 0x1c1640787048d6f 0x1cc21e8c80f07a1 0x20141424731901e 0x1d9e4028766850b) (w 0x1c0a3b8c8050ee1 0x1fbc3b947038fb2 0x1b4e3d486d28ee7 0x1b42370c7490dc1)) (q (w 0x1d2404d46d18e92 0x1b563fb86d48137 0x149a384c7f70e11 0x1fe437445278fee) (w 0x1ac63fc86b08dd3 0x1c3a36bc7f90dad 0x1f9c36d470f8ff2 0x1bae3f386ea8db7))) (q (q (w 0x1d32379c7e70de5 0x1f9c3ab47498fce 0x1d5e3f387688e9b 0x1a3a7c7cb0e9d) (w 0x1f2c0d240078f96 0x1c463e58710834b 0x1e623a8c79d0ea1 0x1e7435c47698f3a)) (q (w 0x1cbe3ce872e8d73 0x1b7a377c73b0ddd 0x1cec37b46df8e76 0x1b3e39d86ce8def) (w 0x1ce236ec73b0db9 0x1cec38a47398e76 0x10e62f284388e2b 0x1af239dc56514a5)))) (q (q (q (w 0x25dc18e46bd8b02 0x23844a083148f27 0x1dfc53f479985e2 0x272a3bfc0b5094e) (w 0x5343cec229044e 0x97a3d4c243047e 0x97a3d6c2f101b6 0x1ec640c87af8e5a)) (q (w 0x8fa3d9c30511c1 0x1f2e112862312a2 0x1f660ab823104a5 0x1f8631189750631) (w 0x7bc18647e385f2 0x1f9632289c50d16 0x113420b834f0d65 0x13b439747e78892))) (q (q (w 0x8943d647ef89e6 0x1fe610789788fef 0x1e623fdc9771161 0x247447047998552) (w 0x22ea3fec2f1044a 0x25d431247ff91b6 0x173a402c2b11162 0x15ac1fa86210fda)) (q (w 0x203e197843e8fdb 0x247620984111391 0xe024bac3f10701 0x261411f4977937e) (w 0x25724bcc961123e 0x2576336866b037e 0x272a35ac9ed0d69 0x1a2a4dfc16502d6))))) (q (q (q (q (w 0x5840c449ed8c8a 0x86c10a81ac9427 0x25fe26d897e842b 0x28f61f483ef0721) (w 0x173a529c5f50cdd 0x144a4a3c517128e 0x2a262478a8789ba 0x1642065c02f0195)) (q (w 0x144a3e2c72f0f8a 0x122c26d897f122a 0x2a36116825e9517 0x18ae31586fd0fe1) (w 0x144a37ec48b085d 0x186c4f64a8f89b6 0x2a1e2458a869523 0x952549c5010731))) (q (q (w 0x19aa54ac0a90292 0x69439b4a978c92 0x2a3a15fc2bf034b 0x5a42a24737891e) (w 0xc14274867c951f 0x2a6e1db866a9533 0x97253aca750ced 0x59c1304a9d8baa)) (q (w 0x2a861f78516953f 0x171217fc2ff0cf5 0x3b40854aa38b3e 0x1b5439982ba954b) (w 0xaee32f865904fe 0xa94553c63b0cb9 0x2aa630d8690854b 0x2aae0e781d10cf1)))) (q (q (q (w 0x2ab60e781d10cf9 0x932557c6971271 0x2a745554ab184ea 0x97254ec1cf039a) (w 0x98a559c22b05fa 0x97255ac1cf039a 0x6cc32f4ab7839e 0x2aee14f8aa69573)) (q (w 0x150255ec03d0a89 0x2af255fc3c7079a 0xb9c12e4abd8076 0x9542fa866a9583) (w 0xbb431f867a9587 0x2b0e3058ac2958b 0x10fa563c35f0aa1 0xf0c33b4ac98832))) (q (q (w 0x3a565c4e50a2a 0xbac18c4acd8062 0x6c0c54acf853e 0x2ae60da8ab895a3) (w 0x10fa565c5d11595 0x19e2569c419018e 0x1eec3f84ad58c7e 0xe8445e4ad78c4e)) (q (w 0x7fc3854ad9873a 0x268c0c641f583ea 0xa644c64adb8636 0x2b763a38318931b) (w 0x25324e0c9c10a2d 0x10442174adf958a 0x25a64b4831a95c3 0x231c4748a0304bd))))))) (q (q (q (q (q (q (w 0x2b8e2ce86769407 0x1efa572c75906ad 0x136c3974ae78e5a 0x104437e4ae989ca) (w 0xc564d183148dfb 0x171a4d1c6931271 0xd1c22b4aeb8b5a 0x28f428b4aed819e)) (q (w 0x1cf4463825e95df 0x1634484831c95e3 0xbcc5014909855e 0x15440f6817a9407) (w 0x1cf418d417b8aae 0x27d2579c2f31406 0x248421849f582d2 0x7bc2dc4af58a26))) (q (q (w 0x2a4654889c515ef 0x19da4d1ca9b1345 0x1bc0874a9b8c6e 0x13a417c896895f3) (w 0xde41e3851492d3 0x2afc28a4afb87ca 0xbbc0b6825c957f 0x2bfe0b7826095fb)) (q (w 0x2afc1e183bf0a81 0x2c064a58512957f 0x1892581c4e70a29 0x2c1e48f8b058fd6) (w 0x1882526c5d31499 0x144c3d18b0992e6 0x15440c985529617 0x2c3630986730327)))) (q (q (q (w 0x15262a483d906d9 0x1342587c3f10a21 0x1fca268c4d5072a 0x8403a44d59252) (w 0x23ca010c08f0122 0x25ea588c59f0c6e 0x11452c4b13881e 0x144c492844894b3)) (q (w 0x188426a8514924b 0x2c5e34b8a0c962b 0x2c5258cc56b0c41 0x150258ac56b07e2) (w 0x19f258dc5a10696 0x27f428b4b1d8b3e 0x36c45d4b1f8b9a 0x20042e989249643))) (q (q (w 0x2c8e53585329003 0x2532466c8cd0cbd 0x19ec1e485a70c7e 0x19c447484470cfa) (w 0x2c9e30a8632964b 0x10fa594c0db1471 0x17ec337852b8a56 0x154a595c2510bea)) (q (w 0x2872596c55100e6 0x14a42974b2f826e 0x2cce33884489663 0x1b062b985290d81) (w 0x27ec32f832f0b12 0x3040074b359196 0x174c5994b378192 0xd0628a83410f3e))))) (q (q (q (q (w 0x2cce16b84c91209 0x18542b985291659 0x2cee2d286769673 0x16941a483cb07a1) (w 0x15021e5c8e90ce2 0x184c4f64b3d9236 0x19c43da8a22967f 0x2d0625d866c9447)) (q (w 0x2d0e1578ab90639 0x240e31b89030cf1 0x11e623a84790861 0x10ba527ca4f0c49) (w 0x231c3f44b07960e 0x2d1e12f8625168b 0x18045a4c5290bf9 0x2d36112823e9697))) (q (q (w 0x11b25a7c0a101bd 0xbcc46d4b51884e 0x1a841e74b5389c2 0x2d5e4b1823e96ab) (w 0x36c27181311249 0x2d6e3f4862496b3 0x18943f4867111dd 0x2d7e303866a96bb)) (q (w 0x15425b0ca4f0895 0xd7630c85af06ba 0x1a32038c07111a9 0x15ac3fd4b6389fe) (w 0x2d9e05a823e96cb 0x57a3ecc60f0fb1 0xb5c3364b698386 0x55c133824c96d7)))) (q (q (q (w 0x191416a866896db 0x53a5b7c5950c0e 0x19144c44b718dd6 0x1ebe3d7878c9313) (w 0x8fa5b9c72d0f59 0x19b25bac7df0e2e 0x2de625f8b778b26 0x2cfa5bdc72d11c1)) (q (w 0x2bc418c4b3f8d26 0x2df60b48a2495e3 0x1dc25bfc59d0a81 0x5142914b81844a) (w 0x65617881949707 0x16ea5c2c2f31639 0x155c2a8817907ba 0x2e262cb815e970f))) (q (q (w 0x2bde3438af70d15 0x13844e84b8b8c26 0x203640687e893a3 0x8fa5a3c5d5168d) (w 0x15c43134b8d856e 0x2e361128b8c971f 0xc14481c59f1205 0x2e4e0e3859a9723)) (q (w 0xf3a5cac5290a65 0x2d5c21943cf8d46 0x2e661798316972f 0x121a599c6091665) (w 0x97a5cdc4f90c96 0x2e7e1128b9d85e6 0x2e8610783f50b99 0xc5a5d1c1c50b35)))))) (q (q (q (q (q (w 0x18545a54ba58416 0x2e9e10585cc9697 0x9325d4c7d70b95 0xa541a28665005e) (w 0x55c22e85330a5e 0x19f25d5c5ff04d6 0x33c12f4bad922e 0x18141348632975f)) (q (w 0x2ece27185129763 0x6325dac1370631 0x2da42964bb782c2 0x2da62f285f70a66) (w 0x2ee625d869511c9 0xc6221ec43d0a65 0x23741304bbb8556 0x13040378106977b))) (q (q (w 0x55c117824e977f 0x250e10989429783 0x15425b0c40f16c1 0x11d41c84bc38c32) (w 0xc0c4a64bc58752 0xc40af4bc785fa 0x2f2616e883c8063 0xfb432c83a306f1)) (q (w 0x158458d4bcb8b16 0x2bc05b86ba9637 0x2f3e46e825e979b 0x199c0e282870359) (w 0x91411a4bd18cd6 0x1aec5e2409f813e 0x197411f865b0036 0x1e7411f4245847a)))) (q (q (q (w 0x37454f814e8f3b 0x1c2c38386b90dd6 0x2f560dc865e97a7 0x2f5e0f883df0b71) (w 0x258415a8bd50479 0xfc2254bd59196 0x1fa4396867104c2 0xd625ecc0dd0fea)) (q (w 0x76445d4bdb877e 0x238406d8bdd8e56 0x2bce09b8af297bf 0x295a4e0c3f11381) (w 0x231c5394be189c6 0x26564ca844894e7 0x269a5f1c4e31175 0xa643374be582b6))) (q (q (w 0x173c3c984890b12 0x83c1fb813f0a2e 0x2b1e2948ac697cf 0x1a323c5c78b0a85) (w 0xd125f4c59d09ae 0x2fb60138beb8766 0x1a445f7c5f308ad 0x184c34c863297e3)) (q (w 0x18dc2708a2c97e7 0x18dc270867697eb 0x2fe634d8bb097ef 0x239a5fdc8111275) (w 0x12645874bfd8932 0x183c1608bc097ff 0xf641b542c184ce 0xcec306843e87b3))))) (q (q (q (q (w 0x300e2b686229803 0x2a82602c7210479 0xd344ac4c07892e 0x302e261866a9813) (w 0x8f2606c4c90cd5 0x18f43b8495392a6 0x30461cf84ae981f 0x279a609c32f0d81)) (q (w 0x18d43454a7394e6 0x305e26b8b14982b 0x2dba5c9c3b91725 0x184c5fc4b6f8d2e) (w 0x2b4e3088ad297f3 0x2d52596c6151659 0x182c1e74b558c0a 0x2efe0a18bbe879f))) (q (q (w 0x1e625e0c60f1781 0x19144d14799825e 0x2a4630d8a909347 0x24224b4c13712d1) (w 0x13c41e54909840e 0x2eae2c08baa8797 0x10221a0c4e10681 0x1562204c40b0726)) (q (w 0x268a205c5550bd6 0x128c56c45558d26 0xf2e1f383ca8ab3 0x268e24584970721) (w 0x19b456185f30a55 0xb74264852b8cd6 0x270c4144ac3818e 0x2b663b687de9387)))) (q (q (q (w 0x2ef260cc6951389 0x28ba5dec8c70ce2 0x17542ed865d1332 0x9e413d825c9333) (w 0x27c64f885429837 0x150260ec1d1039e 0x175c4bd4541869a 0x188426a8516983f)) (q (w 0x189c5a2825e89ab 0x30861a6844a968b 0x308e30d841f08ad 0x1ab41c88491085d) (w 0x8b41304c258d76 0x27742174c2781aa 0x2776465891f0946 0x2e2614c1d70b59))) (q (q (w 0xdfa615c6af0db2 0xe0e1a483830782 0x542616c1b102a1 0xfcc26a4c2f8dce) (w 0x226e274889a9863 0x262a619c5b10815 0x30d606d84f5060a 0x156a52dc30514b5)) (q (w 0x271251bc619146e 0x3746154c378d26 0xccc48e4c3981aa 0x195c2c58431086a) (w 0x186c27e84569877 0x7340eb85cc987b 0x2cee2e98b3a987f 0x31061fd84ff0a45))))))))) (q (q (q (q (q (q (q (q (w 0x17142e681b50f89 0x245e48b8a2c9887 0x1972525ca4b0c49 0x2c243ea4c45855e) (w 0x25264a4867c9613 0x311e31e84eb0ced 0x199a3acc75906b1 0x17dc21f4c498b2a)) (q (w 0xe7c28945f78bc6 0xf944a64c4b8a2a 0x313e22e882c989b 0x4dc3af4c519066) (w 0x314e17c84e9140e 0x1bd635c86f502e1 0x1aea62ac7110f2d 0x2ac09381290072))) (q (q (w 0x4a207ac0b101ea 0x2f3407381270072 0x1e5407a8c11015e 0xf0c1c887090dbe) (w 0x1b8c28985151896 0xe63a289290e7a 0x20aa073c575158d 0xc6207ac61f18a2)) (q (w 0x19ec31f8c530072 0x19f409b88b712fe 0xe4201cc4e905f2 0x2b7440c4127979a) (w 0xe609b82f90072 0x1b2a094c0ed0219 0x1ae437646df8d5e 0x2522563c14f0dc7)))) (q (q (q (w 0xfc42e6494987e2 0x13642458af495bb 0x184c30a88a89823 0x315e16f895a98a7) (w 0x31661f2834906f1 0x9462dc231001d 0xf741cc4025849e 0x11fc1cc4c5d88fe)) (q (w 0x2c5c4f685af18bf 0x24441db86970c32 0x3186168860b155e 0x1a5c58b8c5d13d9) (w 0x182c5578911076e 0xfc437f4c5d85a2 0x10bc45a83ef18c7 0x4b448f867109aa))) (q (q (w 0xca43f587e90166 0x157c0f386211626 0xe6423988310b72 0x2084417882b081e) (w 0xe6462b84b1096a 0x31961db848905a2 0x7cc53c81410651 0x1f5c12885c7126e)) (q (w 0x188458987f10152 0x12241878507099e 0x17642a14c67884e 0x1fa439687b504c2) (w 0x31a631381690fea 0xb441878325126e 0x6b4160822098d7 0x51c06d8c6b037e))))) (q (q (q (q (w 0x2a5421842218abe 0x1fac380891f0312 0x7cc31381690fea 0x8841938329126e) (w 0xc3c2078c67105e 0xedc24482d10c16 0x8862af85ef0b12 0x16240f98b090b8d)) (q (w 0x17642228260952b 0x24a42a185470a26 0x1fa43f9872d0f6a 0x4b431481690fea) (w 0x2a541928329126e 0x88441584bb105e 0x167463283970b6a 0x12243228697061e))) (q (q (w 0x20b4168860b155e 0x20cc2af89110c36 0x31844188c5d0c26 0x20840988b0a8443) (w 0x36c52b882b1666 0x11fc1cc84ff105e 0x157c110868d09ae 0x184c30d8833105a)) (q (w 0x1a5c6308c5d1062 0x2abc48883b70912 0x2082110c2d10c16 0x2dbc45f43259666) (w 0x2382110c221152b 0x179c52f4b0985ce 0x29ec41445e78bf2 0x71c0e2810e8bf3)))) (q (q (q (w 0x8fc00d8ac6838f 0xf042e24a5f847a 0x1fa447485a50cee 0x1db253dc7f10fae) (w 0x31761a6834f179a 0x31860d381ab05c1 0x5dc632c3690aad 0x25c6154c678c3a)) (q (w 0x137c26c876a98d7 0x129c05a8a1e98db 0x2d9a50fc8cb12c2 0xcc44e44b678552) (w 0x31c624c89ae98df 0x154a518c1611461 0x2dec3fa4c7382c2 0x2a44a24b7b8c42))) (q (q (w 0x1dac3a6835898eb 0x31e63ab876a98ef 0x7aa52bc0db14ad 0x8945a24c7b81b6) (w 0x31f60b489e6968b 0x18dc4684c7f8e5a 0x320e0b4818c9903 0x2b92315c62b031d)) (q (w 0x150c2a286bb0b42 0x32162c6894c95cb 0x30d2643c34d06f1 0x30d63f4867111d2) (w 0x14b23acc6bb0eb1 0x1122018c52f0062 0x186458b4c8981aa 0x138406d8af2962f)))))) (q (q (q (q (q (w 0x322e3a389ba95e7 0x972646c6290fea 0x1fa439688e9140e 0x4641314c8f8fea) (w 0xa6c153870c9923 0x24be49783169927 0x290236fc6df00b9 0x1c1a520c35501ba)) (q (w 0x124432c4c958dd6 0x17bc1274c978c72 0x1c343e745df8bbe 0x13e027836c9933) (w 0x196a64dc5a31299 0x13842884c9d8c6e 0x23743d84c9f87e2 0x28b2650c8db0f63))) (q (q (w 0x1ee42a049b7936e 0x28b44db88130bae 0x57a651c34d0b3e 0x89c11e4ca5805a) (w 0x13942d48676994f 0x2b862488ae09953 0x2b524dfc9bf0a89 0x2cec2234cab85da)) (q (w 0x8dc1394b3b877e 0x32b60b386b284e7 0x18740734caf8e0e 0x18e423a865881cf) (w 0x18ec151865a9963 0x32d62d387069967 0x28b265bc1b31299 0x81c18b4cb98c6e)))) (q (q (q (w 0x145265ec2af1977 0x6d42e24cbf947a 0xcbc4be4cc18b9a 0x33161d485c49987) (w 0x1aea663c4970a2d 0x1b5c3784cc9807e 0x19641cf85c49997 0x1f5c3f588cb0b16)) (q (w 0xf1c1bc4ccd8fe2 0x332c0b84ccf8782 0x3346666894c9997 0x334e17b82ed0e15) (w 0x27723dec7bd11a1 0x130c5b54cd5881e 0x5a45024cd78d46 0x1fd439687f699b3))) (q (q (w 0x18a266ec62719b7 0x17442a14cdf986a 0x338e2cf8a2d19c3 0x1452672c3c31299) (w 0x59c6154ce78262 0x36c46e87ac99d3 0x1cb4675c67109c6 0x18a4676c7f50fd2)) (q (w 0x2f8606d8be099df 0x2ef2678c0dd0d65 0x2dc43834cf381b6 0x33de0b78a4099eb) (w 0x33e60e981db0a85 0x1fd45dac7471769 0x60411e4cfb8c52 0x1cb4390831713ce))))) (q (q (q (q (w 0xccc21a4cfd8e8e 0x34060dd85ce99ff 0x632681c0b70d65 0x34161ac8037007e) (w 0x341e1e683c10b99 0x342654080f9062d 0x1f7a685c69513d9 0x1e5c2564d0d88ee)) (q (w 0xe3c25647118e22 0x2f6e5ed8446871f 0x343e24886391495 0x2f22688c4c1021d) (w 0xfc0c54bc985a2 0x345631d865a9a27 0x1f7a68bc2f30cf1 0x30b40c546438c86))) (q (q (w 0x1d6437681691906 0x30b40c64d198d72 0x2ae415d4c2d8316 0x1ab255cc5cf03f2) (w 0x173a68dc01706e6 0x69415e420f841e 0x18dc66a8390834b 0xe6268ec4eb09e2)) (q (w 0x164c323846f07f6 0xb5c303866b0a46 0x51435184c319ae 0x20d434a898887f7) (w 0x209441788371042 0x347e115870a9313 0x34861c880d50d75 0x3452691c4f90731)))) (q (q (q (w 0x276c3564d15853e 0x276e68d834d02d2 0x346e19983491391 0x349610185910b89) (w 0x349e16886a30659 0x20da694c27f0fbd 0x34ae41288350442 0x34961e48d250b99)) (q (w 0x63a568c01315a1 0x1712696c0130036 0xe42697c3bf0792 0x7dc3834d318662) (w 0x52c153824283ef 0xbfe31f82fe9a67 0x1b7a69ac14d1289 0x52c29b4085810a))) (q (q (w 0x165429a4537844a 0x34e635d876c9a6f 0x34ee31f82790cf5 0x96c15e81b30311) (w 0xd2419a4d3d85e6 0x1e543cb87090e9e 0x31e23a7c3a3095a 0x149a3cbc349069a)) (q (w 0xcd437f874b06a6 0x1d3c32a87df0f2e 0x1cbc32145278746 0x1c1a321c3490f2e) (w 0x164263cc20303f2 0x12443b54d3f8752 0x8040fb4d418946 0x806303890c83ef))))))) (q (q (q (q (q (q (w 0x1c1a653c2a3194d 0xe3a6a1c2eb05ea 0x2140c6438f8716 0x45c0888704810b) (w 0x346c3b78d0c8e0b 0x89421884330746 0xe02686c34d081e 0x351e4f38d458306)) (q (w 0x10c421983a30d59 0x11dc13f87909a93 0x29f430389049a97 0x2dc69a4d4d906a) (w 0xe7c1418d469a6b 0x10b423b84ad0f22 0x632141c0b50f36 0x2f4c0b189e7039e))) (q (q (w 0xdcc19883910c82 0x103c0a58283085e 0x63a141c349044a 0xaf421781b306e6) (w 0xa0c11e827f1a96 0x9fe05a8225081e 0x350431c8d31085d 0x89462e87df04fe)) (q (w 0x9fe1a48735081e 0x306c12e82810201 0x1b7c04081f70456 0xe9c3ac8d1902d2) (w 0x1acc21686ad0716 0xa062ea86588203 0x8a43218d29047d 0xd3c20787971a36)))) (q (q (q (w 0xcc41a78d1a8507 0x112c06c8bcc86e7 0x103c19883730722 0x13cc2768477815e) (w 0x112c01b8d128e6b 0xfec410479781b2 0x1f0e35987c287f7 0x1bfc1ce83a50b9d)) (q (w 0x13b405b8d070e6a 0x344e06c844a98bb 0x21c268cc6a31145 0x21e2698c6970d2a) (w 0x90a68ccd311a32 0x20ba698c14b0566 0x35435743fb87f6 0x12b43a787950896))) (q (q (w 0x35436944ad8746 0xf342a3876e8da7 0x34341c881630fbe 0x1aec29b8bd30f1e) (w 0x1b4c00386b91a92 0x1cb43f982a101ee 0x2f643f48d350f6a 0xe8c112823f08f2)) (q (w 0x247c20784310866 0x1c844a2814b0fd6 0x112a003c6270fea 0x1acc141874f81aa) (w 0x137c2708c6d0dfe 0x11e41d18007095a 0x1fac48f84310866 0x1fd43908d350ce2))))) (q (q (q (q (w 0x189c1128bd90fd2 0x5a43ac4007881e 0x1cd422582610507 0x89420780db09e6) (w 0x1cd633884ad815e 0x112c130827f0505 0x894338840f01b6 0x9fe05786b3179a)) (q (w 0x97c0b4867515b1 0x13d413f428384c2 0x337439a842f071e 0x1fac48f87010e5a) (w 0x2d43f487f30ec6 0x295c0038bcd0f36 0x2f643fa87211a6a 0x138c2078627044a))) (q (q (w 0x60c1bf400794ae 0x1d4c3b683350a8e 0x1fcc3b187e90f6a 0xd3c02a837c84ff) (w 0xc5c08d8792871f 0x1aec13f47358416 0x348406a83c1079a 0x195429387df0896)) (q (w 0x11e411f84990946 0x19c42188433128a 0x34d43f5891f14fe 0x2f643f487f50e42) (w 0x9fe2078627044a 0x3502293c1690a8d 0x9fc05786b309e6 0x34d4207822517b2)))) (q (q (q (w 0x1e3e31387f50e42 0x9fc3c784ad085d 0x1c338872d14ae 0x1c8469a87eb123e) (w 0x8945ec87e90fea 0x1b4a003c40f0c4e 0xd3c689427f81c6 0xcd43a886ec895b)) (q (w 0xd401d837f185a 0x41e383c10896 0x30b401d844a806b 0x1bfc376834f00aa) (w 0xd600080350e5e 0x1bb627684f31392 0x5a41168d1b18ed 0x13cc50287ad0896))) (q (q (w 0x9fa3a8c40f01b6 0x9fe3b186ed045a 0x1d4233ac6750fbd 0x1fd43968a0502ce) (w 0xe8c23c87e90ce2 0x247c20784310866 0xd623a8c6270fd6 0x1d54001833313b6)) (q (w 0xd4388870f04fe 0x1c0406d84f30896 0x1d8c3f486710fea 0x10cc1d184790fe6) (w 0x1fac48f840f0862 0x16c460c40038c4e 0x354546427f8c32 0x19d611686750f1f)))))) (q (q (q (q (q (w 0x62c1ac82590895 0x1aec00f8333002e 0x103c3b786750fbe 0x62a12cc4f10ce2) (w 0x309c35d801f002e 0x34b46848c2a8ceb 0xdcc3ac479b8416 0x59c3cd4a8d803a)) (q (w 0x1d1c1788a050f1e 0x189c3fa87010e5a 0x2b6669588268f37 0x1e6e00184f50f36) (w 0x59c684c0371859 0x59c684844a9a1b 0x342637486b101ba 0x173a689c59502bd))) (q (q (w 0x3ec18c4d1b8416 0x1c3cd4d2181fe 0x1bac63c4d3594ae 0x2f646868d050456) (w 0x342454683730eaa 0x19c43fa8701081e 0x1f7a546c01d0fd2 0x2acc0fb4d058456)) (q (w 0x7de35986df030a 0x2e2559c64f1a69 0x2aca684cc2715a2 0x145a559ca5709c6) (w 0x1aec09e8391073a 0x34a2686c01d1856 0x6e40a84d298456 0x16b40fc85ce9a8f)))) (q (q (q (w 0x80c2e64d4b8b8a 0x58c17d8d4f8e16 0x309c3c783711852 0x1fbc37686ff0f9a) (w 0x1d8c3fa87010e5a 0x743f887d70fe6 0x1c27684f309ea 0x19c406d844b14ae)) (q (w 0x354620786270fd2 0x232c55c80ad1519 0x13cc3f887d70fd6 0x19c406d844b09da) (w 0x35441d2839d0fd2 0x10b452b8be10f36 0x2a3620780070c4e 0x194438582030b8d))) (q (q (w 0x2643c787df05f6 0x2ae631d8d048ca3 0x2e2682c2031a59 0x2ae43858d050ca2) (w 0x1f346848c2902c6 0x35043f786db0eae 0x13cc3cd84a70946 0x1cb45f0800709ea)) (q (w 0x1f5c3f487f50e02 0x247c546842f0fe2 0x295c20786270fd6 0x308404b80b88ca3) (w 0x741c886ff0dba 0x4940808084951b 0x112c1ce83a70236 0x36c37682631842))))) (q (q (q (q (w 0x1b443708a57081e 0x2b4461587f30ec6 0x1ed452080070e02 0x5a461387e90ce2) (w 0x10bc31387f50e5a 0x29045688c2b094e 0x1c2078169184e 0x1fd4380872d0ca2)) (q (w 0x1ed433887eb123e 0x2f843cd86270fd2 0x353a042c00714ae 0xd643b783711572) (w 0x19d40b181691852 0x35041c887cd0e9a 0x36c27987ef0896 0xd43f887d70e5a))) (q (q (w 0x2acc43b84310946 0x11e43f987630866 0x19c404287eb123e 0x189c3fa87010fd2) (w 0x4062078a57000e 0x19d43a6816904b1 0x18dc68e8d410e5e 0x128c01a810109e2)) (q (w 0x1d8c218843308f2 0x1cb4380891f0ce2 0x1fd43f587e90fe6 0x295c20788770c4e) (w 0x4060428ab3000e 0x31da092c4991625 0x103c01a837313b6 0x1fd4380800714ae)))) (q (q (q (w 0x1fcc3b187e90ce2 0x17ac52442598c4e 0x29e44ea864b0b9a 0xffc20283870732) (w 0x148c1f1846f1882 0x208434e860f028a 0x1104213882f106e 0x2acc52b84d70c3e)) (q (w 0x1fc43eb81250202 0xcbc21884890f4e 0x189c3f5891f0866 0x1c4128085081e) (w 0x40427180028203 0x13d4042800714ae 0x59c686400394ae 0x1dba042c78f04c6))) (q (q (w 0x5443ef81890a7a 0xa7c157865503ea 0x350439786eb0e6a 0x31ac04c844b078e) (w 0x1d1c003840f1856 0x1fa433887f50e02 0x295c23a80030c4e 0x82c69641018946)) (q (w 0x7d64028002824b 0xbc4502878f19d1 0x1c207842f003a 0x1fac48f87f50e5a) (w 0xdc60fa80030c4e 0x1cb408081671409 0x7d400186270fea 0x1fd4380812506e2)))))))) (q (q (q (q (q (q (q (w 0x1c2a080c0030c4e 0x4043a8412585de 0x3432080c00314ae 0x10bc1ce80ad006a) (w 0x4f424d85170862 0x1fd43808007081e 0x1fa433887eb123e 0x189c3f989290ec6)) (q (w 0x34d452b84d909be 0x190a0fac0030202 0x138437f82590132 0xba43f486710896) (w 0x7d400e8c39010a 0x247c2078431085e 0x295c26c84df0fd6 0x1cb43f989291a6a))) (q (q (w 0x40400386270fea 0xe9468d40858006 0x103c2178085073a 0x1fc43eb87eb123e) (w 0x310a001c0030c4e 0x1cbc3e681691852 0x10cc01a8674810b 0x268c36e80851a12)) (q (w 0x7d40018509092e 0x34d426f84e109b2 0x19c43b187d70202 0x1fc43968701123e) (w 0x1fd43f587e90fe6 0x1c52b840f0c4e 0x1e17d894c8007 0x26a01ac0031045)))) (q (q (q (w 0xd1c225408581c6 0x4061128bd881c7 0xb3445f41f5979a 0x13546038c6284b3) (w 0xdc631087f31252 0xa6412985e70cbd 0x99c5b681570c1e 0xe9e3078b22870f)) (q (w 0x232c217832f070d 0x103c31087eb123e 0x2c4c41a80a9006a 0x18ec1d28c84870f) (w 0xb0c32e865f0396 0x2c2419443ff8532 0x13b462e83ff03e6 0x19c43eb842f09e6))) (q (q (w 0x1fc4396891f1196 0x18843fa87eb0fd2 0x1a7405a8821028a 0x138c41a882f104a) (w 0xe1e1c3840f106e 0xc9c1968217117d 0xe1e1c38b1287ff 0x209a202cbd514bd)) (q (w 0x2d46954387870e 0x25ec327842707f6 0x187c207844109c6 0x250a1c3c38709ae) (w 0x209a1fdcd270582 0x8bc3f24387870e 0x103c0fa46438bde 0x19465a1870a83eb))))) (q (q (q (q (w 0x40405782250809 0x2aec32844058556 0xbbc54681708ca3 0x2e4002878f184e) (w 0x137c63686db0de6 0x19d609e801d09b2 0x19443c981cf0631 0x1946155865e839f)) (q (w 0xe9e0ab8583074d 0xcd2370c5d50479 0x73c09c805b0706 0x1abc35c87530d96) (w 0x30e406e82b10d76 0x1b743c780b8839f 0xe0e1c882f1100a 0xfc36a82ef04c5))) (q (q (w 0x1b2e05c8c2b0db2 0xbbc29e870d0ed9 0x2643c78c270ee2 0xac461c844b0d96) (w 0xe0c23d8d0f188a 0x112a1c1c4f30133 0x36c502878f1992 0x1eb223dc39105e2)) (q (w 0x2c8a365ccd50baa 0x25c0e746ed8b06 0xe1c00183c70896 0x19c446587f50e8e) (w 0x743f987630fd2 0x18843f5891f085e 0x8dc04c8b13081e 0x1fa433887f50e5a)))) (q (q (q (w 0x103c48f842f003a 0x1fac4658abb1626 0xe1c36583870c42 0x18843f587f50e5a) (w 0x73e2bb8b948133 0x101204cc0991069 0x247c21887f50e42 0xc1c1840f0fd6)) (q (w 0x1fa433887f50e5a 0x247c218842f003a 0x1fac4658abb081e 0x1cb436583870c42) (w 0xe1c31087eb0fea 0x297c0d883168707 0x14f40b84405847a 0xa6c153870a8a7b))) (q (q (w 0xe0c3fb88668d97 0x26431087f50e5a 0x1b8432e4099870e 0x1b8625f83988707) (w 0x27b42d885af17a2 0x27b239ac6191832 0x1d6430c803f141e 0x191439a47519062)) (q (w 0xc4c2e747358d2a 0x19d411183a504be 0x208461c82dd04aa 0xc1b8813d0a1a) (w 0x55c04c860b046e 0x19c43fa872d006a 0x2a43f887d70fd2 0x247c2178431003a)))))) (q (q (q (q (q (w 0x137c20786270fd6 0x2812189c38709b2 0xe943a885c50a7e 0x135c23d8373073a) (w 0x1fa433887f50e5a 0x10c400e87f10fae 0x189c3f5891f085e 0x20bc34a8387081e)) (q (w 0xdc622288370132 0x20c41aa8c210d59 0xdc41c684730e6a 0x20dc04c84d7088a) (w 0x10c400e87e90ce2 0x189c3f5891f085e 0xe621b8c82f081e 0xdc4476438d8b26))) (q (q (w 0x2b43f486710c16 0x26432783131312 0x1fac48f8431046e 0x16421b8c40f0c4e) (w 0x171410380dd0f86 0xf041e68d070896 0x2b41b8838b078e 0x10bc00e83131312)) (q (w 0x247c33887d70862 0x189c3f587e90fe2 0x2643278387081e 0xa643fd4099846e) (w 0xdc611187ac8627 0xe2e41080b51049 0x1cb417888e11049 0xe1c04c86270fea)))) (q (q (q (w 0xe1e2ce868c8133 0xe9626a83f71035 0x2532100c2cb0401 0x1f840fd8205053e) (w 0x209c40d82f11502 0x7ee09681450286 0x24dc167869d07fd 0x195c2e34205904e)) (q (w 0x253455a81d7062e 0x1eb45028cbd0456 0x1cb43eb820505e2 0x18843fa87f10e8e) (w 0xc06d882f03f6 0x11d425184f3006a 0xd641a88210132 0x26401a84a71069))) (q (q (w 0x193c2718988806b 0x209c189893e83f7 0x182c48881fb105e 0x138c04c8489006a) (w 0x183c0ab81ce806b 0xd601a882483f7 0x10ca100c6950401 0xad400342058666)) (q (w 0x7d447087cb0602 0xe4431087f50e5a 0x26423a80350946 0x138c417431389e6) (w 0x1bc429e87de879b 0x2bc0fa86b10f22 0xbec1d18433016e 0x1c44130844b0602))))) (q (q (q (q (w 0xc4c27980db11c2 0x141c04c84750006 0x8942078101079a 0x1fac48f87f50e5a) (w 0xd431187e90ce2 0xacc3698ac683eb 0x8fc219801f01ee 0x247c0fa80b5128a)) (q (w 0x1fd43f587f30e42 0xd43118101044a 0x20dc04c8003081e 0xf74282400394ae) (w 0x352201ac9ed141a 0x7043364099803e 0x4060ab86ec81ef 0x70605e80c3001d))) (q (q (w 0x18e43b341f59042 0x21611480848627 0x26621980990481 0x806261827f0401) (w 0x17321e6c49b1099 0x7f454043ff8b46 0x74c0b8447b85de 0x14f6613878f0a0b)) (q (w 0x67a33ac33306f9 0x55c16085831286 0x1bb61998c6e8da7 0x95237bc6f702e1) (w 0x1744468475193ee 0x1db460747538a82 0x1e6e0ab8b948f23 0x171a001ccdf0005)))) (q (q (q (w 0x1acc6a047c38b4e 0x10cc21780af016e 0x1fee3b687708fcb 0xde2402c14f0481) (w 0x1aec3c84867873e 0x1eca3c8c3330dda 0x154a3d9c7f50e5a 0x246c6104877947e)) (q (w 0x18042c08bf291db 0x25ee1d187109237 0x29da4edc6ed0865 0x1a4c48649f7881e) (w 0x283e34f8c0a921b 0x26aa520c91f13b5 0x2c9a4d5c5d10a4a 0x54c4d34a498af6))) (q (q (w 0x38e33880e294af 0x249253bc0db17c5 0x36c492c4e3026e 0x2ace0018832951b) (w 0x93c29a82310195 0x162414c824d14ce 0x183c213808d0cba 0x2ad62ca81ac8197)) (q (w 0x294a563c9a70359 0x2b1a529c24f0b12 0x7840748bc114ce 0x26920f0c19d033e) (w 0x14cc29789a5838a 0x2c4e5f5852e958f 0x154a3eec7470fb9 0x248464f4b238b3a))))))) (q (q (q (q (q (q (w 0x7860ab81e09243 0x171a01fc03f0eb1 0x2fb429747598362 0x1814294879b0d7a) (w 0x9325b6c1570b02 0x16043028a6b158e 0xbc5f54ac782ae 0x3202017c5330a5e)) (q (w 0x150417987bb102a 0x20dc418859f104e 0x25c43528829106a 0x2b1c01785eb0a4a) (w 0x55c2c086051236 0x94a2a0c42716da 0x17ae2f585ef005e 0x25c4236869f0a81))) (q (q (w 0x109c2c081570bd6 0x150655986050882 0x7ae1aa816f03d5 0x17be309869312e1) (w 0x1a845aa85e90c65 0xe1435e4ac78c0a 0x55c0808a6b16ab 0x2d543cd41018c0a)) (q (w 0x1e6e2c286050a52 0x2db62d1816d0a85 0x1af25cac58b1909 0xac453381f500c6) (w 0x2f0641a81570532 0x19745f0c6391729 0x2db45e088b50cbe 0x2ae4404879b1062)))) (q (q (q (w 0x1ddc4b586710f6a 0x40405489ab0862 0x103c41a882f0932 0x11ac0ab85850c0a) (w 0x202405e80ca8f37 0x20dc4b5800f0c6e 0x2fe4218806300ca 0x20bc41384990da6)) (q (w 0x11ac0ab8585106a 0x103c3cd81010152 0x1b2205ecab30a82 0x4e441784e10936) (w 0xb440fa882705e6 0x9440d87d90532 0x32e0ab8837001e 0x18c032806708d6))) (q (q (w 0x161405e81e10bde 0x2f655986050a82 0x40625984c10731 0x209209cc7dd0635) (w 0x17fc4b640bd817a 0x20ec16b885e83eb 0x15060eb86788967 0x1b262e783c30b8d)) (q (w 0x20ca3cdc0170865 0xc6a3eec00304d6 0x1f7405e480983fa 0x1f761a289d4817b) (w 0x209241dc1ef0595 0x205c33f40bd817a 0x111c3c481d90f76 0x19fe1a984f10b52))))) (q (q (q (q (w 0x16040ab85eb12e1 0x16bc30c8c188bd7 0x25b623f84ce916b 0x17ae302826b0bd5) (w 0x1f0a302c4ad0fc9 0x167420547c383fa 0x1f9606d89f68817 0x20da4d5c01f12f1)) (q (w 0x1f9655986990fca 0x22bc478c2f311e1 0x1a6655986990fca 0x22ec13083c7007d) (w 0x2a3201fc40f0896 0x138c4d747e58932 0x258e4b18b66915f 0x20ba461c8c306f1))) (q (q (w 0x103c54649af8d32 0x103c3f289ae93ef 0x2f065b9878c935f 0x138c5f1c2f117bd) (w 0x26bc34c88a117d7 0x291c43c4699817a 0x2fb62d2894c935f 0x302e25184911299)) (q (w 0x28a61f88a291165 0x23234cc699104d 0x103c31b8bf70b7a 0x291c41b408d8932) (w 0x1a64614c69b181f 0x23428846999566 0x1ddc48f88e90f42 0x23624c840f0862)))) (q (q (q (w 0xd3445985d11679 0x1a6441a4b3d9946 0x236270808c8d33 0x350a5d0c7d71741) (w 0x11dc3024b7196e2 0x13cc276891f03b2 0x23845ef87250e56 0xaac20787fd05e2)) (q (w 0x18165ed851088ef 0x23fa395c2ab0ff9 0x2f4283800308ee 0x2f044774bdb904e) (w 0x2f6e5ed88349783 0x20ba4abc58112ad 0x1f965ed840f0fca 0x18043198613135d))) (q (q (w 0x5fc00189311246 0x20d43f28ab30d32 0x18cc30988368fcb 0x1a6452385810c02) (w 0x1a6655987e504da 0x20d23f2c4e31451 0xd4c4e446998d32 0x5bc4e5492386aa)) (q (w 0x102e1a3840a935f 0x2b7a5edcbeb113d 0x4ac33e83c503ba 0x1e340ec86e5102e) (w 0xd0449288bb073e 0x4dc54584e1081e 0xfdc2e6412b85f2 0x258448f809883bb)))))) (q (q (q (q (q (w 0x138c5ee87ac8133 0x1b1c18b439f81b6 0x904153814e878b 0x122c1b946c7847e) (w 0x1ebe3d788ba8dcb 0xc443868c11197d 0x10c2492c40f054e 0x1b0a4bdc43312f6)) (q (w 0x4aa545c16f06aa 0x492095c039054e 0xd345e0412585d2 0x130c165893e95bf) (w 0x2f7614c810e9783 0x692594c4e31651 0x23c44514c39836e 0x1a4c34f864f11ee))) (q (q (w 0x4ac47bc6991566 0x2acc3508827017a 0x7f44b4412b8d32 0xa6c35c870b0b4e) (w 0x310601c80d9054e 0x1442622c79f165d 0x36c09549139226 0x4ac1cf890a8257)) (q (w 0x1a6432780bd044a 0x276a095c8f71566 0x1e843cf891f0796 0x103c60883f10a2a) (w 0x1c461f6871091ef 0x1ddc3ad8379085e 0x2cf62cf8b3c93b7 0x2e5c5ba83331a71)))) (q (q (q (w 0x3176165866a96eb 0x318e61b85b51715 0x31be4178bc10715 0x31bc13f84d717c5) (w 0x2f8e2ff8237105e 0x1cd413f84b117a1 0x1ff213fc64513da 0x146439ac66b0532)) (q (w 0x20c45f1882f04fe 0x17fc62988370c8a 0x31de1128ade97c7 0xc5f18adf11fd) (w 0x27f428a4c85844a 0xe7c64249fd8b8a 0x23c40958ab30d32 0x11b234cc0bd044a))) (q (q (w 0x141c220842706de 0x36c4da8a9891e3 0x103c4dac59f09c2 0x16140fa8c85906e) (w 0x292447888311052 0x4ac30f817f1262 0x21452045858bfe 0x19fc3c687850926)) (q (w 0xc14477890703d6 0x103c410838b01b6 0x20c41a680bd046e 0x2162ff812b1492) (w 0x283c19686491285 0x2f62ff82d7028a 0x2f4042891b106d 0x5fc4988827105e))))) (q (q (q (q (w 0x4ac2c288fd0c3e 0x2f65718b2c810b 0x2652095c14d0a6d 0x1384411816901b6) (w 0x2a2a0f5c225081e 0x13d44ca453781ba 0x187c0f588fe8b0b 0x78c4ae41eb810a)) (q (w 0x208c0b4895883c7 0x21420781eb069a 0x28ec41841eb844a 0xdcc12b467f8bfe) (w 0x2dd438b863d0ce2 0x23be207823f172e 0x95c21886e50865 0x1c5c38f867112d6))) (q (q (w 0x34a409546e5881e 0x241e3c087770e5a 0xdcc2ee81d9088d 0x10cc15e848b0c7e) (w 0x1ccc483828d0862 0x53435d86af0eda 0x23bc3728241036e 0x89427080d501ba)) (q (w 0x30e412041d9881e 0xc0c3c68721047e 0x1ebc45d849b05fa 0x138411281d91472) (w 0x177618287ae83b3 0x19fa372c4e101b6 0x259421841eb83d6 0x53469c89068cff)))) (q (q (q (w 0x1e04390823f0482 0x15e459347af844a 0x23fa45dc8291062 0x1b9630f82250dca) (w 0x1dec2d986310aa5 0x19241dc81ad0732 0x71c08785f10c8e 0x51466b84c3141e)) (q (w 0xe2c16b88f1105e 0x185411b85ff0152 0x18c637281eb1062 0x6b42d9877b0aa5) (w 0x164c32386490732 0x51466b8a0f0b2a 0x14a42b986150bfe 0x23be1de83988ef7))) (q (q (w 0x19b437686470b26 0x10cc24484930cd6 0x1b0a478c7af0862 0x1c32483c167069e) (w 0x8fc698827d0606 0x1c8404d825f0506 0x28e43c087770e5a 0x26e112840f0862)) (q (w 0x15440b083470d85 0x16cc1cc427d8aa6 0x19242ca8593035a 0x1224335866d0c8e) (w 0x1dec41088f10136 0x14a413e89070bfe 0x89441886150ae6 0x9b881e))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(3,3320765255824324280364),(16,515044718053547161499015979150),(18,73751411801025942693945478),(20,66497856797758229383905413),(23,73753035303672658330419349),(24,73753182904654541010337960),(26,633902378470275643323539177662),(28,572010483352567861),(31,56830784619348350871534148931916283908),(37,6494006103054195196039),(39,1035941177416278183),(56,544759511306622050728527675525),(57,1121523314164293729),(66,76473745330339520126296128),(68,900799095143538729),(70,4686035998007800537108),(76,8457975279315060953397518277951494),(77,1569464773669891814325597844952700363703300169308532031508),(79,102266997989525),(81,12081062043),(83,76473634987712128990462130),(94,7748497032860723172618638663098462),(101,23204159869048510181440371420985230149805849370709),(113,1860096053350121494),(115,130857387614409),(116,139100905971886),(117,9224371956933029240979),(122,16710811732),(123,9445872506202152607909),(128,123709890871453),(146,222105711403052),(147,27203967239144242988359686),(148,544759510679549845812714553484),(149,767561209891769560786784108550),(156,1661864000788758560),(189,74357498236005667501834374),(200,109413085282471),(201,75264709141079201391853694),(202,175928370536496),(210,37479061866046405432672284),(224,99516339626118),(227,8744747577974843482260),(231,1099005315826131108),(234,170427658133519),(236,172884047498817371872788908509398558908436),(238,13577299091390355341329),(239,126941269622481847775969294),(240,9335097437577800917128),(241,77380587606836832391102641),(245,42540427931296786643302151343279964213),(250,1148557009912398008),(251,6287861435664469036653501887856644),(253,127006747828393),(256,9408979015306290380957),(258,12544168821175697440773),(263,13577290084189959888913),(266,106115355779217),(272,140204712665269),(285,1387141674136010772),(290,517280375533267470266346813816649917022214),(294,846777897163456660),(299,12618144956902162448454),(300,1148524020670898357),(313,136351858360373),(318,4990062092083231716573771790172182),(319,633902378470275654319527960798),(320,1711436585126035507),(322,126035017979635242799349786),(325,9298023808193998979227),(326,12544222866021097578525),(329,1724931989905834064),(330,1139538264241840292),(331,9076897086833086128283),(338,1711436584052023325),(349,7707625167041847724932197085708316),(351,37478951172067865758367772),(352,106115422920873),(353,106115557081245),(357,139100905914525),(367,139103053660317),(369,29319845686888028388589600),(370,9298023808193663434908),(383,210015244501051),(393,126035128804232467466305562),(394,10957658747848140128288),(402,1148557007496159260),(405,77378373754333815486283921),(416,38386973832971928358617110),(430,9408884439714182586569),(440,170436315504705),(441,27204041057644087159070738),(445,572025878663102544),(449,114859316620739711664037924),(451,1153061707239112815),(453,98966516178965),(454,139104127500494),(455,99135754523020228232028167),(456,224306412503116),(463,436896998315532338),(466,5313207285964377653280),(467,7416473924325422211220),(471,554659404659050867546205044872),(482,32644834412686027782586416),(485,1860056470931497033),(486,9371648620262064889941),(487,9335178524913699397813),(488,124825649582289029129879566),(491,16711868512),(492,1076477972109123718),(493,9335151507164628623556),(509,76472859994754359898742944),(511,13577272069241694453807),(514,53175366974505505301794327769575997446),(515,8523538517),(516,123159329702032),(517,1044962118283944007),(529,22885113960),(540,7859263343236157448361),(542,9003056067342920614037),(552,1143983031339155536),(554,1711437685778645084),(571,4612077878329112797237),(572,1531276106215890964),(573,66524815941664),(574,126941712488478997090025498),(598,1540278906820042759),(601,9334903780586948034588),(616,1135030266232471708),(618,4464580493531446640672),(642,10847144917140509089798),(659,13208364209916567142441),(661,633901773675207343042540773524),(664,129757942939812),(667,463918595878305799),(670,93702598165064095688187910),(672,14093884496541143916583),(676,1076488417469587590),(677,175926223011888),(678,562996686222671901),(682,9408979025203169960124),(684,14021056788617746849869),(706,4685864852973139836950),(750,4685896380921659408406),(751,1112492474403037348),(755,107764153352301),(757,9445854478608161480873),(759,9408979025202364457129),(763,1022438075987951764),(764,13422952529),(770,479174403733819261588376388718254826782726),(789,4464580466589988847624),(791,19647332235247982129479712),(792,2854839792543379940168814003848748913708670997),(801,77380661434346623454322867),(808,14020088505352482988085),(822,1153060608667254972),(824,3383639),(826,99135754514013029111234565),(831,27808430166953311500271636),(838,1153061708313116862),(839,1044959372659728548),(844,761165517469425729),(854,2804229396311381688324),(855,213856219611140),(856,216055242866692),(857,218254266122244),(858,4612100396326377136148),(859,124824616366432827151122451),(860,222652312633348),(861,224851335888900),(862,9298280533713791295624),(863,15385147558008749203476),(864,136905037242564),(865,3210102802481169088534),(866,1720444884831887425),(867,762659318182941565120581632004),(868,1657384043480211504),(869,1819489987679658030),(871,3350793),(872,3547409),(873,7416460413526540099720),(874,213858904293420),(875,216057927548972),(877,3252501),(878,3350805),(879,2656412220204165152772),(880,1139534415615705294),(881,161079661477892),(882,9187050553694493409333),(884,3219749),(885,3252517),(886,27203967239142594794635270),(887,3350821),(889,3252519),(890,30829305680793252013326340),(891,15089896044747857125382),(893,3449129),(894,1531277205727518788),(895,3320765255824928448516),(896,3547433),(897,128452426897000134244352014),(898,124826092151012864009969687),(899,217707194990636),(900,213861052039244),(901,222105241501740),(902,224854020571180),(903,216060075294796),(904,307038147393944825487071715356),(906,3350833),(908,170434436153382),(909,127556503052325),(912,3547445),(913,136901614182452),(915,3137847),(917,562997786539630612),(918,3547447),(919,222657145061452),(920,124826092304153396034289690),(922,5192923331761572758811640106229780),(923,12987079838376621506589),(924,3350845),(925,4464575988282216226838),(931,3547457),(932,3252549),(934,3252551),(935,1540278906820018195),(936,73751153519583464705466516),(937,7748766872050519959116362096910398),(939,26643054691),(940,13577299093589848334373),(943,19647332235247982129446932),(944,3481929),(945,3514697),(947,126035018123768025208995866),(948,3318109),(949,217709342736460),(950,27381252195),(951,27112816739),(952,1878068121400131634),(953,1896082519909613618),(956,15384967400829044949012),(959,4612068869479718101021),(961,2810177),(963,1396185707835727910),(965,314470019275912684102266372134),(967,170430141284371),(968,567612091587574696761397413998729885794310),(969,4464580475937112850464),(971,846840451219166216171825692679),(972,391848905266298909),(973,12544168821172140580869),(974,762589200042650530362150666244),(979,12544348967910376710164),(980,762589200042650530363560067078),(982,170430141308978),(983,6916616142445832006070290968887302),(984,14131746243216962732054),(985,207266465374261),(986,3383655),(988,3449191),(989,3481959),(990,945894393560854487196821405758),(993,13577375654783513796655),(994,4575283472122610548780),(997,544992733543440404),(1003,3481969),(1004,828761848581095571),(1006,623995532835135331207757758596),(1007,1860053722890649650),(1008,4464580475937247166496),(1009,4686017987456105152544),(1010,3800466178931396591689),(1011,119998505593084561550655492),(1014,544994933439070225),(1015,222657480679500),(1019,170430141308981),(1020,4464580475937246937105),(1021,15386422093198788280370),(1022,391848905736101908),(1023,4685896380921659506710),(1024,309514329740872988338164072470),(1025,29319919505393919335858198),(1026,762659317740206193254135398404),(1028,1441187619047596064),(1030,207266465685601),(1031,9003002017000365129797),(1039,116558702747783),(1053,1139542110183596189),(1066,9371909852130196578344),(1075,99135754550044025355288644),(1083,628947897455209185316324098214),(1101,139652338819167),(1111,1585320401323089985),(1112,175926223011869),(1113,12618036868861838114889),(1114,9408979015306290381007),(1115,1720444885033271358),(1116,210015244755038),(1117,9445854496199273136200),(1118,114860497212369227316109380),(1119,140200686117036),(1120,1720444882952806462),(1121,12654934852911363571780),(1122,108210298305266001851498518),(1123,3383607),(1124,210015244755041),(1125,3416445),(1126,37782916796576829731733536),(1127,37783433354953239219109968),(1128,1720444884832018494),(1129,1153061708313116883),(1130,66498963579883003948712076),(1131,170432557203478),(1132,14094708658023879393302),(1133,1544804497485185046),(1134,1540282755446104086),(1135,170428463489046),(1136,170430141284405),(1137,1148557009912430812),(1138,9445881522748330311893),(1139,1531274456680013844),(1140,3383679),(1141,38388007008281438160666684),(1142,13245226163519336554518),(1143,14631403599),(1145,37783433363966486458892368),(1146,1157564209166024768),(1147,21103462059576118352882442727860617222),(1148,8053751880),(1149,16711753824),(1150,16710893640),(1151,8053850184),(1152,25703686248),(1153,572025880273805374),(1154,9408979022452780179644),(1156,563000535318634528),(1157,1157562001888608320),(1158,9408979025203170083004),(1159,8117382613242311508032),(1160,1148557007965921461),(1161,1400672816735158352),(1162,3137889),(1163,38387896242242555669512224),(1164,13577871051842036301872),(1166,3136320334185749331972),(1167,3416405),(1168,12581251468755078930505),(1169,31133160660864922755940356),(1170,3925063200119948727611843454928300731282079764),(1171,74357498236005668642955430),(1172,3514721),(1173,1445708812874547232),(1174,1445708813008764960),(1175,1391648023146627120),(1176,101712879157288),(1177,3449173),(1178,9445872513898734166197),(1179,101716972797992),(1180,9445881522748867313852),(1181,1720444884831944769),(1182,170427859386390),(1183,9408979022453115945148),(1184,2629943),(1185,106115355779241),(1186,169328347742228),(1187,500954135271504628011421937738106657964064),(1188,314470019275885660304069607472),(1189,2891897),(1190,3320765255823988736044),(1191,9002970478057333629075),(1192,3088693),(1193,544968543817842724),(1194,66524010545172),(1195,1153058410314793129),(1197,9445872513898734067869),(1199,1441256888481480736),(1200,3416373),(1201,12581062299975925776413),(1203,29319845709414273399390228),(1204,572017632325673008),(1205,3514709),(1206,8265145769249046364316),(1207,138544975421525),(1208,9445854497302006636713),(1209,3449209),(1210,12101532540045925842952),(1211,257520848017045989605989679112),(1212,15384967400829514850324),(1213,6896326303388851185985661870243860),(1214,544983389372448788),(1215,1720444883154198590),(1216,9335052421375286984858),(1217,762644817235097913190701768754),(1218,1531270607113969684),(1219,1148557008301629628),(1220,567521729212481564),(1221,115465033918152339079282710),(1222,1711471770773463132),(1223,3121529),(1224,1441187618913329184),(1225,140204578291884),(1226,3468379744108309430294),(1227,1441240395807162416),(1228,37782326446705681365180436),(1229,9003056067342652514500),(1230,73753035303679256004509896),(1231,1396185707835703334),(1232,228702781145117),(1233,1837521980522930254),(1234,138554371514557),(1235,1139538264241578148),(1236,13208364209916567248966),(1237,126033652911562739270451205),(1238,1387154318989631508),(1239,31131979884579026288918532),(1240,1585336894333091872),(1241,3449175),(1242,572013784035156050),(1243,38387896242240905932324934),(1244,38387896201704660659650625),(1245,1441221706257014832),(1246,3449161),(1247,59485062437019034444343754795411193860),(1248,31435650392701960785756168),(1249,109960826789897),(1250,9445881522749001547998),(1251,170430141186086),(1252,3320765255821304053764),(1253,2140029502323630850052),(1254,1044959372659425413),(1255,95668719894569),(1256,14093884498192760496193),(1257,3320792278522472734724),(1258,9298258019017209512132),(1259,76171071437359852419358856),(1260,13614165527149926465572),(1261,4594122308233212432014992476733648695011606556),(1262,15385147574503101579341),(1263,1878069772278267964),(1264,238048428572710),(1265,76473634987712128386293907),(1266,169328817643556),(1267,170428463489062),(1268,1040433780048076967),(1269,12101501001654193168392),(1270,9445881522749001416894),(1271,12101532540045925859396),(1272,108210298332288151586324518),(1273,114860497212369227316109332),(1274,31132238211055851418157078),(1275,436899747228983361),(1276,1711436584052219964),(1277,15385147558010427047996),(1278,33249445004549917436936224),(1279,32644834489262066062721056),(1280,9003056067342383816868),(1281,1860056471401144342),(1282,170430141308966),(1283,1720444882952634419),(1284,1531332181376016466),(1285,38387195193901912921784342),(1286,9445881522749001547966),(1287,76473782584192612810850461),(1288,1441221704109490208),(1289,10921224649951651635236),(1290,1540278906014556182),(1291,175926222913568),(1292,1878069772278399068),(1293,62870636653085369849487502),(1294,1585320400987488288),(1295,15385147554160458506269),(1296,9003002017000365522965),(1297,124825649627337670324174870),(1298,170428664815654),(1299,1711436586065240109),(1300,31133418946815949248544841),(1301,77380661164111953577377937),(1302,1720444884832018526),(1303,12544348966810663755796),(1304,9076870067985173766183),(1305,136904701427878),(1306,66497856833787026402869393),(1307,77077544414117043620905126),(1309,1153058410180960440),(1310,224306882363473),(1311,139654017376430),(1313,13577375654783514107952),(1314,1855543526596149296),(1315,69827377684565),(1316,9445854496202427924649),(1317,563017031751532604),(1318,4612231011163079073852),(1319,2809977),(1320,4464580491881843572758),(1321,626471412470813081807980101741),(1322,4464580491881843671062),(1323,1139538264241578153),(1324,9076843046387410083975),(1325,572025880273813598),(1326,1035937873579024425),(1327,762589200042668544762002423814),(1328,1035944471051493460),(1329,37783396443444095414935572),(1330,5030646720144626139966433471561894),(1331,1022420481855627428),(1332,12101532526851450347528),(1333,1022418282630906004),(1334,99135754491495030840434705),(1335,9445602261633180622909),(1336,257522661221316978011508359190),(1337,544992733677658150),(1338,7748506940007408914998317124788318),(1339,188022998622293),(1340,9664077865),(1341,13909417055807135875151),(1342,139101174472878),(1343,12544348966810663952413),(1344,544971293200875552),(1345,37782953658532082641051652),(1346,1130537662727880868),(1347,1585320401255964704),(1348,1585320401255530525),(1350,436899747228958785),(1351,13208337187768711561257),(1352,77380661434351023514378446),(1353,1148540514956067020),(1354,140204712665279),(1355,9445872510600199241915),(1356,210015244632161),(1357,1720444885033402462),(1358,1720545490481061935),(1359,1396143375027191815),(1360,1585320401323008032),(1361,13577375654783514107984),(1362,544759510679549847462585974924),(1363,1711436584052031547),(1364,9408965508355497582782),(1365,1720444884831576111),(1366,1720444882952527919),(1367,9408979022453853921468),(1368,74960485212607560323203220),(1369,136346421878869),(1370,139104127238318),(1371,1396143375564267558),(1372,1860055372158091323),(1373,1711436584052072507),(1374,13208337187768711176199),(1375,886471457437845056170932953120),(1376,170437120507942),(1377,9445872510599729422493),(1378,1720444882952659003),(1379,76473745614130075439399093),(1380,9003002018100078477460),(1381,115465402853036562720612384),(1382,108312969494662),(1383,1441220604597854240),(1384,10920940888539839766533),(1385,8117535783463230546077),(1386,1720444884026376251),(1387,24093073512),(1388,69277554573364),(1389,257511175503540295367743766536),(1390,13577299091390355546160),(1391,3800421139085892526130),(1392,1531292598890307652),(1394,59485062437019035034702612248821547012),(1395,2941239),(1396,1824027674583752780),(1397,7464832944337719897384996473012270),(1398,9076798001593969074199),(1399,15054128484548317233184),(1400,2398355985747843219478),(1401,572010484829003824),(1402,29319919527918515347783700),(1403,77380661420849021262217422),(1404,66498484090639526938181777),(1405,871608923411475773052359835680),(1406,1396172513696170031),(1407,1396172512689307655),(1408,544988887534764064),(1409,1585320400517718048),(1410,3407993),(1411,544986138151632964),(1412,170437120811061),(1413,4464580493531580956704),(1414,9408961004756541432034),(1415,1585320401457348681),(1416,38388006945228844958449744),(1417,604184865207686417045010022532),(1418,544988887534608416),(1419,9408979019154983493822),(1420,25233924169),(1421,1612345298024783945),(1422,1720444883556876350),(1423,33249297399069380650074144),(1424,188022797295701),(1425,9076843046387410321519),(1426,8376949631491195938415345142317100),(1427,9445854496202495418552),(1428,436899747228983316),(1429,5132053810961823121390707389276308),(1431,1585320400987488321),(1432,1099008067021627556),(1433,1148557007496159389),(1434,126039704213774038393856060),(1435,117110136283270),(1436,136905171460193),(1437,115465033918152339079438415),(1438,38387232159454252388466761),(1439,1148557009912316094),(1440,9445872506202488479932),(1441,114859759342597481028755488),(1442,544992733677658134),(1443,67628085788694),(1444,9224480056519031406770),(1445,1126036811544150194),(1446,169328817643540),(1447,10403111046),(1448,123159665246293),(1449,12655038445049581412374),(1450,76171514132194375289446569),(1451,1535760461839351828),(1452,436899747228958749),(1453,3375225),(1454,66526292648006),(1455,1153060609606779068),(1456,544983389372465174),(1457,9445881514501254799550),(1458,544975691448811549),(1459,11363577191111095369757),(1460,8560239617486827618436),(1461,9445872506202152771741),(1462,1612345848116297775),(1463,140204712665261),(1464,2398360480550706520068),(1465,238050106417202),(1467,1153060607593390268),(1468,1153060607928934588),(1469,544992735355453493),(1470,1396172513696194601),(1471,13208945174268498165830),(1472,1878068121400131637),(1473,77379554490089513994952861),(1474,1720444883556876353),(1475,628947897455209185317934907527),(1476,8744680027829260558468),(1477,77380661420850670529659086),(1478,1387177408263856148),(1479,206716306792489),(1480,69827377963111),(1481,16913375373),(1482,4612176960270029504558),(1484,1441221704109490224),(1485,9408852908469007302810),(1486,1396185707835703318),(1487,1396185707835727894),(1488,15680227915791633752081),(1489,138554371571901),(1490,1441187619047702569),(1491,13577299091389214629929),(1492,1914090322020401200),(1493,636377653938272567027515695273),(1494,38387453493361538668937248),(1495,170434436251698),(1496,9445854497302006735029),(1497,1585320401323089952),(1498,1950111969327956028),(1499,10921224649951651635208),(1500,1148557009039925461),(1501,11806479192865823432736),(1502,1860038328989302806),(1503,8301958157414907936913),(1504,9408979022453115568285),(1505,9408911461862038323398),(1506,1837528577726980174),(1507,4685878361574743728172),(1508,1139514621720789020),(1509,940933566386332923277360046150),(1510,1842018980395655174),(1511,12618969113984703643670),(1512,77380587633871626241040558),(1513,6287762396230122753600748932710404),(1514,15385147558008279416877),(1515,16040902799),(1516,1697904893777821703),(1517,74961665497931820455960629),(1518,8117288054694178029629),(1519,423386199433396277),(1520,4612240021110173155374),(1521,42540427931279256296544506737750188085),(1522,1139538264241643693),(1523,61151627840759842286248788334012276753),(1524,1153061705090981983),(1525,436896998315532341),(1526,38387490355314591615270956),(1527,9261373532570748764310),(1528,631423777755100336306609701014),(1529,9408961008055076266168),(1530,14093884498193163231319),(1531,14093884498193632993367),(1532,1148554809747972277),(1533,1873567272162541633),(1534,12544348973408069525524),(1535,12987070831177568526409),(1536,990909030104375444),(1537,25233924137),(1538,1950091627557437476),(1539,1585320400853245984),(1540,38387195193901912921882662),(1541,37782363340203724858834988),(1542,77380587633871625771253917),(1543,139646366048341),(1544,29319808824936074953621524),(1545,136905037242437),(1546,9445881518899099844731),(1547,1004369243867258912),(1548,9408979023553500029150),(1549,170428396429350),(1550,108210298305266000442286118),(1551,4464580494630958309396),(1552,12618036865013211799574),(1553,9408839397120100843670),(1554,56494725332533973593065928753254809604),(1555,170430141087763),(1556,9482747956305186185301),(1557,1918587496001439842308),(1558,732948758678933967724783665156),(1559,1747425245675167748),(1560,36573843403009610410622993),(1561,9408884439712303276198),(1562,25301082199),(1563,9408979025203304448222),(1564,37479061866046405432614940),(1565,6896328783197754171522873055936518),(1566,9408852905719624155286),(1567,1657381842846081063),(1568,314466089639638476521707028484),(1569,911161349673200055890911805516),(1570,1855536378629718081),(1571,1720444884026613847),(1572,9445872513900345000109),(1573,1585320401457225760),(1574,240187571441019956135555612716),(1575,16711852118),(1576,14295171158),(1577,136905774579814),(1578,191870819483724),(1579,9445872513897794543773),(1580,99135754568063921825587268),(1581,99517815898244),(1582,77380587633871626240901277),(1583,122610379243724),(1584,864795044384989340),(1585,5192928284428645756664407540875439),(1586,74357498236005668642668679),(1587,8560329705974398263431),(1588,4464607518978239438870),(1589,1918587497101152796676),(1590,1783478785128718412),(1591,631425893596456417060996161557),(1592,12987070831177568526401),(1593,9076870068535266394151),(1594,169334790332452),(1595,3800421139085892526133),(1596,217707195015209),(1597,31435871731117794966093862),(1598,1396172513494868009),(1599,1950115267661439017),(1600,1720444885033345086),(1601,10920940922625371480072),(1602,1143970936711209045),(1603,99135754595085519656919108),(1604,1540282755446358035),(1605,1950128464149880880),(1606,4686017987458252677168),(1607,1697926884815781926),(1608,1396168115448234017),(1609,1842007985816510510),(1610,161082346160172),(1611,1711436585126027349),(1612,201764276387884),(1613,33551491928951996283306028),(1614,1711437685778645052),(1615,12987079838376689066057),(1616,14130777969297078075414),(1617,38387896246749453831823433),(1618,810742502202318997),(1619,1387177408666705956),(1620,14093884496543895789647),(1621,1720444884026400827),(1622,1787951594671849476),(1623,17531121683047830522052612),(1624,1711436585126060123),(1625,1711436585125765173),(1626,1783495278876639276),(1627,27203708975711765798461486),(1628,1720444885033345118),(1629,1441187619047702573),(1630,1441220604597878829),(1632,1657385142991847469),(1633,887275652884635668),(1634,13577299091390087168077),(1635,12986944723789992796192),(1637,30829748429675369062522886),(1638,13909408048608015351885),(1639,12101532538946816909380),(1640,62642404904655235852395224682708975660),(1641,1819524072808636460),(1643,1139540463197888669),(1644,1396172515172687913),(1645,207263780839477),(1646,544992735355478069),(1647,69827109388375),(1648,13208422760010325221414),(1649,115465624213968196417077286),(1650,33551012273072582468943916),(1651,1585320401457250333),(1653,1860157076916592705),(1654,207264452108353),(1655,544992736026746945),(1656,1787976882365546500),(1657,227055460081702),(1658,2140029502325107499012),(1659,13209409045030117236743),(1660,13208337187768711503919),(1661,4464580493529634553916),(1662,130868618329269356206637097),(1663,12544200348022356475909),(1664,13577272056596035665965),(1665,14647097629632178044934),(1667,1657381843852976176),(1669,9408979023552627589310),(1672,68009641365157813406564492),(1673,9335119953376042066052),(1674,1711436585125814331),(1675,1720444884832075841),(1676,1157564200911634496),(1677,13577290084189959888937),(1679,222104771739692),(1680,11806335077677747380245),(1681,1148541615004565708),(1682,7464827991972952164004957038108713),(1684,1860040527677202491),(1685,106111328813108),(1686,10920940892388331790341),(1687,1657384043480211527),(1688,11363433064927097757716),(1689,11363487112520941248532),(1691,9335151503864080212132),(1693,1720444882952626235),(1694,3523920656794282556890347415876182774493970455),(1695,1639378441399410732),(1698,812120100794327292644841283621),(1699,1315111018065862660),(1701,7464832944337719897384996607475753),(1702,1148538864211968124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596370,get4 s2596370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b438b80e31465 0x26c14c8a7d047e 0x14a42b9861504fa 0x36c418840f044a) (w 0x1b9431881d9105e 0x7ac30f89310c9e 0x4ac69e823c8137 0x1c043908c7d05fa)) (q (w 0x338a071c2250e5a 0x265407187bf1032 0x2d40b4864f09c2 0x14dc05b86af0e66) (w 0x23fc057840f044a 0x25ac3cd40e38c3e 0x6240c5871f03ee 0x31f417e812b0482))) (q (q (w 0x89404c87250df2 0x3542c241d982d2 0x89429b80e303b2 0x5a46048169081e) (w 0x103c0f589310136 0x26e41382250c3e 0x10c2071c05914d1 0xd20ecc40f1242)) (q (w 0x283c3098b6f117e 0xb5c48284b70c8a 0xe2c22080358bfe 0x135c5ef41eb846e) (w 0x191434489c505ce 0x9f654a868a83ef 0x2084141c2d71209 0x14de218828d0912)))) (q (q (q (w 0x14a414a8c5f1209 0x27b40a482990b5e 0x2c24120823f0d12 0x14dc3c0872d0e42) (w 0x187c207857911fe 0x20a430986450bfe 0x72c2dc4585844a 0x52c0a683dd17a6)) (q (w 0x8fc34489ed04f2 0x2c2463e8c270482 0x894322872d0e42 0x23fa318c83102d2) (w 0x161431887810a6e 0x184c2ff861f081e 0x353428c846c8a6f 0x1e3422345858b62))) (q (q (w 0x16144188631069a 0x2dbc45f89ed09ae 0x103c220842703ee 0x14dc1b786130c9e) (w 0x214411883703d6 0x16c4344409b8136 0xb5c4238a7d117e 0x27aa0f5c64505aa)) (q (w 0x1eec29341f780b2 0x27b22c2c4470f12 0xf76322868907ba 0x23fa04dc09b104d) (w 0x209413488bb136a 0x187c327840f1a56 0x1612318c09b0bfe 0x20c42cf834d09ea))))) (q (q (q (q (w 0x208c2ff86330ae6 0x36c505458584d2 0x161430a883102d2 0x193c6958823104a) (w 0x26c042840f0c62 0x26e3398ad8810b 0x209a2c2c0db0891 0xf640bd4085810a)) (q (w 0x214203890a87b3 0x12c41cc40858c9e 0x177627a85dc8c63 0x10ba344cd310f51) (w 0xd41c546e59826 0x208c56c88370a6e 0xdbc350864f0882 0x18cc136846d080e))) (q (q (w 0x110421386a11762 0x141c042855d0bfe 0x15bc4984035904e 0x23d4319861f11fe) (w 0x2142ae85ff006a 0x14de30a8830806b 0xd429b86131909 0x20c42b088fe8a6f)) (q (w 0x1854042861f0a6e 0x36c2ee4035806a 0x3740b38994810b 0x177601a8ab28a6f) (w 0x20ca37cc2250109 0x169c4a64035806a 0x14b468985328ef7 0x574299479b8c0e)))) (q (q (q (w 0x1342ab48bb867a 0x23d61c6893891e3 0x16c46a68a7d08fe 0x22fc4f68b1707ba) (w 0x20dc30c860716de 0x241e32788310df2 0x20e2485c56d10a5 0x15b442e491b8ada)) (q (w 0x29f42d88b169243 0xb9c5ef4959952a 0x25962d8855292bb 0x6624dac56d1045) (w 0x55c52b894313d2 0x2162505c5290582 0x101c56c4a398ada 0x282a483c64f120e))) (q (q (w 0x26d42ee4a0b84ce 0x1be44124a41806a 0x1a5c559c8371517 0x15745208a0b120e) (w 0x338a2eec8310bba 0x144a483c7b511d2 0x157c0014a0b8262 0xd62ee80351483)) (q (w 0x9ca2eec8770aad 0x164c49c487782fe 0x2c5e2b6800295c7 0x2592431c55f10c5) (w 0x259630c81ad13d2 0x209a1edc33907b5 0x9bc5934035806a 0x2cb625b866a964f)))))) (q (q (q (q (q (w 0x7d613781f5106d 0x2bf461382e917a5 0x52c0a6872d18fa 0x103c218867f0f02) (w 0x14ba33fc169044a 0x1ff20dec031037a 0x23a433b47fd8552 0x102e0b0840a96df)) (q (w 0x17641148227137d 0x26fe2ce8b6e8453 0xd25b7c4c3127d 0x2e5e4328b7597d6) (w 0x2f62f886350179 0x2f3438086710f2d 0x2f7e2dc8a0c8f2f 0x24c04581e5043d))) (q (q (w 0xa9c592873c83cb 0x138401c89bb05f2 0x2c9635c86ca843f 0x2ad25f6c5a717d9) (w 0x2dd447f4ab58c92 0x164c26586669813 0x167c59c88309827 0x17c40184c5f8b3a)) (q (w 0x34fc5d44c858cce 0x2bd43e08a3d0f4a 0x1b5438689251822 0x193c20782f70622) (w 0xd414d82a709c2 0x16944d18af4924b 0xa9c49283110e1a 0xbdc17684e1081e)))) (q (q (q (w 0xe843e242ed806a 0xc46604882485ef 0x24963ed8929165d 0x1e343e287211a65) (w 0x22cc2d084970916 0xd4207864f1452 0x2ea61738c7c965f 0xd34459842d1185)) (q (w 0x230e1f8840f1452 0x17fc1878573164d 0x258c4734b27806a 0x258e5e88489044a) (w 0xb2c3358ab50cd9 0x1540b5818c956b 0x19ac0e582990f52 0x34cc4738489156a))) (q (q (w 0x1e143808721123e 0x122433f47a98f1a 0x30dc59f81ef17a2 0xd343d4844709ae) (w 0x19142ff8035113a 0x111a33fc40f0c26 0x103c418834d0f52 0x191401a820b0ade)) (q (w 0x7bc5e047a98bfe 0x1ea426b8c37167e 0x17fc2b7820b0cfe 0x8a233fc0350c26) (w 0x1eec6998b670666 0x1e143c4872112f2 0x2f42114c2a90f1a 0x7bc1c98397099e))))) (q (q (q (q (w 0x135c61b8b3f1716 0x15bc1a68229088e 0x103c2138845113a 0x184c32285ff006a) (w 0x1ea61ee8bde8453 0x258e2ff8963108d 0xd342238c7f0f19 0x103c3d482e712c6)) (q (w 0x25e63098645006a 0x19c445987fd108d 0x24fc24488e70eee 0xc3c207897918c2) (w 0x1ff611485ff006a 0x3124143c28705c1 0x258a170c645127e 0x239c3c0872d18fa))) (q (q (w 0xb9c0f782e10912 0x1ff426b8c37167e 0x17fc187867f0452 0x8a63098645006a) (w 0x17241f386ed13b5 0x151c333816b0b12 0xe642ce8473096e 0x304c5d483dd141a)) (q (w 0x19c439687bb0fae 0x193c207878d0f12 0x15bc30986450bfe 0x5ae1a680350416) (w 0x22740b580db1841 0x5ae05780b5081e 0x184c59f83dd1a45 0x17fc3228c1312ba)))) (q (q (q (w 0xb8426b8c6285c3 0x184c32285ff18de 0x211a0b5c22902d6 0x8a405a816b18ee) (w 0x2dd401a8b27106e 0x1e6a0b5c6f91046 0xb860048229868a 0x3de2ca80f7134d)) (q (w 0x1eaa25bc22516cd 0x2e9a2e4cc9f1916 0xd459c859d124a 0x19fe349869f1146) (w 0x1f5c56e8b2f0b9d 0x15bc20788b30f12 0x226c1f880350416 0x15bc220867f1152))) (q (q (w 0x1a4c34f88a307e2 0xe3c62c81268cff 0xe3e21684970916 0xdcc3c4c05513d5) (w 0x144426f84d90dda 0x26f4494838f085e 0x1f4c3ea87db123e 0x2bc1f8856f081e)) (q (w 0x22a427188c286e7 0xdcc56e859d1672 0x228c2b7820b0cfe 0x19fe349869f006a) (w 0x76424b848b043d 0x20bc20780350416 0x1e5a10fc69f0cfe 0xe443b2875b0296))))))) (q (q (q (q (q (q (w 0x122c1c785a50f8a 0x17245d385cf092e 0x15bc327840f06e6 0xdce01a83f10416) (w 0xf9c1e585a51489 0x1f140d78030871f 0x2e9c2e383ed0b12 0x19f22e4c20b0ade)) (q (w 0x1f44474875b85f2 0x82c1c7864f0b92 0x1bb22e4c56f006a 0x1c044ed818d00aa) (w 0x584223878d0ce2 0x16742a88553068e 0x2d4327840f0b92 0x82c1c78373015e))) (q (q (w 0x1726294856f006a 0xd1c1ba8bb71465 0x26cc3eb8447174e 0x206440988150e02) (w 0xdd6105856f188e 0x16742a883471371 0x14a42e4863d06ea 0x2cf444e86150ae6)) (q (w 0xdcc2b785ff081e 0x19fc10f84f5006a 0x1b2a10fc16b0d3e 0x36447b437383fa) (w 0x138409b834101a6 0xfc4349885d006a 0x87c0b5869f10ae 0x4dc620834086eb)))) (q (q (q (w 0xfc41ba80b7015e 0x1a4c10f885d10ae 0x209401a816b0d3e 0x130c55a416b8622) (w 0xc460b58b96843f 0xeea1a0c5a11935 0xce4265840100de 0x130c39a43758b26)) (q (w 0xd444f86950c8a 0x1e6442443bb8c0e 0x82c43283110776 0x5ac456885b006a) (w 0x10060a5823c8777 0x2522188c31111fd 0xbb424b848b0ef6 0xa9c1c784e103b2))) (q (q (w 0x10920ecc0350536 0x2fea176c0a5090a 0x10cc4bd87910c7a 0x14dc3ff80d50f5e) (w 0x193c29c822505e6 0x103c0ec82a9071e 0xeec27a820b0ade 0x219442d80350622)) (q (w 0x2cf445241d982d6 0x15bc20784f503b2 0x5ac1dd885b0622 0x2584503823e83b3) (w 0xc5c39e873f11d2 0xeec0ec820b05f2 0x5ac432885b006a 0x15602a818c83b3))))) (q (q (q (q (w 0x7661dd84f503b1 0x894179892f047d 0xeee3038b6e871f 0x13fc27c8c130731) (w 0x181c5ed86950402 0x22b432280b51092 0xd40b5886503b2 0x76463b88a483b3)) (q (w 0x5ac4328311006a 0x8062ff855483b3 0x2b0a188c5011845 0x17fc50744258c1e) (w 0x132e1348ac6890b 0x304a29bc60f1175 0x157c52145558c0e 0x19fe2b38c828b93))) (q (q (w 0xfea369c2670da5 0x15bc07143fb84ce 0x7ae34b81ea81c7 0x266210fc607043d) (w 0x5b460e4735894e 0x1dee2b08ca28ecb 0x2cf229ec0050a79 0x186413f478d8ac2)) (q (w 0x1e5e1e08b3a8f23 0x2caa3ccc91d1849 0x31c126860b0992 0xadc50f47af85ba) (w 0x1e4634a87908fa7 0x6b23eac5550731 0x12044f68b4b051e 0x80433584cf08fe)))) (q (q (q (w 0x1a4c32286150bfe 0x15cc2948b0d0b62 0x16c45f2842701d2 0x11fe2b98529161a) (w 0x3a449f82010c61 0x16c462b847f0403 0x19143498b0d0b5e 0x17fc2b98529106e)) (q (w 0x256c410447f82d6 0x2bd2240c4890936 0x12045944631881e 0x20a447d86930c8a) (w 0x31ea3edc16b106e 0x5a41a6856905e2 0x208c01a840f1062 0x278223fc47f0fb6))) (q (q (w 0x2c743c588190bb2 0x101c23f478b8b3e 0xfb402b89c888ff 0x20945f5882e8fb7) (w 0x157434c47fd806a 0x212628388fc8fff 0x19406548658ffa 0x17fc0f0806700c6)) (q (w 0x141c13587ff0bde 0x219447f8829006a 0x2b7c5f140cb88fe 0x1a4c112846d0a0e) (w 0x11042138837104a 0x32c01a85ef86de 0x11b634f846c90cb 0x17aa34fca8b10c9)))))) (q (q (q (q (q (w 0xdbc34f846d88da 0x1104213847f0196 0x11fe0dd85c68197 0xdf22f5cae70a89) (w 0x1a7e2b783790fb6 0x20ca3edc5630311 0x32642d640cb8196 0x227e09e882090cb)) (q (w 0x2a3245dc407106d 0x1914207895b0912 0x2082461c693006a 0x103c461848116b2) (w 0x1a4c33981d90c8a 0x1e0c18d41d99176 0x4dc17880db11ba 0x82c1cfc39f09c6))) (q (q (w 0x7660ec803510b6 0x14a42b985af1619 0x7660ec882e8903 0x29c23c1c3fd0a45) (w 0x802461c1690ad2 0x15cc2408b0d0b62 0x230c41885ff0a52 0x208c41482f101b6)) (q (w 0x22ec2358035081e 0x5ae41981d902d6 0x20a20eccce111a1 0x1ff401a846b0bde) (w 0x3a100c8250df2 0x1f640f0833d00c6 0x32c054826b074e 0x5ac10080350ffe)))) (q (q (q (w 0xdbc23640cb9052 0x80422084270196 0x7f438640cb82d6 0x32c419416b840e) (w 0x7862b5890a8197 0x95c647840b0cf9 0x1fa4474867109c2 0x155c0b08a048403)) (q (w 0x2d843fa83470e5a 0x36c001855d0c4a 0x14a449082578c32 0xe9e01a855f1472) (w 0xa100c2f30401 0xe9e20380cb074e 0x22ba205c0b71649 0x2a5c0d6446d8912))) (q (q (w 0x18922f7c60b01d2 0x336c31246f999da 0x1ff606580350fb3 0x1ff4203825710d1) (w 0x1ff606580350a52 0x1cb43fe87f710c5 0xd400186250fea 0x330c0fd47fd8196)) (q (w 0x1ffe1d387fd0196 0x20da431c55f1061 0x1894207882f0402 0x32c00180350aba) (w 0x32c01a852904ae 0x95e43180028403 0x22c2100c0cb0402 0x8dc327898901fe))))) (q (q (q (q (w 0x247c21784070a0e 0x18943fa87eb0e8e 0x8040658035081e 0x1ff43ff81fb065e) (w 0xd60658257074e 0xe62065c55f1101 0x2daa100c4b5098a 0x256448242578992)) (q (w 0x1e6c0168028874f 0x13242ba833b0d1e 0x105451e40298a52 0x2082016c5110c0a) (w 0x4c44104605981a 0xc641b9831a8ffb 0x1a3a3ffccd306e7 0xcb2434c5290aea))) (q (q (w 0x29220f1c32703c6 0x2c02457c26d0d42 0x81c66948b18912 0xa74156870a9187) (w 0xc64461831c91bb 0x105431e847c9187 0x684365447d89d6 0x1eb2275c7ff1186)) (q (w 0x9b452447ff918e 0x239e43488289187 0x23de41387d91065 0xe3e1538207071d) (w 0x209247bc8f71049 0xe9c41b86250f66 0xd441586090976 0x189247dc8f71066)))) (q (q (q (w 0x209441987b38f66 0xe9c1ee820091fb 0x20dc30c890b9612 0xd4415860911fa) (w 0x18943fa872d11ee 0x77a47ec8251066 0x75454e85a7187e 0xaf439986d50606)) (q (w 0xfc464f8b1501fa 0x1fd439689730ad6 0x1fc43eb87f31252 0x1fa447484e11a76) (w 0x1a5c41b88e70c4a 0x1c845a681b711fa 0x255431281490fea 0x23dc18788fb105e))) (q (q (w 0xd4415864f1066 0x20aa0efc825044a 0x239e01a873388ce 0x181614c82a90c09) (w 0xbcc2708c5f0cf9 0x23dc5b9881891ef 0x23de413882f044a 0x209247dc20b15e5)) (q (w 0x23de0ef88e711ee 0x524335843b0a65 0x2f411f82410532 0x23f630485290ae6) (w 0xf2c64f8cc51885 0x167462383f10ade 0x11a4414864f1672 0x24a438e87d70e2e)))))))) (q (q (q (q (q (q (q (w 0x22bc41188fd0e3e 0x138447b86a10c12 0x8940ef88e7105e 0x1c7641280351056) (w 0x162407bc0f71909 0x15bc64f85c50912 0x15cc59c859d07e2 0x205c3eb89290a52)) (q (w 0x11a4414871d102a 0x23dc45786a11046 0x20bc01a882b0c12 0x181238ec1df11ce) (w 0xa245a546058c12 0x259421d84370cd6 0x52429489a7039e 0x1a4c30286090476))) (q (q (w 0x31720e7c57b0c8a 0x1c5a11dc6090992 0x15cc0fa42898ffe 0x8944138289039e) (w 0x20dc01a882b104a 0xe620e7c1df0e3a 0xe9c25a84c50902 0x77c38e8837039e)) (q (w 0x73e01a882b0c12 0xe620fac56b0b89 0x5140f14289867e 0x10ee0a58bd2886f) (w 0x10de16b86a3086d 0x2e7c5a987271315 0x10ea25ac4e105e6 0x3ac1cc443b844a)))) (q (q (q (w 0x2ce42d8823a81d7 0x112211dc6450d26 0x1b6405d4717882a 0x163c65a46d98d5e) (w 0x31e41f685cf0b9a 0x3643f3458f8ed6 0x6c11e471d8d66 0x105c64447ff8db2)) (q (w 0x20cc3d9883691cf 0x36c25a47b3904a 0x20dc30488af104e 0xd44158467105e) (w 0x19ac2b980bc896b 0x1a8430484c905ae 0x19f417e858e817b 0x1e943eb8c5f188e))) (q (q (w 0x138407d8c9f11ef 0x23dc28a48fd8ade 0xfc427086b311fa 0x2ef247bc0b10ade) (w 0x208447b80dd02ce 0x23a41e588e7017a 0x23ec41384e10ce2 0xd44158467105e)) (q (w 0x162462f85c4817b 0x145407d882104ae 0x2f43cf87d1193e 0x15bc47d88270d42) (w 0x20dc27084b51046 0x20ac233882f07e2 0x1ecc41281cf006a 0x95e2348828817b))))) (q (q (q (q (w 0xd441587b3017a 0xc0c0b189e6817b 0x182434b890a896b 0x1ece30c80351056) (w 0x1cb43d987ad104d 0x20cc11286250fea 0x1c1a47bc0bd104a 0xba417782070e3a)) (q (w 0x1d1c3388319063a 0x4f428a87ab0f3e 0x8ec41080b10156 0x209427186450c0a) (w 0x73c233882f07e2 0x2f434984691052 0x73e01a882b11ee 0xe9c3d984891225))) (q (q (w 0x20941f881cf104e 0x20a4233882f09c6 0x182447b80bd08d2 0x2d6a05ec0351056) (w 0x73e27a80db1406 0xf7211dc0dd153d 0x36c5284605952a 0x23ee0b48bbc91ef)) (q (w 0x23ea47ec3011995 0x19c45e748fb81b6 0x189c3fa87e90e5a 0x244e4638cea9217) (w 0x255a492c41b0bf9 0x175c2f5492f84da 0x10fa2f5c6c304c2 0x2d8a361c535194a)))) (q (q (q (w 0x203c34f49498616 0x149c61380a90b42 0x8940b4823b169a 0x1ed43fa87210e5a) (w 0x189c3f987630fd2 0x2fa4511480f869a 0x203c3d9883092af 0x1cb430488231052)) (q (w 0x24fc14c86270fea 0x193c56c86090976 0x784239830f0ce6 0x2ee41c6841b08ca) (w 0x35342da894888e7 0x156a3d9c4bb0c9e 0xd9e2d9817906ce 0x16743f480db1445))) (q (q (w 0x15ac1a6868d0c4e 0x1e44414830b1062 0x32a3c8c64f1a9a 0x11943c840cb8ad6) (w 0x18245dc838d09f2 0x17d4127438d8976 0xb44133893502ae 0x288c17383868f23)) (q (w 0x82c4e1818e901f 0x15bc2b188809293 0x22d627f88b492b7 0x36c3d685db1841) (w 0x258e26b844c92bb 0x145a4bcc7fd0a25 0x26661f5849f893e 0x36c46d87b11315)))))) (q (q (q (q (q (w 0x4c442647b1860a 0x20f6098883c91b7 0x16d434684d71415 0x1f4010430b8616) (w 0x4ec1f1881d042a 0x21542898511025a 0xb1416a8a7d0616 0x110442882011072)) (q (w 0xb1626284c90912 0x206a16ac4e10f61 0x24ea185c8210276 0x144c244866b0c6a) (w 0x1fa447487f31252 0x28843e544c58c52 0x17b63048a0d0bda 0x6c421f80a90485))) (q (q (w 0x171c1cc82110836 0x1c542f6859d0b6a 0xfdc4298a3d0676 0x144c28a8b15091e) (w 0x72c4288a950c12 0x6c647285930b12 0x8f4055875914bd 0x8943e58cf70b3a)) (q (w 0x16240d884d70d1a 0x24a43eb82c511ca 0x1fc439086710f6a 0x157c3fa87e90fe6) (w 0x20e442788590c4a 0xb5c1688a9512b2 0xa64428885d14fa 0x8ec05886ba8363)))) (q (q (q (w 0x1cb447382250f96 0x18a43f486710fea 0xa64162c56d147a 0x24a4289848f0a2a) (w 0x16d62b686290fe6 0x16d442f864f1a55 0x8ec0a686d88b6b 0x239c11287cb047a)) (q (w 0x19c43fa87210e5a 0xa6401a86290fd2 0x243c2da84b30ada 0x1b622dac0350c9e) (w 0x89411d8169184e 0x7ac30c88468bdb 0x2b442f641eb85ae 0x12ca2f6c1690f96))) (q (q (w 0x138c2da44b39792 0x24a45d945b58362 0x1d6631487158fe6 0x6c42da84890ada) (w 0xb5c09888388363 0x1c2a2dac1b110a2 0x17443208c7d19f2 0xb1420a8731005a)) (q (w 0x3c407d851107e2 0x1f2c3f989290f6a 0x1d5435d86b90296 0x1fa433888e70d62) (w 0x8ec390823d029a 0x18a43fa872d044a 0x17b40f5402d8ada 0x1a32078c299006a))))) (q (q (q (q (w 0x16740e885ad1752 0x14343e685c50b9e 0xb435c84d709be 0x1f2c3f887d70156) (w 0x8f40a6872d0476 0x18a43fa8721044a 0x239c36c402d8ada 0x8ec0a6802d09c6)) (q (w 0xd411287cb047a 0x1fd4390872d0532 0x15b431487e90ce2 0x12ca016c8e50b12) (w 0xb601681d18262 0xb443c82d711b5 0x1cb409880f0805b 0x15b431487f50e02))) (q (q (w 0x236c0e884c9107a 0x16d40d8802d0992 0x157c0988758805b 0x8041ee861910b2) (w 0x2ccc48288390912 0x1824428885d152a 0x6c638a862481e3 0x173c423850d11f5)) (q (w 0xca41ee81f30c32 0x16240988201152a 0x191433584c91272 0x15b441e812d0c12) (w 0x1fa43f887d70362 0x132424480f10c4a 0xb430486450cd6 0x1e32016c2d5106e)))) (q (q (q (w 0x2162078c77b0ba6 0x300451680a903be 0x122433585f30c6a 0x1fcc47489290a26) (w 0x182411b86250fd2 0x138458a88530c3e 0x77e0b4890683a3 0x7ae105856d0f25)) (q (w 0x4dc14c802d1046 0x109401442c5805a 0x1914236866a8053 0x1fcc494860910ba) (w 0x2fa4289446d8c52 0x19ac2c484890b8e 0x14aa259c6451272 0x12cc41b450d8c12))) (q (q (w 0x1d1c304831b05ce 0x82c3f989290fea 0x4dc31487f10fae 0x11b6162802d08da) (w 0x19ac294835d0401 0x157c0f086451472 0x1824236855d1242 0x1824262446d858a)) (q (w 0xe62259c13709c2 0x191c59b836786ce 0x19ac28685ef0bd2 0x213c45885290c12) (w 0x70c1ed84e103a2 0x1824294852d10d2 0xa448d41d18676 0x28e40e8812d027a))))))) (q (q (q (q (q (q (w 0x12cc2ae855f03c2 0x82c2b68c8c8053 0xb4162846d0052 0xcec3614029905e) (w 0x32142f885f30b0e 0x14e42e485890cce 0x1ec2016c61f0c12 0x167c63441d189ea)) (q (w 0xc641038124858b 0xfbc24f4125863a 0x1f9c069871c88db 0x127e62a84ae81a7) (w 0x7fe15681ff0639 0x161a259c697106d 0x52429a85310a52 0x173c0c7832f0b12))) (q (q (w 0xdbc106805914da 0x141c2598028898b 0x110434b889b0f62 0x12ce41385070052) (w 0x82c50b452b99de 0x17f41238c008a6b 0x91c20d8398848f 0xf6c296835d0cc6)) (q (w 0x14a430c8869017a 0x1aa451c833b0c8a 0x187c304855f03c2 0x12cc18785070052) (w 0x1f2a123c52b0aba 0x1f2a07dc0fd01f6 0xbbc404441b8ffe 0x12ce397812511ba)))) (q (q (q (w 0x1352058c0b10f95 0x354678452b8912 0xde400b83368b0f 0xba436b45b586fe) (w 0x1ac420b874e8bdb 0xdfc00b805b0d9a 0x17be1a68cf706f2 0x156a055c0ab0f95)) (q (w 0x1b2c09246418be2 0x11b425941258e5e 0x199e00d814e8cc7 0x253449182b30161) (w 0xbec418848f077e 0x25e447385150602 0x19c42718b7b11ee 0x189c3f989290fd2))) (q (q (w 0x8dc05e846d01de 0x2c631387f31252 0x11241df8415093d 0x23dc28a85131896) (w 0x1fa433884e301b6 0xefe31387f31252 0xefa247c325104d 0x2c601a864f0162)) (q (w 0x2c41dfc131091d 0x33bc339864f15b2 0x106e112841a8163 0x2c605882d5106d) (w 0x2c216ac0630da5 0x2f4418448f8abe 0x1b2e2b588868d87 0x2c2247c48f0d85))))) (q (q (q (q (w 0x15ac414471590c6 0x8bc21c85fc8e3b 0x191430c89650592 0x1c54434871c8593) (w 0x123c058824702ae 0x91e2b5883e8163 0x1b1427a85d31165 0x237221cc8e90ce2)) (q (w 0x2b5c293448f8d72 0x13d627a80f08d8b 0x2c443f80291a32 0x45c08d873a8053) (w 0x22ca38ac31d062e 0xfb41a0841509da 0x19bc2c48d1b0b8e 0x1c5414c829b054e))) (q (q (w 0x19c43fa87470416 0x18a43f887d70fd2 0x1cc6097831c8e2b 0x18a43fa872d19b1) (w 0x2c444e88570052 0x1ecc239402983c2 0x11cc27a883688e7 0xa436188271052)) (q (w 0x21cc27a886a88e7 0x2c423986a31a32 0x51c19444738052 0x19e40f98a7905ce) (w 0x208c487859f0b92 0x162431a80350c9e 0x1fa447482d11682 0xf3c31487f10fae)))) (q (q (q (w 0x78401484730976 0x1b12239c8271062 0x21cc435859f069a 0x11cc3518d1910a2) (w 0x11ce01481e10162 0x2e9c62381af05ed 0x167c1e5802d0b92 0x20dc3228714805b)) (q (w 0x208c412820b005a 0x1fa43f888e90fae 0x12ec304864f0c52 0x11cc01481e11052) (w 0x24fc14c8730805b 0x12ec3048821106e 0x82c3fa8747084a 0x148c0dd899685ef))) (q (q (w 0x135c1d083e30f8a 0x3c42e48ba7188e 0x82c17b859f0796 0x1d1c25d864f1046) (w 0x1f5c3f488e90fea 0xb441486290fe2 0xb6239802903c2 0x18a43f48439106d)) (q (w 0x63a21cc69503c2 0x6e41fc831d0106 0x1c3c3e287750376 0x17245d383a10f2e) (w 0x19c447487d7188e 0x1fa43f887470e02 0x167c10586290fea 0x1a5421c8853110e)))))) (q (q (q (q (q (w 0x784058864f005a 0xa641884730052 0xa2016c0b1105d 0xe32014c02d08ca) (w 0xb441b88270f66 0x218c66e80b11a32 0x288c12d85468107 0x20e66f808284b7)) (q (w 0x1d4a12dc7b504b5 0xe362cf87b511d2 0x2d921fcc6a30f21 0x20dc4c4893f0532) (w 0x12ec05886090c9e 0x2c4179838c8163 0x119441486290fd2 0x12ec41283f9104e))) (q (q (w 0x18244318083005a 0xbda014c8310052 0x18a441188370d2a 0xfb423e894c8107) (w 0x3f407982ad053a 0x1d1c4b98b990b9e 0x1fc43eb87c30fea 0x3f604b86d881e7)) (q (w 0x2c62156c0bd0051 0x15c24742f7986a 0x2e640c4818f02c6 0x1824164438d8ae2) (w 0x143416888268593 0x10e601682ad0976 0x209a239cb2b1561 0x10e601684390d46)))) (q (q (q (w 0x16540d68367001d 0x17a432486470b26 0x1a8c16883cf0cda 0x10e406080c9104e) (w 0xb415684bb0a52 0x82c5cc43678052 0x1fd43a388230162 0xab411b81e10c52)) (q (w 0x2c614c802d06ce 0x187c304827508e6 0xd9c18782ad0976 0x294c07943cf805a) (w 0xf2c1c6831b0292 0x3c41080330416 0x1cb4380878f1046 0xbcc3fa87e90e8e))) (q (q (w 0x2c40f080830c52 0x12ec30f860904ea 0xf3c06380c90182 0xb41b3830f055a) (w 0x79c0cd40839052 0xb2417b88788163 0x12ec1fc81fb14ae 0xab42bb86090a52)) (q (w 0x326014802d0106 0xb2406481cf106d 0x15dc52b82ad03f6 0x20a401485290106) (w 0xa4232802c8053 0xb636a87128053 0x115a041c98f0c45 0x26b421840c9881a))))) (q (q (q (q (w 0x73e0b18cae81e7 0x14520f3c56f15b9 0x6442a8413f827e 0x2d5c53f41918aa6) (w 0x1a5454842ad816a 0xbde3238b5e8593 0x1f821b3c2a90fc5 0x1164416438d85e2)) (q (w 0xa441543cf8052 0xd1c2ce8a6487f3 0x11ce30d8c188873 0x19f21e9c3d30731) (w 0x133223ec4e50b4a 0x321a247c64b0c8a 0xd8c5e144bb8ac2 0x163452f44cd8b5e))) (q (q (w 0x2d0c55d87068a1b 0x186c27e8d0a8b93 0x19bc32286a88d8b 0xad420047138cda) (w 0x1c56001886e8803 0x1642262c3f50989 0x3c22c8c70d0f8e 0xaa401c40f189c2)) (q (w 0x1d3e2b985328e63 0x82402c8315031d 0xc5631d8be08413 0x200a3a9c2ab062d) (w 0xd042e24759869a 0x1dee01389d68eeb 0x7623c6c2ab12a5 0x1ca439687bb1032)))) (q (q (q (w 0x18dc48086788f27 0x1ec61d188668f2f 0x2c52239c4fd08e5 0xcfc2cd47b3826e) (w 0x1a2605a86888f77 0x151a3e1c0af1a05 0x10c23e3c16f06a2 0x1f8e05787cd8826)) (q (w 0x13523f3c5670c4d 0x10c23ffc5110236 0x139c2884803949a 0x4e609c8adc9013) (w 0x2b52016c02d0421 0x162c45e421185fa 0x37c22b481d8662 0x247c46589f29073))) (q (q (w 0x200a41ec6250fd6 0x293453144238846 0x2f7432d4803894e 0x1972427c5891726) (w 0x187c23848518922 0x214e5438aee88e3 0x207242ac58b0cb1 0x240458e44a38946)) (q (w 0x15440f685ba903b 0x158c0ef48578aae 0xfdc10685ce83bf 0x103c24c87e490b3) (w 0xfc426c85108fcb 0x217e2e9844a90bb 0x22b2433c64b1249 0x266c4ea486b83a2))))))))) (q (q (q (q (q (q (q (q (w 0x2e5415c865a9137 0x2e3c41448ad8e1a 0x2d9c05a89849163 0xe0a46ec91f12c2) (w 0xab21c1c9611196 0xd2439742ad856e 0xfac24e851691cb 0x24160b4893c9203)) (q (w 0x18ba3edc20b0fb5 0x15bc09c462f8556 0xd342f549078416 0x36c3ac45eb82d2) (w 0x243e39089e48eb3 0x412478c8f102f5 0x3b204ec09d0142 0x120e08780ed8906))) (q (q (w 0xe2248dc2a3039d 0x197a030c36100c2 0x1e3215cc2b90b1a 0x1284618478d844a) (w 0x41c145810e9243 0xa2e09d8920820f 0x1c42490c39d066d 0x14a43a7471187ce)) (q (w 0xb445d1474f8c02 0x14a462981929247 0x24964a585168327 0x134e1c9839709a5) (w 0x1c61ca84c100e1 0x1e2a03fc1f100fd 0x7c62b182f302d2 0x130639687b913e1)))) (q (q (q (w 0x14bc29983b30ef5 0x1264318477b82b2 0x1e2e11581ce8c63 0x23cc0d385890061) (w 0x206426088128f73 0x328445b44c18cf2 0x15bc10185ce8cf3 0x24e63008a3a91e7)) (q (w 0x218249dc1350a2d 0x6ac11a48618ad6 0x252e2748b14927f 0x1fa3adc4e90eb5) (w 0xc143cb407f87be 0x1ed447487bc87bf 0x2af457f47bd8b3e 0x25ce2e98d1692a7))) (q (q (w 0x9f2302c61b0c09 0x181213ec6970c36 0x28c2fe49798d2e 0x15d40f685569317) (w 0x16ec30e835f0a52 0x235c68b45b78b6e 0xb2627e82c891af 0xdf21e4c3c906f1)) (q (w 0xdc1ad499786b6 0x14421adc3790702 0x319a4cdc4e507ca 0x2eb24d3c5290aee) (w 0x1bb421749ad860a 0x107405f8c009373 0x275e26e894c9393 0x2b224edc1b30635))))) (q (q (q (q (w 0x192c57b49e18c1a 0x18341a18ac893db 0x2f440f789c48687 0x2c0a4f9c6450d16) (w 0x7bc2dd4a0387ca 0x14a42bb8a56940f 0xac1da83449417 0x171c0b08b228057)) (q (w 0xbac36a4a0f831a 0x71412a4a1785ea 0x287e307815b0a5e 0x3a510c9cd001d) (w 0x1152510ca2102ba 0x29a4c7c625131e 0xb6c12a40a7883e 0x171a16dc60f02b6))) (q (q (w 0xe62511c8230416 0x20b2433c5af10ce 0x28e64158a2d806a 0x28ee307815b1a6d) (w 0x1cd62a680b50e69 0xab2522c2890a59 0x15bc4414a4d881e 0x29120f0c1e110b6)) (q (w 0x2e243a7485b8c1a 0x15cc294828910b6 0xee41da86c0948b 0x10442488312876b) (w 0x64e2b981928773 0x183c0ae8c5b04a1 0x176c2564491849a 0x29463068b48895b)))) (q (q (q (w 0x144c28a848d1899 0x14141304a539896 0x1a544f9450584be 0x1a4252bc4c30c0e) (w 0x298e31a85d116fe 0x64a457c5ff115d 0x18444a741938a72 0xf6e30383da929f)) (q (w 0x10da3c8c60b0f21 0x2c03844378986 0x1cd615b873480e3 0x17aa07bc60701ed) (w 0x158c16245eb8ad2 0x163e2b7858e858b 0x218a262c17f0989 0x299616082cd13d2))) (q (q (w 0x66216ac2d5001d 0xb04127894314ca 0xb54118860f02ae 0xb0613380030aba) (w 0xb0616080650da5 0x1adc3c7811f11cd 0x1cb404c867101aa 0x2f643fa87eb0fd2)) (q (w 0x103c41282250c4a 0x2661b782c10152 0x14c208fc0351069 0x2d340a48655109e) (w 0x2084412814512aa 0xcbc244811f0f4e 0x157401a84330862 0x247c4b080990006)))))) (q (q (q (q (q (w 0x26620782c11196 0x2dc11280db007d 0xc2af8825015e 0x1fa433887f50e5a) (w 0xb041b780990c4a 0x26d4001403f960a 0xe0a01fc03f0133 0xcbc21686510e36)) (q (w 0x41a160c2ab1196 0x2d320e3cb93038e 0x1fdc41342d5816a 0x18943fa872d0d6f) (w 0xdc450f46d3807e 0xce44be859b0152 0x55c0fd852f065e 0x218c41285290c1e))) (q (q (w 0x1cb4001855d104e 0x26401a86250fea 0x2d7201fc6d3007e 0x293c5904099868e) (w 0x1b4e2b5888486e3 0x7ea38dc69d1705 0x1fac430891f1412 0x187c0f086250e6a)) (q (w 0x1d423d3c4a70196 0x218430781570382 0x187c0f08223044a 0x5840bb8175138e) (w 0x91c39680990aae 0x1b4c31287a70fea 0x78406585290c32 0x1574207861f006a)))) (q (q (q (w 0x1b4a04cc03f0006 0x91e0018035148e 0x183c0fd81571625 0x91c36546d38a52) (w 0x26601f80990006 0x2e5445684ab08a9 0x1c243ca83910c6e 0xb960d382e4848f)) (q (w 0x331a255c4e91359 0x2adc0c4470987d6 0x2a6c2de85108ea3 0x15d419e85328f2b) (w 0x9ec13c825e867b 0x14a42ba892684f7 0xa7c60547a78c3a 0xd4014888c8fef))) (q (q (w 0x21862c885c4909f 0x2a6a1d1c3a310a9 0x151a42ac3c30782 0x8fa2a3c1d303b6) (w 0x2216112825f14de 0x17aa456c5b11325 0x158c521492781b6 0x1cb43da88c49287)) (q (w 0x1f9c462c7f50fd2 0x33ea4bec56702d2 0x138c1b849ad85e2 0xe4c00487dc86e3) (w 0x215e294885702f6 0x5a406d84e31329 0xec43604995844a 0xac0a98106936b))))) (q (q (q (q (w 0x18040e386c10a5e 0x1a0c5c349c78a52 0x13411a84570bfa 0x1bb2341c61d001a) (w 0x10d421884110826 0x236618288d89413 0x24ea264c4c915a5 0x285412f493b87ee)) (q (w 0xb8a50ac8c70ce2 0xb8e09e82b10942 0x17642ed88ed151d 0x103c21748ed8bd6) (w 0x174c4ef4a1f8932 0xbb44c549df8f42 0x16e44c9869085db 0x2e620980b89317))) (q (q (w 0x153e22b854f0d21 0x722521c6450d55 0xf9428a4a4f8056 0x14441d0865894cb) (w 0x107460043a1893a 0x9845768544883b 0x29b62ed840d0bae 0x11e623c801d0669)) (q (w 0x29be00b801f0c55 0x1ab2479c58d11e5 0xbbc5ca4a71803a 0x116022817c94fb) (w 0x4ce17881330ff1 0xb20bec39713d9 0xb62e285cd036a 0x2f1a0dac0ad1395)))) (q (q (q (w 0x230433b82b30786 0x1fa439088e9169a 0x1044312839d0fea 0x2d414684350ba6) (w 0x126c494851112d6 0x14540d98ce4873b 0x2ab44bf82ff1896 0x23a44948a110eb6)) (q (w 0x1fd43f487f30e8e 0xf0e17c81371502 0x58c39687010ea1 0x1d6e05a8b8c8ea3) (w 0x2092370c4b10dc1 0x13fc1cc42d185a2 0x86c19444ff89f2 0x192c345421b859a))) (q (q (w 0xbf414247f98c32 0x8ea142c63f0456 0x10f412642fd895a 0x224221ec61114ce) (w 0x35c36c44ad8936 0x1d7c578801b01a2 0x18be17882250c5e 0x1e2a448c5031525)) (q (w 0x291c416478b845a 0x5f6280817c9183 0x3a4e5c4990861 0x23aa05fc0c5017e) (w 0x52463a40c58c6e 0x5b43b2870291d7 0x16ae18181d50b56 0x292a4f6c2a31699))))))) (q (q (q (q (q (q (w 0x30e2508c2a30c76 0x98412f827b03a6 0x19063208690948f 0x237c13081d3135d) (w 0x19c453b41d3844a 0x20e0418c9c935f 0xfe415803f1059 0x210e42180991081)) (q (w 0x29fe44b80991119 0x1fa447484e90f29 0x232c22a87f31252 0x1e5624c86210fd6) (w 0x2102241c4830209 0x225a545c4990942 0x1eec297484f909e 0x15cc29486010e9e))) (q (q (w 0x924087415f82be 0xedc1d9874f0496 0x29a124cb930b36 0x57401847bb846a) (w 0x27542cd83450a5e 0x69c0bc836b0726 0x14a40c885530aa2 0x7ec5aa86d28323)) (q (w 0x4321b5c5730a52 0x1a2c1db844f052e 0x6a4184864d0062 0xb0616089fa852f) (w 0x30ca184c4f90ff1 0x1a6c46144f982ea 0x13a449689ba9187 0x26ee0968a1c925b)))) (q (q (q (w 0x28760a4832f0e9d 0x20d22acc5591299 0x1eea546c03517fa 0xe4c17047bb8016) (w 0x14a451f85bb02f6 0x16ee0e0849085c3 0x1af254ac85706d2 0x1b4c0fd8bab004e)) (q (w 0x15cc294861512e2 0x8c406082548d7b 0x136626c87168183 0x3112369c2ab1699) (w 0x180446147179226 0x14a43bd836a9227 0x11321b5c62d0af6 0x1c5a1a7c0dd069e))) (q (q (w 0x1c5e414862d87e2 0x20dc489882708d2 0x3123bdc6731056 0x37406a87210a1a) (w 0x19e440c82250556 0x25c417989d1104a 0x141c30a86a7104e 0x13842bd817f0c9e)) (q (w 0x301440c40d5906e 0x14bc2ce81490cee 0x180c2c485291672 0x138411286371056) (w 0x37418280c481bb 0x281c59c40c589c2 0x16942e581f30646 0x3761f88837077a))))) (q (q (q (q (w 0x172c0e680db04c9 0x26ec06e894d0b4e 0x205c39687d71252 0xc1445b8819102a) (w 0x1384467848d093a 0x3761f888370c6e 0x144459c89bf0f3d 0xad415180dd0cae)) (q (w 0x138411280c50532 0x3161f888370c6e 0x35206ec1570879 0x117441680d58ef6) (w 0x9964158467105e 0xcfc29786651745 0x14a40fd815701ba 0x20ac3018a490af6))) (q (q (w 0x9943bd80c481bb 0x20a42bd845d105a 0x20ac233882f08d2 0x37441280bd106a) (w 0x316415845d105a 0x18ba06ec0bd01e9 0x3d20fdc2ab026e 0x9b406e883501aa)) (q (w 0x119c41740d584d6 0x35641580d501bb 0x25c2132c62d11f1 0x354062426d86d6) (w 0x20b44898c0e818b 0x35606288af106a 0xc8e06d82f115e1 0xdae4168ab30189)))) (q (q (q (w 0xc8a2e5c72b1049 0x2a408089c7025a 0x11ac2a688210b96 0xaac416836b0902) (w 0x109c2bd8825044a 0x20bc32780d5018a 0x9ae135826c8647 0x109c2bd86150646)) (q (w 0x354413864f018a 0x9b451c883484db 0x1ad2136c0c5084e 0xb0624c82ab0582) (w 0x144417784df1729 0xb0439f87a10ea6 0x1a6431c85c10b7e 0x126432e8abb0cbe))) (q (q (w 0x287421743238556 0x201c3908933047a 0x89415583231016 0x31420784990af6) (w 0xa6c1538bec8647 0x15ec30a826a86d7 0x9ae06284271472 0x209c13583231049)) (q (w 0x28e441a882d01aa 0x35613680c5084e 0x31421384630d79 0x142c33e426b81aa) (w 0x114c27c82ca84db 0x1a4c32289f30cd6 0xc8e2ff857b0c2a 0x20a41f881370955)))))) (q (q (q (q (q (w 0x13aa27cc59d0b6e 0x1cb439e881904da 0x28cc0b08787118e 0x13e41de83630e5e) (w 0x20dc1798b390b3a 0x122c41a88210646 0x31424c849b092e 0x1224135882501aa)) (q (w 0x352136c0d507ae 0x2ed4405432388c2 0x20941558323105e 0x1e0437244f984d6) (w 0x19742c485d3176a 0xc8c41784f90ca2 0x9ac412826d0556 0x174c3724323818a))) (q (q (w 0x202c328865d0b12 0x2cc227cc2ab0f02 0x33d22dbc5890c02 0x14bc1d9859b035e) (w 0x52430085290e9e 0xba427c8721047a 0x1ad405b832305de 0x15ec0bf864f0556)) (q (w 0x9ac41280c5044a 0xa3c59f432384da 0xa3e2ff8501014e 0xe642c989b511c5) (w 0x18542408965051e 0x282c29480d50af6 0x19241198b4a851f 0x90406b840a89f3)))) (q (q (q (w 0x1cb43908b9f047a 0x25cc217440b844a 0x167420587811032 0x27a40d685530396) (w 0x2b3404a842109f2 0xa543608149065e 0x20942bd86150b26 0x14a413680c504d6)) (q (w 0x20dc50580d5134e 0x16fe1918835051e 0x118433e84e9105d 0x72c2ce840b1032) (w 0x13e44f481ad0aa6 0x56400780950842 0x3142bd86150292 0x3544d38529104a))) (q (q (w 0xa3c41b82f31416 0x13e44f487a6812b 0x282c0058421068a 0x6b405885528817) (w 0x2ce441740b193d2 0xb2c68b84850b3a 0x206421788210ba6 0x1c94396891f11ba)) (q (w 0x19242ee81610f0e 0x3c01380b10356 0x2543a7832f0816 0x282c14788370b7e) (w 0x15ec30a8529134e 0x209406280d5084e 0xc8c41a826d04d6 0x18044618450812b))))) (q (q (q (q (w 0x1184417849907e2 0x209c4578835018a 0x3542318829012a 0x51408088d4812b) (w 0xe4c1ca83b51042 0x89406687dd055a 0xf64412800d0012 0x14a42b981911762)) (q (w 0x11ac416840f0c02 0x1a94213864f0c2a 0x2c641783d7012a 0x2c4062c733105d) (w 0x3562308a388163 0x20d441780c5084e 0x34443ee40b18162 0x14bc015815d0496))) (q (q (w 0x15cc29486010d82 0x20ac23088c0818b 0x64641a882f08ce 0x31606285970491) (w 0xc6c40d8ba10e85 0xbc4062812d0286 0xf642b780090fba 0x2fcc2ce846b11fe)) (q (w 0x64441b819308c2 0xaac15888251042 0x119c30a861f0532 0x15cc2948601105e) (w 0x20d404a88230416 0x16da062c0b1104e 0x8241e281918292 0x50c40d85f905e2)))) (q (q (q (w 0x20a42b7820b025a 0x283a0a1c0951046 0x18544e189490322 0x15bc10585730a52) (w 0x1bec04a88231052 0x6463a187d70e82 0xeac0c7805303c9 0x5740ad802b068a)) (q (w 0x16242db86c10292 0x20a42b7820b0ae6 0x1d0437d80951046 0x64a0c8c8270322) (w 0x196c51186370b3a 0x1d0c46587d70322 0x20a42b788270e7e 0x119c2a580951046))) (q (q (w 0x50c04a88230416 0x50e41388350ae6 0x118441b80851059 0x2094137822517e6) (w 0x119c41580950286 0x2682042c5730c02 0x21441084a7166a 0x209c41a84671056)) (q (w 0x2c441780c508d6 0x97c3c58262810b 0x21423380d48163 0x16bc5b14085905e) (w 0x3561128cfc818b 0x50e11487bb0731 0x2c7a0c8c2b51235 0xfc42284193826a)))))))) (q (q (q (q (q (q (q (w 0x28ac12c832a83cb 0x219c1ca8a448413 0x2fe40af81a9046a 0x193c0e888370902) (w 0x240068603104e 0x2540428b3907b2 0x15cc1b785290882 0x2ec405e415f8c2a)) (q (w 0x20d2114c6150d42 0x209c2b9822902be 0x141c2208b511056 0xb820afc36f010a) (w 0x15cc30a84810b66 0x61c48c852e846b 0x1f5c12089750292 0x1e043be87210ec2))) (q (q (w 0x9062b783f1086a 0x29c13e893f0bb9 0x5ec267896d00e6 0x2c00485930cc2) (w 0x904197879b0d82 0x89411a82df0716 0x11745d880f5104a 0x208c28386150d42)) (q (w 0x20b41b78827012a 0x15cc294860102be 0x12240428b390b3a 0x187c62884d080e7) (w 0x212120c0850a0e 0x1cc41a848903ca 0x6f41db848e83cb 0x64a0dec3290d16)))) (q (q (q (w 0x22fa0c9c81b14f2 0x5040de83211436 0x141c1b4807f0326 0x12242ce85291046) (w 0x2da20dec5b10586 0x2422b87dd0762 0x26740de817b11e2 0x6f628385290b5e)) (q (w 0xe640d483b70061 0x1404519817b0d06 0x24e40de8453089e 0x11740f2869b0b5e) (w 0xdbc41386150482 0x15bc1f8815f105a 0x14a430080951046 0x1cc0428b390ae6))) (q (q (w 0xda416785ba8063 0x2fe422e885709a2 0x1854039803104d2 0x209c0428507012a) (w 0x18040af882d06de 0x117454a40318ae6 0x9a42658bf9059e 0x1ce2b986010c2a)) (q (w 0x18dc24c87b9147d 0x1674294883510ae 0x191c1cc417b9056 0x3dc11a866b0b26) (w 0x18540bd86a105ae 0x14a43008827012a 0x20dc0428b390ae6 0x64c0a0808a837b))))) (q (q (q (q (w 0x1674411806900fe 0x33414b812880d3 0xe541da8069001a 0x267434d86150fba) (w 0x15cc28385290b5e 0x126459c85b10586 0x1cc0de83a7106a 0xfc404a88230ade)) (q (w 0x20ac413860106de 0x57c4168031189e 0x8c0454069810a 0x64c0a0806b021e) (w 0x1264034800900fe 0x16c441a899d0586 0x20ac0de83a70b5e 0x209c2838073189e))) (q (q (w 0xfc40af882d06de 0x180404a88230ade 0x2ce42ce85730a52 0x3d2011c031010a) (w 0x209c1d388350a9a 0x1a641282250c02 0x8d42c981ab0285 0x5ec35080f705c2)) (q (w 0x20b41b788270c2a 0x254411856f07e2 0x2ce42b985290c02 0x20840348837010a) (w 0x1a60af80310046 0x132c5fc84511069 0x313c41580690936 0x15cc01880231042)))) (q (q (q (w 0x57c413808507e2 0xc6231882c8047 0x20a42bc88270452 0x1e1453b40698046) (w 0x11a44158463105a 0x1ce04280231052 0x1964086863505d9 0x27542c48b93076e)) (q (w 0x10bc14c832f0d82 0x1cc48f88cb166a 0x208420784990152 0x20b429486010e6a) (w 0x15e45d8882508c6 0x1a441a88270c2a 0x8c41484691056 0x26bc3bb4073810a))) (q (q (w 0x118c4168073151a 0x8c41484691056 0x20d44138c29010a 0x8c414803100d2) (w 0x8e30f802311f2 0x21401187171059 0x11a41cf882a8063 0x25441180230416)) (q (w 0xc64168031010a 0x118c2ce89071051 0xc404a88231672 0x214011813705e2) (w 0xc609b892c8047 0x28e2034c69313e5 0x16945d6407388c6 0x16bc28189c480ff)))))) (q (q (q (q (q (w 0x11a422e887c810b 0x21ec2318888812b 0xa6c6654095812a 0x3de14d875e819b) (w 0x332a086c201074d 0x100c29141298546 0x57e2c58bc68287 0x20920bdc1690fb5)) (q (w 0x9a44124193859e 0x187c18789308357 0x7961498cb8837b 0x12aa114c69b1455) (w 0x4c40d842358b3e 0xd2c1e841b18942 0x9260938a088483 0x92e3ff811911bd))) (q (q (w 0x44c42a83b91299 0x14441d081bb060e 0x115445b8a4b0a26 0x1fac46584990c6e) (w 0x23a417f87f31252 0x96627486250fd2 0xf0a134c9371049 0x23a446b426b89d2)) (q (w 0xbcc3fa87e90e5a 0x31e063882484db 0x2092137c2ab0d69 0x178454242318462) (w 0x169c55585cc851f 0xa5e5bb83988527 0xe02156c1311081 0x1c0a165c3a307da)))) (q (q (q (w 0xb6441241d583aa 0x93e1278824859f 0x2092129c2531049 0xb34412425184a2) (w 0x95612a8824859b 0x2092126c24d1049 0x30c41242d98c1e 0xb8630588248187)) (q (w 0x2092176c6111049 0x554412426784ce 0x8be117882482ab 0x2092163c2c71049) (w 0x56c412415782ae 0x5760ae882482b7 0x2092138c23704e1 0x8dc05142dd85ba))) (q (q (w 0x3a607488248147 0x2092190ca671049 0x2b4c412432394d6 0xe7e48888248657) (w 0x20921d0c9351049 0x2fe441243ab884a 0x9601288248763 0x2092110c2211049)) (q (w 0x8dc63043b58bbe 0xf1632188248787 0x20921c5c2370715 0x1ebc41243d187f6) (w 0xfee29b882487b3 0xa1a205c7911049 0x8dc3614287846e 0x2f611b80bc8843))))) (q (q (q (q (w 0x2092083c237020d 0x253c41244259246 0x11465108824889f 0x209216dc2db1049) (w 0x7044124453966e 0x115624888248383 0x71a240ca3b1049 0x132441241c7846e)) (q (w 0x86e10d8824846f 0x209221ec43d1049 0x82441240c18182 0x223c011888c8413) (w 0x15b4106862a890b 0xcf6294833c891f 0x124627b84ef178d 0x1c2a255ca6f1505))) (q (q (w 0x132635c82fb0602 0x132e05b814d12a9 0x1fac05b89ab0485 0x14c2121c7f50e42) (w 0xdfc2f181610872 0xcbc0a485890b9a 0x1fb41fa84c5031a 0x83402c8a69091e)) (q (w 0x1c042b5836f0c3e 0x1f5c3f987630fea 0x1660bf8b190fe2 0x8360c68a3106fd) (w 0x32da21cc5d70a85 0x171c65882791556 0x1fac465808314f6 0x2a6c3cb87f10fae)))) (q (q (q (w 0x188c66687e911d2 0x290c346448f8c6e 0x20ca268c6190d22 0xd444b44f988d6) (w 0x8bc2fe4537890a 0xb1c12a454b8c9a 0xc8c29942c7845e 0x73c02a86b88a9b)) (q (w 0x163464a8d468ae7 0x15ee158865c8af3 0x1ed412e85d9151d 0x5a43fa87e90e5a) (w 0xb9c1c385268b2f 0xe1e3f485970f6a 0x115a2dbc1311361 0x247c079451b8a36))) (q (q (w 0x4744f340f392c2 0x444089825e823b 0x59c06b82608223 0x89408e82608227) (w 0x16ee2ff890c823b 0x16fe11282a915e1 0x13022e0c1310a2d 0x158c2cf816905e6)) (q (w 0x144448a8a988983 0x5a43c98c7c8b97 0x75c0ed8a728bbb 0x2f5431d8cf483af) (w 0x75c2e641db9496 0x25d22e6c56d03f2 0x9ac3124337866e 0xffe0fc83fe84d7))))))) (q (q (q (q (w 0x17da1b0c3610711 0x138c47d43898912 0x1ed44d484468bbf 0x137c2d083530ce2) (w 0x137e01b86ba888f 0xbfa09fc3f3027d 0x131c57c43f389d2 0xbc406d85be898f)) (q (w 0x1a630980688b7f 0x81c11e81b90b8d 0x6ec18b41b9854e 0x15ea103c2070b8e) (w 0xb04582457b894e 0x7d61f881f48bc7 0xd6a2fbc3e70b89 0x30fc67046038eaa))) (q (q (w 0x23a43da859f0526 0xa4e3f887d70fd2 0xe42305c9db0fc1 0x237a307c4ef09ee) (w 0x2a62308c9e70076 0x18563f488e90b3e 0x18ae31187d30fd5 0x180a316c0a904a9)) (q (w 0xfc438846038e1e 0x333c09f805a8c87 0x1f0c358876b0d9a 0x20ec336405b815e) (w 0x130c34a84730d8a 0xde401b805a827f 0xfc437e8975092e 0x12c44778a08806f)))) (q (q (w 0x4aa02dc489097e 0x237c30882a101a2 0x4ae18282d5128a 0x19ec1cc84d70f05) (w 0x19b431a86470b26 0xb440a386a30742 0x10c42ed81128cb7 0x4ac32d848900b6)) (q (w 0xc1430384c51036 0x23a43b187d71052 0x1fc439687010e42 0x189c3fa87e90fe6) (w 0x187c411845f0ada 0xb7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,3320765255824324280364),(16,515044718053547161499015979150),(17,2040039),(18,73751411801016595033145396),(20,139102516093015),(21,116561655931021),(22,7464199112387480576967483427454992),(23,73753035303672658330419349),(24,572010484359241776),(26,16979255381),(27,263428731653581715359789952663929820580319933327646724),(28,572010483352567861),(31,1013427578131259513),(34,126455515504777),(37,6494006103054195196039),(39,1035941177416278183),(42,89464347903039054343880711),(44,1107952033685905425),(45,462826060411917541650058082350127219187732),(48,70126220870269782511984775),(52,9408979025203170099420),(56,8301958159064376705157),(57,139104932757705),(63,38386973864497126689980448),(65,4686036011203349512252),(66,77380661434359820211380431),(68,900799095143538729),(70,4686035998007800537108),(74,136894969708616),(76,123703179010133),(77,140196054564916),(78,6936696433976968110220),(79,102266997989525),(81,12013756469),(83,76473634987712128990503090),(85,4464580473187863863315),(88,11437260573068826427396),(92,83419017873729301931794436),(94,139103723774005),(95,117108525670534),(96,9002970478055991173172),(97,86321663090740),(98,9445881510652964102334),(99,117108525670452),(100,9076798001593164415059),(101,126457259958377),(102,2068966730215651793863039443591174),(105,14648255077280830267396),(106,15975173135897138208809),(110,16711852128),(113,1477220814515675153),(115,130857387614409),(116,139100905914420),(117,75566055071188231870718099),(118,121508518387858),(120,572013784035156041),(121,15384998935372755279892),(122,16710811732),(123,19647332230744382502076436),(125,4464580491329805754397),(126,3099179117818564100100),(128,123709890871453),(131,5111711971772292256281481385705525),(134,77078356151939223887921345),(136,170427658018843),(137,170427658084359),(142,170427859386395),(143,8322211925),(146,792308828851619089899925651488),(147,27203967239144242988359686),(148,2535553758662547331754168758362118),(153,66527433334801),(156,272378244293090789647089795104),(159,9408979018055069393053),(161,77379554490089513793355921),(170,92919806599220),(171,11342749748),(173,11611185204),(174,11074052148),(175,38388006949724746326466604),(181,224854490431537),(189,1333122118912909348),(190,9445881518899636953303),(200,37781182604447477131264004),(201,106115556941876),(202,175928370536496),(210,37479061866046405432672284),(213,136902151184436),(216,563016480385064989),(218,210467337800197687965095346180),(220,911216960260902315087240773677),(222,136902151184424),(224,86321663098932),(227,623993416772075996859885322293),(231,2140020493476518051844),(232,1040471),(233,767553956336851874659996680196),(234,1052342729202156314309305950246),(235,544996584786927663),(236,945894393560854487196821340198),(237,567611759665958857512346472746228755243012),(238,13577299091390355341329),(239,1860056472005361705),(240,136352864993385),(241,633901773675207332047424520352),(242,38388006922706997926920272),(243,13577299087540454031401),(245,544971293066600480),(248,572013783833649193),(250,13577348634285529899081),(251,12101501001654193168401),(253,4612122913775093719068),(255,11806208965891655467037),(256,139103053717710),(258,12544168821175697440773),(259,111232981816206196163985453),(260,77380661164109752943386676),(262,3657725147760045242221036917539506038908461064),(263,13577290084189959888913),(264,210015244632123),(266,106115355779217),(269,77378373754327766762922036),(271,1153060607928680605),(272,140204712665140),(276,77078208348279411769082001),(279,12550823988),(280,12013690932),(282,572013784035098656),(283,9335020892328060756020),(285,1396163716596441095),(288,1022571721710216170903888797710),(289,1697903792789823493),(290,517280375533267470266346813816649917022214),(291,63140905975317195086882775011676340270),(292,6896247073412763693256891206901766),(293,58492319661126355583067184031521480737),(294,846777896022474804),(295,9002857885867223318580),(296,9002857885867223187508),(297,9002839868169239298100),(298,9002857882567748780084),(299,16711852104),(300,572025880273756245),(301,124825649627337670324174911),(306,540485287437566017),(307,106115288604724),(308,101709120962600),(309,69827109331009),(310,1697926885889548310),(311,4612100396326712680468),(312,136352328261685),(313,136351858360373),(317,170428396429334),(318,9408979025751449460929),(319,633902378470275654319527960798),(320,1711436585126035507),(321,9408979022452780179613),(322,1878070867628875802),(323,7084410015748688412725),(324,119861063303365),(325,37783396443450691880722449),(326,12544222866021097578525),(327,138004548583588),(329,13909417045911195484207),(330,1139538264241840292),(331,9445872497405925638332),(338,1711436584052023325),(342,954848889419759649),(348,1711436584051908637),(349,7707625167041847724932197085708316),(351,37478951172067865758367772),(352,126039076547078578135113781),(353,106115557081245),(354,572023680042082326),(355,9002853371271070253108),(356,9408979014756534509774),(357,940933566386332923277360046088),(358,106115557072948),(359,103915459944500),(360,139101174472756),(362,1387155418501259293),(364,2007092),(365,1139508573870653492),(366,139100905775156),(367,139103053660317),(368,16980549684),(369,4612122911576070422557),(370,1135012671898640540),(374,16443416628),(379,1153060607593504956),(382,12618969110135473250311),(383,210015244501051),(388,9445881510652964200638),(389,85771571437601),(392,1148538315932745878),(393,126035128804232467466305562),(394,563017580701925422),(400,1022420481855488052),(401,1022418281489924148),(402,1148557007496159260),(405,8117535783463230349364),(411,6653432566578855182147646289674244),(414,1099005316161634437),(416,4095641104608263618604),(417,990910129816895621),(423,1540282755446284295),(429,6653437518339196800118881595760708),(430,9408884439714182586569),(432,70126220870269782511911047),(435,38387859353240412939878429),(437,38387490355314592085155893),(440,66526963753045),(441,14906410399176365350944),(442,1139523419156750481),(445,572025878663102544),(449,15385147558008749203492),(451,933484170282471397431785865257),(452,1022434226556010589),(453,85767611654165),(454,544992733879042080),(455,571992890361094164),(456,224306412503116),(462,1062190941566178007024063127581),(463,1148557007965921332),(464,9445872513898734166068),(465,1711436586065436741),(466,5313207285964377653280),(467,9408979022453518598337),(469,1153060607123234868),(471,554659404659050867546205044872),(472,1148554809747972148),(474,1112492474402897972),(476,15385147559110341468186),(477,1148557008301424797),(479,9408979005402094501921),(481,864795044049289269),(482,77380661434346623454306356),(484,99136012854002302860206148),(485,1860056470931497033),(486,9371648620262064889941),(487,139103322153081),(488,9335065917327406268468),(489,119860794851527),(491,16711868512),(492,1139527816062410804),(493,1139538264241840329),(494,9445881522749001294014),(495,572025880273862760),(505,210015244525627),(508,139096341798996),(509,1044959371853865012),(511,13577272069241694445609),(512,11363757328498919055401),(514,53175366974505505301794327769575997446),(515,8523538517),(516,123159329702032),(517,9445872497404247613492),(525,6247281770849392185832137310748678),(526,990909029499961491),(528,139095066730549),(529,37783396443447943907213332),(530,1067465274826399796),(539,9335151503314123161757),(540,13208364209916567248934),(541,6287762396230233434063541922578436),(542,8560248620288304250932),(547,15237479035876695269455),(551,959370087072161844),(552,8560307180824805031988),(553,117107988676660),(554,846777894948618292),(566,1585320400316006429),(568,123159531028601),(569,1148557009174143191),(571,4612077878329112797237),(572,841897153210738620199806238789),(573,66524815941664),(574,1720444883154100286),(575,13577299091387939422253),(576,1139534963693428788),(577,56826376431345253139759244),(578,116556286443604),(583,4686036011203483762792),(584,572009384579162156),(591,37480131907821365579317276),(593,14021056788617746817097),(597,20771641875603716322531416846541127721),(598,9298113844446847803421),(601,96717386334426158434877469),(602,1396185707030372393),(603,1387155418836803613),(605,12101528030949210136644),(608,572024229798092841),(610,7464738912279247260951529746931729),(611,64382863906313925882445969),(612,283750966988161028),(613,544982287713116165),(614,9408884439714182652111),(616,631424382218050680967256342718),(617,1135030266232430748),(618,4464580493531446640672),(620,1540284404982276118),(623,1842011281465352196),(629,14906410433261427138592),(634,69825901289545),(636,15101141112),(639,140202833862860),(642,93702598165043754723098630),(646,6247291675879978268150239059918854),(653,77682560721752317327098006),(659,13208364209916567142441),(661,8154005873315648503840),(664,129757942939812),(666,175926222856224),(667,9335088446873300566118),(670,11438305440071300743187),(672,14093884496541143916583),(675,13208337187766832455727),(676,1076488417469587590),(677,77078097897519442973646900),(678,73753035168549273930465332),(679,42374213577181429352227435052864430230),(682,1153060609606656157),(684,63145226128560959319472702295252516908),(697,67298171137367640167806294498958524420),(700,37782953514402599168942084),(701,14020088513048594620445),(706,188022797295698),(707,218258896773124),(711,980559736975304085178721714217),(712,4575283464424686731308),(715,13909313462567795408937),(725,1052357243690982083009507115055),(730,812186592599899358982828531782),(731,1585336894333091869),(733,1148557009912299708),(735,391848905266167837),(736,1585320401323032605),(740,980563370873363775201135149088),(741,4685968444013859799120),(742,13577348617789164085289),(750,38387453524891682654822441),(751,1860043277463117865),(753,70122309768655806451425333),(755,107764153352301),(757,3800421132487279058966),(758,1769950391912742956),(759,59489890207579535826670932936966340624),(763,13577299093589848612937),(764,13422952529),(769,54500457450347302581139396755766976580),(770,9445881522746920919233),(773,96718530149646271223537696),(775,224308895670348),(776,170428463489031),(778,207266465505377),(789,4612231011162609066013),(790,9002857882567747993621),(791,37782031208728509599186972),(792,37782510954693660795731988),(800,631423777755140872551546732710),(801,4575211414528773922844),(808,14020088505352482988085),(817,871606505301550601014392127517),(819,1315075283132653589),(822,1153060608667254972),(824,3383639),(826,99135754514013029111234565),(831,10921017483819036778504),(836,762596756087309065124738998278),(838,1153061708313116862),(839,1044959372659728548),(847,6652853202781566289913570828369926),(854,2804229396311381688324),(855,213856219611140),(856,216055242866692),(857,218254266122244),(859,170437187919925),(860,222652312633348),(861,224851335888900),(863,15385147558008749203476),(866,1148557008301646014),(867,762659318182941565120581632004),(868,1657384043480211504),(869,1144024264971591785),(871,3350793),(872,3547409),(873,1387177409069359124),(874,213858904293420),(875,216057927548972),(876,3099179116718851145732),(877,3252501),(878,3350805),(879,2656412220204165152772),(880,139103322218702),(881,161079661477892),(884,3219749),(885,3252517),(886,27203967239142594794635270),(887,3350821),(889,3252519),(890,30829305680793252013326340),(891,15089896044747857125382),(892,66526963753025),(893,3449129),(895,3320765255824928448516),(896,3547433),(898,124826092151012864009969687),(899,217707194990636),(900,12986944723789791436832),(901,222105241501740),(902,224854020571180),(903,216060075294796),(905,626472622282292606750177099964),(906,7896071221203576725568),(908,170434436153382),(909,77077323035185856701276317),(910,13422764137),(912,3547445),(913,136901614182452),(915,3137847),(918,3547447),(919,222657145061452),(920,572010483352510493),(923,12987079838376621506589),(924,3350845),(925,4464575988282216226838),(931,3547457),(932,3252549),(934,3252551),(936,15975348769684663377956),(939,26643054691),(940,3800466180030908145696),(941,1387177410411536413),(943,19647332235247982129446932),(944,3481929),(945,3514697),(946,13209264929842041069615),(947,126035018123768025208995866),(948,3318109),(949,217709342736460),(950,27381252195),(951,27112816739),(952,1878068121400131634),(953,1896082519909613618),(954,7464194160628172102779461423284268),(956,15384967400829044949012),(959,4612068869479718101021),(964,12101501001654193168391),(965,229707773003489284),(966,563016478237302820),(967,170430141284371),(970,4686036011203081019477),(972,6896328775943940990410314177626116),(974,762589200042650530362150666244),(979,127008023060646),(980,77380661434359820144066734),(982,170430141308978),(984,12101532537847171063878),(985,544988887534608449),(986,3383655),(990,15237582619218283118654),(993,1787975784867209222),(994,4575283472122610548780),(995,13208364209916567166983),(997,544992733543440404),(998,1531274456545263635),(1002,9445872513898600054941),(1003,3481969),(1004,66526292484149),(1007,1860053722890649650),(1008,4464580475937247166496),(1009,1531274456545533971),(1010,4612149942521160179785),(1011,206716307038249),(1015,222657480679500),(1019,309513120482948917892873568300),(1020,9445881510652762874046),(1021,15386422093198788280370),(1022,10469777441),(1023,106389936706580898820784191),(1024,309514329740872988338164072470),(1025,37783396443444093938540564),(1026,762659317740206193254135398404),(1028,1585320401323032655),(1030,207266465685601),(1031,68626588210671336022206808027711397910),(1038,4686017987458655567934),(1039,116558702747783),(1052,74357129229057803179671686),(1054,4612231013362102345748),(1057,8301998720048258031644),(1060,16711950408),(1063,1139537163924217958),(1064,14020088513048997437500),(1065,15054128484548317192224),(1068,13577290084191100542993),(1069,8707908162163903733966),(1070,12986944727639021772873),(1071,1540298698364862486),(1072,7464233776522854812820152871403564),(1073,15436030057),(1074,38085258954455229361668140),(1076,127007888842916),(1077,139654620708951),(1083,136351857418281),(1090,6288309625574591352972000750649364),(1096,140202699579596),(1101,9298258019017209553092),(1103,85768417058849),(1110,1148555909729673388),(1112,206721608785961),(1113,12618036868861838114889),(1114,1148557008704381135),(1116,210015244755038),(1117,17046364245),(1118,114860497212369227316109380),(1119,140200686117036),(1122,13909313462567795212310),(1123,3383607),(1124,210015244755041),(1125,3416445),(1126,37782916796576829731733536),(1128,1720444884832018494),(1129,1153061708313116883),(1130,66498963579883003948712076),(1132,1720545490481430550),(1133,1144000075715584033),(1135,170428463489046),(1136,170430141284405),(1137,1148557009912430812),(1138,14942268071505056833607),(1139,188022797295635),(1140,3383679),(1141,169335864860725),(1142,31435871731112847163596822),(1145,13577366632189015728169),(1146,77380661434358719827263676),(1147,544992735825420358),(1148,8053751880),(1150,30829932951159301686484998),(1151,8053850184),(1152,12987070831176427577376),(1153,572025880273805374),(1154,1396172512890789910),(1156,563000535318634528),(1157,4464580491881843507222),(1159,238048294379556),(1163,38387896242242555669512224),(1166,3136320334185749331972),(1167,3416405),(1168,1459212464192790532),(1170,544988887400448032),(1171,463918595274326057),(1172,3514721),(1173,1445708812874547232),(1175,1153058410314866857),(1181,193520556802065),(1182,170427859386390),(1184,2629943),(1185,13577375654783446548521),(1186,169328347742228),(1187,500954135271504628011421937738106657964064),(1189,572023679639691296),(1190,3320765255823988736044),(1192,3088693),(1193,108210298305266003730644999),(1194,66524010545172),(1195,68626588210661664615649895393501167638),(1196,1148557008704118973),(1197,126457259827241),(1198,12618969118932506058817),(1199,1441256888481480736),(1201,1540353673946251286),(1203,29319845709414273399390228),(1204,572017632325673008),(1205,3514709),(1207,138544975421525),(1210,12101532540045925842952),(1211,257520848017045989605989679112),(1212,1148557007630491841),(1213,6896326303388851185985661870243860),(1214,544992184458616854),(1215,1720444883154198590),(1216,9335052421375286984858),(1217,762644817235097913190701768754),(1218,1531270607113969684),(1219,1148557008301629628),(1220,567521729212481564),(1221,631423777459952426178917548204),(1222,1711471770773463132),(1223,572025880273846364),(1224,1441187618913329184),(1225,140204578291884),(1226,3800466176182281740329),(1227,54504960150234700186564868084101873670),(1228,12986944719391476154397),(1229,12987079838376689000521),(1231,1396185707835703334),(1233,1837521980522930254),(1234,138554371514557),(1238,544992736026566716),(1241,3449175),(1243,38387896242240905932324934),(1244,6896247073412763711272389227724806),(1246,3449161),(1248,31435650392701960785756168),(1249,109960826789897),(1250,9445881522749001547998),(1252,990909029500035219),(1253,12544348973407935283220),(1254,1044959372659425413),(1255,95668719894569),(1257,3320792278522472734724),(1258,9298258019017209512132),(1259,29319956358351318570876972),(1260,13614165527149926465572),(1262,15385147574503101579341),(1263,1589839394113216572),(1264,990910129817288852),(1265,76473634987712128386293907),(1266,169328817643556),(1267,170428463489062),(1269,12101501001654193168392),(1270,1387177408666705940),(1271,12101532540045925859396),(1272,108210298332288151586324518),(1273,77380661434359821083853020),(1274,31132238211055851418157078),(1275,436899747228983361),(1276,1711436584052219964),(1277,15385147558010427047996),(1278,33249445004549917436936224),(1279,32644834489262066062721056),(1280,9003056067342383816868),(1281,1585320400450560032),(1282,170430141308966),(1284,102762089251001896586608646),(1286,9445881522749001547966),(1288,563016480049291317),(1289,10921224649951651635236),(1290,1860034479557951510),(1291,213859374194732),(1292,1878069772278399068),(1295,12544348973408069525572),(1298,170428664815654),(1299,1711436586065240109),(1300,31133418946815949248544841),(1301,77380661164111953577377937),(1302,16980295765),(1303,12544348966810663755796),(1306,66497856833787026402869393),(1307,77077544414117043620905126),(1308,16980295892),(1310,224306882363473),(1312,66527366406229),(1315,767560303418801812444239069206),(1317,563017031751532604),(1318,4612077878327770497053),(1319,584371778990724007074964283556),(1320,9224480049370997866674),(1321,7139717694815128776633433838682144),(1322,4464580491881843671062),(1323,9408979023552627589277),(1324,9076843046387410083975),(1325,572025880273813598),(1326,1035937873579024425),(1327,762589200042668544762002423814),(1328,1035944471051493460),(1329,7261734061884462672133291944763462),(1330,12986944728737727979552),(1334,7261870235288784176543076104953894),(1336,2804229396311583113222),(1337,544992733677658150),(1338,7748506940007408914998317124788318),(1339,188022998622293),(1340,9664077865),(1341,13909417055807135875151),(1342,37782953658532082171240506),(1343,8486515701484524347494),(1344,544971293200875552),(1347,1585320401255964704),(1348,1585320401255530525),(1349,954848891298914397),(1351,13208337187768711561257),(1352,77380661434351023514378446),(1353,1148540514956067020),(1356,210015244632161),(1360,1585320401323008032),(1361,13577375654783514107984),(1362,544759510679549847462585974924),(1363,1711436584052031547),(1364,9408965508355497582782),(1367,9408979022453853921468),(1372,1860055372158091323),(1373,1711436584052072507),(1375,886471457437845056170932953120),(1376,170437120507942),(1378,1720444882952659003),(1381,115465402853036562720612384),(1383,1441220604597854240),(1384,10920940888539839766533),(1388,69277554573364),(1389,257511175503540295367743766536),(1390,13577299091390355546160),(1392,1531292598890307652),(1393,9445881522748867059900),(1394,59485062437019035034702612248821547012),(1396,1824027674583752780),(1397,7464832944337719897384996473012270),(1398,9076798001593969074199),(1405,871608923411475773052359835680),(1406,1396172513696170031),(1408,544988887534764064),(1409,1585320400517718048),(1411,544986138151632964),(1412,170437120811061),(1413,4464580493531580956704),(1415,1585320401457348681),(1416,38388006945228844958449744),(1418,544988887534608416),(1419,66526292647977),(1420,25233924169),(1421,1612345298024783945),(1422,1720444883556876350),(1423,33249297399069380650074144),(1426,19647295310230786880356356),(1430,77380587633871626173907101),(1433,1148557007496159389),(1442,544992733677658134),(1443,67628085788694),(1446,169328817643540),(1447,10403111046),(1462,1612345848116297775),(1464,2398360480550706520068),(1468,1153060607928934588),(1469,544992735355453493),(1470,1396172513696194601),(1472,1878068121400131637),(1474,1720444883556876353),(1479,206716306792489),(1480,69827377963111),(1482,4612176960270029504558),(1485,9408852908469007302810),(1486,1396185707835703318),(1489,138554371571901),(1490,1441187619047702569),(1491,13577299091389214629929),(1495,170434436251698),(1501,11806479192865823432736),(1502,1860038328989302806),(1503,8301958157414907936913),(1506,1837528577726980174),(1507,4685878361574743728172),(1509,940933566386332923277360046150),(1510,1842018980395655174),(1513,6287762396230122753600748932710404),(1514,15385147558008279416877),(1515,16040902799),(1523,61151627840759842286248788334012276753),(1527,9261373532570748764310),(1528,631423777755100336306609701014),(1529,9408961008055076266168),(1530,14093884498193163231319),(1531,14093884498193632993367),(1535,12987070831177568526409),(1537,25233924137),(1539,1585320400853245984),(1541,37782363340203724858834988),(1546,9445881518899099844731),(1547,1004369243867258912),(1548,9408979023553500029150),(1549,170428396429350),(1551,4464580494630958309396),(1552,12618036865013211799574),(1555,170430141087763),(1557,1918587496001439842308),(1558,732948758678933967724783665156),(1559,1747425245675167748),(1564,37479061866046405432614940),(1565,6896328783197754171522873055936518),(1566,9408852905719624155286),(1567,1657381842846081063),(1569,911161349673200055890911805516),(1575,16711852118),(1576,14295171158),(1586,74357498236005668642668679),(1588,4464607518978239438870),(1589,1918587497101152796676),(1590,1783478785128718412),(1592,12987070831177568526401),(1593,9076870068535266394151),(1598,1396172513494868009),(1600,1720444885033345086),(1607,1697926884815781926),(1608,1396168115448234017),(1609,1842007985816510510),(1611,1711436585126027349),(1619,1387177408666705956),(1620,14093884496543895789647),(1621,1720444884026400827),(1622,1787951594671849476),(1625,1711436585125765173),(1628,1720444885033345118),(1629,1441187619047702573),(1630,1441220604597878829),(1632,1657385142991847469),(1637,30829748429675369062522886),(1638,13909408048608015351885),(1640,62642404904655235852395224682708975660),(1643,1139540463197888669),(1651,1585320401457250333),(1657,227055460081702),(1663,12544200348022356475909),(1664,13577272056596035665965),(1667,1657381843852976176),(1674,1711436585125814331),(1675,1720444884832075841),(1679,222104771739692),(1680,11806335077677747380245),(1682,7464827991972952164004957038108713),(1684,1860040527677202491),(1685,106111328813108),(1686,10920940892388331790341),(1687,1657384043480211527),(1695,1639378441399410732),(1698,812120100794327292644841283621),(1701,7464832944337719897384996607475753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c1d683d308ad 0x19b429185e90be6 0x176c21884890742 0x1a8c131825d019e) (w 0x15c402a412b85a2 0x189c4a8894480ab 0x28b4232882a875b 0x218c5a243d388be)) (q (w 0x119c1e788328bd3 0x20841c5805a879f 0x115a02dc5e5086e 0x31f4418861d06c6) (w 0xc1446f80cf00b6 0xf3c51c84fb1056 0x1fac48f87f50e5a 0x16e30f82731046))) (q (q (w 0x1a8c02d8605106d 0x181202dc3cf1472 0x9ce1e78a390d46 0x282424984a51299) (w 0x1b54373814f0002 0xb541d682a10566 0x1fd439088210716 0xace31387eb123e)) (q (w 0x148c2c483e31545 0xacc261814519ae 0xef411286a30b56 0x1fd43968a3909f6) (w 0x1fc43eb87e90f6a 0x9cc41b805b02fe 0x20a41e7882b0c4e 0xc1c159443787a6)))) (q (q (q (w 0x16cc0b0821f04ba 0x14a42bb85510aae 0x1fd439683bd044a 0x18741b1817f0c4e) (w 0x9cc41b84371062 0x20a4351862700b6 0xf3c51c882b07a6 0x16e1e988290ad6)) (q (w 0x28e410fc4611065 0x220a02dc05b079e 0xf4c41442739092 0x20cc183c56b0567) (w 0x119c51c443788c2 0x2292252c4370927 0x129444c8561017a 0x2f618384370566))) (q (q (w 0x2082159c38b1055 0xc1e14c82d705aa 0x20ac18386a316f1 0xf3c31387f50e42) (w 0x12c417b4437817a 0x20ac18384370732 0x1fd4390805b0d46 0x87c05e83cf0c4e)) (q (w 0x21aa02dc3cf1472 0x261c416802908ce 0x1164415805b05a2 0x131440d40bd9056) (w 0x1f5c17bc2e11052 0x1fcc3f887010ec6 0x102a183c6270fea 0x16c35183d10a3e))))) (q (q (q (q (w 0xf462ce83e0879f 0xe4c010807d0359 0x56c52784808043 0x17c432482150042) (w 0xf8617082d10cd2 0x20da205c5730e15 0x10de3518605060a 0x176c0b384ef1371)) (q (w 0x120612f826311b2 0x39431e84ef0ecd 0x2084359858f0822 0x1fd4396848101ae) (w 0x1fa447487eb123e 0x15c431387f10fae 0xf3c4118837086e 0x18141de8489043e))) (q (q (w 0x68c35180bd0986 0x1560b380548347 0x16c50481670255 0x1cb428c851f0912) (w 0x189c3f5891f0fea 0xf3c4118571017a 0x80c411412b843e 0x2b44104437879e)) (q (w 0x82240c0051412 0xf8413b8595042a 0x63c0c489c3039e 0x1b9c02a86ae8043) (w 0x1a8c0d1802102a2 0x1c0428e851f084e 0x1fac48f84810fea 0xf3c41185710c4e)))) (q (q (q (w 0x87c24484c3077a 0x8605e83d300b6 0x1d402980931385 0xb6c0a4815d0316) (w 0xb8412e822304aa 0x1db4064877080a7 0x1aec31f83630c3a 0x59c0e7878b1062)) (q (w 0x2a441b805302d2 0xb9c09580b1019e 0x840f984370652 0x147428c851f097e) (w 0x1cb435182d10c0a 0x247c24087f50e02 0x208c2b886270fd6 0x122426183bd079e))) (q (q (w 0x2f41e9805b043e 0x282405988208043 0x130c24480210002 0x189c3f5891f077a) (w 0xf3c4118571017a 0xe641e98829043e 0xc1a010c4bf0962 0xb4414b4053828e)) (q (w 0x16c01083a10c8e 0xf4c02940558d46 0xf3c411805b08c2 0xff417b4053843e) (w 0x11841e980530a46 0x1c04351805b0042 0x1f5c3f987630fea 0x208c2b886270fe2)))))) (q (q (q (q (q (w 0x15427d821f079e 0x1f5c04485ce80ab 0x148c3f883e307fa 0x78402984fb0c4e) (w 0x162402a85930732 0x841d0866d0c8e 0x11841e78823043e 0x16c16883d30d46)) (q (w 0x8451680bc8043 0x1bc417785ec8043 0x1404b850511be 0xba42054005844a) (w 0xd34293405385de 0x16e112840480ab 0x19aa03ac12f0b7d 0x22632287a90786))) (q (q (w 0x279a05ec2fb11c1 0xc0c46388e90a82 0x20d415589908193 0x23a40ec412b904e) (w 0x20a20a8c59f0f6a 0xf9c417818b88be 0x7f4386894d147a 0x68e1a085c70b8a)) (q (w 0x275a0ecc63910a1 0x137a0f0ca531406 0xa5e1c083790026 0x77640d8a7903b9) (w 0x20f216dc49b1041 0x2dc441342f78932 0xa64169824313ca 0xb4e3fa8721035e)))) (q (q (q (w 0x31aa183c1d1106d 0x10cc217803b1a42 0x345c2ea85d3133e 0x1cb43a382f304da) (w 0x23a43f5891f0fea 0x12b442543a18fd2 0x28643f543c39516 0xf3e58386250ba6)) (q (w 0xf4e48f88cb1179 0x133a0abc1571045 0x83a1c9c393072e 0x67c411420f87ea) (w 0xf860c9824c833f 0xb441cf83b7155d 0x126c41f439f85c2 0x287c08f43f590f6))) (q (q (w 0xae415281b4886f 0x1206271888a836b 0x208c309869b125d 0x8c27a889c894b) (w 0x12c62c08822895b 0x12fe15b84a10cbd 0x20720cec19d1045 0x110c34f44df860a)) (q (w 0x1d2c49e83e71242 0x10ec35781910b9a 0x1f5c3f98763029a 0x1fd4396823b0fe2) (w 0x105420b8225171e 0x23941be41918546 0x1c2c02b801d0596 0x6444a287510db2))))) (q (q (q (q (w 0x105c20a841b0546 0x1fac46585710ba6 0x1cb411d87f30ec6 0x2e3c3fa87210802) (w 0x18e43974191844a 0x1db41a483ed0ee2 0x740b4837d0702 0x352a1bec05715a2)) (q (w 0x18e4329872f07da 0x30841e387fb0c6e 0x1acc2c388e70896 0x1c2c38687cf06fa) (w 0x1d444f28ca70e0e 0x1fac3808571128a 0x1fcc3b187e90ce2 0x1cb411d87f10fae))) (q (q (w 0x2e3c3fa87210802 0x1274588437d844a 0x6c07e43818b16 0x1b404e848281fb) (w 0x43a04ec1a9059e 0x4bc41042cf8382 0x106e09b882e882f 0x11fa221c89f105d)) (q (w 0x1374348894d0b3a 0x24a43eb851309ae 0x1fcc3f883e907de 0x2c0a225c62909aa) (w 0xa9c649894d147a 0xbb4060447f826e 0x1ce23480728183 0x5f2241c84f0a6d)))) (q (q (q (w 0x1864042417d8c36 0x1a62ff8068810b 0x9f227ac631023d 0x158c1ff427d8c8a) (w 0x13ee16c854c87ff 0x13421b3c12f06cd 0x18642a744d18046 0x10ee0a6843a8a0b)) (q (w 0x208a10bc2171045 0x84c41142198432 0x87610e88228427 0x208a28cc5771045) (w 0x15f4411451d8b06 0x99e13388228a3f 0x208a033c0671045 0x18c411405f80be))) (q (q (w 0x5560aa882280c7 0x208a0b9c1731045 0x5dc411417582ea 0x54e0a9882282ef) (w 0x208a0acc1591045 0x1c8c411406580ca 0x6660cc88228a6f 0x208a0cbc1971045)) (q (w 0x5fc13a419b8336 0x9d60068aa482ff 0x150616c81570a65 0xa642a6c90f0fe9) (w 0xb5c596454f8c4e 0x8c41845518c8e 0x15ce24c86508aaf 0x82c63e89410329))))))) (q (q (q (q (q (q (w 0x162c19a457785e2 0x15f62c98712866b 0x23a2c0c5a10bed 0x1a2a020c0930082) (w 0xf82047c68d115a 0x160e0ab83e1818e 0xc1e34e83071059 0x20d22d5c2a30489)) (q (w 0x199c11f43f987f2 0x1b5c1518227194e 0xa9c65d423f8dd2 0x16ce05b86f4854f) (w 0x1960328063001d 0x16742ec8ac11551 0x231c3da8527151e 0x5644e645bf82d2))) (q (q (w 0x2c922e6c5190a52 0x55c12945e581a2 0x12c431942538462 0x17de2c0876a8bdb) (w 0x6b2302c3ed0f89 0x1e3c20246318426 0xbbc11280d50c22 0x1016390872d0e8e)) (q (w 0x7600f801d1289 0x10ea1bec19106f9 0x1cb44aa8b4d0546 0x18ce31287f50e42) (w 0x18e647988650b89 0x13240a68ad10759 0x8940b48c7d0802 0x1fd439087010e5a)))) (q (q (q (w 0x132606880d70c4e 0x4322a6c54d0c4d 0x18b2086c609010a 0x55c0748a09078a) (w 0x122418784b70f8e 0x27c21e2c60713e6 0x1ed43fa872d02d2 0x84436462d8fd2)) (q (w 0x16c410b81ac8c7f 0x1a2c34683290c9a 0x19260a382088c8f 0x16c40d681531401) (w 0x1a342f0864d0732 0x1946294868b0ff2 0xe6210dc1470435 0x30f2184c0c50612))) (q (q (w 0x1674067865b91a6 0xe1c3168263068e 0x1fd439684fd02d2 0x20c402a88288cbf) (w 0x1b410c81c880ab 0x54c29741c982a6 0x67a10cc6070b2a 0x21b20e1c1bf0386)) (q (w 0x5ac1c846618e2a 0xde216803682d7 0x171424f853f0f61 0xaa46498bc509ba) (w 0x26b45018b1509aa 0x24a43b18a25026e 0x2bf43f887d70fe6 0x189c3fa872d044a))))) (q (q (q (q (w 0x10b414b466787e2 0x544ba4297815e 0x344334c6bb0dda 0x1f2c4aa8a4701ae) (w 0x280c24d89a3052e 0x1cb411284d5150e 0x1fcc49487630fea 0xe42335c3f10c4e)) (q (w 0x125c14b8cc10b42 0xbec3ff81d30916 0x24a43b1872d022e 0xfc43f887d70fe6) (w 0x1c845a680af0486 0x9020e9c6270fea 0x14444d182418b42 0x184408a8119179a))) (q (q (w 0x1fa45a681d311be 0x24a43fa87210e5a 0x74e1f886270fe6 0x692121c1b31a01) (w 0x268a33bc2fb0602 0x1de2334c48b0cd2 0x268c3768669052e 0x344288848b0482)) (q (w 0x237c30881150232 0x4c40e982430cee 0x1cb43f487eb0cd6 0x1fcc49487630fea) (w 0xfc431387f10fae 0x74e00d8b70822b 0x24a43fa872d0495 0x92e26a86270fe6)))) (q (q (q (w 0x19a624c83f117fe 0x16420cbc157032d 0x16742e28cc10752 0xb9c17482ef0d22) (w 0xf9440442e989ae 0xee626e83b88cef 0x16a125c24b0a21 0x16e51282f102de)) (q (w 0x1a5452b855509fd 0x2bc02d44ff8c8a 0x148a33cc6d300b7 0xb2423984c307aa) (w 0x20d21eac4fd0d2a 0x12dc410861b09fe 0x32c31487f50e42 0x11be30f846f08e2))) (q (q (w 0x1c8439687470cf1 0x20c431482ab0fea 0x307a237c0cb08de 0x130e58d85810cae) (w 0xf12237c46f104d 0x11cc1de859d03de 0x262434a82c90d8a 0x13f42838673106a)) (q (w 0x247c3f487b50c36 0x18a43fa87210fd6 0x26441688310196 0x1020f7c46f08e2) (w 0x107c5cd85210206 0x1ec1cc410382fa 0x1ee020809100de 0x1ec20183fd0731)))))) (q (q (q (q (q (w 0x7cc02f810300f7 0xc6418b881b025a 0x70406582f10266 0x1b403c81ac8207) (w 0x5f429080410122 0x20e2020c05f00f6 0x192c20f836d01d6 0x1ee30d8397072a)) (q (w 0x284052851b0a45 0x1c45df8403001e 0x97a038c39906da 0x302c31d822b0e0a) (w 0x10403d8071077a 0x206c09681f30eca 0x4cc65e8319062e 0x186c27e80cb05e2))) (q (q (w 0x10624488310f6a 0x2a408184890845 0x32c31487f50e8e 0x5ac2e88b1a80e3) (w 0x10418b8a4b1576 0x1fd4396874705e2 0x128c41887e90f6a 0x1fac46581d9123e)) (q (w 0x1c416380cb0c52 0x6d2020c2d902ae 0x17542e88afd12a6 0x200c2bd80718166) (w 0x1cb40208821094e 0x1ed43f588cb0fea 0x32c41886290fd2 0x1ee64b81a28083)))) (q (q (q (w 0x70426180331875 0x1ed43f5891f0152 0x2863f887d70fd2 0x2c1c39785d71635) (w 0x2bf4197870b15c2 0x28412a82230bce 0xa7c410807b0cae 0x10414c82af0562)) (q (w 0x20c40ab82d90946 0x232c48f87f50e5a 0x1f5c3f487b50fd6 0x11c406586290fe2) (w 0x26441681ef08de 0xddc219404188e2 0x20a4020882680f7 0x19c44ae40419056))) (q (q (w 0x188c3fa872d0fd2 0x29637089f28143 0xc9a050c5650141 0x24ea081c217117e) (w 0x24a433441338932 0x23120d1c6270fe6 0x5be1a880d702de 0x2bc3e1850d0bed)) (q (w 0x76611281d9169a 0x5140c981030659 0x20d2081c2670d3a 0x85c31841ef8042) (w 0xb1e34583290c9a 0x742618c0b0869 0x5b438386b30f86 0xb9c2f489e701a2))))) (q (q (q (q (w 0xa6415a82a3058e 0x1c84396816f03b2 0x1f5c3f487b50fea 0x232c25188310fe2) (w 0x51431087eb123e 0x1c843ad869d1042 0x30f20ecc6210fea 0xbc34380df0a92)) (q (w 0x17d42fd8231103e 0x186c1278321049a 0x3052163c2d909fa 0xa64166865d117e) (w 0x129c0ab82c70593 0x18843f588cb1042 0x7bc0ec810304ce 0x186c27e80cb0d3a))) (q (q (w 0x106414804108e2 0x25d400a80130759 0x27b43834103803a 0x3440b686b30db2) (w 0x22fc46f89e7035e 0x195c3ba41d985ce 0x20aa163c48d093a 0xc41640418082)) (q (w 0xc5e02080cb059b 0x15941a6848111ed 0xc5c446888910f6 0x26441543178082) (w 0x1060208317105a 0xc7218bc3e91605 0xbd4175847f02d6 0x301c18b872f06e6)))) (q (q (q (w 0x24a454387f50e8e 0xc7631482eb8fe6 0x20bc4138863026e 0x4b41788bba864f) (w 0x10422f8326865b 0x4dc17543279056 0x18940018895072b 0x120c2f188a6872f)) (q (w 0xe5c2ae855f113a 0x16c3e54397864e 0x1fd4390872d0e8e 0xeec421405b8c46) (w 0xa6415582a9106a 0x104c5c0405b80b6 0x157c02d8a7e8553 0x16e193839714fe))) (q (q (w 0x16c439855f0cc1 0x16540e4405b864e 0x21b43ec88888393 0x2aa202dc32700b6) (w 0x6b40f481ed1122 0x55c0cd83750392 0x9dc03386450a3a 0xa64259894d1042)) (q (w 0x7cc0d981fd180e 0xe3454383171036 0x1fd43a38195026e 0x1f5c3f9892917ce) (w 0xb8432286210fe2 0x20bc41a805b0082 0x253423c8ae080b7 0x13542e483c10e92)))))))) (q (q (q (q (q (q (q (w 0x11ec6038b011212 0x24a448f87f50e8e 0x232c24c8abb0fe6 0xdbc20d86210fd6) (w 0x209c020805b105e 0x1c4401405b859a 0x1c6253857b0562 0x325c36485590b9d)) (q (w 0x10422f805a8367 0xe140e1859a80b7 0x14742a0852f0672 0x20b20e1c2d902ae) (w 0x16e431800300b6 0x247c46589f91395 0x16c41541c98932 0x20d4099881a80b7))) (q (q (w 0x1f520f4c0670267 0x1a5c322897902fa 0x264c03e839883db 0x22fc554807d8c96) (w 0x24c5eb806d00de 0x135426b83e30122 0x1264580821d0282 0x1fcc49488350266)) (q (w 0x2aa213bc55f0c42 0x24c5eb806f1526 0x140c55443278122 0x22fc0488bd7064e) (w 0x24c036806f00fa 0x87412583e30122 0x18843f989290266 0x4b441a84990abe)))) (q (q (q (w 0x7a402d81ed04ee 0x18843f9892903da 0x20bc020805b0abe 0x5f447a407d9062) (w 0x24634b89790c0e 0x175c0a789530dc5 0x10d421887cd003a 0xa640db80910786)) (q (w 0x1ed411287cb12aa 0x1fa43968721123e 0x157c31087f50fd6 0x20c403e838b00b6) (w 0xa6404888a0803b 0x21142af87cb0c56 0x1f41c5801d113a 0x7643182cd00b6))) (q (q (w 0x1f644e8a411129 0x264049c45f1059 0x20d200ec041003a 0x20b20bec8210c56) (w 0xb4404841e98132 0x64c19081c284ef 0x67a193c15704ce 0xe92033c21d00ce)) (q (w 0x20bc1e1830b8616 0x55c13b832700ce 0x7413380410a3a 0x10422f886300b6) (w 0x7443182cc803b 0x2ac359401d9056 0x2a244a6876b0542 0x106098831708da))))) (q (q (q (q (w 0x734308860b0199 0x4dc1788195135a 0x1fd43968747144a 0xe54413405b8c4a) (w 0x1892055c82f0c4a 0x297a066c82f072a 0x43c0d782d30c22 0x71c298802b020e)) (q (w 0xaac05480af0292 0x20d419686d30f1a 0x12dc41084ff0202 0x14640558619044a) (w 0x1c843968747003a 0x146426686290fea 0x209c38e801d0a52 0xac0f480aa8057))) (q (q (w 0xc4411187188057 0xf6c3038399014e 0x178c3fa88350e5a 0xcf2053c82f0c4a) (w 0x107c4f1800f02b2 0x181c10c8399035a 0x5dc294851f07b6 0x29a055c7a702ea)) (q (w 0x14a43d3835d02c2 0x209c1af851f0c32 0x21ba053c01d0056 0x29c066887106e2) (w 0x264049802a814f 0x45c335402b814e 0x1cb4112826114e6 0x72049c6250fea)))) (q (q (q (w 0xb7c26740a78a32 0x9f41d38ae30a02 0x1a5c04289590c0e 0x20d4015801d010b) (w 0x3342b581a2819b 0x2c02083c82f1052 0x98412e81170246 0x89424c87a702c2)) (q (w 0x33431287f50e5a 0x336417801d020e 0x20b2083c11f1059 0x18943f4867114ee) (w 0x297a066c0cd105e 0xf8c0688c3f0252 0x29cc30888df035e 0x40417388bf0e36))) (q (q (w 0x5f429484cd0ca2 0x1fd4390872d044a 0x20d431287f10fae 0x186434e84fd0042) (w 0xac06681e90a72 0x117c38e80a7003a 0x2aa015c0cd03d2 0x147c30c852906ba)) (q (w 0xecc5d1824c814f 0xb642978533005e 0x2ae294851902ae 0x14cc2c4832f079d) (w 0x14a40ab82d90a5e 0x740538470819b 0x146406640a7906a 0x162419783d2819b)))))) (q (q (q (q (q (w 0x33624c80cc8253 0x6a4280830d0ff1 0xecc2cd8399034e 0xb642978541099a) (w 0x74294851902ae 0x29c32786ab0056 0x7406681070c3e 0x932053c82f0056)) (q (w 0x14cc01783b3084a 0x14640ab82d90a5e 0x29c066c2670a52 0x29a083c01d0056) (w 0x56601586731a56 0x56432785290385 0xac0538267020e 0x19cc69540a7803a))) (q (q (w 0x13f434a80a4820f 0x1a54170827e814b 0x14120acc4fd0c32 0x97413082e7019e) (w 0x58431287f50e5a 0x66c11185f50bf6 0x7141a2802704aa 0xbc1d9859b037e)) (q (w 0x55c16c852f0a66 0x56400e85290a32 0xac00e84fd08be 0x7a4053401d814e) (w 0x239c37a401d803a 0x138c6798301069e 0x9e081867111c2 0x20aa015c5190ca1)))) (q (q (q (w 0xabc0f0401d803a 0x26b423d8acf1202 0x1fd43a3856b026e 0x29e58c87f31252) (w 0x5f609b856d0639 0x2df444e41a7803a 0x18943fa872d034e 0x2fbc34541a7803a)) (q (w 0xe1c17380cf068e 0x1fd43968c7d120a 0xd443c441c38c36 0x71e1a08860838b) (w 0x71433b84dd0491 0x73624c8bff0946 0x25345e6814b12a9 0x301c54385131346))) (q (q (w 0xc0408b8123062e 0x24a463e890505f6 0x1fd439681130fe6 0x20c4112856d0c52) (w 0xa643444117803a 0x2440898301108a 0x31f411288a103da 0x159c26441e1913a)) (q (w 0x24140f0889d0493 0x1f43fa872d0e42 0x45c44e88710fce 0x105a03ec01d034e) (w 0x171c5408589027e 0x3064362859d05ce 0x241208bc4fd0c36 0x1f9c3fa872d0492))))) (q (q (q (q (w 0x13f40e18695106a 0x743f3856700fa 0x1f603e81e91062 0x351209fc7c30f39) (w 0x1c845a6823d085a 0x18a43f987630fea 0xda400741a7844a 0x3ae1cc80eb0622)) (q (w 0x301c0a683f10d59 0x255421a87e30496 0x247c05a849b0262 0x44c3f989290fd6) (w 0x15b431487f50e5a 0x192c07541c3844a 0xfbc3cc40eb8732 0x44c0d1824b07d2))) (q (q (w 0x1fcc49487f50e5a 0x12643f184cb044a 0x15b431487eb123e 0x1c1c3b68ab88347) (w 0x2d3409f8bcd0856 0x1d5c15486b2827f 0x4fc15186550e0e 0x7e418081d4827f)) (q (w 0x1cb43f8816303ae 0x8942b686290fea 0x1acc508870683ab 0x44c0ea813f0fc6) (w 0x1fac48f872d0fd2 0x1fd439084010996 0x4fe112856d0c52 0x3494694842906f1)))) (q (q (q (w 0x1ae43e0876b0ede 0x9ec06886af0d66 0x69c2458243034a 0x14e41f880930496) (w 0x1fcc49487630fd2 0x44c26587f10fae 0x15b431487f50e5a 0x24e0ea81c3044a)) (q (w 0x20d40be8085104d 0x20bc00e807d0346 0x237c2f280d4810b 0x44c51282f102c6) (w 0x2920bec2250e5a 0x1f430c88b50c0e 0x14e409f8835010a 0x20b203ec01d00fa))) (q (q (w 0x1f603e801d162e 0x171c0dd82f5057d 0xb9c13c8aa90b3a 0x82c20d89910636) (w 0x1fc43eb87f50e8e 0x1f400e856d0c52 0x72c2c840858c8a 0x162433783930b72)) (q (w 0xb9c554859d0b8e 0x7fc18d8299053a 0x3bc09e846d1322 0x1fd43a3820b010a) (w 0x1fc43eb87f31252 0x191400e856d0c52 0x216417807d05c2 0x29628984890af9))))))) (q (q (q (q (q (q (w 0x1fcc494830f0c3e 0x1d1c4c8829905c2 0x20bc2b686290fea 0x21426b88910836) (w 0x21641a801d00fa 0x216042807d0135 0xb9c13c82f50895 0x18a43fa87470636)) (q (w 0x171c2c4866f0912 0xa6417384d10b3a 0x21430d89910636 0x1fd43a3820b061e) (w 0x15b431487f10fae 0x191403e82e1003a 0x1f43398ad90836 0xa6449480a4810b))) (q (q (w 0x106c31481eb0fe6 0x2b64170856d0c3e 0x21426b8891073e 0x20bc03e801d0ce6) (w 0x2a1c53e4085906a 0xf0434586350cb2 0x144c26a82e709ae 0x1d1c105861b0636)) (q (w 0x2aec3f989290fea 0x15b431487eb1196 0x15e40d9409b8932 0x5ec33f85a3002a) (w 0x247c380820b0c5a 0x1fc43eb87eb1196 0x18a43fa8747197a 0x4dc04d40a58ada)))) (q (q (q (w 0x7430f830f0d56 0x1b7a04dc0850c9e 0x149c33f8097007a 0x325c2de85c318d2) (w 0x272c5838ad10dfe 0x12642b6816914da 0x1cb41fb83ef07e2 0x232c48f87f50e02)) (q (w 0x18943f487b50fd6 0x13541e088310347 0x12642b6861b1602 0x14443ff8c90834f) (w 0x6cc1f481a28367 0x15b430d883102d2 0x1fcc49487f50e5a 0x740d384990c4a))) (q (q (w 0x15b458541a3810a 0x16f421c41a7803a 0x1fac48f82f71396 0x6ee31087e90f6a) (w 0x1bfc36e80b9160d 0x41407083b9147a 0x1bc0dd80a915a2 0x4c40b488210326)) (q (w 0x4b41cd864f0266 0x1fcc49487f50e02 0x12642b686210fd6 0x24a45ff851107d2) (w 0x12642b686210fe6 0x22440d388271062 0x1f404d81a309ae 0x26e0428499003a))))) (q (q (q (q (w 0xbdc21a85c30955 0x1fac48f83f10932 0x30b205cc56d0c42 0x273c568803300ba) (w 0x39c3d385b102c2 0x214c37786cf0172 0xfdc58083c109ba 0x1fcc49487f50e02)) (q (w 0x13541f888290c42 0x21404d856d0932 0x2e202ec01d00fa 0x1fac48f89cb0822) (w 0x2e61f4856d0c52 0x97c1158b950501 0x13742738119187e 0x1cb428881b30ffe))) (q (q (w 0x24a43f588cb0fea 0x18a43f887d70fe6 0x24741978b0681c3 0x2b444e7803300c2) (w 0x39c2ba81610b62 0x18a43fa87010f4e 0xfa41f780b91052 0x4cc07083e307e2)) (q (w 0x18a43f989290c9e 0x26c02e84990ada 0x292019c085003a 0x1fd43a38ba5053e) (w 0x1c1a02ec56d0c42 0x21605882fb0602 0x2aa2019c033105d 0x3b42d7864d0522)))) (q (q (q (w 0x13f416781050202 0x2c2035c06b0012 0x196a04dc2f1197a 0x29627e85af06c6) (w 0x45a047c8bf011d 0x19cc56c88350416 0x15b431487f10fae 0xc8401740b9803a)) (q (w 0x20d402e883081db 0x85440d405d85e2 0xca416c84c50c9a 0x20a432f82e70d16) (w 0x1c0427e861b1062 0x1f5c3f987630fea 0x742b686230fe2 0x64c082c69d0c3e))) (q (q (w 0x7403e805d104e 0xcc22f803307aa 0x2e4038882680bb 0x1fd439688311042) (w 0x1fa43da87eb1196 0x1c600e856d0c46 0x2e408284a70591 0x232c27e861b1042)) (q (w 0x742b686230fd6 0xcc03e80710d3a 0x176019845f00ba 0x2a45d3807b031d) (w 0x93c128859d0292 0x17cc2fd840d1552 0x1fac48f87f50e02 0x1c610587f10fae)))))) (q (q (q (q (q (w 0x156a03dc1c108a9 0x93c34081491426 0x1c0430d85fb00e2 0x22a038c20b0fea) (w 0x10c2908a3700da 0x152c28d8049009a 0xda427e861b00e2 0x4040a180ea80e3)) (q (w 0x812045c4fd014a 0x97c04d85db1a5a 0x24038808b019e 0xbc45d2829900f6) (w 0x1fd4380872d0e8e 0x15b431187eb123e 0x14a400e820b0066 0x206c03e82d900ba))) (q (q (w 0x262441382d9098a 0x141c03e86731052 0x1fcc3b187f50e02 0x15b431187f10fae) (w 0x740bf80ef0066 0x30c03540098c3e 0xccc4c2400b8016 0x274058825f0152)) (q (w 0x6bc005808b019e 0x16440d821b05ce 0x1fd4396861b1052 0x15b431187eb123e) (w 0x1a7404781930d3a 0x7427e861b0012 0x117c03e803300ba 0x2cc20540098066)))) (q (q (q (w 0x2e9440182ef015a 0x1c043a3820b0562 0x129c15c82a50fea 0x15b431187eb1196) (w 0xcbc14785fc8017 0x20f421a840d0b12 0x129c054809f145e 0xd1c02b867480d7)) (q (w 0x97422b80d1039e 0x1c611185fb04be 0xb640ad806b04a9 0x1c2035c1a90a52) (w 0xb9c0358223175e 0x23c16486490436 0x206c00588270d3a 0x129c02c82a50572))) (q (q (w 0x186c4148821106a 0x247c3fa872d09fa 0x1fcc3b187eb1196 0x56400e856d0c46) (w 0x2403e803300ba 0x209a004c03308be 0x1fd43a3812d0a6a 0x74004856d0c52)) (q (w 0x30fc00f85788017 0x6340c780e30b9e 0x206c2fc84a7054a 0x20a4695882114f2) (w 0x2c0a281471386 0x1c0446587630fae 0x1fd43f587f30fe2 0x15b403e86730c52))))) (q (q (q (q (w 0x117c004801d0066 0x7458b882d0066 0x2e6968cfe8013 0x7611684130fbd) (w 0x2a8200fc00b00a5 0x60c49e4033893a 0x8343e589e501fa 0x79c2e7859d0cae)) (q (w 0x1fd439087010e5a 0x1fc43eb87f30ec6 0x14e1f8856d0c46 0x61c4a68d2f13d5) (w 0x1f2c4aa89ed0cae 0x1fc43eb87f30ec6 0x1fd439082250802 0x1274246856d0c46))) (q (q (w 0x6143a4833680bb 0x1b64068893d010a 0x104294805300ba 0x1cb408987630206) (w 0x1fd439082250802 0xfc4125849d03aa 0x15b431187f31252 0x14e26489048083)) (q (w 0x34ba004c0091055 0x15341ac824b0cae 0x10ec0c8874d147a 0x239c22487070e1a) (w 0x6c426c890511ee 0x36c27181d5017a 0x24a43f486710ada 0x8ec3f887d70fe6)))) (q (q (q (w 0x1fd439084010e5a 0x153a02ec2250c4a 0xb9c49e83290302 0x1ae0f98b7b01b6) (w 0x13b44328b950b8d 0x8ac0b18169078e 0x281465e8a151216 0x15b417880db0f5a)) (q (w 0x1fd439687470fd2 0x82c60187f10fae 0x1c24501872e80e3 0x285c617407b950e) (w 0x8b404b826080fb 0xd1c0678bf0810b 0x18b42cb82630b3a 0x1fd4396861b02d2))) (q (q (w 0x23e11284008117 0x16a04dc2a3154d 0x109c327805b8cce 0x20a441780cb0012) (w 0x14fc60d409d904e 0x198c24f82bf0f62 0x1c4c2c485810b8a 0x182c18d829903fa)) (q (w 0x122423a82e90fc2 0x109c30f8b1509aa 0x2430486450c9e 0x1d8c3fa872d0e8e) (w 0x1fc43eb87f31252 0x106c04fc3f10c52 0x1aac04e861b1062 0x20bc41480cb0c3e))))))))) (q (q (q (q (q (q (q (q (w 0x227c04f40a5904e 0x186c004809d0756 0x27641880cb014a 0x20a404e80a71069) (w 0x2422d8827105e 0x13c0268456813b 0x2422c809c813f 0x20d434b8a90813b)) (q (w 0x2b61f8824a814b 0x27405289791069 0x2d344f682c6814b 0x1fc43eb87f50e42) (w 0x2c405489e08163 0x27bc531832f144e 0x1fac46580090c36 0x1fcc3b187e90f6a))) (q (q (w 0x2c624483f10c42 0x14fc17d8cc10e19 0x33c49e88df02da 0xd1c1a584570722) (w 0x123425081d90162 0x186c0b7824b093a 0x1cb40048419084e 0x40c3f887d71252)) (q (w 0x1fd439087f30ec6 0x20bc41883f10c42 0x294065809d1052 0x262a052c00908b2) (w 0x2c610b8213117e 0xdb40278047032d 0x27c0218196808f 0x94a027c04708ae)))) (q (q (q (w 0x114c06f809f85da 0x2c40238457009e 0x99c00484190c36 0x2b7420483d0808f) (w 0x10c0cb81f3043a 0xd9422b804d0092 0x32c00484190c36 0x134c1a1404d84ce)) (q (w 0x27c007815507c2 0x20bc023804d08a6 0x20a413382210012 0x29431087f10fae) (w 0x2422c80cb013a 0x12402183ae808f 0x2422d80468087 0x20a402d8826808f))) (q (q (w 0x243278427105e 0x209a024c00908b6 0x1364178829014e 0x124004845b106a) (w 0xe642c9885a8093 0x80452880a31302 0x662027c5290c8a 0x6b40a9852f037e)) (q (w 0x9c40078a510466 0x154c1b485b10d0a 0x279c067816108ae 0x187c3fa872d11be) (w 0x18342e684190c36 0x189417385290012 0x133402786ab0ca2 0x187c024855d0a52))))) (q (q (q (q (w 0x2402384190c36 0x13e34b810c8093 0x294442d80a3090d 0x2762c485190a52) (w 0x29cc30881af1995 0x75c34882e7117e 0x1cb465985c50b3a 0x1f5c3f588cb0fea)) (q (w 0x92a04fc6290fe2 0x186c04f809d0912 0x1fcc49485390832 0x116c41483f10c52) (w 0x23ac299409d8012 0xedc28c828913c2 0x192c1cc851910b6 0x1c8404e85e10be2))) (q (q (w 0x13c41a86290fea 0x190204ec009008e 0x237c49e82e702c2 0x16bc1b18457019e) (w 0x27400484190c36 0x1fd439680470092 0x116c38e882f0c52 0x12600484590012)) (q (w 0x306c3e7803b0ded 0x171443285ad04f6 0x90c0fe87130b12 0x26b40ca8a030532) (w 0xfc4413861f0836 0x1fd43968747105e 0x1fc43eb87f31252 0x804414803b9632)))) (q (q (q (w 0x11c22d85390ce6 0x276004804905da 0x20bc04fc0a71051 0x27441a800908b6) (w 0x14ac01d409d904e 0x20bc1f888270836 0x156c2f886870d56 0xb9c067826302c2)) (q (w 0xd8c39684d108ae 0x18a404e87f50b5e 0x186c339861f1052 0x11c22d85390832) (w 0xee004804905da 0x170204ec2670b05 0x24a41f888210942 0x19cc69586210fe6))) (q (q (w 0x2422d80491052 0x2401d882f013a 0x5dc632403b8092 0x2944118800f014b) (w 0x133429982890c96 0x15742e681570a52 0x12417684590076 0x2420c861b008e)) (q (w 0x241457685be8077 0x20d432288310c36 0x1cb43f480090832 0xec52e86230fea) (w 0x1cb40298830808f 0x12652e86230fea 0x2422d80470076 0x40c0be8826808f)))))) (q (q (q (q (q (w 0x1fd439087f30ec6 0x20a401d856d0c52 0x20d2029c00908b6 0x11c0048053009e) (w 0x109c020404f905e 0x20a401d80090c36 0x11c004845b009e 0xa640f54047905e)) (q (w 0x82c1ec8443128e 0x19140bf8ad907e2 0x11c1768673106a 0x1fcc49485710012) (w 0xec5c787f10fae 0x11c08388290c3e 0x134027c00908b6 0x253417d808a809b))) (q (q (w 0x1b457d88bf00a7 0x504195810f065e 0x12844108193018e 0x2c5426a84750912) (w 0x16440d80090066 0x1fcc49487630c36 0x1f5c1f883ff11e6 0x22e01d86250fe2)) (q (w 0x27bc45f834b00a5 0xcac087832f00da 0x384244848d093a 0xffc47987f30ec6) (w 0x18943f887d707e2 0x31c0c9812d0076 0x186c02c881b0012 0x22c3fe808b0076)))) (q (q (q (w 0xcbc57d860280a7 0x122425088210656 0xcc58a84d508ea 0x2d3a045c3f10882) (w 0x6b422b8a3702f2 0x1b44f7854b068e 0xcac087832f0a52 0x186c07084890212)) (q (w 0x1d8c1f882ed0832 0x31c09686250fe6 0x16440d81930012 0x14c04588310c36) (w 0x18943f987631252 0x22c3fe80090076 0x1fcc3b1892900a6 0x15b402780090c4a))) (q (q (w 0x20a4023804d0076 0x1164417800908b6 0x4c4192403b8012 0x2c5402d83be808f) (w 0x109c41788350e3a 0xec27e84d70012 0x1ecc413404d86de 0xa244f0404f905e)) (q (w 0x135c1cf804e80a7 0x140c280839909fa 0x13602688350076 0xec27e84d7009d) (w 0x19345288830809f 0x9d415a82c70146 0xb0c5a689ed0216 0x14446a80790152))))) (q (q (q (q (w 0x24006805f0096 0x1fd4390848907e2 0x87458c87f10fae 0x14040298008801b) (w 0x20c2025c03b0a06 0xad4163800d06d2 0x2fc5a689ed0086 0x874037804b0152)) (q (w 0x206c41087210fae 0x4c43fa87f10912 0x2c64070812d026a 0x20bc38e83f1162a) (w 0x135c00484190c36 0x140c280839909fa 0x13c026836f0076 0x4c404e8820801b))) (q (q (w 0x3401d84d7162a 0xea006c04f0012 0x344174043982e 0x20d2006c03b09fa) (w 0x13c0048043008e 0xdbc02080488087 0x2402184270c36 0x64c2634041801a)) (q (w 0x4c440d8821018e 0x186c58a8059025a 0x104027800d09ae 0xec28185010732) (w 0xec27e882f0012 0xee22d8828801b 0x21e2006c00d0012 0xbac449404189d2)))) (q (q (q (w 0x1040068b1509d2 0x106314800d162a 0x10e44981151151 0xc3c006866b1125) (w 0x1352020c0411296 0x252c00688930932 0x224a020c04107e2 0xb6c4154047879a)) (q (w 0x3427488868093 0x20fc1fa85b68097 0x1060208828809b 0x13e1d68c390f95) (w 0x14635980970d8d 0x20da029c7311081 0x4dc020405b801a 0x1be182847c80db))) (q (q (w 0x1f2c1d681b70579 0x19f203cc739052e 0x13a045c30303ae 0x323c30880d10b66) (w 0xc1446c81d70b52 0xbfc3fa872d1532 0x1e44d187e911d2 0x142c24c807985fe)) (q (w 0x1fa447480ef0a1e 0x16c31387f30ec6 0x49a04bc06d0082 0xc14027897f0c22) (w 0x28e1f5809d8f2a 0x13a428882ff0116 0x23a43fa872d01de 0x1fcc494899b0fd2))))))) (q (q (q (q (q (q (w 0x1b404b805b0c4e 0x22c037809c80b7 0x3bc285849705fe 0x1fa447487f50e5a) (w 0x1be00688870c42 0x3bc1f783e90139 0x1fa447487f50e5a 0x144400688870c42)) (q (w 0x1bc02582ff0116 0x1fcc4748929026e 0x16c44386210fd2 0x12e4158041001a) (w 0x13a402dc00d11b5 0x1e2037c0410096 0x3ec287850b1516 0x1d8c3f488e907ea))) (q (q (w 0x16c03686250fe6 0x28a03cc0410096 0x22c288883f07ca 0x1cb4037839d05fe) (w 0x24a43f488e90fea 0x16c03c86250fe6 0xab4020804b00da 0x1b2a020c0410096)) (q (w 0x31cc647404b801a 0x13a454c83050b3a 0x14a402dc7e911d2 0x18942ae80cb0c3a) (w 0x7d2020c0410096 0x1f5c3f488e914ea 0x134443404b8fe2 0x18a40be87f4809b)))) (q (q (q (w 0x1be020806d8996 0x3402080930085 0x10e03784970932 0x27421683e50791) (w 0x126454c83f3009e 0x3bc25a804f892e 0x1fa447487f30ec6 0x10c31487f50e5a)) (q (w 0x13a021c06f0082 0x1fcc3b187e911d2 0x18a43fa872d096a 0x1fcc49480ac809f) (w 0x28c125406f8c52 0x1ba03cc99b07e6 0x132c0be40438086 0x272049c7f500df))) (q (q (w 0x25e54c83f30b4a 0x221c25a84970126 0x1fa447480ef001a 0x24e31487f50e5a) (w 0xbcc06a86111649 0x25a04ec72d096a 0x1fa4474824b07de 0x12d407787f31252)) (q (w 0x24c3f1809d0e5a 0x3444387eb123e 0x10c31487f50996 0x1b402740438082) (w 0x10400680470936 0x70c426404f8086 0x24e04e87f480db 0x1fa447485b700f1))))) (q (q (q (q (w 0x24a43fa872d096a 0x247c3f180930fe6 0x1b431484cb0fd6 0x10c020800d009e) (w 0x24a40068043009a 0x3da020c6290fe6 0x15544484043844e 0x13603486930c8a)) (q (w 0x22a2027c4e500fd 0xa6414d85bb038e 0xc6c153831903fa 0x1eac3d287470fae) (w 0x1d7a036c0230c9e 0xa5c57e804308fe 0x1a446389bd1152 0x135c4d1873d0e82))) (q (q (w 0x1ec28a831706e6 0x122c244813700da 0x8c11283f1092e 0x24a401b406d85e2) (w 0x1d043a2891f137a 0x20ca01bc0b70e7e 0x169c09c406d80da 0x10c1c7816b129a)) (q (w 0x13c39784eb006e 0x4dc1f884970916 0x20a201bc06d05f2 0xde01b883308c6) (w 0x1efc40c8acb157d 0x158441840438f56 0xdc41988290046 0x13aa01bc83308c6)))) (q (q (q (w 0x12bc02187690e8e 0x164c4484043893e 0x224c027c8e300d2 0x136c31e891680db) (w 0x27f2021c3f10086 0xfc402183a909d2 0x1214077864f10f6 0x8c244806d14c2)) (q (w 0x118c01b8833026e 0x10e419845d1066 0x110424285610129 0x20c42b0882880db) (w 0x10c22e806c80f3 0xa1a01bc0371066 0x1a4c44880890b32 0x8c47180690b76))) (q (q (w 0x11a021c5ff0c2e 0x1224187804300a6 0x117401b883305b6 0xaac31740379066) (w 0x12840fd88aa8087 0x11e01b88ab0932 0x17b2029c5190a5d 0x3bc02140698c02)) (q (w 0xf0c24c8043826e 0x20d401b804708ba 0x12840fd4037806e 0xfc401840478932) (w 0x15dc01b40318416 0x13401888a880db 0x1174242849b108e 0x229c01b84891102)))))) (q (q (q (q (q (w 0x1ee4198023008e 0x22a401c836b12d1 0x126c24b8847009a 0x1ec22d84850916) (w 0x229c01b84890416 0xde4198023008e 0xda01cc04d106d 0x20cc230882f00da)) (q (w 0x11e0de85ec806f 0x80c0a589d91285 0x158c0b485dd178e 0xe641de80470b3e) (w 0x154401188310b26 0xb5c33685890bfe 0x125c24d88210d42 0x185c244882b0916))) (q (q (w 0x20bc01b845d104e 0x1364b7882a808f 0x11e023845d105e 0x20dc141845d0091) (w 0xdc24485ff104e 0x12634d8068806f 0x11c01b845d0099 0xde10f8833105e)) (q (w 0x11e15182b50e0d 0x2472036c91f0f31 0x175c4a985450696 0x10d414683330662) (w 0x1c943db871f12d6 0x2d411280f305aa 0x1fe27485ca80f7 0xfc427380770481)))) (q (q (q (w 0x232c3b081cc80ef 0x31f43928729123e 0xfc45ff85170236 0xee4120894c8113) (w 0x26c1ff81210246 0x31f4482811d0946 0x247c4658bd50fae 0x1e843cf87a50e5a)) (q (w 0x5a41f880890f56 0x3443594089844a 0xfc403f409381ae 0x20a401188310b3e) (w 0xdc41b8461105e 0x6f402440959066 0x49204bc6170093 0x175c2088b1b15fa))) (q (q (w 0x247c3da84310bb6 0x1e843cf87470e5a 0x259c28b83310f56 0x20c401b8097104e) (w 0x26e1f888330046 0x206c41082d71455 0x4b40de81350262 0x4dc413409d8d26)) (q (w 0x209a04ec09d0147 0x27441a804904de 0x20cc30b80370136 0xdcc3e386b88137) (w 0xf744e282e70b3a 0xe42aa82df1122 0x20c42b086730c2e 0x20cc34986450046))))) (q (q (q (q (w 0x1eac3cf87470f6a 0xdc04b88270a2e 0x209a01cc3f11066 0x1e8425880490582) (w 0xdc01c88350a2e 0xe61f888330c2e 0x2dc01c80490145 0x3d404d82b3015e)) (q (w 0x20cc22e86170882 0x20cc1eb8829012a 0xa6403d88208073 0x5a4418809103da) (w 0x8c220883101ea 0x1d1c4af8a0c80f7 0x145c58f87ab0b3a 0xfc410581370123))) (q (q (w 0x185c349807b104e 0x20d203dc02312b6 0x110441880f50112 0x4aa03dc07b0046) (w 0x1ec41440899256 0x118404a8039105e 0xc6201bc833006e 0x1d1c35f838303a6)) (q (w 0x242428b87ab0f42 0x118c41940398556 0x28f41c04037806e 0x67a03dc4db15d2) (w 0x26da022c199008a 0xb0a04ac35309e2 0x514323868d0b62 0x14a04bc6190d3a)))) (q (q (q (w 0x1624029c5290c1a 0x22fc18f8a348137 0x14444ef8a28813b 0xe0c3ae40a387e2) (w 0x1d242c385b5029a 0xe2053c44518da 0xe6250813d07e2 0x1abc2b9874b0669)) (q (w 0x2dc06c88cb13f6 0x13d440087a1015e 0xaac24c813718e2 0x39418940ad823e) (w 0x85c2cd40b189da 0x20da059c19f0a5e 0x20c441480b581e2 0x20cc0118037105a))) (q (q (w 0x228c25688948173 0x20cc01b80b910fe 0x108427187588173 0x20840988037105a) (w 0x20b205fc82f1052 0x162c05340c3806e 0x17ac52688cd0146 0x20d415b84a10092)) (q (w 0x15841f882250c26 0xe2051c0231062 0x20d441384a10112 0x4c441983f10146) (w 0x208405f80c30172 0x23e201cc82f1052 0x30c08f808986de 0x103c3bf40a38072)))))))) (q (q (q (q (q (w 0xadc06180390112 0x20ca01cc8210146 0x119c31f408988ce 0xdc41a882d006a) (w 0x293441540359066 0xdc41682250112 0x320201ac039006a 0xe62cf88e904b6)) (q (w 0xd401b80751059 0x155c41940359042 0x3c4599883680eb 0x1d44178829106a) (w 0x209c01b882d006a 0x47c415883308d2 0x99203ac037105a 0xdc417882d023e))) (q (q (w 0xc4440407580ea 0x1d424988348063 0x209a03ac833006e 0x12641b86130092) (w 0x28e011883101e2 0x28a053c14f13c9 0x20bc41688f903f6 0x3bc03a8427006e)) (q (w 0x249a051c833006a 0x2e60118831044a 0x20b4213883311f2 0x22604480a3006e) (w 0x20a441587e50aad 0x20cc01b882f105a 0x2b2051c08900ea 0xd5403640ad89c6)))) (q (q (q (w 0x7944db881107de 0x2545fb80af016e 0x18dc2cf808d09c2 0x155c0248499081e) (w 0xdc41680891056 0x126419807506de 0x1242ab840f1329 0xdc417882d1056)) (q (w 0x12605180891066 0x2b403a80430069 0x12401b882f105a 0x20aa01ac0a306de) (w 0x129441b40438112 0x10c0618827080e 0x2e441440499066 0x1244198037105a))) (q (q (w 0xdc27c8034806f 0x30c23b8042806f 0x141c47f8075006e 0x203c50a4035806a) (w 0x17642928982806f 0x20dc04d80828087 0x12601a871d1062 0xd407f80f91249)) (q (w 0x20b430e805a80db 0x14a428c842707f2 0x20c43f488e91192 0xd44178625106e) (w 0xc020882c80eb 0x1d438e882f1056 0x2b72001c36f006a 0x1fd439681d70eca))))) (q (q (w 0x1fc43eb87e90f6a 0x10601a85650c4a 0x1d8c08182251009 0x18943fa87210fe6) (w 0x1d638386eb006a 0x69203dc07b1971 0x40c053807500da 0x1fd439087f30ec6)) (w 0xfc466087070dd6 0x23a410887f10fae 0x1b601a86250fd2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9371954851840975609896),(2,767553654363651388035844710419),(3,3320765255824324280364),(4,17114497145),(5,6896752157180290783000830541111301),(6,17114521721),(14,1860053722890674195),(15,3791529595354470462561127016397012065629577234),(16,16980385985),(17,2040039),(18,73751411801016595033145396),(19,4605550385475806068427529902244631388526911528),(20,139102516093015),(21,633902378211953671196877766696),(22,7464199112387480576967483427454992),(23,73753035303672658330419349),(24,69520613897483895645413417),(25,1585335794821341216),(26,983093),(27,8377269068685465823023291995570198),(28,124826276911212319453405254),(29,14430150728),(31,1013427578131259513),(32,463924092832489519),(33,93096291166377289047310389),(34,70126183868681498664402984),(35,1783494176009527342),(36,5152259462236601935473376863100968),(37,513187851101594594599742181547800756207689),(38,138552692973661),(39,1148557009912299735),(40,65969186995961004850152893171342819332),(41,1062976519947976744),(42,108207347258563623123607593),(44,1107952033685905425),(45,113950335341725187126059105),(46,37783396411919997669384233),(47,79723788034088),(48,70126220870269782511984775),(49,110510113611816),(50,110510717607976),(51,70125113998062017532010536),(52,1153058410314793000),(53,51512777611417241564172913391513772073),(54,21104009724254636582571295637839921192),(55,15975425350120990220329),(56,4649142523054520803369),(57,16980582601),(59,15237474528977324941329),(60,15436677225),(61,1010281489889990783714854756449),(62,2398360484949021466628),(63,572017632325894224),(65,4686036011203349512252),(66,170426852614163),(69,115457101791184544235692079),(70,4686035998007800537108),(71,1387177408263987241),(72,348491518001465358438795823919890770034720),(73,26642407428),(75,631419243803661423435591163944),(76,123703179010133),(78,5172559200886179811323421951950993),(79,900788653071802433),(80,544992185599729729),(82,74357498236005668642414632),(85,76170849986356776333115432),(88,126035128795224718187315229),(89,41875631349640631068418917597365469224),(90,1143970936711209033),(94,170430141259829),(96,959370085729984564),(98,9445881510652964102334),(99,117108525670452),(100,1860056473280094255),(101,126457259958377),(102,8523350635138930606120),(105,14648255077280830267396),(110,16711852128),(115,130857387614409),(116,139100905914420),(118,4949482411549683983873408609984564),(120,572013784035156041),(129,812181757523900280310449217541),(136,170427658018843),(143,8322211925),(148,15385652018895737552981),(159,4612231010063097438249),(168,15237582619218283053094),(171,11073388584),(174,11074052148),(175,38388006949724746326466604),(185,96218475716648),(186,127005338427432),(187,127004801294376),(189,1333122118912909348),(197,15101255752),(201,106115556941876),(202,175928370536496),(205,8560081975006121230376),(206,8560118003803140194344),(213,136902151184436),(218,7707625162205886110979209098739716),(220,911216960260902315087240773677),(226,12101528036446298251271),(228,15385147560759206051860),(232,1040471),(234,66524010635305),(237,567611759665958857512346472746228755243012),(238,13577452217076690985001),(239,1860056472005361705),(241,633901773675207332047424520352),(247,15101075580),(248,572013783833649193),(251,12101501001654193168401),(259,111232981816206196163985453),(260,77380661164109752943386676),(263,13577290084189490126865),(264,210015244632123),(268,1139538264241578024),(271,15101255800),(276,77078208348279411769082001),(279,12550823988),(280,12013690932),(282,572013784035098656),(283,9335020892328060756020),(287,118788325534465815065493544),(289,1657381842846195757),(290,517280375533267470266346813816649917022214),(291,63140905975317195086882775011676340270),(294,846777896022474804),(295,9002857885867223318580),(298,9002857882567748780084),(299,16711852104),(300,572025880273756245),(306,540485287437566017),(307,106115287646248),(308,101709120962600),(309,69827109331009),(310,1697926885889548310),(313,123708480880712),(317,170428396429334),(322,1878070867628875802),(325,37783396443450691880722449),(329,13909417045911195484207),(330,1139538264241840292),(338,1711436584052023325),(339,1441187619047645229),(349,7707625167041847724932197085708316),(351,37478951172067865758367772),(354,572023680042082326),(357,940933566386332923277360046088),(360,139101174472756),(364,2007092),(366,139100905775156),(369,4612122911576070422557),(370,1135012671898640540),(382,12618969110135473250311),(387,141302345416897),(388,9445881510652964077758),(389,5756032735871155052636),(394,563017580701925422),(400,1022420481855488052),(401,1022418281489924148),(423,1540282755446284295),(429,6653437518339196800118881595760708),(432,70126220870269782511911047),(435,4686017987456105095197),(445,572025878663102544),(446,2535600808243201823434412361285660),(452,1022434226556010589),(456,224306412503116),(464,933445177074616031322422280196),(465,1711436586065436741),(469,1153060607123234868),(472,1148554809747972148),(474,1112492474402897972),(485,1860056470931497033),(492,1139527816062410804),(495,572025880273862760),(496,7859182271294428389428),(505,210015244525627),(508,68177841807444),(509,1044959371853865012),(511,1657381293090267177),(514,15975272216738207801391),(526,990909029499961491),(528,139095066730549),(530,1067465274826399796),(539,1531277205459083332),(542,8560248620288304250932),(545,123155771826209),(547,15237479035876695269455),(551,959370087072161844),(552,8560307180824805031988),(553,117107988676660),(573,66524815941664),(574,1720444883154100286),(583,4686036011203483762792),(584,572009384579162156),(593,14021056788617746817097),(594,140204444229672),(600,16712015912),(601,96717386334426158434877469),(605,12101528030949210136644),(607,14020088505352818434077),(608,572024229798092841),(610,7464738912279247260951529746931729),(611,64382863906313925882445969),(620,1540284404982276118),(623,572023680109699166),(637,8560172056894273388596),(652,15638257704),(654,15638011944),(655,128108608430120),(659,13208364209916567142441),(664,129757942939812),(667,136901613223976),(670,11438305440071300743187),(672,1044959371517657128),(675,13208337187766832455727),(683,2039910),(706,188022797295698),(711,980559736975304085178721714217),(725,517280375533267470266346809313050289651718),(742,127007888285736),(751,1860043277463117865),(759,59489890207579535826670932936966340624),(770,37480722203630075017502764),(775,224308895670348),(776,170428463489031),(778,207266465505377),(793,309521583037360596154547601426),(796,4103508639613941002927021329086858671801352233),(801,4575211414528773922844),(804,77380661308229890432180276),(824,3383639),(839,1044959372659728548),(856,216055242866692),(859,170437187919925),(860,222652312633348),(872,3547409),(873,1387177409069359124),(874,213858904293420),(877,3252501),(885,3252517),(889,3252519),(892,66526963753025),(893,3449129),(896,3547433),(899,217707194990636),(901,222105241501740),(902,224854020571180),(903,216060075294796),(910,13422764137),(912,3547445),(915,3137847),(918,3547447),(919,222657145061452),(923,12987079838376621506589),(925,4464575988282216226838),(931,3547457),(934,3252551),(939,26643054691),(945,3514697),(949,217709342736460),(950,27381252195),(952,1878068121400131634),(953,1896082519909613618),(966,563016478237302820),(970,4686036011203081019477),(979,127008023060646),(986,3383655),(990,15237582619218283118654),(995,13208364209916567166983),(997,544992733543440404),(1003,3481969),(1015,222657480679500),(1019,309513120482948917892873568300),(1022,10469777441),(1030,207266465685601),(1068,13577290084191100542993),(1070,12986944727639021772873),(1071,1540298698364862486),(1073,15436030057),(1076,127007888842916),(1083,136351857418281),(1090,6288309625574591352972000750649364),(1101,9298258019017209553092),(1112,206721608785961),(1113,12618036868861838114889),(1116,210015244755038),(1117,17046364245),(1123,3383607),(1125,3416445),(1128,1720444884832018494),(1132,1720545490481430550),(1139,188022797295635),(1140,3383679),(1142,31435871731112847163596822),(1145,13577366632189015728169),(1147,544992735825420358),(1148,8053751880),(1150,30829932951159301686484998),(1153,572025880273805374),(1156,563000535318634528),(1157,4464580491881843507222),(1163,38387896242242555669512224),(1166,3136320334185749331972),(1167,3416405),(1172,3514721),(1182,170427859386390),(1190,3320765255823988736044),(1195,68626588210661664615649895393501167638),(1197,126457259827241),(1201,1540353673946251286),(1203,29319845709414273399390228),(1210,12101532540045925842952),(1211,257520848017045989605989679112),(1213,6896326303388851185985661870243860),(1214,544992184458616854),(1215,1720444883154198590),(1222,1711471770773463132),(1223,572025880273846364),(1224,1441187618913329184),(1227,54504960150234700186564868084101873670),(1228,12986944719391476154397),(1231,1396185707835703334),(1234,138554371514557),(1241,3449175),(1243,38387896242240905932324934),(1246,3449161),(1248,31435650392701960785756168),(1249,109960826789897),(1252,990909029500035219),(1254,1044959372659425413),(1257,3320792278522472734724),(1258,9298258019017209512132),(1262,15385147574503101579341),(1266,169328817643556),(1267,170428463489062),(1274,31132238211055851418157078),(1275,436899747228983361),(1279,32644834489262066062721056),(1284,102762089251001896586608646),(1290,1860034479557951510),(1299,1711436586065240109),(1303,12544348966810663755796),(1312,66527366406229),(1322,4464580491881843671062),(1324,9076843046387410083975),(1325,572025880273813598),(1330,12986944728737727979552),(1336,2804229396311583113222),(1337,544992733677658150),(1340,9664077865),(1341,13909417055807135875151),(1351,13208337187768711561257),(1356,210015244632161),(1373,1711436584052072507),(1378,1720444882952659003),(1384,10920940888539839766533),(1388,69277554573364),(1389,257511175503540295367743766536),(1394,59485062437019035034702612248821547012),(1396,1824027674583752780),(1397,7464832944337719897384996473012270),(1406,1396172513696170031),(1412,170437120811061),(1415,1585320401457348681),(1419,66526292647977),(1420,25233924169),(1422,1720444883556876350),(1443,67628085788694),(1446,169328817643540),(1462,1612345848116297775),(1469,544992735355453493),(1474,1720444883556876353),(1479,206716306792489),(1480,69827377963111),(1486,1396185707835703318),(1489,138554371571901),(1490,1441187619047702569),(1491,13577299091389214629929),(1502,1860038328989302806),(1509,940933566386332923277360046150),(1513,6287762396230122753600748932710404),(1529,9408961008055076266168),(1530,14093884498193163231319),(1537,25233924137),(1555,170430141087763),(1557,1918587496001439842308),(1569,911161349673200055890911805516),(1575,16711852118),(1576,14295171158),(1598,1396172513494868009),(1600,1720444885033345086),(1620,14093884496543895789647),(1621,1720444884026400827),(1622,1787951594671849476),(1628,1720444885033345118),(1632,1657385142991847469),(1637,30829748429675369062522886),(1638,13909408048608015351885),(1640,62642404904655235852395224682708975660),(1651,1585320401457250333),(1657,227055460081702),(1667,1657381843852976176),(1674,1711436585125814331),(1675,1720444884832075841),(1679,222104771739692),(1686,10920940892388331790341),(1695,1639378441399410732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ec03680511739 0x1c1c385870d0dd6 0x10466087c70422 0x20dc1f881030b3e) (w 0x1f5c0018565105e 0x1c843da88e90ec6 0x1fa43f987f10e5a 0xd411286250fea)) (q (w 0x11f4049858e8007 0xc141f988d912fe 0x15c4081804189d2 0x23a43fa87210e5a) (w 0x1f5c3f987630fd2 0x20dc01a8b8f0fe2 0x1cea001c003105e 0x1b61a6803512ae))) (q (q (w 0x1c8439680270fd1 0x188c3f987630fea 0x34416882f006a 0xd41b7871d0006) (w 0x1d602e8034804f 0xfe203dc48d10b9 0x109c006882d00ea 0x244178027006a)) (q (w 0x274a013c0350006 0x17ba00bc37f002e 0x17440408545030a 0x162c0198bcb0b9e) (w 0xd3425d837f002e 0x1f5c03d8027088e 0x19c43da87631252 0x1fa43f987f11196)))) (q (q (q (w 0xfc41fc86230fd6 0x109c38e882f105a 0xd40018009001a 0x18440b8400386de) (w 0x11c379830514e6 0xdbc38e8b4d0192 0x1c8439687e90c6e 0xc0f78b190fea)) (q (w 0xd3c47e4017806a 0x36c26b8b7b127a 0x19c44108b09012e 0xadc15182b50e5a) (w 0x188c3e587f50fd2 0x5c41b800d105a 0x20c401a836f0e3a 0x332a00bc00303de))) (q (q (w 0x184427b80d10b56 0xc1445c825f14e6 0x23a451382250192 0x1fa439687211196) (w 0x18dc58c87f50fd6 0x1c74416800d106e 0xc0f7803506de 0x27940a48048804f)) (q (w 0x105416582468067 0x1d5c05d87710026 0xadc15180470db6 0x8fc378853d0066) (w 0x26441580170a0e 0x1d8c3fa87210e5a 0x289c1e586730fe6 0x32411287eb1196))))) (q (q (q (q (w 0x1c7401386230fd2 0x7bc31b803506de 0x10342c240138006 0xcfc015843f09ae) (w 0x12e406286190c1a 0x20dc34e8b090612 0x1fa439686710026 0x264311882b0fea)) (q (w 0xc00b80a9004e 0x20c401a836f0e3a 0x11ec08c808a8027 0xd458c87e911d2) (w 0xa140888318802f 0x184400b8ccb0536 0x267c1798b9d054e 0x1cb43a387eb044a))) (q (q (w 0x1c7401a8b190fea 0x20dc009882706de 0x5e01a882d001a 0x166c0d7800517a5) (w 0x14cc2c483b31a2a 0x14a428c860d00a6 0x1e3420281490036 0x20c401a82250da6)) (q (w 0x20d415587210e5a 0x5c04c882b0842 0x2c643fa87eb1196 0xd40018013104e) (w 0xd9c05b897a800b 0x1bac27b882b00a2 0x2c7422c85d30c7a 0x1f1c68b81b90e0e)))) (q (q (q (w 0x89457e82f3173a 0x1fd4390872d0a0e 0x1f5c3da87eb123e 0x7bc4138cab0fe2) (w 0x18843f488e90006 0x20dc2cf836f0e3a 0x1401a882d001a 0x333451384908027)) (q (w 0x32e431b8c81002f 0x23a43f588cb0026 0xdbc38e86210fd2 0x20b400688370b3e) (w 0x1fa2009c005006a 0xdbc38e86210072 0x1452083f9069a 0x1b2013c013006a))) (q (q (w 0xc34e8b0901b6 0x18843fa872d0fd2 0x1adc01a836f0e3a 0x1c7431087f50e5a) (w 0x4c01a800506de 0x20aa002c027106e 0x2e3c3fa845900de 0xc0f78827006a)) (q (w 0x4fc4154013800a 0x20b4009800308b2 0xdf2009c035000a 0x9e01a82b70472) (w 0xe6c69687ef01a5 0x51c184888500d6 0x1c1c38582e7060e 0x2f40ea8b7b104e)))))) (q (q (q (q (q (w 0x21dc04780db00e2 0x1cb438e80030c3e 0x19c43fa87210e02 0x206c2208b8f0fd2) (w 0x74441b861900b2 0x20d4002883106de 0x4e01a80130842 0xa9c0a881650e19)) (q (w 0xfb45c282f90c1e 0x20dc2cf8ba71956 0xdbc38e882d001a 0x1fa447487f50e8e) (w 0x145c787f10fae 0x7bc41380350026 0x29041fc40038006 0xe00980350006))) (q (q (w 0x167c48180171971 0x20b400688370c6e 0x1fac465836f0e3a 0x145c787e911d2) (w 0x5e00180350026 0x18cc45980270489 0x309c2d085d10bae 0x5a402a8a8f0a8e)) (q (w 0x1c741128c7d05fa 0x1fd4390872d06de 0x1ed433887eb1196 0x14e40028b8f0fd2) (w 0xd3401a8a410006 0x1cba001c013002e 0x266439b8ae914ca 0x17344e4800e800b)))) (q (q (q (w 0x20b4001818a8027 0x2a6439389e6802f 0x39c3d3859d02c2 0x20bc0018829060a) (w 0x20b40068837002e 0x218c26f4027806a 0x20bc27480271062 0x20b40068837002e)) (q (w 0x119401f4017806a 0xd400188290882 0xd82013c017105e 0x12fc410801300c6) (w 0x275444d8589076e 0x14a419d860d0a5a 0x9c31287eb1196 0x20a428f864f006a))) (q (q (w 0x96441b40138006 0x9c00980091056 0xe240ed4013806a 0x52400d8b6d0d1e) (w 0x1f2c4f280430152 0x1ed43fa87210fd6 0x147411286250fd2 0x183400188290676)) (q (w 0x20c4520882b10c6 0xe01a80170026 0x5b429f85d319a1 0x33cc47b84d914aa) (w 0xad415180db09c6 0x20c443184470006 0x18943f486710026 0xe01a8017004e))))) (q (q (q (q (w 0xc009c11f07f1 0x172001c035002e 0x9c00b8013162e 0x12001c0350006) (w 0x296400740058276 0xecc5d180b3089e 0x146402985cd0a82 0x55c16c861d0a52)) (q (w 0xc22009c00304ce 0x5e25e84c7013a 0x208422189990965 0x1aa423e897f0756) (w 0x209c179861f105e 0xa4416800d106e 0xa441684590006 0x1fa447487f50e8e))) (q (q (w 0x6e58c87f31252 0x330438580050059 0x23a42cf82930422 0x1f5c3f989290fd2) (w 0x292002c3f10fe2 0x208400288310a32 0xf6419083b508a6 0xb44133882f049a)) (q (w 0x2c6400d830f03de 0x3441b81570e3a 0xa4416845b1052 0x102002c003106a) (w 0x9e197897500ae 0x8dc41084e919cd 0x3441b83f1004e 0x1fa447487f50e5a)))) (q (q (q (w 0x1f5c3f989290ec6 0xc2b886290fe2 0x16002803b106a 0x1441781ef0035) (w 0x20b2002c03b106a 0x1600288350052 0x20ca00dc44118a2 0x3c447c4027800a)) (q (w 0x8c4188005084e 0x9c233882f105a 0x99456c40298036 0x14213882f0052) (w 0x9c233801b105a 0x14dc03440058006 0x27c419401b8006 0x20ba013c45b000a))) (q (q (w 0x209c013802988b2 0x2e444184027905a 0x20cc01380130057 0x744002864f105a) (w 0xed452c80248027 0x15041d984250166 0x96294851900a6 0xa4002880d1805)) (q (w 0x4c41981d1105a 0x14c4d285328027 0x1432782d90a32 0x92013c00302ae) (w 0x55c002864f05b2 0xd2400340258006 0x11344858163093a 0x36c2718bbd161e))))))) (q (q (q (q (q (q (w 0x1ec2b887e90ce2 0xfc447987f31252 0xa631287f10fae 0xb62e781f90c71) (w 0x2732019c34d12f9 0xc2a01ac00302ba 0xf8403388210942 0x218c37c882704d2)) (q (w 0x14414851d10d2 0x20ba01cc00302ae 0x20dc006882d0df2 0x17ba01dc8330026) (w 0x20c441083f10516 0x9a401283e10e3a 0xe41b7803b104e 0x1fcc33887b50ec6))) (q (q (w 0x1441786250fd2 0x4c41b800d105a 0xe600181571066 0x20b201dc4651051) (w 0xfe41b800d0142 0x206c0bb805f0335 0x30410781bf08a2 0x15042c483b30b36)) (q (w 0x14a428c8053004e 0x193c38e803f1062 0x1fc43eb836f02ae 0xc002803b0c4a) (w 0xd344b18036804f 0x1a7438e883101b6 0x9c4138269004a 0xdbc31287e90ce2)))) (q (q (q (w 0x3441680390076 0xc4198013106e 0x18942ef87e8804b 0x9e41b800d105a) (w 0x184229841d001d 0x16241db88591036 0xd444d852d13aa 0x9c41885290aea)) (q (w 0xb64414833b0ada 0x1fc43eb80250c9e 0x20cc009882f0c4a 0x20bc0148003000a) (w 0x20dc006882d000a 0x9e01288330026 0x3441680db0065 0x34038882c8053))) (q (q (w 0x5a019c833106e 0x19240a380c70326 0x1a00bc0030d3a 0xc041d184f309da) (w 0x28541bc885f089a 0xb2003c0db0ce2 0xb62c584a9054a 0x98c12f81631a3d)) (q (w 0xbec180870c806b 0xd61c8872f006a 0xde20a84950161 0x1c1a4802d0069) (w 0x2baa003c0db11e6 0x1f240d082030b1a 0xfb41f3870f006a 0x232c06d8037000e))))) (q (q (q (q (w 0xcc41380171042 0x131440d80291062 0x1cb438087630fae 0x1fac3f487f30fe2) (w 0xdbc2b888b10fea 0x20b401280270076 0xb644198837001a 0x1e0018013000a)) (q (w 0x32042e284db02bd 0x18dc2cf89171952 0x4e6278006801b 0xc8c297833f1745) (w 0x1432782d909f6 0x7cc02240178006 0x31c41082e505c6 0x20a4417801707e2))) (q (q (w 0x11a401180050c9e 0x14dc2588157087a 0xc003830f08ce 0x36c1a688ec800b) (w 0x23e44188569002f 0x8c009861f084e 0x2d2002c005000e 0x11a44138829094a)) (q (w 0x1a012c0070aae 0x942b1801704ae 0x1400380130aae 0x1406e8006800b) (w 0x241358836800b 0x2b92003c0051066 0x9740bd85d9002a 0x34446387b50df6)))) (q (q (q (w 0x2b6c39e874101ae 0x4dc178819513ea 0x4e2b181690416 0x15b400ac7951069) (w 0x9e2748b0e804b 0x1441a804d06f5 0x1474033881b07ee 0x672014c00302ae)) (q (w 0x19400781ad02e6 0x8c4117821907f6 0xa4168824f0642 0xc0ab82d90a3a) (w 0x189c30a8830801f 0x9a4007871d019a 0x1c4138009106e 0x20da007c003000a))) (q (q (w 0x144158009002a 0x13942848c42802b 0x16a014c59f03be 0x20c4294861d0aea) (w 0x122c24b8029005b 0x1f5c3f480051056 0x1ac2019c64f0fe2 0x10c43aa8ad1010a)) (q (w 0x139401e85d706ae 0x77c16285270a86 0x1cb42b6859f02d2 0x1fac48f87f50e02) (w 0xb431287e90f6a 0x20dc1b780150066 0x24312882d0ada 0x20aa00ac0051056)))))) (q (q (q (q (q (w 0x102012c005004a 0x1c3c3aa835b0666 0x23a43fa872d0ada 0x1f5c3f987630fd2) (w 0x122c1f886250fe2 0x1694025402d892e 0x125c014802d09ca 0x20dc16c84890916)) (q (w 0x1f5c3f4856d0012 0x1441586250fe2 0xc41382d10c9e 0x544148025004e) (w 0x3c31287f31252 0x1c0028009106e 0x2445d40079066 0x20cc00380051056))) (q (q (w 0x14cc094852e800f 0x20b2007c00305b2 0x3b4126401593ee 0x9e002882a804b) (w 0xc00282d90049 0x126c0548966804b 0x14c44108323065e 0x9433282dd0a5e)) (q (w 0x12c400d882907e2 0x20d416c81570a6e 0xc08f882d0c2e 0xbcc0b481508037) (w 0xc6c39e80310053 0x118c00d895b0416 0x47c416802305e6 0x242016c007004e)))) (q (q (q (w 0xfc4349804f0912 0x1cc30b8829106e 0x1cc00d895b0416 0x20d408f882d005a) (w 0x6e01380070046 0x6c24c84630029 0xc8a00ac007004e 0x1e8400781c90152)) (q (w 0xa6441483f10a2e 0x55c29b84b1004a 0x3e0018499000e 0x1dca009c0131101) (w 0x8b4209817b0eda 0xbbc00f807d0e1a 0xc6c0058abb0ca6 0x1c0448f88cb1322))) (q (q (w 0x1eac3d087a30e8e 0x82c1f8851713fe 0x2e00184991212 0x2c24c89f70025) (w 0x54007802312b6 0x4dc01380070036 0x14dc25880248017 0x29c2007c00302ae)) (q (w 0x26cc1aa843711ce 0x204c4db891f13ba 0x2fd4270808d1022 0x20dc08f840f0c6e) (w 0x15fc23183b1105a 0x2b62009c00306de 0x4c41483f1046a 0x560018557104e))))) (q (q (q (q (w 0x1294007898d106d 0x6400e8c2a801f 0x21c29d8a09062a 0x270c0ee81f700ee) (w 0x1b443cf8a791036 0x7143d0891f0f56 0x1f5c1ff87a3137a 0xfc424c85170f4a)) (q (w 0x50410440198006 0x3bc15d80190006 0xffc3d088cb0356 0x23cc00688370d36) (w 0x1e7c47487a50fae 0x8c03c84990a2e 0x209c41483f10aae 0x6d4504400d8006))) (q (q (w 0x27044bb834b0666 0x145c3d088cb123e 0x28ba00cc3f10932 0x15c35c81b50826) (w 0x2084152870b0032 0x7141ff88f3001a 0x232c4de87d7001e 0x1e843d187a5123e)) (q (w 0x1e400a84990a2e 0x4c41483f10046 0x1fa006c557104e 0xb442cf81e30912) (w 0x155c41a8ad90d42 0x3e00188270356 0xdec40d8229106d 0x4b441381ab026a)))) (q (q (q (w 0x3c24c81930006 0x4c41483f1025a 0xc16c8557104e 0x9c005800d0ffa) (w 0xc12a4007800e 0x3600182d88017 0x3a2007c00304d1 0xc15f40138006)) (q (w 0x660018540802b 0x55a00dc0030a6d 0xc1d0401f8006 0xe00180aa804b) (w 0xb631e84750cf5 0x18f41038d070c09 0x1cf43e88ba70b8e 0xa42cf81f10982))) (q (q (w 0xa62b7820b05e6 0xc6562811904f5 0x117c019c007105d 0x171469f842e806b) (w 0x1b541f683310f82 0x18f41a5816d129a 0x23443de81510ba6 0x1fd43a382f3040e)) (q (w 0x1fc43eb87eb123e 0x1fa4474859f0422 0x8441488270c46 0x20d401a80cb0066) (w 0x2a01ac831004e 0x5d44cf80130446 0x1cb42ce855302c2 0x4431187f5004a)))))))) (q (q (q (q (w 0xcbc1a288270e3a 0x146400c802f052a 0xd4294861d08be 0x8400f8005001a) (w 0x87c0138033106a 0x218c1ef400b8066 0x20cc418859f0016 0x1fda008c03308c2)) (q (w 0x20c53d81af0b4e 0x15ac313848f131e 0x3c2c483b30b36 0x14bc41588291066) (w 0x117c28c80190006 0x193c31b80110a52 0x7c002800d0016 0x2292001c03308c2))) (q (q (w 0x117c139400b88c2 0x3e00180330052 0x2c007846110e9 0xd401988350042) (w 0x3e0c580328017 0x2474217802d0c85 0x5412183ed06ee 0x19f2008c5a70b4a)) (q (w 0x23a4179826d0232 0x4441540138fd2 0x6240c7816700ae 0x4c2d38015036e) (w 0x2e9418d8031025e 0x1c0448f88e90fae 0x1fa43f887470e5a 0x145c787f50fd6)))) (q (q (q (w 0xc2b6820b05e6 0x2c0118833001e 0x98c00e8cac8017 0x463ab8093168e) (w 0xcc41a8021104d 0x4e015800b8016 0x402b8333132d 0x13bc3b5874d0022)) (q (w 0x128c1828a5b09ee 0x4c29c800f004e 0x1cb448f88cb0ec6 0x1fd43f587e90fe6) (w 0xc220856d1806 0x6019821f0016 0x600081d11059 0x40028009106d))) (q (q (w 0x2fcc41b40039066 0x12c4003800d105e 0x600080030036 0x1600184610065) (w 0x20c41398079002d 0x1c417882d08d6 0xc30f80230002 0xa)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h56 h58 h59 h64 h76 h91 h108 h114 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2596370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1194,Z2050,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z370,Z4107,Z370,Z370⟩,(R u21 Z1461 21),(R u101 Z2307 101),Z3246⟩,⟨Z695,(R u27 (R u15 Z1570 15) 27),Z2420,Z3515⟩,⟨Z990,(R Z1844 u44 44),(R u114 Z2688 114),Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3918 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1231 u120 120),(R u121 Z2106 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1506,Z2345,Z3303⟩,⟨(R u15 Z741 15),Z1637,(R u108 Z2478 108),Z3570⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R u56 Z2812 56),Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1312 u28 28) u58 58),Z2170,(R u57 Z3124 57)⟩,⟨Z495,Z1527,Z2370,Z3333⟩,⟨Z817,(R u114 Z1757 114),(R Z2615 u59 59),Z3616⟩,⟨(R u85 Z1107 85),(R u37 Z1960 37),(R u56 Z2872 56),Z3810⟩⟩,⟨⟨⟨Z174,Z4038,Z174,Z174⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u108 Z2255 108),Z3192⟩,⟨Z618,Z1547,Z2388,Z3458⟩,⟨Z936,Z1801,(R u56 Z2653 56),Z3656⟩,⟨(R u85 Z1156 85),Z2009,(R u121 Z2931 121),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1199,(R Z2062 u120 120),(R u121 Z2978 121)⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,(R u85 Z1478 85),Z2329,Z3259⟩,⟨Z720,Z1583,Z2437,Z3522⟩,⟨(R Z1011 u28 28),Z1867,Z2753,Z3721⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3928 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1245 57),Z2122,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z459,Z4153,Z459,Z459⟩,Z1512,Z2349,(R Z3315 u120 120)⟩,⟨(R u15 Z748 15),Z1656,(R u121 (R u114 Z2516 114) 121),Z3577⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),Z2823,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1325,(R (R Z2193 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨Z505,Z1533,Z2374,Z3341⟩,⟨Z883,Z1770,Z2626,Z3620⟩,⟨Z1128,(R u37 Z1970 37),(R u56 Z2882 56),Z3820⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4049,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1433,(R u108 Z2263 108),Z3206⟩,⟨Z650,(R u27 Z1554 27),(R u15 Z2392 15),Z3489⟩,⟨(R u27 Z945 27),Z1811,Z2657,Z3663⟩,⟨(R u85 Z1166 85),(R u56 Z2019 56),(R u121 Z2935 121),Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,Z1203,(R u57 Z2070 57),(R u121 Z2982 121)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,(R u85 Z1487 85),Z2335,Z3263⟩,⟨(R u15 Z725 15),Z1609,(R (R Z2456 u44 44) u64 64),Z3540⟩,⟨Z1016,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2778 u50 50) u53 53),Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3933 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),(R (R Z2140 u44 44) u58 58),(R u108 Z3098 108)⟩,⟨Z476,Z1516,Z2358,Z3319⟩,⟨(R u15 Z781 15),Z1723,(R u114 Z2590 114),Z3591⟩,⟨(R u21 Z1077 21),(R u101 Z1936 101),Z2850,Z3773⟩⟩,⟨⟨⟨Z139,Z4019,Z139,Z139⟩,Z1337,(R u108 Z2198 108),Z3166⟩,⟨(R u27 (R u15 Z524 15) 27),Z1539,Z2378,Z3399⟩,⟨(R (R Z908 u17 17) u50 50),Z1775,Z2641,Z3639⟩,⟨(R u21 Z1133 21),Z1983,(R u57 Z2923 57),Z3826⟩⟩,⟨⟨⟨Z291,Z4070,Z291,Z291⟩,(R (R Z1443 u76 76) u91 91),(R u108 (R Z2275 u76 76) 108),Z3210⟩,⟨Z672,(R u27 (R u15 Z1559 15) 27),Z2399,Z3500⟩,⟨(R Z959 u17 17),Z1819,Z2667,Z3670⟩,⟨(R u85 Z1171 85),(R u56 Z2028 56),(R u121 Z2939 121),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1220,(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1500,Z2341,Z3296⟩,⟨(R u15 Z731 15),(R (R Z1629 u28 28) u64 64),(R u108 Z2462 108),Z3564⟩,⟨Z1037,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2799,Z3747⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3943,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1305,Z2152,(R u57 Z3111 57)⟩,⟨(R Z480 u12 12),Z1520,Z2366,Z3325⟩,⟨Z791,(R u114 Z1750 114),Z2594,Z3604⟩,⟨(R u21 Z1083 21),(R u101 Z1941 101),(R (R Z2855 u117 117) u120 120),Z3787⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,(R u27 Z1355 27),(R u108 Z2250 108),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u15 Z530 15),Z1543,Z2383,Z3412⟩,⟨(R u114 Z925 114),(R Z1788 u33 33),Z2645,Z3651⟩,⟨(R u21 Z1143 21),(R u101 Z1996 101),(R u57 Z2927 57),Z3830⟩⟩,⟨⟨⟨Z332,Z4078,Z332,Z332⟩,(R u21 Z1449 21),(R u37 Z2287 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z683,(R u15 Z1563 15),Z2411,Z3509⟩,⟨Z981,(R Z1839 u44 44),Z2681,Z3708⟩,⟨(R u56 Z1189 56),Z2033,(R u121 Z2943 121),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u56 Z1195 56),Z2052,(R u121 Z2975 121)⟩,⟨⟨Z371,Z4111,Z371,Z371⟩,(R u21 Z1462 21),(R u101 Z2311 101),Z3251⟩,⟨Z702,(R u27 Z1571 27),Z2425,Z3517⟩,⟨Z992,(R u108 Z1846 108),(R u114 Z2689 114),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3922 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1235,(R u121 Z2109 121),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1507,Z2346,Z3306⟩,⟨(R u15 Z743 15),Z1653,Z2485,Z3572⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),(R u56 Z2813 56),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1314 u28 28) u58 58),Z2185,(R Z3129 u53 53)⟩,⟨Z502,Z1529,Z2371,Z3335⟩,⟨Z818,(R u114 Z1758 114),(R Z2616 u59 59),Z3617⟩,⟨(R u85 Z1109 85),(R u37 Z1961 37),(R u56 Z2875 56),Z3813⟩⟩,⟨⟨⟨Z177,Z4043,Z177,Z177⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u108 Z2257 108),Z3198⟩,⟨(R u15 Z619 15),Z1548,(R u15 Z2389 15),Z3460⟩,⟨(R u27 Z941 27),Z1808,(R u56 Z2654 56),Z3658⟩,⟨(R u85 Z1157 85),Z2011,(R u121 Z2932 121),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 Z1200 56),(R Z2063 u120 120),(R u121 Z2979 121)⟩,⟨⟨Z401,Z4115,Z401,Z401⟩,(R u85 Z1481 85),Z2330,Z3260⟩,⟨Z721,Z1588,Z2439,Z3524⟩,⟨(R Z1013 u28 28),(R u37 Z1873 37),(R u56 Z2767 56),Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3929 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2124,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z465,Z4165,Z465,Z465⟩,Z1513,Z2351,(R Z3316 u120 120)⟩,⟨(R u15 Z749 15),Z1657,(R u114 Z2586 114),Z3578⟩,⟨(R u85 Z1066 85),(R u101 Z1932 101),Z2824,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1328,(R (R Z2194 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨(R Z507 u76 76),Z1536,Z2375,Z3351⟩,⟨Z894,Z1771,Z2630,Z3632⟩,⟨Z1129,(R u37 Z1971 37),(R (R u56 Z2883 56) u64 64),Z3823⟩⟩,⟨⟨⟨Z284,Z4067,Z284,Z284⟩,Z1435,(R u108 Z2266 108),Z3207⟩,⟨Z651,(R u15 Z1556 15),Z2394,Z3491⟩,⟨Z946,(R Z1813 u97 97),(R u56 Z2664 56),Z3665⟩,⟨(R u85 Z1167 85),Z2022,(R u121 Z2936 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1213,(R u57 Z2074 57),(R u121 Z3026 121)⟩,⟨⟨Z405,Z4123,Z405,Z405⟩,(R u85 Z1488 85),Z2336,Z3291⟩,⟨(R u15 Z727 15),Z1614,(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨Z1017,(R u101 Z1889 101),(R u114 Z2796 114),Z3737⟩⟩,⟨⟨⟨Z88,(R (R Z3937 u12 12) u76 76),Z88,Z88⟩,(R u121 Z1280 121),(R (R Z2141 u44 44) u58 58),Z3100⟩,⟨Z477,Z1517,Z2359,Z3321⟩,⟨(R u15 Z785 15),Z1727,(R u114 Z2591 114),Z3598⟩,⟨(R u21 Z1078 21),(R u101 Z1937 101),Z2851,Z3774⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,Z1338,(R u108 Z2201 108),Z3167⟩,⟨(R u15 Z525 15),Z1540,Z2379,Z3401⟩,⟨(R u114 Z922 114),Z1782,Z2642,Z3641⟩,⟨(R u21 Z1140 21),(R u101 Z1985 101),(R u57 Z2924 57),Z3827⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1444 u76 76) u91 91),Z2276,Z3211⟩,⟨Z674,(R u27 Z1560 27),(R u15 Z2400 15),Z3501⟩,⟨Z968,Z1822,(R u114 Z2675 114),Z3680⟩,⟨Z1182,Z2029,(R u121 Z2940 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3895 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1222,(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨⟨Z429,Z4132,Z429,Z429⟩,Z1501,Z2342,Z3297⟩,⟨(R u15 Z734 15),(R (R Z1631 u28 28) u64 64),(R u108 Z2467 108),Z3566⟩,⟨Z1038,Z1905,(R (R Z2803 u117 117) u120 120),Z3749⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1309 u28 28),(R u108 Z2154 108),(R u57 Z3112 57)⟩,⟨(R Z481 u12 12),Z1521,Z2367,Z3327⟩,⟨Z792,(R u114 Z1752 114),Z2606,Z3613⟩,⟨(R u21 Z1085 21),Z1957,(R (R Z2856 u117 117) u120 120),Z3789⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4031,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u27 Z1358 27),(R u108 Z2251 108),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1544,Z2385,Z3415⟩,⟨(R u114 Z927 114),(R Z1791 u33 33),Z2646,Z3652⟩,⟨(R u21 Z1144 21),(R u101 Z1997 101),(R u57 Z2928 57),Z3831⟩⟩,⟨⟨⟨Z333,Z4103,Z333,Z333⟩,(R u21 Z1452 21),(R u37 Z2290 37),(R (R Z3234 u59 59) u64 64)⟩,⟨Z684,(R u27 (R u15 Z1565 15) 27),Z2413,Z3510⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1840 u44 44),Z2682,Z3710⟩,⟨Z1190,Z2042,(R u121 Z2944 121),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1196,Z2055,(R u121 Z2976 121)⟩,⟨⟨Z377,Z4112,Z377,Z377⟩,Z1470,(R u101 Z2320 101),Z3252⟩,⟨Z718,(R u27 (R u15 Z1572 15) 27),(R Z2430 u79 79),Z3519⟩,⟨Z995,(R u108 Z1859 108),Z2693,Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3923 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2112 u97 97),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1510,Z2347,Z3309⟩,⟨(R u15 Z744 15),Z1654,Z2488,Z3574⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1911 37),(R u56 Z2814 56),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1317,Z2188,(R u121 Z3132 121)⟩,⟨Z503,Z1530,Z2372,Z3337⟩,⟨Z819,(R Z1760 u97 97),(R Z2618 u59 59),Z3618⟩,⟨(R u85 Z1111 85),(R u37 Z1962 37),(R (R u56 Z2880 56) u64 64),Z3816⟩⟩,⟨⟨⟨Z183,Z4047,Z183,Z183⟩,(R (R u27 Z1367 27) u59 59),(R u108 Z2260 108),Z3199⟩,⟨(R u15 Z622 15),Z1550,Z2390,Z3467⟩,⟨Z943,Z1809,Z2655,Z3660⟩,⟨(R u85 Z1158 85),Z2016,(R u121 Z2933 121),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 Z1201 56),Z2064,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,(R u85 Z1482 85),Z2332,Z3261⟩,⟨Z722,(R (R Z1600 u79 79) u91 91),Z2444,Z3525⟩,⟨(R Z1014 u28 28),(R u37 Z1875 37),(R u56 Z2768 56),Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3930 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2135,(R u108 Z3090 108)⟩,⟨⟨Z466,Z4166,Z466,Z466⟩,Z1514,Z2353,Z3317⟩,⟨Z777,Z1658,(R u114 Z2588 114),Z3579⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1934 101),(R Z2832 u53 53),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1335,(R (R Z2195 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨(R Z509 u76 76),Z1537,Z2376,Z3352⟩,⟨Z897,Z1773,Z2636,Z3635⟩,⟨(R u21 Z1130 21),(R u37 Z1972 37),(R (R u56 Z2884 56) u64 64),Z3824⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,Z1438,(R u108 (R Z2271 u76 76) 108),Z3208⟩,⟨(R (R Z670 u69 69) u79 79),Z1557,(R u15 Z2395 15),Z3495⟩,⟨(R u27 Z954 27),(R Z1814 u97 97),(R u56 Z2665 56),Z3666⟩,⟨(R u85 Z1168 85),(R u56 Z2023 56),(R u121 Z2937 121),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1216,(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,(R u85 Z1490 85),Z2339,Z3293⟩,⟨(R u15 Z729 15),(R Z1627 u28 28),(R (R Z2460 u44 44) u64 64),Z3551⟩,⟨Z1018,(R u101 Z1891 101),(R u114 Z2797 114),Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3938 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1282 u81 81) u91 91),(R (R Z2143 u44 44) u58 58),Z3105⟩,⟨Z478,Z1518,Z2361,Z3322⟩,⟨(R u15 Z786 15),(R (R Z1735 u33 33) u50 50),(R u114 Z2592 114),Z3601⟩,⟨(R u21 Z1080 21),(R u101 Z1938 101),Z2852,Z3784⟩⟩,⟨⟨⟨Z151,Z4024,Z151,Z151⟩,Z1339,(R u108 Z2205 108),Z3168⟩,⟨(R u27 Z528 27),Z1541,Z2381,Z3408⟩,⟨Z923,Z1785,Z2643,Z3644⟩,⟨(R u21 Z1141 21),(R u101 Z1987 101),(R u57 Z2925 57),Z3828⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4076,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1445 u76 76) u91 91),(R u37 Z2278 37),Z3227⟩,⟨Z678,(R u15 Z1561 15),(R u15 Z2401 15),Z3505⟩,⟨Z969,Z1825,(R u114 Z2676 114),Z3690⟩,⟨Z1187,(R u56 Z2030 56),(R u121 Z2941 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3900,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1225,(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1503,Z2343,Z3300⟩,⟨(R u15 Z736 15),(R (R Z1632 u28 28) u64 64),(R u108 Z2472 108),Z3568⟩,⟨Z1039,(R u37 Z1906 37),Z2806,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3946,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2158 108),(R u57 Z3117 57)⟩,⟨Z491,Z1524,Z2368,Z3328⟩,⟨Z793,(R u114 Z1754 114),Z2610,Z3614⟩,⟨(R u85 Z1103 85),Z1958,(R u56 Z2862 56),Z3791⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4033,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u108 Z2252 108),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u27 Z532 27),Z1545,(R u15 Z2386 15),Z3420⟩,⟨(R u114 Z929 114),Z1797,Z2647,Z3653⟩,⟨(R u21 Z1145 21),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3832⟩⟩,⟨⟨⟨Z336,Z4104,Z336,Z336⟩,(R u21 Z1455 21),Z2299,(R (R Z3236 u59 59) u64 64)⟩,⟨Z687,(R u27 Z1566 27),Z2414,Z3512⟩,⟨(R (R Z988 u81 81) u91 91),(R Z1842 u44 44),Z2683,Z3712⟩,⟨(R u56 Z1191 56),Z2046,(R u121 Z2945 121),Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3876,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u56 Z1197 56),(R Z2058 u120 120),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z379,Z4113,Z379,Z379⟩,(R u85 Z1475 85),Z2325,Z3258⟩,⟨Z719,(R u15 Z1573 15),Z2435,Z3521⟩,⟨Z1001,(R u108 Z1861 108),(R Z2698 u120 120),Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3925 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1242 57),Z2117,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,Z1511,Z2348,(R Z3314 u120 120)⟩,⟨(R u15 Z747 15),Z1655,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3575⟩,⟨(R u85 Z1060 85),(R u37 Z1912 37),(R u56 Z2815 56),Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1322,(R (R Z2191 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨Z504,Z1532,Z2373,Z3339⟩,⟨Z823,Z1765,(R Z2619 u59 59),Z3619⟩,⟨(R u85 Z1112 85),(R u37 Z1969 37),(R (R u56 Z2881 56) u64 64),Z3817⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,Z1431,(R u108 Z2261 108),Z3205⟩,⟨(R Z643 u5 5),Z1553,(R u15 Z2391 15),Z3488⟩,⟨(R u27 Z944 27),Z1810,Z2656,Z3661⟩,⟨(R u85 Z1159 85),(R u56 Z2017 56),(R u121 Z2934 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3881,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u56 Z1202 56),(R u57 Z2067 57),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,(R u85 Z1484 85),Z2333,Z3262⟩,⟨Z723,Z1606,Z2450,Z3539⟩,⟨(R Z1015 u28 28),(R u37 Z1879 37),(R u56 Z2769 56),Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3931 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1268 121),(R (R Z2138 u44 44) u58 58),(R u108 Z3097 108)⟩,⟨⟨Z469,Z4167,Z469,Z469⟩,Z1515,Z2354,Z3318⟩,⟨(R u15 Z780 15),Z1712,(R u114 Z2589 114),Z3589⟩,⟨Z1076,(R u101 Z1935 101),Z2849,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1336,(R u108 Z2197 108),Z3158⟩,⟨Z512,Z1538,Z2377,Z3359⟩,⟨(R (R Z906 u17 17) u50 50),Z1774,Z2639,Z3637⟩,⟨(R u21 Z1131 21),(R u37 Z1974 37),(R (R u56 Z2885 56) u64 64),Z3825⟩⟩,⟨⟨⟨Z288,Z4069,Z288,Z288⟩,(R (R Z1441 u76 76) u91 91),(R u108 (R Z2273 u76 76) 108),Z3209⟩,⟨Z671,(R u27 Z1558 27),(R u15 Z2398 15),Z3496⟩,⟨(R u27 Z956 27),Z1818,(R u56 Z2666 56),Z3668⟩,⟨(R u85 Z1170 85),(R u56 Z2025 56),(R u121 Z2938 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1219,(R u57 Z2080 57),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1493 85),Z2340,Z3294⟩,⟨(R u15 Z730 15),(R (R Z1628 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3563⟩,⟨Z1036,(R u101 Z1895 101),(R u114 Z2798 114),Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3939 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1288,(R u108 Z2145 108),(R u57 Z3106 57)⟩,⟨Z479,Z1519,Z2365,Z3323⟩,⟨(R u15 Z787 15),(R (R Z1737 u33 33) u50 50),(R u114 Z2593 114),Z3602⟩,⟨(R u21 Z1081 21),(R u101 Z1939 101),(R (R Z2853 u117 117) u120 120),Z3786⟩⟩,⟨⟨⟨Z157,Z4025,Z157,Z157⟩,Z1340,Z2222,Z3178⟩,⟨(R u27 (R u15 Z529 15) 27),Z1542,Z2382,Z3410⟩,⟨(R u114 Z924 114),(R Z1787 u33 33),Z2644,Z3645⟩,⟨(R u21 Z1142 21),(R u101 Z1995 101),(R u57 Z2926 57),Z3829⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4077,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1447,(R u37 Z2284 37),(R (R Z3232 u59 59) u64 64)⟩,⟨Z681,Z1562,(R u15 Z2402 15),Z3506⟩,⟨Z972,Z1831,(R u114 Z2677 114),Z3707⟩,⟨Z1188,(R u56 Z2031 56),(R u121 Z2942 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3906,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1230 u120 120),(R u121 Z2102 121),Z3052⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1504,Z2344,Z3302⟩,⟨(R u15 Z740 15),Z1633,(R u108 Z2474 108),Z3569⟩,⟨Z1041,(R u37 Z1907 37),(R u56 Z2811 56),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1311 u28 28) u58 58),Z2168,(R u57 Z3118 57)⟩,⟨Z492,Z1525,Z2369,Z3331⟩,⟨Z797,(R u114 Z1755 114),Z2613,Z3615⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),(R u56 Z2871 56),Z3792⟩⟩,⟨⟨⟨Z173,Z4035,Z173,Z173⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u108 Z2254 108),(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1546,Z2387,Z3449⟩,⟨(R Z930 u81 81),Z1799,(R u56 Z2652 56),Z3654⟩,⟨Z1154,(R u101 Z2000 101),(R u121 Z2930 121),Z3833⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4105,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1456 21),(R u101 Z2304 101),(R Z3237 u59 59)⟩,⟨Z690,(R u15 Z1569 15),Z2416,Z3514⟩,⟨Z989,(R Z1843 u44 44),(R u114 Z2687 114),Z3713⟩,⟨Z1193,Z2048,(R u121 Z2973 121),Z3872⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
