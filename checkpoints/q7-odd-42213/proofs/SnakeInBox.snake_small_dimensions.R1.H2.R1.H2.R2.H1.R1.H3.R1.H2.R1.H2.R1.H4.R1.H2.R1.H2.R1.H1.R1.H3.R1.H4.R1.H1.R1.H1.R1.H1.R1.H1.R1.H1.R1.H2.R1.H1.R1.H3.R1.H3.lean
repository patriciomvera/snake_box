import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2713900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 16913186902) (lf 99517145063557) (lf 99517145063557)) (lf 17114325175) (lf 123709890928797)) (node (node (lf 110510650499207) (lf 3457353) (lf 110510650499207) (lf 110510650499207)) (lf 1417379) (lf 118211393151111) (lf 13208364209916567371814)) (node (node (lf 10537345157) (lf 3309947) (lf 10537345157) (lf 10537345157)) (lf 3691421747) (lf 7449747535) (lf 17114718439)) (node (node (lf 10478164998020239958028) (lf 117659019165736) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 136901614182553) (lf 1540282755446259734) (lf 69826438225983))) (node (node (node (lf 2483101701) (lf 3506473) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199943) (lf 139653412798566) (lf 30239724199943) (lf 30239724199943)) (lf 680003) (lf 69825364418639)) (node (node (lf 9887797121271134814221) (lf 3359063) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11879686285) (lf 12101424440460528091144) (lf 1621353597059760200)) (node (node (lf 30238247673863) (lf 15771762704) (lf 30238247673863) (lf 30238247673863)) (lf 1387141674136125476) (lf 53331750412305) (lf 1712305)) (node (node (lf 855771900466610318) (lf 116560447045686) (lf 855771900466610318) (lf 855771900466610318)) (lf 16845856923) (lf 119311441764505) (lf 2072825))) (node (node (node (lf 4764803079) (lf 3473717) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 97926681115943859833552900) (lf 53332689952801)) (node (node (lf 13892722831) (lf 3539297) (lf 13892722831) (lf 13892722831)) (lf 11879702671) (lf 745551) (lf 15638241449)) (node (node (lf 118207768879239) (lf 10940022812) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036711958) (lf 15101206673) (lf 1859795)) (node (node (lf 10805813401) (lf 13422362691) (lf 10805813401) (lf 10805813401)) (lf 106115557138605) (lf 9150593986187843240088) (lf 3318163))) (node (node (node (lf 22541129293831) (lf 3408193) (lf 22541129293831) (lf 22541129293831)) (lf 128105521160359) (lf 56630151028807) (lf 55531981545509)) (node (node (lf 7674638256168252833928) (lf 3244397) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215841098488869093392) (lf 7315497029) (lf 1639370194860736556)) (node (node (lf 12416458905) (lf 14228414548) (lf 12416458905) (lf 12416458905)) (lf 101717107974297) (lf 51132995625029) (lf 1121531562716496056)) (node (node (lf 1368227) (lf 16644636744) (lf 1368227) (lf 1368227)) (lf 35738356211759) (lf 14698569883) (lf 3440913)))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 16644833376) (lf 125905692565637) (lf 125905692565637)) (lf 35738356260913) (lf 121510330736797)) (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (lf 1532067) (lf 7896134315035445444742) (lf 127008828350631)) (node (node (lf 14295441541) (lf 3408255) (lf 14295441541) (lf 14295441541)) (lf 3691405331) (lf 14027448519) (lf 140203773452495)) (node (node (lf 121506572230797) (lf 16912810024) (lf 121506572230797) (lf 121506572230797)) (lf 9150449853405433495704) (lf 122610110881943) (lf 1720444884026638398))) (node (node (node (lf 1122437) (lf 3244331) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 2064619) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728707) (lf 15101321431)) (node (node (lf 112709673787525) (lf 3490135) (lf 112709673787525) (lf 112709673787525)) (lf 12684992653) (lf 114912455614661) (lf 15638257893)) (node (node (lf 47832446984199) (lf 10939990040) (lf 47832446984199) (lf 47832446984199)) (lf 169328817643556) (lf 12396576851988690042896) (lf 1007667)) (node (node (lf 999903581619536014) (lf 16644489270) (lf 999903581619536014) (lf 999903581619536014)) (lf 35738222026781) (lf 119311441666201) (lf 2072769))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (lf 22542605918217) (lf 125908377215173) (lf 1585320401457250336)) (node (node (lf 1187857) (lf 3391845) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 1794253) (lf 16712016073)) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091751) (lf 5704933395) (lf 17114800375)) (node (node (lf 10805780625) (lf 15301640259) (lf 10805780625) (lf 10805780625)) (lf 139101174472861) (lf 6376104027) (lf 3449251))) (node (node (node (lf 22541129293829) (lf 3547567) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034123428) (lf 56630687948871) (lf 13134550210374361710628)) (node (node (lf 10109185075051814371347) (lf 3244399) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 106114751783057) (lf 14832771277) (lf 16980484301)) (node (node (lf 14564139161) (lf 15302156388) (lf 14564139161) (lf 14564139161)) (lf 136902151184567) (lf 186922681647172) (lf 8255135803)) (node (node (lf 29140078370853) (lf 123159530176596) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672815) (lf 53332555816989) (lf 3227927)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 15301697636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208975238779502624) (lf 9298167940976811278492)) (node (node (lf 110511187370117) (lf 3342667) (lf 110511187370117) (lf 110511187370117)) (lf 4094042157) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 14295670941) (lf 83572547584016) (lf 14295670941) (lf 14295670941)) (lf 12148170899) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 121508719730829) (lf 116560312827956) (lf 121508719730829) (lf 121508719730829)) (lf 4094124059) (lf 8191327264458147414166) (lf 9408965512754617893054))) (node (node (node (lf 11074117765) (lf 3359023) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 17047683198) (lf 127005338443943) (lf 127005338443943)) (lf 55530505183301) (lf 17114587355)) (node (node (lf 112711552966797) (lf 3293533) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 119310502109321) (lf 16712016103)) (node (node (lf 10256777044238822162438) (lf 13087473688) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 103916265447589) (lf 14027448465) (lf 1666398938913718322)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 35738221912093) (lf 136903762026697) (lf 1144052860462039232))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (lf 57727649128457) (lf 117111747289221) (lf 15101206689)) (node (node (lf 82209907429036952849055752) (lf 3359079) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 1794243) (lf 893035)) (node (node (lf 118209782145159) (lf 123155772080156) (lf 118209782145159) (lf 118209782145159)) (lf 7010591510958326464662) (lf 14430150867) (lf 17114783975)) (node (node (lf 106113677893785) (lf 2064451) (lf 106113677893785) (lf 106113677893785)) (lf 139100905906333) (lf 6376087635) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 98531217821735768159698950) (lf 1062977070778040484)) (node (node (lf 1728659) (lf 3482023) (lf 1728659) (lf 1728659)) (lf 11879686313) (lf 13758931085) (lf 139104127590573)) (node (node (lf 10537361555) (lf 2031779) (lf 10537361555) (lf 10537361555)) (lf 106115288703145) (lf 121510330785989) (lf 16980598971)) (node (node (lf 55528088969221) (lf 16644735060) (lf 55528088969221) (lf 55528088969221)) (lf 106115691372719) (lf 12839352759550854397980) (lf 3375385)))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 139653278580836) (lf 56628003282983) (lf 56628003282983)) (lf 12953460897) (lf 53332690001999)) (node (node (lf 110512261177481) (lf 3424597) (lf 110512261177481) (lf 110512261177481)) (lf 4094009357) (lf 57729796874309) (lf 57731273498697)) (node (node (lf 954862087519223940) (lf 105562780467216) (lf 954862087519223940) (lf 954862087519223940)) (lf 6863008549520194945170) (lf 16040714383) (lf 1958065)) (node (node (lf 14966841505) (lf 139650057355316) (lf 14966841505) (lf 14966841505)) (lf 16845873339) (lf 9076798001593970114710) (lf 17114833089))) (node (node (node (lf 13221798021) (lf 3277107) (lf 13221798021) (lf 13221798021)) (lf 100617059360903) (lf 55531042086981) (lf 9371954918371161194702)) (node (node (lf 1216014783430647814) (lf 3408225) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449600047) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 10268893319) (lf 123155503644696) (lf 10268893319) (lf 10268893319)) (lf 1499191) (lf 14027432081) (lf 2023603)) (node (node (lf 35736342700049) (lf 15772155968) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187741) (lf 136904298930329) (lf 3227907))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929608) (lf 8412634141899923931268) (lf 106993846205060452603936802)) (node (node (lf 7674566190327676371080) (lf 3228009) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605737) (lf 6241787981) (lf 1941739)) (node (node (lf 153933305790472) (lf 12215148598) (lf 153933305790472) (lf 153933305790472)) (lf 9076653869361651826838) (lf 14430134419) (lf 16577781943)) (node (node (lf 319523) (lf 116561655005256) (lf 319523) (lf 319523)) (lf 9298023808193998979228) (lf 16846135515) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 876591) (lf 127008023060679) (lf 61029942616135)) (node (node (lf 14295441555) (lf 3252619) (lf 14295441555) (lf 14295441555)) (lf 12953460905) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 981886983818403986) (lf 98967321215016) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280857) (lf 1761367) (lf 16980599005)) (node (node (lf 88255274378863047984037892) (lf 125358687682646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866551) (lf 121510733455517) (lf 3490073))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 139652339056726) (lf 125906229469349) (lf 125906229469349)) (lf 17114325167) (lf 123709890863261)) (node (node (lf 92919001325703) (lf 3490121) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 127007486173319) (lf 13208337187768711561254)) (node (node (lf 12147990681) (lf 3416479) (lf 12147990681) (lf 12147990681)) (lf 3959857203) (lf 6375989319) (lf 16040911055)) (node (node (lf 10805813403) (lf 123156577386536) (lf 10805813403) (lf 10805813403)) (lf 7084382990303170461848) (lf 119311441748167) (lf 1720444884832075870))) (node (node (node (lf 4630585349) (lf 3522857) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 2031723) (lf 56628540203047) (lf 56628540203047)) (lf 811075) (lf 123710025195735)) (node (node (lf 9887797121271134789636) (lf 3408215) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12684992677) (lf 12101532526851584983048) (lf 1621353597059760168)) (node (node (lf 47830433718279) (lf 16644177936) (lf 47830433718279) (lf 47830433718279)) (lf 169328817643570) (lf 53331750395977) (lf 1071986469257216176)) (node (node (lf 999887088542466190) (lf 117659958689846) (lf 999887088542466190) (lf 999887088542466190)) (lf 9224227824150620029082) (lf 123709622509769) (lf 16980582625))) (node (node (node (lf 2617434119) (lf 3506485) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 117111747322053) (lf 1585320401457348688)) (node (node (lf 11745222791) (lf 3309923) (lf 11745222791) (lf 11745222791)) (lf 16040468655) (lf 12175328519692063703106) (lf 136904835899593)) (node (node (lf 118209782161559) (lf 92369446043676) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 1728595) (lf 1859763)) (node (node (lf 10805813393) (lf 14228676692) (lf 10805813393) (lf 10805813393)) (lf 106115557138589) (lf 9150593986187843141784) (lf 3326211))) (node (node (node (lf 22541666164743) (lf 3440961) (lf 22541666164743) (lf 22541666164743)) (lf 97318121808009) (lf 56630687899719) (lf 57731139018789)) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 5167947789) (lf 16980484325)) (node (node (lf 14563942553) (lf 14362632278) (lf 14563942553) (lf 14563942553)) (lf 136901614297269) (lf 1531274456545771588) (lf 2056315)) (node (node (lf 1466531) (lf 16913072200) (lf 1466531) (lf 1466531)) (lf 69823350956087) (lf 9224371956933029675162) (lf 3358995)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 16913268832) (lf 125906229436549) (lf 125906229436549)) (lf 11806208975238779502624) (lf 139103053717661)) (node (node (lf 92918464454789) (lf 3244363) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064430754) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 14295670937) (lf 3441023) (lf 14295670937) (lf 14295670937)) (lf 92484965266054652776169490) (lf 14966989007) (lf 140203773452463)) (node (node (lf 10805813389) (lf 139649252048936) (lf 10805813389) (lf 10805813389)) (lf 9150449853405299277976) (lf 119311441649815) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3260715) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 17046683755) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1859779) (lf 15101321423)) (node (node (lf 95118293082253) (lf 3539287) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 119310502125765) (lf 136904835916005)) (node (node (lf 10256632912558071889926) (lf 92369177608216) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101716973740197) (lf 14027448521) (lf 811091)) (node (node (lf 999903581216882830) (lf 16912924726) (lf 999903581216882830) (lf 999903581216882830)) (lf 33539064504349) (lf 136903762043033) (lf 16980385985))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 117111478853765) (lf 1585320401323032608)) (node (node (lf 44532435656713) (lf 3457381) (lf 44532435656713) (lf 44532435656713)) (lf 16040583343) (lf 1925325) (lf 16712016041)) (node (node (lf 12282159239) (lf 13087506460) (lf 12282159239) (lf 12282159239)) (lf 101717107859607) (lf 6107619411) (lf 16712130791)) (node (node (lf 12953329817) (lf 15302418532) (lf 12953329817) (lf 12953329817)) (lf 103915996946589) (lf 6241869907) (lf 3457285))) (node (node (node (lf 22541666164741) (lf 3178821) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 56630687883271) (lf 13134568226422339960868)) (node (node (lf 1237139) (lf 3285391) (lf 1237139) (lf 1237139)) (lf 11879702673) (lf 15906513101) (lf 16980484269)) (node (node (lf 7969822190145161576584) (lf 15436374118) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 1531274456545771588) (lf 13946306040904549089338)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (lf 11732696719070832541742) (lf 53332555767885) (lf 3277079)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 15772450916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187619047604256) (lf 1826911)) (node (node (lf 110512261111941) (lf 3178833) (lf 110512261111941) (lf 110512261111941)) (lf 7315267629) (lf 57729259987013) (lf 9076843046387410583718)) (node (node (lf 14295670917) (lf 85771570872336) (lf 14295670917) (lf 14295670917)) (lf 12550856883) (lf 16040714439) (lf 1958125)) (node (node (lf 8117414157133615939724) (lf 123157382692916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8254890043) (lf 9076798002144061571222) (lf 17114833145))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 17047715966) (lf 100616656707719) (lf 100616656707719)) (lf 55531042054213) (lf 14967038159)) (node (node (lf 918820095555379332) (lf 3342685) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449485359) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 10268893331) (lf 109961363914776) (lf 10268893331) (lf 10268893331)) (lf 12416622757) (lf 14027432137) (lf 2056439)) (node (node (lf 35736342732817) (lf 117660629778496) (lf 35736342732817) (lf 35736342732817)) (lf 33538661785629) (lf 119311307448473) (lf 3162371))) (node (node (node (lf 13355835527) (lf 3178813) (lf 13355835527) (lf 13355835527)) (lf 10920688686960707141640) (lf 125907840311429) (lf 8302034753247350751392)) (node (node (lf 114908697043081) (lf 3424615) (lf 114908697043081) (lf 114908697043081)) (lf 35737416622121) (lf 1053962173398220994) (lf 909419)) (node (node (lf 7896026202252887867526) (lf 16644276252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9076653869361651925158) (lf 14698586323) (lf 17114783959)) (node (node (lf 123705863938201) (lf 2064579) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 6376087579) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 118211393167559) (lf 1044961022799544484)) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 15906611405) (lf 130307497500845)) (node (node (lf 12550643867) (lf 2064419) (lf 12550643867) (lf 12550643867)) (lf 136902151184565) (lf 14564368581) (lf 17114816731)) (node (node (lf 55528894341157) (lf 16913170516) (lf 55528894341157) (lf 55528894341157)) (lf 12953575607) (lf 123709890978005) (lf 3408153)))) (node (node (node (node (lf 873787397950718084) (lf 3408169) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546759) (lf 15435915366) (lf 30239321546759) (lf 30239321546759)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 110512261243017) (lf 3473749) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 44535120437257) (lf 57731273498665)) (node (node (lf 1237015) (lf 116557896908816) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 8781650092566125265038) (lf 1941713)) (node (node (lf 12819062927) (lf 105565330604086) (lf 12819062927) (lf 12819062927)) (lf 12819325083) (lf 123709622509781) (lf 2089209))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 55531042021381) (lf 1843297)) (node (node (lf 9731956871) (lf 3440993) (lf 9731956871) (lf 9731956871)) (lf 91277957943850287122137102) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 12282175639) (lf 125354526933016) (lf 12282175639) (lf 12282175639)) (lf 30239992635415) (lf 15101206729) (lf 2056419)) (node (node (lf 53328528744465) (lf 16644571200) (lf 53328528744465) (lf 53328528744465)) (lf 103916399665309) (lf 136903761928345) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 3162431) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331913224) (lf 8412670172895966150788) (lf 15504023779)) (node (node (lf 7674638247921714299016) (lf 3309929) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 7315529805) (lf 1958123)) (node (node (lf 1261025489527685128) (lf 12886237248) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9076653868811560468630) (lf 14698569875) (lf 16577650871)) (node (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (lf 1564735) (lf 14832853147) (lf 3326221))) (node (node (node (lf 79791760605864921497911300) (lf 3375433) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876603) (lf 118210990497927) (lf 57731273252903)) (node (node (lf 12147990675) (lf 3449251) (lf 12147990675) (lf 12147990675)) (lf 11879653521) (lf 1695823) (lf 69826438094895)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 1540282755446358086) (lf 16980484317)) (node (node (lf 99517413531813) (lf 126458199326806) (lf 99517413531813) (lf 99517413531813)) (lf 17114325179) (lf 139103053766813) (lf 3522841))))) (node (node (node (node (node (lf 548869) (lf 3440925) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 125359358771296) (lf 125905424130181) (lf 125905424130181)) (lf 9371810785588751548590) (lf 139103322218653)) (node (node (lf 110511187370119) (lf 3539273) (lf 110511187370119) (lf 110511187370119)) (lf 1532079) (lf 127008023044231) (lf 13208364209916567142438)) (node (node (lf 14295474329) (lf 3359103) (lf 14295474329) (lf 14295474329)) (lf 3557187603) (lf 7449731143) (lf 16040911023)) (node (node (lf 10537361549) (lf 125355600674856) (lf 10537361549) (lf 10537361549)) (lf 9150449853405433594024) (lf 122610110881991) (lf 1720444884832075838))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137479) (lf 2031851) (lf 56628540137479) (lf 56628540137479)) (lf 1614019) (lf 15101321435)) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 12101532530700077023240) (lf 1621353597059530792)) (node (node (lf 47832447000599) (lf 16912613392) (lf 47832447000599) (lf 47832447000599)) (lf 169328347856932) (lf 53331750395921) (lf 1007715)) (node (node (lf 999903581619568790) (lf 125356540198966) (lf 999903581619568790) (lf 999903581619568790)) (lf 1548349) (lf 123709622509721) (lf 16980582593))) (node (node (node (lf 4764917767) (lf 3522869) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 125907840344261) (lf 12986944728738600452128)) (node (node (lf 13892706439) (lf 3342691) (lf 13892706439) (lf 13892706439)) (lf 12819226791) (lf 1695949) (lf 136904835899561)) (node (node (lf 12282159251) (lf 98966515908636) (lf 12282159251) (lf 12282159251)) (lf 1396149973036613654) (lf 5839167571) (lf 1728691)) (node (node (lf 12953329821) (lf 14362894422) (lf 12953329821) (lf 12953329821)) (lf 139101174472885) (lf 9150593986187708924056) (lf 3350935))) (node (node (node (lf 40133852209159) (lf 3506497) (lf 40133852209159) (lf 40133852209159)) (lf 101716168319113) (lf 47833655336967) (lf 13134568226422340206660)) (node (node (lf 1812127763) (lf 3342701) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 7315628109) (lf 15906676941)) (node (node (lf 12416393353) (lf 15033720928) (lf 12416393353) (lf 12416393353)) (lf 106115288719529) (lf 1531274456545771588) (lf 8523833435)) (node (node (lf 1859747) (lf 139651399532616) (lf 1859747) (lf 1859747)) (lf 69823350956079) (lf 1810525) (lf 3391763)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047702576) (lf 139103053652125)) (node (node (lf 110510650499205) (lf 3260747) (lf 110510650499205) (lf 110510650499205)) (lf 1417261) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 12147990661) (lf 3506559) (lf 12147990661) (lf 12147990661)) (lf 12282405043) (lf 16040730831) (lf 131407143362735)) (node (node (lf 12684861581) (lf 100067638165556) (lf 12684861581) (lf 12684861581)) (lf 4228358203) (lf 135804653068487) (lf 17114816735))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 17047576702) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 140202699612375)) (node (node (lf 112710479126669) (lf 3178845) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 10256777027746147745798) (lf 98966247473176) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12416622771) (lf 114912858284177) (lf 811059)) (node (node (lf 1318945) (lf 13087801408) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 123709622493385) (lf 2040033))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (lf 57727649128487) (lf 125907571875973) (lf 15101305041)) (node (node (lf 44533509398537) (lf 3506533) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 1695939) (lf 15638012073)) (node (node (lf 14429642887) (lf 116558702215196) (lf 14429642887) (lf 14429642887)) (lf 105015642841255) (lf 5839151123) (lf 16712130775)) (node (node (lf 15100813465) (lf 2031683) (lf 15100813465) (lf 15100813465)) (lf 139100905971885) (lf 8255152219) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 3227973) (lf 40133852209157) (lf 40133852209157)) (lf 8560118005452542083208) (lf 98530627489893313900199942) (lf 125909316706469)) (node (node (lf 1269907) (lf 3309935) (lf 1269907) (lf 1269907)) (lf 106114751766697) (lf 14832738501) (lf 15906480301)) (node (node (lf 1270064576834273307) (lf 1925283) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 136901614297257) (lf 186923151433796) (lf 17114833147)) (node (node (lf 29139809902597) (lf 14227955796) (lf 29139809902597) (lf 29139809902597)) (lf 106115691405495) (lf 53332555767837) (lf 3293463)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 16644866148) (lf 1368103) (lf 1368103)) (lf 1441187618913386528) (lf 53332690034775)) (node (node (lf 92919001391241) (lf 3375445) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 40136939708425) (lf 9076870068535266164902)) (node (node (lf 810733705035399300) (lf 92368640737296) (lf 810733705035399300) (lf 810733705035399300)) (lf 12282388627) (lf 13893165199) (lf 16040960177)) (node (node (lf 10805797007) (lf 16644472884) (lf 10805797007) (lf 10805797007)) (lf 4228341787) (lf 9076770979996205891734) (lf 2089213))) (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (lf 127005875314855) (lf 46734143692805) (lf 17114587351)) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 7969930299079227113608) (lf 15638257833)) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (lf 12685058213) (lf 114912724066449) (lf 2023651)) (node (node (lf 53328528777233) (lf 123158187999296) (lf 53328528777233) (lf 53328528777233)) (lf 11658617006051033448476) (lf 136903762026649) (lf 3187075))) (node (node (node (lf 11208417415) (lf 3244349) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929636) (lf 125908377182341) (lf 1859683)) (node (node (lf 114910844559501) (lf 3457383) (lf 114910844559501) (lf 114910844559501)) (lf 26941189333009) (lf 1679437) (lf 876643)) (node (node (lf 1253401) (lf 16912711708) (lf 1253401) (lf 1253401)) (lf 9076653869361651925142) (lf 14295916691) (lf 17114783927)) (node (node (lf 8265006124671490523280) (lf 17046683715) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9298023808194401697948) (lf 14967087323) (lf 3178761))) (node (node (node (lf 40134926016521) (lf 3227975) (lf 40134926016521) (lf 40134926016521)) (lf 483373) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 10537345171) (lf 3391859) (lf 10537345171) (lf 10537345171)) (lf 11879686289) (lf 14832738445) (lf 1957999)) (node (node (lf 14698127515) (lf 2064547) (lf 14698127515) (lf 14698127515)) (lf 101716973658265) (lf 14832804037) (lf 16846119099)) (node (node (lf 55528357404677) (lf 139652204838996) (lf 55528357404677) (lf 55528357404677)) (lf 12953575599) (lf 123709890977949) (lf 3424537)))) (node (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 16644882534) (lf 56628540153895) (lf 56628540153895)) (lf 565315) (lf 69825498701903)) (node (node (lf 6198790635083801870468) (lf 3490133) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 57729796874249) (lf 57731273269289)) (node (node (lf 30238247673875) (lf 117657408552976) (lf 30238247673875) (lf 30238247673875)) (lf 33538661834789) (lf 1712209) (lf 1941681)) (node (node (lf 14966841499) (lf 13087719478) (lf 14966841499) (lf 14966841499)) (lf 16845889723) (lf 119311441764553) (lf 17114800321))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 97926090784102505085681668) (lf 53332690051153)) (node (node (lf 96216999387271) (lf 3490145) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 8560262142083443753096) (lf 16712016101)) (node (node (lf 14429659287) (lf 16644243480) (lf 14429659287) (lf 14429659287)) (lf 34638307581975) (lf 123709085524113) (lf 2056403)) (node (node (lf 53330676293657) (lf 16913006656) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021045) (lf 9150593986187843240136) (lf 3260675))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (lf 101716168335525) (lf 1630279) (lf 8634112179769926238370)) (node (node (lf 7674638256168252850316) (lf 3342697) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 5436448781) (lf 1925347)) (node (node (lf 153933775577096) (lf 1597603) (lf 153933775577096) (lf 153933775577096)) (lf 106115288719541) (lf 8043744303020015894674) (lf 16712016057)) (node (node (lf 811043) (lf 123158724870216) (lf 811043) (lf 811043)) (lf 35738356244535) (lf 16846151899) (lf 3211535))) (node (node (node (lf 84122371432583) (lf 3408201) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 127007083520135) (lf 61029808136231)) (node (node (lf 14295474323) (lf 3187075) (lf 14295474323) (lf 14295474323)) (lf 12953460881) (lf 5436465223) (lf 13503516619794991923246)) (node (node (lf 10478164982626875817996) (lf 13087604776) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 136902151184553) (lf 1540282755446358038) (lf 1139548160517701820)) (node (node (lf 95119098552453) (lf 15772336214) (lf 95119098552453) (lf 95119098552453)) (lf 12819292335) (lf 123709890928845) (lf 3162395))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 15772418144) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 139103053717709)) (node (node (lf 110512261111943) (lf 3162443) (lf 110512261111943) (lf 110512261111943)) (lf 1925295) (lf 8486466157489772093634) (lf 128108608413863)) (node (node (lf 12147957893) (lf 3383707) (lf 12147957893) (lf 12147957893)) (lf 3959873587) (lf 7449862223) (lf 16040714415)) (node (node (lf 103914386186381) (lf 16644374568) (lf 103914386186381) (lf 103914386186381)) (lf 9150418326558640242840) (lf 135804653084887) (lf 1720444884831944766))) (node (node (node (lf 9592613182895642705925) (lf 3195179) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 88858040197222780681601030) (lf 2064491) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1630403) (lf 123710025162959)) (node (node (lf 95117487743109) (lf 3473751) (lf 95117487743109) (lf 95117487743109)) (lf 15906218149) (lf 12101532530700077006856) (lf 1621353596925313064)) (node (node (lf 47832446984211) (lf 85772107743256) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136125476) (lf 53331750363153) (lf 1007699)) (node (node (lf 999903581619568782) (lf 126456051843126) (lf 999903581619568782) (lf 999903581619568782)) (lf 35738222026805) (lf 136903762043081) (lf 2072801))) (node (node (node (lf 4765048839) (lf 3359031) (lf 4765048839) (lf 4765048839)) (lf 26940786663461) (lf 112713432342661) (lf 1585320401457348640)) (node (node (lf 927837190414786694) (lf 3375461) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 1679555) (lf 128108474212521)) (node (node (lf 14429642899) (lf 100066027552796) (lf 14429642899) (lf 14429642899)) (lf 101717107957927) (lf 6107603027) (lf 1126035161941164210)) (node (node (lf 15100813469) (lf 15033983072) (lf 15100813469) (lf 15100813469)) (lf 106115557073053) (lf 1794139) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 3522881) (lf 13745036271621) (lf 13745036271621)) (lf 6789194545579406164104) (lf 56629748359175) (lf 13134568226422340206628)) (node (node (lf 5570224147) (lf 3211631) (lf 5570224147) (lf 5570224147)) (lf 11879702697) (lf 14027432133) (lf 15906676909)) (node (node (lf 14563877001) (lf 15301640227) (lf 14563877001) (lf 14563877001)) (lf 106115288719513) (lf 186923151433810) (lf 8523833403)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 53332555817045) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 126459138850916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187619047702560) (lf 8265136760400524181660)) (node (node (lf 92919001325701) (lf 3293515) (lf 92919001325701) (lf 92919001325701)) (lf 3288703013) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 14295474309) (lf 3539327) (lf 14295474309) (lf 14295474309)) (lf 12550840499) (lf 14027448463) (lf 140203773255855)) (node (node (lf 14832345229) (lf 105565196386356) (lf 14832345229) (lf 14832345229)) (lf 4094124083) (lf 9076798002144061571270) (lf 17114816703))) (node (node (node (lf 1155205) (lf 3326251) (lf 1155205) (lf 1155205)) (node (lf 96218610196615) (lf 2064632) (lf 96218610196615) (lf 96218610196615)) (lf 46734412161093) (lf 14967070935)) (node (node (lf 112710479093893) (lf 3277149) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 119310502125705) (lf 128108608659625)) (node (node (lf 10256777044238889312262) (lf 105563317338136) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 103915996995749) (lf 123709085573265) (lf 679987)) (node (node (lf 35736342732825) (lf 109964048269376) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 136904298930389) (lf 2040001))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (lf 26940786647049) (lf 125908377247941) (lf 15101304993)) (node (node (lf 82209907429036952849072136) (lf 3539301) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8781505959783715618958) (lf 1794255) (lf 136904835670185)) (node (node (lf 14429905047) (lf 117658213859356) (lf 14429905047) (lf 14429905047)) (lf 105015642742935) (lf 6107586579) (lf 16712130743)) (node (node (lf 88521223381137) (lf 2031811) (lf 88521223381137) (lf 88521223381137)) (lf 139100905971869) (lf 6241869851) (lf 3514795))) (node (node (node (lf 40134925950981) (lf 3260741) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 98531217785703672605851654) (lf 1062977070778040516)) (node (node (lf 1466515) (lf 3342703) (lf 1466515) (lf 1466515)) (lf 97318390276241) (lf 15906480325) (lf 139104127590605)) (node (node (lf 1270064576834265106) (lf 2031651) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 136901614297241) (lf 119311307530437) (lf 16980599003)) (node (node (lf 55528894308389) (lf 15772319828) (lf 55528894308389) (lf 55528894308389)) (lf 12953575611) (lf 53332555702301) (lf 3326231)))) (node (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 16913301604) (lf 30239724216359) (lf 30239724216359)) (lf 12953575613) (lf 69825498701915)) (node (node (lf 110511187435657) (lf 3391829) (lf 110511187435657) (lf 110511187435657)) (lf 7315234853) (lf 44535120453641) (lf 1908841)) (node (node (lf 954848893111255172) (lf 100065222246416) (lf 954848893111255172) (lf 954848893111255172)) (lf 12550824083) (lf 16040845519) (lf 1958097)) (node (node (lf 14966595727) (lf 16912908340) (lf 14966595727) (lf 14966595727)) (lf 12819341499) (lf 9076798002144061472918) (lf 17114833121))) (node (node (node (lf 1613957) (lf 3326257) (lf 1613957) (lf 1613957)) (lf 127004935774343) (lf 55530236715013) (lf 17114587343)) (node (node (lf 1216014781417381894) (lf 3375457) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 7449468967) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571364) (lf 15101206733) (lf 2023635)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 123709622395033) (lf 3195139))) (node (node (node (lf 13355901063) (lf 3277117) (lf 13355901063) (lf 13355901063)) (lf 10920940888539839889416) (lf 7822338331541218279556) (lf 6913040483)) (node (node (lf 6493974569610265067656) (lf 3539303) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 5436448837) (lf 1007723)) (node (node (lf 153933775577110) (lf 11275624488) (lf 153933775577110) (lf 153933775577110)) (lf 9076626847213796245654) (lf 14698602707) (lf 16577781975)) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (lf 9298023808194401632412) (lf 14832853203) (lf 3326217))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 40134926082057) (lf 40134926082057)) (lf 483375) (lf 113812943986823) (lf 1892455)) (node (node (lf 12147957907) (lf 3539315) (lf 12147957907) (lf 12147957907)) (lf 106114751733905) (lf 15906480269) (lf 69826438291535)) (node (node (lf 120407060603027) (lf 17046986878) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 990910679573217476) (lf 9372081034554964132026)) (node (node (lf 55528894275589) (lf 123159664394326) (lf 55528894275589) (lf 55528894275589)) (lf 12819325111) (lf 139103053766869) (lf 3473689)))) (node (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (node (lf 56627600613383) (lf 16913317990) (lf 56627600613383) (lf 56627600613383)) (lf 581699) (lf 69825364451415)) (node (node (lf 9887797121270329483268) (lf 3539285) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685025453) (lf 12101532530700077023300) (lf 57731139051561)) (node (node (lf 47830433718291) (lf 123154966773776) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125476) (lf 53331750412361) (lf 1908945)) (node (node (lf 14966841487) (lf 109963377180726) (lf 14966841487) (lf 14966841487)) (lf 12550824091) (lf 136903762043093) (lf 2089153))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 97926681079912863791333380) (lf 53332690051105)) (node (node (lf 11745239183) (lf 3514795) (lf 11745239183) (lf 11745239183)) (lf 12819243183) (lf 647245) (lf 15638241481)) (node (node (lf 100615582834823) (lf 16912678936) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036711974) (lf 14027399313) (lf 2056371)) (node (node (lf 53330676293649) (lf 139650862661696) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021021) (lf 8265118743802991411352) (lf 3293443))) (node (node (node (lf 13745036271623) (lf 3375425) (lf 13745036271623) (lf 13745036271623)) (lf 101716168335497) (lf 47834058006599) (lf 1876069)) (node (node (lf 7674638256168252850312) (lf 3178861) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 6241755205) (lf 2056427)) (node (node (lf 10268893321) (lf 14227767331) (lf 10268893321) (lf 10268893321)) (lf 101717107974313) (lf 1744981) (lf 16711884985)) (node (node (lf 1351843) (lf 126457259802696) (lf 1351843) (lf 1351843)) (lf 69823350956091) (lf 14967070875) (lf 3326223))) (node (node (node (lf 92918464454791) (lf 3424585) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 127008023109831) (lf 13208364209916567371846)) (node (node (lf 14295670931) (lf 3219847) (lf 14295670931) (lf 14295670931)) (lf 1466419) (lf 6376005711) (lf 13503584176538449985582)) (node (node (lf 10478164998020239958042) (lf 116559507521576) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 136902151184537) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 125905692598437) (lf 16644751446) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 139103322218709) (lf 3244315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ea3b5c6d70ed5 0x18642bd4a3588c6 0x182c4a94a3788d2 0x28e61d283af0efa) (w 0xd461a8873906b1 0x1fd41acc8fb1175 0xd5251ec6471477 0x15142be4a3f861a)) (q (w 0x290e39387869483 0x18ac0d480570a35 0x2322161c2bf0586 0x22842c04a459206) (w 0x56c523c7f10fa6 0x292e18083229493 0x21ec526c9071141 0x1a0c3968342949f))) (q (q (w 0x1f343e788d5109e 0x8742c088a71152 0x211a528c4630d3a 0x29563f88a53920e) (w 0x295e18081570682 0x2966031806b000d 0x9f41f48217067d 0x1eec405882903f2)) (q (w 0x1c3d987b90f6a 0x31e16680c694b7 0x297639c87430d1d 0x1fc252fc12502ad) (w 0x298e2be8a61949a 0x29963c387290681 0x1f243e7890b109e 0x15f2533c8a51152)))) (q (q (q (w 0x3f400d4a698e5e 0xd02535c577006e 0x15142b34a6d8602 0x29c63a9859294df) (w 0x41c00d4a73827a 0x1d5c2454a7581ee 0x241253bc5910b26 0x1cdc2cb4a79920e)) (q (w 0x189c23985918b22 0x29f61d7832294f7 0xc4c0bc4a7f8e5e 0xe044bd4a81862a) (w 0x1e4c4cc4a839376 0x2a1e0e6816a950b 0xfbe1f783f50515 0x19fa0e5c1cb02d5))) (q (q (w 0x16c44d843f58cae 0x2762544c9bb135e 0x27c2545c5b50b76 0x2a2e54589e10b66) (w 0x24f449985b11269 0x241c44a49339516 0x23ec4024a8b9142 0xc7c0c08a8d907e)) (q (w 0x2a3e4818860863f 0x26f21bfc37f1505 0x26fa3cec79d0f26 0x1e763ce8a330f4a) (w 0x1f74548c8ff1111 0x1400080b90986 0xdfc1bd8986800b 0x241c45b40b99506))))) (q (q (q (q (w 0x19241bfc90506f7 0x2a0e54585688fbb 0x23ce3e988f30e61 0xdd61ba8379130d) (w 0x29c241fc8fb107d 0x1e644dd4a718c6a 0x1e663ce8a2f1462 0x1e7646a88f1114d)) (q (w 0xd52549c72b0cd1 0x225a54ac7550802 0x2a6645c8a979206 0x112454dc6e30cdd) (w 0x2a7e363866e953b 0x22f21bdc37b1141 0x2a8643288bd917e 0x1652547ca8f1079))) (q (q (w 0xdf449e4aa388f2 0x2e605c892b125e 0x2014495c8fb1131 0x1e0a497c1810ad6) (w 0x1f3c4864aa58e4e 0x2aa62218576954f 0xdd44bc83811329 0x15962a2856486eb)) (q (w 0x1d4c31a847b0b2d 0x25e623d85908b2f 0x217a555c3e30f0d 0x1f9c0954aad920e) (w 0x2ac6529885e955f 0xca2559c1c10341 0x191255ac863107e 0x25322e7c5d30b9e)))) (q (q (q (w 0x4b22e9c9450216 0xbb414547e78fce 0x2ade0e081a2928b 0xc9255cc847067d) (w 0x1e844de4abb8602 0xc0c3c183ea957b 0x1f043f643eb8e52 0x1fb63e788068f83)) (q (w 0x130c41688b5111d 0x3fc00d480784fa 0x2b063678760957f 0x15b2561c47b0035) (w 0x5f440287c91132 0x1f1441748998bda 0x1d541aa482f84fa 0x2b1e521857a958b))) (q (q (w 0x19a2564c23306a1 0x1dc41454acb8e5a 0x29ce31a8a72959b 0x26423f4c8f90fd1) (w 0x174e2e98103020a 0x26462fc860909a5 0x2b3e25c84e70975 0xa2a3f7c7c50fdd)) (q (w 0x240c41e4ad1853a 0x25c44e7801a95a7 0xdac1c089a8939f 0x2b5e45f884295ab) (w 0x2b6e1928ad9913a 0x2b7e1808add8ad2 0x2b862d485bb13fd 0x2b844f085ab13b5)))))) (q (q (q (q (q (w 0x232c478889a95c3 0x2b96334856915c7 0x1652573ca990c95 0x8b41a84ae988f6) (w 0xfe61fc828a95d7 0x1052556caad1209 0x2b9c2b64aed951e 0x227645f889c95cf)) (q (w 0x1652561c4271585 0x7841364aef8e8a 0x18a42c84af183be 0x2bd648388d095e7) (w 0xd5a57bc7650f0d 0x178a57cc7370e8a 0x1cbc2b44afb8ede 0x20b6416827c95fb))) (q (q (w 0x2bfe2ad81770bc5 0x15f2580c2f104e1 0x1d6c1ab4b039486 0x7840f18959160b) (w 0x2c26558840e960f 0x2c2e3e988470685 0x27924c8c99114d5 0x44c55f4a6b8c6a)) (q (w 0x2c363d089e2957f 0x1d1a501c79b1405 0x43c00d4b0f8bb2 0x5aa588c9910aaa) (w 0x1e343bb4b13812e 0xa1e14382850bba 0xcfa3c6c79b13e9 0x3d400d4b1587c6)))) (q (q (q (w 0x2c2419f4b178202 0x23ec4314b0987c6 0x177c31c4b19903a 0x6a40d085111637) (w 0x2c7e2248672963b 0x12f2590c7750e8d 0x2c962218b238a66 0x2c9e1d781b71611)) (q (w 0xc8a594c7a1127d 0x3ac00d4b2b8e5e 0x17742bb8593006e 0x239a2ecc5510bb2) (w 0xf9437e84c31522 0x12242a889909523 0x2cb602c81e1084e 0x2b1a597c7af0705))) (q (q (w 0x1f243e7890b1152 0x186c19f884b109e 0x23ec45247cf87c6 0x15ec563c90b114b) (w 0x1f3c394872f1556 0x23ec43f47cf8c36 0x1294598c8bb10ff 0x212a59ac6491667)) (q (w 0xcfc59bc90b11f6 0x23e43dc4b398f0e 0x2cf600388291677 0x207259fc3cd0515) (w 0xef459f4b4191f6 0x1c59d888a967f 0xe743bb4b3b8986 0x2d0e18a874706aa))))) (q (q (q (q (w 0xc825a2c3a10eed 0x23e44454b478602 0x2d2e30d857a9693 0x2d3644b890310f9) (w 0x178a5a7c08b04e1 0x19ba5a8c1750bf6 0xf8c2094b538dde 0x2d5e180833e96ab)) (q (w 0xefe1df83d10515 0x1e1a5acc1ef0cd1 0xe6c2024b5b86fe 0x1f0a5aec1a90346) (w 0x1c7413847c38f8a 0x1f161bb82030ce2 0x23242b1872b0cc9 0x232643e87c7112e))) (q (q (w 0x1d1a5afc0fb0035 0x8243394b618626 0x2d8e45f88a88413 0x4345af4b65909e) (w 0x2da60f7825496cf 0x2d5a5b5c3130515 0x1dbc3a34b6d87c6 0x2dc62f6856696df)) (q (w 0x103a5b9c1e70649 0x2dde3238b759542 0x2de64db8433135d 0x19ba5bdca990c8d) (w 0x15142bd4b7d8dca 0x2e06547840e96ff 0xdec3234b838646 0x2e1e5b28342970b)))) (q (q (q (w 0x2e2609283010b02 0x2d143a34b8b8c36 0x220e45f8882968b 0x5743fdc7d10ff5) (w 0x2e3e3178592971b 0x1a5c8c4330ac5 0x2ae25c9c7bb0f72 0x2a2c5a54ab98fa6)) (q (w 0x159a5cac5450ace 0x225c1928b978e5e 0x28f40ae4b99907a 0x2e6e1f98354947b) (w 0x128a5a6cb4d0945 0x5cc0d24b9d8d3e 0x2e862ab8b20973f 0x1b9c372828b09a6))) (q (q (w 0x1dc5ce4ba38db2 0x2e9e41788ee974b 0x1c47388ff0f6d 0x48430e86d30dfa) (w 0xd14555878503b6 0x14743914ba9867e 0x8ec5b583549757 0xd345d14bad83c2)) (q (w 0x1b9c0f0823b175a 0x132c5a146d98db2 0xe400d84570992 0x132e36c866f0ce2) (w 0x207236cc30d066d 0xe743a3435986b2 0x208e3e88822903b 0xa2a428c7d110a1))))))) (q (q (q (q (q (q (w 0x5cc1454b438462 0x1f463e88844975f 0x1b62422cb3d04f9 0x13bc22b4b3d840e) (w 0x1f143388673005a 0x2cc43254bb18406 0x79c21686729767 0x2ed644b8b990ada)) (q (w 0x9f25dbc79b1331 0x1cb419f48299052 0x2eee03b84a29773 0xa2a5dec88b0985) (w 0xeec14543b7876e 0x26e44a48bbf8796 0x192c598849e9783 0x285c3c98a189787))) (q (q (w 0x2f1e3d08a32978b 0x5d42f14bc98f36 0x572318c7730c62 0x17b4573477380ba) (w 0x2f3637186709797 0x2f3e41e89030fe5 0x225c5e8cafd0649 0x291440d4bd3907a)) (q (w 0x2f5e4818bd297ab 0x1fdc5ecc8f11101 0x2f7605582aa97b7 0x2aaa5efcbdb02b9) (w 0x241458a8be18e52 0x22dc3e98be3908e 0x15b25f2c1bd0c92 0x1b625f3c7c7112e)))) (q (q (q (w 0x1cc48a4be986c6 0x28ec325491580ee 0x28fa5f6c15d17d7 0x1bc43384bef86c6) (w 0x2ed64818bb497e3 0x5725f9c42d0ad1 0x25225facb5714aa 0x1e1a5fbc1bd0362)) (q (w 0x2fee58a8bf98e52 0x6a5feca5502b5 0x2ea40d5801d01da 0x78415682c7058a) (w 0x46c58a83090e52 0x2ffe1f18215068a 0x15a4600ca970fe5 0x1b4602c15d1807))) (q (q (w 0x30262f58562980f 0x222c3e384c3112e 0x1ee420987bb10c2 0x301c5d480070566) (w 0x8fc5d88a170866 0x265c090878517fe 0x1874394872f0612 0x2d5c1a286130c2e)) (q (w 0x211c4828be3162a 0x157c10a81e10cee 0x27444b98a2713c6 0x211e4d583e3037a) (w 0x2ea63da87b3000d 0x10cc4c48bb1142d 0x265c0ae856900ee 0x278c2af872f0602))))) (q (q (q (q (w 0x2ffe03b815c97c7 0xc944cb8bb11312 0x10cc50b867303ce 0x2ec64f1855f085a) (w 0x17b45b3cb6712a9 0x1640f084270ada 0x9c43af8a76980f 0x150c52189890c26)) (q (w 0x17403b811b03ce 0x2fd452b83250ad2 0x242c5d88c07132e 0x109c58a884b0f92) (w 0x6f44f18059042a 0xb445f189ab07c6 0x20ec42f88950826 0x109c42387d30fe2))) (q (q (w 0x11fc344868700b2 0x26ac1f181bd08f2 0x2e8c33847c99792 0x2e945e98a1703ce) (w 0x19ba423c45d084e 0x10b42198a171746 0x1f1c3e68881108e 0x265c0ae87f30fee)) (q (w 0x7842138363068e 0x1d2c265484780ee 0x2f7c5d244cb83c2 0x132c50b84331097) (w 0x211c3b0858b0b06 0x8d411d898900ee 0x117421381bd0f92 0x1a2434380590e96)))) (q (q (q (w 0x2f243bf847f0abe 0x26f2265c47913c6 0x1e8426585838f5e 0x2dc44aa44cb9652) (w 0x7840d88b668f93 0x29de1f18bc8908f 0x55a423c84702ad 0x1fc44234b67837a)) (q (w 0x4942bf88a10fa6 0x16422e84271356 0xd45af48478a8a 0x2f225afcbbf17d2) (w 0x2d7c4aa85ed172a 0x78422e84270476 0x28a42658a0100b2 0x132c5008b29108e))) (q (q (w 0x2d7e526883a908f 0x15140928abb0afe 0x2ec6478881e9747 0x5741298be38fee) (w 0x11745a58bc897eb 0x14fc3af84bc980f 0x1dc03889e3124a 0x2f4c0ae842d00ba)) (q (w 0x228c3e987c70fe2 0x26f40de8c071142 0x26ac11a83691312 0x1514343845d1746) (w 0x297c530857e8ebf 0x6925d1c545024a 0x5dc0e187470bba 0x134c00d89550ab6)))))) (q (q (q (q (q (w 0x105423a844d075e 0x1c412789e3124a 0x1fcc430815d00ee 0x13bc2b488970f8e) (w 0x285c3398671085a 0xd241a3898903de 0x2e8c4d582350696 0x1d2c22e8427037a)) (q (w 0x1a24343805903c2 0x1d7c0f385451452 0x132c5008847132e 0x2ed445141779652) (w 0x7bc2bf863f142e 0x26240928b891746 0x26f41b4837d1356 0x85422e875f02ee))) (q (q (w 0x28042a286890d0e 0x2ca442389970996 0x22a4553878282ef 0x19243948b4b0a02) (w 0x7bc30c83251792 0x21ac445843f0986 0x1ecc3dc87b50f76 0x18c035811f000e)) (q (w 0x22dc0ae81570ad2 0x15143f8883b112a 0xda62f385eb037a 0x79c0f78673142d) (w 0x1ece2a28c068ebf 0x1f4c3e383691731 0x1d7c3d988a11146 0x2e8c4d582351312)))) (q (q (q (w 0x12ac2478583037a 0x265c0bb87610b7e 0x18ec3a5845d108e 0x157c59486890d0e) (w 0x25cc51384cb1402 0x17b4323417793a2 0x132e5c3857e86d3 0xc923d9c11b0b01)) (q (w 0x30040ab47b58fa2 0x4840ad48478ace 0x1ee452c80071117 0x23ec3fa47b98f76) (w 0x55c3fac8630f77 0x22a618983a2912f 0x296630d8b851695 0x2d2a0bbc7a102ed))) (q (q (w 0xf7c5d34aa78a8a 0x1e0c3c382b90dfa 0x2e265e78324970b 0x1b40ae4b9982ba) (w 0x2ed62d88760974f 0x19ca5e9c8b70c8d 0x1dc0ad4c0788aa 0x2afe2138abe9817)) (q (w 0x5dc4f9805903c2 0x5dc4f94c0d8f42 0x1a7c12b41778f42 0x26444aa4c0f83de) (w 0xc045848a29075e 0x109c2c181bd1356 0x167c02c821503c2 0x1e84594847f0aa2))))) (q (q (q (q (w 0x2e2c4d5499182ee 0x16c45884b8b9402 0x1640f084270912 0x11744c88b8a9623) (w 0x26463d08b29042a 0x1ff25c5c861081d 0x167c59647fd91fa 0xc8a588cb1108f2)) (q (w 0x2f2256bc7f915ae 0xdec32449919322 0x30465ed815a965b 0x160a609c2f501b9) (w 0x60c5404c158f42 0x18ec1aa8b1d0356 0x303c1048a16982f 0x6c45087d31032))) (q (q (w 0x150c2aa856f1696 0xfdc3bb828b0e8e 0x109c3b08c17069a 0x16410a81e108ba) (w 0x572104ca011452 0x22843e9834d8fe2 0x11742a1856f9696 0xd1c0d58b4500ee)) (q (w 0x292408d82090692 0x1dc3cd8bc90c36 0x145423a851113c6 0x1a1c3a5845d099e) (w 0x6f411d81770d12 0x26245148b29182a 0x1e845008991046a 0x20f453f8b4a8413)))) (q (q (q (w 0x1fcc3e987c71142 0x9443344b458fe2 0x232c5a584150e56 0x1f1c3e688a110c2) (w 0x20ec41e88410fa6 0x112450b81ef0652 0x249429f84bd085a 0x2d140ae805d00e2)) (q (w 0xebc2d881bd1792 0x824588848912aa 0x16422e84271402 0x2ca460a81770d0e) (w 0x264411a89891452 0x113c50b42098f42 0x207c1948c0f0ebe 0x134c3e387cd107a))) (q (q (w 0x5742ec87f30fee 0x25541a383af0e8e 0x278c588876100ee 0x11e423f859f0aa2) (w 0x109c51489890412 0x16410a81e10e96 0x5dc3d086890d0e 0x30540de8991046a)) (q (w 0xc543a341779652 0x2e3446042098aaa 0x30340bb89968f8f 0x2a8432541778f42) (w 0x1f4e3d089968f9b 0x16421381e114ea 0x17b44aa481f82ee 0x1d2c2d58760907b)))))))) (q (q (q (q (q (q (q (w 0x26460bb836f0d0e 0x23c44538aa71791 0x10cc34f849f1102 0x2f245418aa69103) (w 0xd41064a758a8a 0x10b433786730dce 0x7844408a1714ea 0x207c18d868908ba)) (q (w 0x8d44c48a010d0e 0x126c3af82569103 0x22542b4842d0932 0x2a9c45089071032) (w 0x26242a288811792 0x1a244c88a0113c6 0x85422e82350d0e 0x27ca344c7a1103e))) (q (q (w 0x1a26344875f8f42 0x1d82440c5b50ec1 0x1a1c0bb836f0b76 0xdbc44086890e96) (w 0x1a1e0bb86870e96 0x2c5a344c9071031 0x228602c842703c2 0x25524c8c301164d)) (q (w 0x1ebc4de89911142 0x5dc5e489ab042a 0x5de34387a1103e 0x2202343cb810641) (w 0x15442c9481f8702 0xe841cf87469143 0xe8616f8414873f 0xeda4c8c3790ec1)))) (q (q (q (w 0xa0c1ec43b78782 0x2ac41a243d587aa 0x13bc33843d98826 0x2642558c67314eb) (w 0x14243294b118b72 0x5dc3d68a0c962f 0x2d1648388c6964f 0xd52593c79b164d)) (q (w 0x199a5c0c36f0276 0x1d82606c3250e5a 0x1dc12c4c178b3e 0x306e36487609833) (w 0x1e2e33f87250f15 0x242a482cb451209 0x196c3494b4591f6 0x2fa260ec74b0d56))) (q (q (w 0x15642ca4c1f806a 0x273a610c75b0292 0x2a2c2b34c238292 0xf1c1454c259482) (w 0x1b0c3b043b98772 0xc3c1078336878f 0x1641ab4c278506 0x1be44034c2980ae)) (q (w 0x1cac3414c2b8dee 0x30be52784a2985b 0x1d82618c65b0d1d 0x1340b54c338d6e) (w 0x30de45f88cc986b 0x234a571cae30cc9 0x23c446a4b45968a 0x1a2634488d091ab))))) (q (q (q (q (w 0x5aa465c8f11195 0x1aac3b048d18052 0x46c1aa4c398e96 0x30f60b983a29877) (w 0x2b4261fc59b1141 0x13c3494ad1857e 0x310e3a183369883 0x28723e1c7c3000d)) (q (w 0x1d443474c45843a 0x31263118590988f 0x196c35487570d25 0x313603a84a69897) (w 0x6a2627c23d06ad 0x2ec06f4c51817e 0xfe61ff83f898a7 0xc3451f82c506ad))) (q (q (w 0x1ccc3b8828b07ff 0x315e32b868098ab 0x12ea62cc759147d 0x21a44334c5b88fa) (w 0xd4416381a890cf 0x195c3414c5d87fa 0x30dc3fc4c5f88c6 0x13402880d6986f)) (q (w 0x318e078874698c3 0x31960088009022d 0x1a32469c8fb11a5 0x151461248fb8cb6) (w 0x130c5a4886c984b 0x10cc50b486d887e 0x14640634b4993c6 0xc660f18318818f)))) (q (q (q (w 0x1c4228cc6df0eed 0x109c24647118db6 0x121e2138486891b 0x1972245c4270915) (w 0x109c244465d8856 0x1576214855c8913 0x115a22dc42508b5 0x109422c4457884a)) (q (w 0x1dde2d18a7a88b3 0x90a11fc1e1047d 0x784120424383c2 0x83e0ef820e8483) (w 0x842106c1df0419 0x77c109421183be 0x29ee3a78bee8427 0x2b425f7c74d182d))) (q (q (w 0x1b443704ad183be 0x89e0ec82268dc3 0x8a2115c1d90455 0x76c185422983b2) (w 0x110620e84408617 0x11b221fc41d087d 0x107c238446d883e 0x11be20f846e88e3)) (q (w 0x10f237fc6d30dfd 0x1b4c37e443d883a 0x196636a86588dfb 0x165a0fcc1d703f1) (w 0x256c5e04597829a 0x2e063a78b809783 0x2eb260bc69918bd 0xa246134bad8eb2)))))) (q (q (q (q (q (w 0x176626885d8984f 0xb0a615c6d31855 0xc041f542c18582 0xfae0eb8a5a8587) (w 0x1a3dfc7bf000d 0x1ef400347b78f6e 0x9e3e58026800f 0x3a23dec7e301d1)) (q (w 0x209413e40e98fca 0x1f8e413827c8f97 0xaea13ec82b04f9 0x20e418542bb9062) (w 0x1f9644384c28617 0x130a412c8890985 0x223c2614827911a 0x130e44884c29057))) (q (q (w 0x1962418c8c50cb1 0x23d439846599186 0x1cc647b87309073 0x1ef23b5c9010ed5) (w 0x241c15d47bd920e 0x3a648180e88577 0x9a41cc9031071 0x22fc3fc402791e2)) (q (w 0x202643488088ff3 0x1f2a42dc8fd10b5 0x23f43f247cb91fa 0x1ede47f87b68fcb) (w 0x20923f1c8ff0fc5 0x23e4406482591fe 0x204e47c8812901b 0x2362434c8f910e9)))) (q (q (q (w 0x23ac437487591f2 0x1e475800690df 0x209a13ec8eb04f9 0x22d4438482791d6) (w 0x21de45a887690e3 0x1efa443c8b51161 0x22d441547bf916a 0x1f7e42e87de9057)) (q (w 0x200a407c85d101d 0x217440b480390ba 0x1f5e42e87d6902f 0x20da3edc85d0fb5) (w 0x133400d483790ba 0x10a6214801a899b 0x6a212c4250035 0x10ac00d4427884e))) (q (q (w 0x131e263801a8857 0x6a268c4d10035 0x272c00d485d92fa 0x22364e1801a9113) (w 0x6a447c9ad0035 0x275c00d489193a6 0x22d64e2801a9163 0x6a45fc99d0035)) (q (w 0x271c00d48c39262 0x6e4a5801a918b 0x134a00cc01909a5 0x3c26948d992ba) (w 0x5600a84d2801f 0x1972269c96d11b1 0x794215465d83ca 0x20c60ee88308857))))) (q (q (q (q (w 0x217232cc1dd0cb1 0x25a4444485d92ae 0x22364b0888c9113 0x2242447c95b111d) (w 0x25dc458489192ea 0x22d64b188b49163 0x230a45fc959117d 0x259446248c39252)) (q (w 0x6e4a0801a918b 0x176246ccbad06a1 0x1b143e245d98e66 0x23ae0f78c0c8f8b) (w 0x23c609f8135111d 0x23d60f78acb0641 0x211247bc3af12a9 0x12f247cc3050606))) (q (q (w 0x23d247ec6bf0892 0x273a47acad3148a 0x289400780150032 0x4fc09a89ce91ff) (w 0x240e3ac86929203 0x21441a04907846a 0xfe45624929921e 0xa4c27088069263)) (q (w 0x252e33386690da2 0x16042a684651725 0x299c52049578afa 0x1c0411a868e92bb) (w 0x25b6576832092c3 0xc3c4bec035066d 0x21ac21e499d984e 0x15242a38b3a887b)))) (q (q (q (w 0x270e600856c935b 0x271e2f689c582ba 0x201a4e5cbb3094d 0x151c0f582b5071a) (w 0x96c12c84150826 0x2a5c5d888630ace 0x5743f987f70f76 0x2a5c57e832293a7)) (q (w 0x87c42249d795a6 0xba41454a5b8432 0x4745c942e985e6 0x2b1630b8af685e7) (w 0x2112565c21d18ad 0x95c19f81f1060e 0xc443b783a2908b 0x273c47f828b02e2))) (q (q (w 0x2ac05d80c1017e 0x38406f80a5015a 0x2d42188ca2512e2 0x2bb63b7862f0aae) (w 0x2784296853511fd 0xc4602e80770622 0x14b609880070fd5 0x1f0a3f5c11d02ad)) (q (w 0x57457bc06b00c6 0xdfc3234afd8fd6 0xdfe2f38617158a 0x1f0c183811d0681) (w 0x7ac10d8217105e 0x2d4612d825903e2 0x2eb608e83090681 0x2bde5d68af716a1))))))) (q (q (q (q (q (q (w 0xc341ae814f1735 0x158a5a8c9a90eb6 0x185c3234b9b8bce 0x20e2606c5e71767) (w 0x96c12c833b0cc2 0x290c2b3433b82b6 0x22e445b8a9714f2 0x9f442b46618c8e)) (q (w 0x1eec0ae427d876a 0x2ece2f48bb290af 0x223a613c29d041d 0x8743414c5f8226) (w 0x31a657b84c298cf 0x31ae428882315ed 0x1654309811b14c9 0x181c5544c6d8b1e))) (q (q (w 0x18cc31788fe98df 0x1d6c0a7859318e3 0x31ce2a8859d18de 0x3c00a8019111d) (w 0x31de394833e98eb 0x31e603b8433094d 0x31ee052808d01c1 0x35a629c08118a5)) (q (w 0x9a63ec0bb0156 0x9e0f8806b0876 0x25e2179c12105e5 0x3fc4e78c7f829a) (w 0x16742bb844b1903 0x29e43f84c838aa2 0x214453c8a64990b 0x2ba2532c8c1116e)))) (q (q (q (w 0x18cc2c84ae9829a 0x31ec62989ce990f 0x51c0a689ce98a7 0x308e0a88c2298f7) (w 0x322615882b30f09 0x322e210841d0ac5 0x1b443f288df0dc1 0x3222647c293191b)) (q (w 0x31de15882af18ee 0xb8e17187cb1065 0x14a629487e51125 0x224e3ab84790b1d) (w 0x2e92648c2930dc1 0x130a649c41f083a 0xb2459f4c958fde 0x130a36dc1e10db6))) (q (q (w 0x75c12b4837906e 0x11434141d983b2 0xacc1578c56992f 0x326e035815c9933) (w 0x159c2b684391359 0x141c33f4c8b9916 0x57264ec5030a0f 0x10c64b424f849e)) (q (w 0x136e26d8c90992f 0x2ef264fc6570cc9 0xf1436c4ca18a3e 0x53c1ad435d86ba) (w 0x13946474ca38eb6 0x324441788e4994b 0x1b4c3c14ca78da2 0x1d9c3c34ca98dae))))) (q (q (q (q (w 0x13943324cab87be 0x32be23c868c995b 0x1e0a658c657192d 0x32ce30e86490a02) (w 0x129a65ac0390849 0x18c4454cb78a4e 0x39e07385669117 0x3c00c80151111)) (q (w 0x15442ce8aa29973 0x32f63fc81569977 0x96a62fcc5f1361 0x116a65fc15d17c6) (w 0x32ca660c4b709e2 0xf6c3c34cc38e4a 0x32d60ef8cb4998b 0x199263ac9b918e9))) (q (q (w 0x1e12663c6d10daa 0x14c406e4cc98ece 0x11fc28d4ccb8182 0x18cc06085310e06) (w 0x333e00c8426999b 0x2222668c8ef0df9 0x1dc461e4cd3801e 0x335e51d815a99ab)) (q (w 0x336616982d91059 0x336e382823b0d1d 0x6400780151169 0x2cc425349fd93fa) (w 0x29e43c34b318c92 0x70c6294cdd90be 0x14fc670c0fb19bf 0x338e16f892305a2)))) (q (q (q (w 0x314c0d282f5175d 0x2ebe51289710386 0x33962098b1904b1 0x3392673c07717d9) (w 0x1ec2674c21707c2 0x308c2c947b18efe 0x184c6404ceb8eb6 0x5442ca4c818226)) (q (w 0x273a676c75b08f6 0x15440898ced01fe 0x33c654b856899df 0x11744f885510b31) (w 0x2e3444284a518f2 0x1dc50a869f0c7a 0x192a679c61313c2 0x215c4314b339666))) (q (q (w 0xea467bc40f19eb 0xf7c088895319f3 0x11745998523100e 0x288c4b785510b32) (w 0x1dc50a869f139a 0x158a67dc2d905a6 0x16442a1845d169a 0x27c42e284330b26)) (q (w 0xec44164b4d93c2 0x104c20a83df07ca 0x4444a98cfd99ea 0x33ec67385231056) (w 0x185c0a78cf3169a 0x184c3ca8a310c3a 0x288c4b7863b02aa 0x1a7c51789bb139a)))))) (q (q (q (q (q (w 0x1d6c4f08077142a 0x28ba5a6c9ff1352 0x33742074ce78f2a 0x1d9c2f88cdd8752) (w 0x1f9440388ad07be 0x33ee088895299e7 0x147c6798cff8bd2 0x1f1c3244cf389b2)) (q (w 0x25bc2af8cf31a03 0xb4c16c89cd1446 0x278403b8ce71462 0x243c3c34cf39376) (w 0x201c1ef8767171a 0x179c2198b310a3e 0xb6467989f10bd6 0x2734511896f05a6))) (q (q (w 0x278403b8a150d3e 0x33ce4dd8ce71462 0x20ac4568cfd0be1 0x33fc681c0770fca) (w 0x2734511896f0abe 0x7ac14d866a99ff 0x104c20a83df076a 0x1f94429885710c6)) (q (w 0x27c42f685e70866 0x192426c851f19fe 0x33cc5c688c1119e 0x1a7c4e68a230636) (w 0x28c44f08077142a 0x28f2429c9bb19ce 0x32ac4034cf380ee 0x2d344298a3c9957)))) (q (q (q (w 0x103a429c9e100ee 0x201a5a6c7bb10c6 0x34162f78cff99f2 0x4444f88bdf18f1) (w 0xb4c16c8d0512a6 0x26ec4e68a2312de 0x341603b8a150d3e 0x31e425384df1a05)) (q (w 0x18f46828b8d110a 0x1a7c4e68a2312de 0x26ec1f18077142a 0x1ee2681c6170c3a) (w 0x21443fd8bbd175a 0x272c46084370862 0x1ee603b869f0c96 0x10cc5f387f315f9))) (q (q (w 0x33e44a9811113e2 0x25bc16982d9100e 0x288c2618077142a 0x2d0457b4cf9939a) (w 0x104c42f886314a6 0x1ee429184c319f2 0x25bc30e86171a06 0x285434f89cd1446)) (q (w 0x2bf257bc9bb07c6 0x32ac261890f0ff6 0x27c267cc2d905a6 0x33e42f385e919f6) (w 0x28c44e68a2312de 0x2d046344cfb99ce 0x218c5628c6994a6 0x2e34209890f10be))))) (q (q (q (q (w 0x340426c851f19f6 0x1a7c4e68a2312de 0x26ec1f18077142a 0x28f46738a3115ee) (w 0x214c6738a3115ee 0xa2a429c9e100ee 0xbd41758baf07ee 0x25c429f81c318a6)) (q (w 0x140514af7944a 0x34406783e50532 0x218c3f08413082a 0x248c03882df10ae) (w 0x254c3ec80fb15ee 0x18f42f585ed0fca 0x187430989cd1446 0x31cc4f8814f0c2e))) (q (q (w 0x3ec57b4005945e 0x13740be40a3829e 0x192c296852901ca 0x1fec40488b902ae) (w 0x254c645889f152e 0x18c03889230146 0x2734511896f00d6 0x33e4d4848f13fe)) (q (w 0x28c21c89c712a5 0x273451189230a52 0xb7c4e940d1891e 0x2bc30684f882fb) (w 0x23fc4e786e9088e 0x1a343498703047a 0x287423c85990e82 0x2bb40be86970d36)))) (q (q (q (w 0x288c4b7895301f6 0x27c40a7875b139a 0x20ac67e8a2f18e6 0x147406882df0a4a) (w 0x27c400280cf17da 0x184c30e861718e6 0x27fc4e68a2312de 0x33ba002c9a9145e)) (q (w 0xb4467040cf8b3a 0x1df20bec95301a3 0x1f861758299959a 0xa3463883110dd2) (w 0x9f40518aed0386 0x10541ed83df07ca 0x2304433817d0826 0x288c4b789710636))) (q (q (w 0x1c4491853f144a 0x5f65178953079e 0x248a3f2ca790f11 0x1e22068c07101a2) (w 0x1f824e9c413155a 0x31c418886e905ea 0xf6c0518aed0386 0x1c44918a2512e2)) (q (w 0x3444e940a3879e 0x14fc0be86490a02 0x254c05180711246 0x179406789f10bda) (w 0xb6465540d1945e 0x219c53c841305a6 0x14a432488c1116e 0x17b44a980a301a2))))))))) (q (q (q (q (q (q (q (q (w 0x25bc2f285e70bd6 0x123c51789cd1446 0x28e03880cf13e2 0x159c0ab85490a59) (w 0x22e454b88c10ff6 0x17ec47f40d18c8e 0x28c068417d8c1a 0x27344b7806b00c6)) (q (w 0x26ec6738a31000a 0x214c4d480cf13e2 0x326a051ca1513fe 0x338c4a940d18ff6) (w 0x8540f582528623 0xf9408d835b04fa 0x10540ad83db07be 0x219c3fd88230826))) (q (q (w 0x2b363b8877c8fc3 0xbd4175871d0531 0x1474290892319c2 0xc443f088c10c92) (w 0x17942f68953079e 0x288c4b789710636 0xc343ad8a2f144a 0xa6651e80cf13e2)) (q (w 0xb6429487dd1955 0x2fd23f0c2df05a6 0xd6c417821503d6 0x130c1ed83df07ca) (w 0x215c4318413029e 0x25bc2f385eb0fc2 0xc343ad89cd1446 0x27c40518299147a)))) (q (q (q (w 0x28544d48005019e 0x26ec4ff8ce71462 0x3202002c853091e 0x338c20940a38b3a) (w 0x254c57e87bb10c6 0x25bc2f585ed0986 0x3362067c9cd1446 0x103c5d683a90f7e)) (q (w 0x322c44f886710a2 0x33fa14cc06b00c6 0x254c14c89c70872 0xb64491853f19c2) (w 0x25bc16882df05a6 0xa6606789cd1446 0x1eec4458c9b1915 0x104c4308863152e))) (q (q (w 0x28c4f880cf0532 0x288c4b7861d0c2e 0x320a051c9bb07c6 0x2c52067c5e518e2) (w 0x31b43948757188a 0x22dc4288a791556 0x11ec06786471182 0x3fc0898c6f139e)) (q (w 0x33e1f185510b3a 0x33c4f885ed0621 0x14042614299945e 0x1eec45e8afd0c92) (w 0x104c4e9886310ca 0x288c4b785eb0532 0x33c4f8837f139a 0x27c433083e3145e))))) (q (q (q (q (w 0x141f180a3019e 0x28c45178a1510a6 0x164dd89ff19ce 0x28e63d8c710b21) (w 0x294c53c8be10681 0xa663448258819f 0xc463fb8bd9094d 0x8743348bd504ad)) (q (w 0x222c23847e18cae 0x1fec57a8acb10d2 0x230445b8781177a 0x272c32587b90862) (w 0x187403b869f1666 0x1ea451747818c2e 0xd12002c0050f73 0x1414341485397fa))) (q (q (w 0x87432b869b1596 0x16742a8889290af 0x2bde37a87829127 0x2ebe35984790975) (w 0x2f86295853311fd 0x6f45fec7b91375 0xe6460f4005800a 0x5242ec84270a32)) (q (w 0x164c2c7874702a2 0x15442cf87a10f36 0x26722ecc30d0e9a 0x1d1c2ee85190732) (w 0x1e843cd86b10cba 0xe663a6855117de 0x2eb24cec4ff0c8d 0x2e4c57e8c4594aa)))) (q (q (q (w 0x1257ecbbd0986 0x1762629c077161a 0x2fbc1cc86b10cba 0x1762636c30d06c6) (w 0x104a2eccc6d0dba 0xe945f44c6d99ea 0x218c12b840f03ce 0x5743fb87bb1762)) (q (w 0x29ec1ed89eb0d3e 0xc341b18357042a 0x5745f182569903 0x2efc36c8be383ce) (w 0x8541ff89551452 0x271c3d0830d06ae 0x320e1b1869f0866 0x53c12285d91902))) (q (q (w 0x15642cc4ce18e9a 0x283c11e81771112 0x307c0f382570d3a 0x218c20783a50db2) (w 0x5743fb87bb1762 0xd5c1ed821519c2 0xd8c0a78a7b160e 0x109a507c74d061a)) (q (w 0x164c2c7814d0226 0x1d342a8859f01fe 0x338e3d089aa99c3 0x146298b0d141e) (w 0x524086888e941f 0xd8c3a68a3f02a2 0x1b6410a8be299df 0xff40a78bc106ae)))))) (q (q (q (q (q (w 0x2de44e3894919de 0x176418683631362 0x26dc4ad899b0d3e 0x2c343a68245141e) (w 0x1d1a2ecc00518a6 0x15441cc86df0dba 0xe661b1830d0e9a 0x1d344d8814f1901)) (q (w 0x32aa1ccc2450732 0x303428082d30a46 0x22ec3c484130c92 0x1fc43dd8a7910c6) (w 0x2864145828d02ba 0x284c50889671392 0xffc1ed83f71906 0x1d340a78a7b160e))) (q (q (w 0x1e6c1cc83630c26 0x27142f281928dbf 0x31d45e0828b0162 0xff41fb8199033a) (w 0x2524677862f0c66 0x256c4dc8b79138e 0x67658683990dbe 0xe662bb85e51479)) (q (w 0x338a36fc00f08b1 0x314c00285d9033a 0x17664bb8ce0833b 0x32cc334841d1295) (w 0xc1c10b824d048e 0x104c0ed87290e5a 0xf8c1a08345158a 0x294c3f98a450bb2)))) (q (q (q (w 0x22ec43187f114f2 0x164c08d815b0f76 0x76e2a8874d0b3e 0x1e6c0ed896919c1) (w 0xd1642888d683b7 0x176630e86171055 0x208c635824f04ad 0xb4c674424f8ff6)) (q (w 0x187430b8bbc9297 0x208c66c833a9373 0x242439783070ff6 0x1d945628b39121e) (w 0x26e45f2851f177a 0x10dc21882f30f7e 0x214c090811d0d3e 0x243c3c2433b87c6))) (q (q (w 0x130c476824f0dfa 0x93e30b861d0bb2 0x291433481eb1089 0x242439688511046) (w 0x10de3c38b39121e 0xbcc5c98c4502b5 0x29e46648cd8908b 0x2e94442887b18d6)) (q (w 0x23b443486fd08e2 0x1a7c2ec89b90986 0x21ee30b861d07c6 0x76e00281db0ebd) (w 0x76c4ad8ce11361 0x76e0ce8c53000a 0x283e3b3827d1611 0x198251ec4d515f9))))) (q (q (q (q (w 0xbcc0ad4afd8bda 0x20ac2a38b9a960f 0x31e466c851f0a46 0x2a5c5d88bd904b2) (w 0x10cc34f87f30fee 0xf8c3cd8a2a96f3 0x199426d8c789737 0x21244268a4517b2)) (q (w 0x23844148307067e 0x195c3f081f1108a 0x214c09084330d3e 0x238655c881889b7) (w 0x136c4148259060e 0x1f840f8884503d6 0x214c09084330d3e 0x96458c840a89b7))) (q (q (w 0x136c13b82d3076a 0x7c40f5884510aa 0x484219869f0fc2 0x148c3c0440b90a6) (w 0x1a7c21b824f0bd6 0x214c090811d0866 0x93c3948a0e849f 0x252c672840b05b2)) (q (w 0x271c34f831b1792 0x2742127ca770866 0x2e3446744378f42 0x10cc34f824f198e) (w 0x2f54334424f886e 0x75e0eb81dd03b2 0x1f8c66c81eb04b5 0x147c238887310ee)))) (q (q (q (w 0x2ec45ec8c790946 0xf7419e815b0fee 0x87434f843303ae 0x33e20ecc21b042e) (w 0x17ac43d8b310a3e 0x77634f843303ae 0x217c431851f18d1 0x77443d84131662)) (q (w 0x75c1bf89c50bd6 0x2f240eec69f0866 0x76410d8217043a 0x1a7c21981d7049e) (w 0x104c1238668867b 0x221443e8867148a 0xcf426dc4231926 0x10cc0eb824f03b2))) (q (q (w 0x1e14515424f8d3e 0x2e6c463879b14f2 0x93c36b86d3198e 0x93e586869f0866) (w 0x334a19ec7a1142d 0x123c0ca13002a 0x93c19e4845867a 0x140ed8abd000a)) (q (w 0xe620edc19d18a6 0x2764127c5510b3e 0x18d44fa4399885a 0x257c4f6833b10ab) (w 0x184c1cc824f083a 0x11745ce433b885a 0x5343fb859517b2 0x44c263839982ba))))))) (q (q (q (q (q (q (w 0x28b431786330dbe 0x3fc535863512ee 0x21542a8859f049e 0x1b7e309874d07c6) (w 0x16544f2845d1095 0x21542a8859f0c6a 0x29e45fd487b8e9a 0xd361a6887d94a6)) (q (w 0x1b7c429811b10f6 0xcee002833b0c26 0xf8c4afc6351431 0x18d41a68a1893db) (w 0xcee309833b13da 0x184c127842d0dbd 0x1b7e1f1885513da 0x21ec0a681131161))) (q (q (w 0x184c127842d01fe 0x1e363c68bc50c6a 0x1bf442ac90f0f11 0x46c474815b0ff6) (w 0x1174238859510d2 0x1a7c598851f1096 0x167c1278b0d085a 0x184c002874d0aa2)) (q (w 0x85c10d878d0ebe 0x1419d821d0dbe 0x317a19dc005067a 0x1d34127842d0732) (w 0x3fc4d789b70c26 0xcec4d885510b3e 0x76c0ce8c53000a 0x2de45228cc6849f)))) (q (q (q (w 0x1a7c0eb815d0fe6 0x23245d2433b8866 0x130c2388c910bce 0x1a7c219887911ca) (w 0x28401387f68733 0xe643ed815d0f86 0x214c672811d0242 0xcec13a827b07ba)) (q (w 0x10cc34f81d7138e 0x28631a8a2a804f 0x75c5bc8b071051 0x102a19dc4330d3e) (w 0x7ac050833b07ba 0x148c01387e103e2 0x252c0eb85270a3e 0x10dc34f89c71662))) (q (q (w 0x184c18d8a6b0866 0x75e5508646804f 0x19aa19dc63513a9 0x191c12385e7194a) (w 0x291443188bb0826 0xcec0ae87f30f76 0x1a7c0ec8b310a3e 0x184c53580a10866)) (q (w 0x9e002895f004e 0x28630983e30699 0x32a20ecc69f09b5 0x7640ee8cc7120a) (w 0xf8c58684330d3e 0x86c10b821d0c26 0x1401380a1108a 0x18bc3198c74804f))))) (q (q (q (q (w 0x93c0138abc8143 0x314c002819d03b6 0x87414c8682804f 0x191a0cec69b0cae) (w 0x149432541d98bca 0x149c59841db8bd6 0x78c0ef833683bb 0x143d78026848f)) (q (w 0x16643a08692804f 0x1ebc0de8abc849f 0x91a013c027000a 0x333a14cc9410786) (w 0x37219dc47308f6 0x294c1a0434d85d6 0x111c25e439990be 0x163a26dc5350817))) (q (q (w 0x12e2335c4730c66 0x338a36fcacf08b6 0x22423c6c00506c6 0x1d342ca81470f42) (w 0x44c07f88908fb7 0x169c2a88ae90fc3 0x2dbc26948458e9a 0x3fc215842703c6)) (q (w 0x2ba43ed884518de 0x1d342a881130cd6 0xf8c06748458b4e 0x14fc04684ba819f) (w 0x1a34164823e9097 0x212c492487b8d26 0xdc25e48c99122 0x2416492853f011a)))) (q (q (q (w 0x3a4a0c10d1291 0x2414448494b9452 0x241407d8954920b 0x136e04684da920b) (w 0x1d742d387a11209 0x20429f84ba920b 0x11ec3d0892512bf 0x15643ed49af8b4e)) (q (w 0x26bc2d388c90016 0x248400c47db8f42 0x10b425e853f0a66 0x2a5c0ae856d00ba) (w 0x191c46088b90ff6 0x51c2c986130c5e 0x155c4a548c98ab2 0x46c30985931243))) (q (q (w 0x1fec45c81570c8e 0x10b42b6889f152e 0x14fc04684db097a 0x17b44648891124a) (w 0x1e843ed847313e6 0x1f6e4d785a70e9a 0x2412464ca990ad9 0x9c42289af0fb6)) (q (w 0x19723edc0050eba 0x27436f465d8dba 0x12ec01684b28dbb 0x252e22d84b2920b) (w 0xf8c067885f0825 0x184c08d8a33135f 0xb7c490858f0b2a 0x31d42ab858e9243)))))) (q (q (q (q (q (w 0x14ac29989210142 0x9140aa86dd120a 0x87450f40a18192 0xf8c209885f10fa) (w 0x26f4064c2df1466 0x1d0402686130d26 0x53457486df0b22 0x2882050c0a10012)) (q (w 0x287a36eca19033a 0x28f43c0419d833a 0x67450889671392 0x46c2c985590aae) (w 0x1eec0ad888b1936 0x187430b841310c6 0x32430986dd07c6 0x11cc4de807105be))) (q (q (w 0x1e6c050845d08f2 0x1e342d3874d0f42 0x9c3ae87db108a 0x2a642b340a1800a) (w 0x306a0cec6470193 0x9c2d3874d0142 0x22f432340a1800a 0x1d762ac84288dbb)) (q (w 0x28600287af0141 0x2464425895f111d 0x2504213478181f6 0x256c2d3878108f6) (w 0x6c45fb86c901f6 0x2843d781bb037a 0x372013c005004e 0x2802050c2eb017e)))) (q (q (q (w 0x9c00280dd8f42 0x9e05d80d6800b 0x104a3c0c073196d 0x11742c7478d9932) (w 0x211664e86488fb7 0xcfa425c99d0c95 0xd0a43ec3e10446 0x13f433f4921844a)) (q (w 0x211642289418a02 0x105237fc8e70dfd 0x8b41a9496785ba 0x258635a8960933b) (w 0x1a3a4eac43b0ad9 0x1d243bf868d164e 0x1e3c1ce851893db 0x6ec29386488a33))) (q (q (w 0xda60db83688f1f 0x123241cc8391211 0x11e46104a0f8a22 0x28b63ac8c4e9443) (w 0x15ae466889d0ad5 0x19d251ec04d1881 0x1c9c2be4a6b8dca 0x191c1bd857c9573)) (q (w 0x2c660a18592960f 0x1652593c6b10ec1 0x10a257cc14315f2 0x14442454b79810a) (w 0x2e6e2ca8b8d8b26 0x5aa5cec74d0ab2 0x2f0603e81c90272 0x21ae5d4886b087d))))) (q (q (q (q (w 0x28d25e2c6f10ef9 0x81c3384bd5985a 0x29345204be38dce 0x1a340bb868e97cb) (w 0x306e1fe8b8097f7 0x2a2e51a8a8b1721 0x19ba616c65b0ce1 0x1652620c6ab0cb6)) (q (w 0x118c2c04c458aa2 0x314e10a8350989f 0x2fea5adcb5b0c8d 0x317e3a586ab0cb6) (w 0x1f0a634c2971919 0x130c4ab811f0246 0x1e7433f4c6b977a 0x11e42594c798b02))) (q (q (w 0x10b42bb4c818b4e 0x324e2d387609907 0x169c6194c9d8d86 0x16b422485769867) (w 0x2b8e5718568996f 0x31121e5c3cb1679 0x10cc2b64b3d82a2 0x17242e88566999f)) (q (w 0x1746092857e8b93 0x210a669c65b0e8d 0xdc2bb4cbd997a 0x12f438d867499c3) (w 0x271e0d889c699d3 0x17b44e1c9c302ad 0x17b42b64cef8362 0x186c1f18a6699eb)))) (q (q (q (w 0xda630d836899f3 0x2c5a67dc4750d19 0x1d5c6574b178c4e 0x33fe3ab859499fb) (w 0x2a8a681c2a70419 0x11e425c4aa38eae 0x341e305877c9a0b 0x2b024a5c9051295)) (q (w 0x10745ac4ac18702 0x1f444674d098846 0x164c28885949a17 0x1d342cf85929a1b) (w 0xc8c546817e9a1f 0x23cc41d83229a23 0x345643384149a27 0x345e4308a9719e9))) (q (q (w 0x103a68cc2fb04dd 0xb7c20943998732 0x11e435b8ace9a37 0x347e5ec84a29a3b) (w 0x34862c780570b25 0x348e0a684810b21 0x1d342a8859f1a41 0x349e17d826a9a4b)) (q (w 0x164428585570029 0x169c25d8acf0b2a 0x34a602680550e9a 0x19ca695c14d0b31) (w 0x1542ca4d2d88ae 0x1bce379820c9a5f 0x1f3a4f6c70113d9 0x16ec56047cf843a)))))))) (q (q (q (q (q (q (q (w 0x34c641982e09583 0x31be2a8859d18dd 0x12f2240c4810b31 0x34d622d8d338a56) (w 0x348269bc47d0971 0x31fa69cc7330e7a 0x8dc6254d3b8c52 0x196c3394d3d890a)) (q (w 0x35061f183409a7f 0x21526a1c6b90ec1 0x1564551485590a2 0x21ec69486929a8b) (w 0x34a635b84790e9a 0x34a23eec7dd0f11 0x2b40704d478cb6 0x10dc4e64d498a72))) (q (q (w 0x1afc22484b2886f 0x103a6a5c4730a56 0x155c5c74d4d836e 0x353e1b78760971f) (w 0x164a6a8c3db06b5 0x340c3374d538aae 0x35563a08d038ce6 0x9b26abc3af081d)) (q (w 0x2140b54d59846a 0x19d26aec13f1ab7 0x1d6c1ad4d5f8dce 0x358e389866e9ac3) (w 0xd5a6b2c09b0979 0x13c57c4d67846a 0x22026b4c75b009a 0xd5a440c74f06de)))) (q (q (q (w 0x1d6c4504d6b8e86 0x35b617f83229143 0x1b0c6a74d6f86aa 0x19c26b8c5bb0e9e) (w 0x26c0b54d738e26 0x35de152820c9aeb 0xd6a6bcc6e70ce1 0x12d26bdc7550802)) (q (w 0x29a41a14d7d811a 0x3c00c888c9aff 0x1d72446c9ef002a 0x1d5c2c88593090a) (w 0x1af42d58d4e8ebb 0x11a455349ef8eb6 0xb9617289449b03 0x12324a2c75906a5))) (q (q (w 0x12cc25e8513009e 0x118c12484a29b07 0x1d5c65d4d85982e 0x2d863ac8b609977) (w 0x361e38087510d29 0x9b26c4c0390419 0x89a6c5c271057a 0x89e33f8683056e)) (q (w 0x2b326c6c65b120d 0x5e26c7c28b077e 0x29a41a0439b8736 0x36465268a53024a) (w 0xc66077832d0631 0x99a196c13b06a1 0xc8a6c9c0350052 0xe6c0d148f991f2))))) (q (q (q (q (w 0x36363578d8c8737 0x11ba554c5fd1551 0x186c5814d9589fa 0x1b744214d9787c6) (w 0x305c3ce85808dbb 0xe746314d9988c6 0x2d365a6815698c7 0x364a6cdc29f04cd)) (q (w 0xfc44ce4d9d853e 0x1c416f8c6c933b 0x37c0c580da98db 0x367e21986688317) (w 0x3686100802904d9 0x312a618c23b1861 0x2a942be4c4b88f2 0x368e038815c954b))) (q (q (w 0x15f26d2cd6902d5 0x81c5f84b87970e 0x369e3a08b1e97e3 0x25ba657c65b195d) (w 0x2cdc3c2496f8f42 0x36ae27784569b53 0x25ca6d6c73d0b31 0x149c325496f92de)) (q (w 0x36be08d859892e7 0x1a3c6d8c5130911 0x1d3c1b687609b67 0x36de3e883209b6b) (w 0x353a6dcc45d1695 0x13642f84d4f8e9e 0x13f43938b4a9b77 0x1d646184dbd9966)))) (q (q (q (w 0x36fe1898c3c9863 0x35124f6c6b113d9 0xe422b4d45826e 0x2eae37a8baa9b83) (w 0x20c232cc4230cb1 0x154468744238846 0x343e2d18d3a9063 0x2fea69dc5a91a89)) (q (w 0x1d444b04bfb8e96 0x30ce3a58c3292c3 0x334a68ec5a71a39 0x1d6c59e4d458e96) (w 0x352e2ce8d4a967b 0x2e7257cc75b15f1 0x6e46364b9d8022 0x2bf60d88afc98db))) (q (q (w 0x1a4634887350d29 0x1b7a34ac69b1595 0x248a565c4b9006e 0x273a04cc9870132) (w 0x64a6e1c987010e 0x130a6e2c4ed09e2 0x2d626e3c5e70bd6 0xc043da4b598cae)) (q (w 0xae447082549b93 0x1a5410e869b1932 0x206c569832491c3 0x324264cc1ef0602) (w 0x233c334866709c2 0x237c64c82551b92 0x195c10e869b0f96 0x1b4c0f7830111c2)))))) (q (q (q (q (q (w 0x1cc234ac96f0d2a 0x32322a7c7690a9e 0x151c21e48e189c2 0x1da42a787311752) (w 0x1384149869511c2 0x233c3348667092a 0x95442b84371b92 0x1a6c34182570082)) (q (w 0x10f64b78657043a 0x95a270c1f70649 0x21aa2a7c21f00c6 0x3614334473192de) (w 0x226c57a8bd91196 0x195c2a28b91112a 0x294c5268d7e90af 0x238653085d090d7))) (q (q (w 0x15fa64cc4ed1b81 0x35fe231854d023e 0x36161928d0b0cd1 0x29860ab8a611481) (w 0xcfa478c10711e1 0x1a021c7c38d071e 0x118c33f4bb99772 0x5626e6c6571b97)) (q (w 0x284c65c4dcf824a 0x1db43aa87469427 0x374608f857c9973 0x374e041823304d9) (w 0x2cea6eac6b30971 0x29042bd811f08d2 0x118c2bf4b3b92de 0x49c18483429baf)))) (q (q (q (w 0x366608d8d989bb3 0xb34383848700b5 0x121e3858790859b 0x19a433282970dc1) (w 0xd941a842978e56 0x2914475466587e6 0x259e0dc89668e17 0x376e025804f0b21)) (q (w 0x1e0a6bec44b1af9 0xc8a6eec7650c3e 0x13643234ddf8606 0x25bc5c24de18c92) (w 0x30ae4b78c2a970b 0x2ea252dc96f14b5 0x25bc0034ba992de 0x1ede4b787b6800f))) (q (q (w 0x1f0a4d6c96f1359 0x25bc5c947c392de 0x1efe4b787be9727 0x20ba416c96f1059) (w 0x25bc414482f92de 0x1f2e4b787ca9053 0x255a3f1c96f0fc5 0x25bc645495792de)) (q (w 0x14b64b7852c9917 0x201a655c96f1955 0x25bc66c480792de 0xb8e4b782e299b3) (w 0x329a13ec96f04f9 0x25bc1794ca792de 0x31ae4b78c6a85e7 0x36d247cc96f11f1))))) (q (q (q (q (w 0x16844ff496f8d8a 0x16d449b4de3927a 0x273a6f1cde30b3e 0x8cc1374de581ea) (w 0x4044e74de78106 0x112c25c4de981ea 0x1efc40a82289bd7 0x209e41388ae9bdb)) (q (w 0x1ab46574dbb9b76 0x37be35f8b1e995f 0x119437e8b9311d1 0x23a651a8b4b0a0a) (w 0xb7629482dd100d 0x37c6367809b04e1 0x37ce4f185271249 0xd5a6fac7110e45))) (q (q (w 0x363c399873f045a 0x8b41454df78efa 0x1ccc39f877106ae 0xa9c14e87229bf3) (w 0x1f565d487d49bf7 0x2540b5407b80f6 0x254c49e8923039e 0x1b3c2d38db49bfb)) (q (w 0x380630d86609bff 0x380e30a85e70339 0x2982702c61b0f11 0x544624e07824a) (w 0x281e5038019001e 0x159a704c7c30985 0x382e2a28909152e 0x103c20a83dd19b1)))) (q (q (q (w 0x147c22f849e9c1b 0xfa46d48b569c1f 0x164a6d4c2230df2 0x38462ac875b0292) (w 0x9a2709c1ef0649 0x2d0a70ac26f0056 0xd841ff4b4383c2 0x22860a188a09c2f)) (q (w 0x38663ae848b0b21 0xf4a557c7b7155d 0x1b621e9c27f050a 0x12143494e1b86be) (w 0x2ef270ec757046e 0x1bf270fc6190c2a 0x8b45b54e218566 0x1d3c1a8835516d7))) (q (q (w 0x2dac4984e2386da 0x10bc704493186a2 0x359e3ac8d6696d7 0x389618081250681) (w 0x11ba713c04f0911 0x34aa237cbbd10d2 0x50c1ab4869890a 0x38a6075816a9a57)) (q (w 0x3272715c21d16ad 0xa6c34a4c9d8e9a 0xc04715832107ce 0x206457a8a5315a6) (w 0x7bc40d8a450cce 0x95434ac69b0cae 0x38be22e86909c5b 0x3342718c1250b01))))))) (q (q (q (q (q (q (w 0x11743d94cd1905e 0xdc22b47b386b6 0xd0c39785d09c67 0x38d65fd8a068ba3) (w 0x36263388d890cdd 0x1df271bc1270af9 0x15461a460f8c1e 0x38e60a1816a986b)) (q (w 0x38ee01b80ed084d 0x186c0de8125135d 0x186c67c8580935f 0x40407a84269c7b) (w 0xcb61b5832c9c7f 0x39061d383ad105d 0x293453c8a431469 0x1032722c85f1c87))) (q (q (w 0x7bc7164e47951e 0x12ea716c69b043a 0xc1452d4e49812e 0x1dc6724e4b8606) (w 0x16a47244ce5837a 0x39362198b589c93 0xd6a3f3c7b70fcd 0x2f52727c3db0236)) (q (w 0x1f5403c4bd588c6 0x39460de84128fab 0x34ba729c739066d 0x2bd45ea4d2f80b2) (w 0x1642454bd5949a 0x215e34e88569cab 0x1a265b4868918ad 0x33e453489290f11)))) (q (q (q (w 0x24a630d812507c6 0x395e2b4843b1675 0x2db2514c7a11451 0x1efc40a4e59842a) (w 0x19f459c4815844e 0x186c67c8e3d14d2 0x396e09283e31252 0x39762bb81050c21)) (q (w 0x1efa0ebc1d70829 0x7bc1904e5f9116 0x398e1a286849cc3 0x15a2732c0530915) (w 0x186c7184e678866 0x39a61ed8ac49c63 0x1e0a735c307067d 0x275a736c61d0dee))) (q (q (w 0x166c3294e6f8866 0x15ea2cdc6010c52 0x1806231854b0c3e 0x3362738ca5b0d05) (w 0xb6412d4e738f7e 0x10ec3344e7583d6 0x137c3254e7783e2 0x20d273cc523094e)) (q (w 0xb8403680650f6e 0x39f61ef8cc89cf7 0x1efa73fc0e70a59 0x1dc2534e8180d6) (w 0x20a410d8b92894f 0x47c09187c29d07 0x3a1e2f5864a9d0b 0x494020803f0ba1))))) (q (q (q (q (w 0x3a263f188108ba3 0xf7c4164e8b8452 0xa3c1904e8d87ca 0x3a466068c8c9d1f) (w 0x2e4a749c7250d01 0xae43404e958252 0xb422b4e97856a 0x3a6e29088069d33)) (q (w 0x12d274ec6c10425 0x10cc5494e9f8a3a 0x346e0df8d1a9527 0x2892750c0530345) (w 0x32b42b14a259452 0xc2c4794a298872 0x23ca13dc6d704f6 0x11a4283430b8b9a))) (q (q (w 0x2e4c13d8bbd1676 0x2bd45268545000e 0x141e6ca857a84f7 0x45a2e6ca790f05) (w 0x371a1aec35d006a 0x11c12b46d79d0a 0x1df43b18782808f 0x1dae3b588f2995b)) (q (w 0x3a8e01184950e61 0x140c011849510d9 0x29042e4857f02b2 0x15142b3856909be) (w 0x3a961d783288b93 0xa6c3704ea783de 0x2394370429b8652 0xeb40f983289d53)))) (q (q (q (w 0x3ab604288909d57 0x117c7044eaf81ee 0x1d0c1ad4eb1886a 0x3ad61c988f29d67) (w 0x1a4a62aca2518a9 0x33141aa4eb7847a 0xa2a662c7330ec6 0xd5c1f683f103c2)) (q (w 0x20a275cca2506aa 0xeb419442d585aa 0x1d942614ebb83d2 0x1e243c385051d7b) (w 0x3b0621b8aae9d7f 0xa6e0f7829b11d5 0x7bc18081e907d5 0x3b1605d805a9d87))) (q (q (w 0xe363b3838d0f0d 0x1962763c4fd0c91 0x196622f84631056 0x117c32c882b0ed5) (w 0x1dae3aa835a8cb3 0x19d216ac2db05a9 0x95a16dc6e30d7e 0x20a416a82af0faa)) (q (w 0x296c12a84371726 0x1da44794255886e 0x137c39842d59052 0x3ac23b4c5670ad2) (w 0x11a3eac42f08ca 0xf412b40478082 0x11e023857f0086 0x1032018c0311aed)))))) (q (q (q (q (q (w 0xc744794d77875a 0x78c0f0835291e7 0x7a41d983289d63 0x3b26354866e8767) (w 0x3b22765c6f10419 0x28941454ec98cb6 0xfbe51283ee8517 0xefa46cca2511b1)) (q (w 0x28945df43bf944a 0xede51283b6977f 0x2b421dcca250771 0x28941fc4ad1944a) (w 0x2cfe5128b3e87f3 0xba2007ca25001d 0x289400a42e9944a 0x665128018802b))) (q (q (w 0x34a219dca250675 0x28941724d29944a 0x351e5128d4685cb 0x388a6c7ca251b1d) (w 0x28946fb4e23944a 0x2d0e5128b429bef 0x37e2498ca251261 0xc1c75a4a25944a)) (q (w 0x3ad609988909bf3 0x22fa766c3e11059 0x2242767c00f0032 0x1aec2594ed18032) (w 0x3b5622e857e9da7 0x35e276bca971721 0x357a76cc6c103fe 0x24c26afc6c103fe)))) (q (q (q (w 0x3b6e09d89318802 0x199a76ec2e50835 0x100c1454edf8cae 0x3141cd81a89dc3) (w 0x1abc69f40c58272 0x3c00a8ed08737 0xe9c1d6882c9a7f 0x3b8e37186749da3)) (q (w 0x19a232cc65910d9 0x100c2434ee58cae 0x72448944038ea2 0x4fc56444878382) (w 0xb9c178828a8ea3 0x3b9e0b9828a9593 0xa2a774c2031c35 0x3b72775c3fd07ee))) (q (q (w 0x36543244edd82e6 0x192402e8e9e9b2b 0x7ec70d4e9f82ba 0x3ec08688c29ddb) (w 0x16dc54348c3924e 0x3bbe0128768950f 0x3bc61d681f30641 0xa2a767c0151d9d)) (q (w 0x1ad448343ed87da 0x359a779cd670e86 0x196c54d4ef5861a 0x1d0c4834a9b8d5e) (w 0x8a277bc6bb1ace 0xe8c14542b5856a 0x2cfc7758aea9df3 0x2b241374efb879a))))) (q (q (q (q (w 0x3bfe3b8828a9dfb 0x9ba1f6c3f107d9 0x8a21f8c2671d3a 0x16dc6ae4e9d856e) (w 0x2dae21a8b6a9abb 0x3c060a2814b1189 0x9b2196ceeb0659 0x2a1a781c2370d5e)) (q (w 0xae437e4a878136 0x2a5c32b8a288573 0x1c943c34a29948a 0x12bc1898efc9e0b) (w 0x1b3411a8ef71ace 0x3bac5cf828a9def 0x3b761dc8edc973f 0x15ea206cc890819))) (q (q (w 0x359c4b54c2f985e 0x118c61741e383c6 0x379c1fb8ad092d7 0x7e2617c7511ba6) (w 0x3a743c44dd3852a 0xfa475f4e9d96ae 0xa543e18b931052 0xc8c26f838d004a)) (q (w 0x10dc1808569064a 0x52c0a289ce852b 0x36ce6d986929dfb 0x1f4c4ca4f078d72) (w 0x3c2e36287609e13 0xd4c133829f07f1 0x26741db42678eaa 0x3bac5df8eec8eab)))) (q (q (q (w 0x3bf41a8899d87fa 0x3ec08689cf0466 0x17b40644eed92e2 0x394a064c54506d2) (w 0xd5c77581fb1b36 0x273c04187510466 0xc3409d810701ee 0x2b246c94d9b92e2)) (q (w 0x25f459f83bd045a 0x28bc4b8830d1dfa 0x31545758ef89e1b 0x45c0fd80ed1dd6) (w 0x3c3477d897d1c36 0x366c4b8830d0abe 0xd4a6cdceed145e 0xc345df822d133a))) (q (q (w 0xf3c4ba8eed8e9e 0x1d1c1168efe9df3 0x10ac448842906a6 0x7ec77dc14b1dd6) (w 0x43477c8be9048e 0x366c3a7830d01f6 0xd5c0f0899c9df3 0x1d3c1868ef914f6)) (q (w 0x1c84137499d9b36 0x281c3d18d3e9df3 0x134426384cd0192 0x4fc0838a078036) (w 0x36747754eff81d6 0x1eb4505434f869e 0x3c364aa80c91b3b 0xd3c1a9822d167e)))))))))) (q (q (q (q (q (w 0x3ac77f8117183e 0x366c3a7830d0abe 0x4ec08b4eff933a 0x157c77f8017001a) (w 0x3dc5034eff933a 0x31543a34a07820e 0x45c0fd865d01e2 0x2cfc60f8be91dd2)) (q (w 0x7841198a071e1a 0x3bfc77a83ff06ae 0x366c3a7830d0abe 0x10a43a34a07933a) (w 0x99c4584c558856 0x3ac186810702be 0xd3c08b415f866a 0xfe20afc0eb02be))) (q (q (w 0x307c5f488b103f6 0x1d3c186835302be 0x1e6c519415f81d6 0x57c1168b3f04cf) (w 0x157c6cd899d140e 0x10a465c889082bf 0x57c60f88b10856 0x366c50380eb061a)) (q (w 0x2409f811682bf 0x1e4c1eb43f981d6 0xa041448977048e 0x101c2af83f902be) (w 0x57e503899d1b36 0x78459f84011465 0x29ec3a783ff06ae 0x318c4584281861a)))) (q (q (q (w 0x7ec32e89310516 0xa0460f8be91dd2 0xffc1ab81e10466 0x281c0af8ef514f6) (w 0x57e1868d9b0e9e 0xfb2140c10d1df9 0xd44729828983f6 0x3ec4e7823306ae)) (q (w 0x26ec1e1810d0502 0x3bea140c30d12e2 0x2fa40fd874f061a 0xf0e08680fb1dda) (w 0x223a14cc29912b5 0x2efc1198be90512 0xf0c53d83ff06ae 0x1d3c07d810d0532))) (q (q (w 0x57c186817b0502 0x41c1ae8a2e8503 0x157c07583f9139e 0xfb457542899376) (w 0x273a14cc3c1076e 0xa2c11983a301da 0xfb43998aeb06a2 0x25f470d81fb1d72)) (q (w 0x25c44dd82890532 0x2cfc4de4289861a 0xd3c1a9822d0533 0x23c40758117183e) (w 0xa243a7830d0abe 0xd3e1868754822f 0xd3c60f87a51121 0x157c08b80eb07f2))))) (w 0x91a08bc2890e9e 0x45c4ad8eb1082e 0x8bc2890e9e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,6493974569610130817159),(24,98967322140813),(35,846840451219166216171825692679),(61,178283314408939000453610389508),(76,1117003217700716560),(80,936844940499099788),(81,9150557956290641444996),(92,101709120864280),(98,549711271537550547573542109319),(99,131401304367238),(100,4685909891720541642781),(103,15237582613718174720022),(104,1950081180787482629),(110,16711860310),(115,1531274456545288211),(116,15384953880132746133523),(139,455617249491749859239544922176),(175,55617340025848366858149953),(187,1121523314164293729),(190,1139547059999326365),(197,7674638254518985408648),(206,3579091739247865643040),(229,7969862735735947444360),(235,29319919527907518755242016),(236,1585388571379613728),(237,12986944723789791100945),(238,257520848090801437952241180680),(241,6789226070776596316262),(252,10773348923201055662084),(260,9224480046622218576019),(262,810742502202318980),(263,1026915284316102788),(264,1026919682362613892),(265,1026919682631049348),(275,7261830578286269596025549368918022),(276,10847144907794660253702),(277,10847144912193109417990),(287,819750800968704134),(288,1035923583082487942),(289,1035927981531652230),(295,609136625549340423124380074134),(298,27038962371691806019827908198121344988148683292676),(307,16913473662),(317,2531760464959142639275102505317450561347376994478089879556),(318,32038784983802034472189980),(320,55617340025848371555786837),(323,138555311251631),(324,614073876825574464721454276672),(325,102266259734690),(330,285877396580008239671250844096035306747627102795874310),(331,110025384135141628253405252),(332,7084401004151521427520),(333,901327954361365321419879522345),(346,10847144917140509089798),(348,1648378493358686271),(349,124825649438156246720233486),(352,68009752131199995640807559),(353,945882303675396962261567692846),(358,4848065412375731341483195644313735),(362,8377615646859404097766704512614444),(365,1139536613296603300),(366,144294679032498808326202026140991415001134),(369,32038895664264827462058000),(370,869296994543542434),(372,869296994543485073),(377,14647012062339038109700),(389,15237452008780970213426),(392,10367538587771379154952),(396,102266998014131),(399,227799103071384261606997467148),(406,6752283043033477562521),(413,65894390187793823386845316),(414,16711975012),(418,2941239),(422,7674633752568625479820),(423,609124836972901523919157403810),(424,855785096552431766),(428,2892073),(436,106390158035979087915786269),(442,101715093651496),(445,2892119),(447,4685909893919564873760),(454,1720444882952626235),(455,1396149423549374502),(460,19647332235249081641074710),(461,1040457421158686884),(463,1108009767241474203),(464,11806208974137992675345),(473,1387137825308483613),(476,869298643609600157),(479,1139514621251829917),(483,9187586560124268388536),(485,8449437548707872874653),(489,864795044384989340),(490,1135012671898681500),(492,19647332212727234408218646),(501,28318010464902690997973752619012672195767316824068),(503,106115691282594),(504,455616342612931225477283119236),(506,13208364209916567396422),(511,9076626847213997645974),(513,1148555359436914863),(517,70125667467949770584162437),(518,945882908765622169971961856047),(529,224307217989731),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(539,67),(542,59488956659663841706005026728650768388),(543,11953940561512800755716),(544,11953940565911115702276),(555,954875284611965060),(556,1026932878649892996),(557,1026937276964839556),(566,12027664488512367419398),(567,2150187984958800258232302042628102),(568,12027736550504854511622),(576,74357129229057803783684231),(579,88520953921552),(580,963883583378350214),(581,1035941177416278150),(582,1035945575865442438),(595,99135754491495030840434713),(609,15053020595190753755202),(611,923326993851793540),(613,26297162157928486757777430),(614,932334193106534532),(616,986377388634980484),(617,119860593524899),(621,8560262140434175893637),(624,1387164214124494853),(643,6937391252185562132846348513902598),(652,138555311210687),(660,262470492148165809933201719312),(662,25994340335139282386731012),(679,89464348038143194538647559),(686,981902380739747986),(690,1531274456680013892),(693,1607835650211070020),(695,314466089639715047061825200136),(705,16913473600),(712,999917878962077846),(715,1148536666665328775),(717,8302003224201131196573),(740,56831393532348857358355310152226381846),(742,1860056473280561246),(743,12986944727088527310875),(744,103374594950219900188172295),(745,84118277095452),(748,122408425186410819356295234),(768,12618144960200965808201),(775,5132068671078403787905528015323292),(792,1148538865957093533),(812,2531776927587639392310315918567464691555831281522489835524),(814,15436906723),(816,38386973864503724162400288),(818,869295344739205270),(821,9076770979996205965513),(835,19647332235247982129479712),(836,272378244514577812723161440294),(840,1071984270166769830),(842,89767428043307229095829545),(875,17614238568164834107961725334996574212),(876,846777897297813668),(877,1139542110049312935),(878,1391665617480417312),(879,574473094970082794893887996036),(880,200118431744044),(889,71637304344289428509073540),(894,1648378493358686254),(895,1765480330611507246),(901,126041880375620437686001705),(904,1144045712428351662),(920,247610980104290664207699984388),(936,7010591510957722378375),(942,69823657410009289765077124),(943,16711843924),(948,6896266878942124277331461853462532),(949,9408695262138332397718),(953,153940822065177),(955,1013428127551529110),(960,99135754568056224505602065),(965,7748766872050519959116362566647870),(966,7261894951168312449307894763348000),(967,12986944728737324933137),(972,1032256),(974,2941271),(984,1135043460573167743),(985,6937193211099269804917620864696407),(986,238047824592932),(987,1769950938648330244),(988,2031809),(989,3449113),(990,15237379927543069720595),(991,1823994134176776196),(992,3318039),(993,1842008532686258180),(994,9187509997278986576008),(995,194065949990920),(996,12544920962997009686610),(997,1751958533056086060),(998,1445708812874547232),(999,314467903397401868480129982505),(1000,3547445),(1001,16711581748),(1002,2150158273491421285300415744196626),(1003,3350793),(1005,9076798002144061571143),(1006,38387453493361538668937248),(1007,3350799),(1008,138552760770694),(1009,1769972931565568044),(1010,1860056472475123774),(1011,25994340200031293565616132),(1012,3252503),(1013,1261038134381191187),(1014,3514653),(1015,3350807),(1018,2629913),(1020,3514649),(1021,3547417),(1022,3186971),(1025,3350811),(1027,262470492037476332793191841836),(1028,3547421),(1030,3252517),(1031,3350821),(1033,3252519),(1034,487301631484059930168359232224634370834436),(1035,3350823),(1038,9076816013242425368754),(1039,9187586561773334241433),(1041,3547433),(1042,14499618272979467206722),(1043,12876304794493026664514),(1044,1783483730447679532),(1045,14942340130748496445506),(1046,1819512527466643500),(1047,1842030525603495980),(1048,1121518367436087446),(1051,11252991316006586122306),(1052,1724945734069534770),(1054,1134992874514653269),(1055,3449141),(1058,886471457437845056170932953120),(1059,3394583760613008416790),(1061,1585320401323024416),(1064,3547447),(1065,18740379517029239962648584),(1066,1400689310483333182),(1067,255046176864326375480163336233),(1069,3187007),(1070,756685010740740136),(1075,3547457),(1076,9076838537839242788999),(1077,15237433991081509568534),(1078,2150183033198643116711202311913476),(1079,3285317),(1080,3318085),(1082,3252585),(1083,3318087),(1085,609136625549358428175966994566),(1086,11437445232199360462895),(1087,3449161),(1088,1121523864859762841),(1089,3514697),(1091,3318109),(1092,1026900988382969956),(1093,10330424401798990340103),(1094,981901280825409620),(1095,864771401797632064),(1096,138548264091780),(1097,1040453574143418569),(1099,176473763946518),(1100,29319587378409656904007692),(1102,3514709),(1104,8191327264458348617881),(1106,3449175),(1108,9224227824150620070042),(1114,963850593599782998),(1118,3514721),(1119,819735405523927094),(1121,815235104430587928),(1122,1008886589873487968),(1124,194069977014340),(1125,3481957),(1128,7969822190145161576581),(1129,3449191),(1130,3481959),(1132,8523251547150365327510),(1136,10367462027677024051225),(1140,3813600310836138461948333715317828014259191812),(1141,107605761626497342771732521),(1145,124826092322162294972129317),(1146,126034354072493372836585513),(1147,1134992872366907445),(1148,6247244621162532862840330510188548),(1149,9076870068535266418886),(1150,8449581680390435315848),(1151,136354073264332),(1152,1116993323170717828),(1153,8560329705973257527462),(1154,8560262142083443769477),(1155,8560329705973257527465),(1162,756683907134595081),(1168,11437445226701466550279),(1172,38387453493357689371549721),(1173,3449173),(1175,227806659927749087301925576716),(1177,119302649348120),(1184,13208337187768711651407),(1186,8523251547150365376678),(1189,574473094970082798742581878982),(1195,983027757818548728225922727940),(1198,38386863152510234679238678),(1199,8560262138234951311495),(1200,1148544913740587177),(1203,11806208974138261053457),(1205,257522661479593917990119702536),(1206,19647258416744840498020384),(1207,1121522215793647785),(1209,12986944727637813362705),(1212,8191327264457543041159),(1214,846777897163571333),(1224,9187586561773535666329),(1238,262468981064678267941168398340),(1239,38386973832963681350451225),(1244,119688342092277903713206338),(1249,3394583752916427022358),(1250,3394583752916427022344),(1251,3579051193653321211912),(1253,257520848017045989605989679112),(1255,136349240836228),(1257,38387453479834795660148768),(1258,1531279404817883141),(1259,1878047778421571637),(1270,140204444541154),(1271,1121522215726538905),(1278,981902380337037398),(1281,136903559987286),(1287,1035950524204638342),(1289,1026940575633997924),(1296,8523368657784315240595),(1298,626473526762809309505936179350),(1300,126034354081518715711144013),(1302,8523224525002509566087),(1306,12618036868861838114889),(1307,12618036870511105556559),(1308,626473226892776360596723966005),(1309,2892057),(1310,9076843046387410083975),(1311,9076653869361651949718),(1312,1540282755446382614),(1313,1720444882952806462),(1314,3416421),(1315,1265563178176659478),(1316,28412966809682178847457288),(1317,169328817659957),(1318,3383639),(1319,2810185),(1320,31133308234815862091358230),(1321,3383607),(1322,2547993),(1323,2287643992258695602198),(1324,38386973855493775927328800),(1325,2150190453584585897409895756611588),(1326,1071984270166614182),(1327,1261055728110796825),(1328,3468379745756368805910),(1329,1265563178176757782),(1330,13023973324872827199510),(1331,12655038443398636167190),(1332,1540282755446104086),(1333,1044961021390258340),(1334,1396149973036736534),(1335,186923151450197),(1336,1148536666665402518),(1337,1148536666665402521),(1338,8560320698774472663204),(1339,136893560250423),(1340,3383679),(1341,1121500773102297238),(1342,1387144422915194909),(1343,1387154319325175837),(1344,981885336094474395),(1345,188571949088836),(1346,1139547607003021364),(1347,8301940157860812103830),(1348,977386677893398592),(1349,255046176938135870873455444041),(1350,2531613),(1351,2629941),(1352,21103746043025664075431042373938323519),(1353,107598235323379625314820132),(1354,1148519072331612310),(1355,3416405),(1356,2892117),(1357,1139537714687279273),(1358,9335097462319832801481),(1359,8707894651363880632489),(1360,2892097),(1361,8523368657784919367830),(1362,115465033918161135642271766),(1363,12618144956902162473030),(1364,8302007727800893153481),(1365,14093884496543291547703),(1366,3137857),(1367,19949268380100378662846468),(1368,1044961022799618212),(1369,7010469897823791005838),(1370,176475643224100),(1371,8191061518541202309262),(1372,1540298698834763798),(1373,169328482099236),(1374,16711680064),(1375,959376134184910982),(1376,1121531560635736217),(1377,7933005284632488460420),(1378,1720444883154198590),(1379,3137879),(1380,102266461036706),(1381,70126110225840184923570312),(1382,1139540462862303419),(1383,8560262140434176327816),(1384,105015844151461),(1385,3416373),(1386,101716168220726),(1387,154485410668594),(1388,2793781),(1389,187470289715236),(1390,3136315825087020679204),(1391,3136315825087154921508),(1392,119307279974472),(1393,32644834507279763442909252),(1394,31435797993682746101760036),(1395,3579082728199984545824),(1396,9076770979996205916295),(1397,7010591510958125162646),(1398,139102919516317),(1399,9076770979995400429718),(1400,1044936279962443912),(1401,1013428677844189334),(1402,3383655),(1403,1720506457818873950),(1404,65289927250955564112724121),(1405,9335052421375286984858),(1406,38386973864499874327928857),(1407,9224371956933029240979),(1408,8560118007651766665352),(1409,115465033918152339079282710),(1410,7932928714643804045462),(1411,29319919527919614859411478),(1412,38385793119740276106379296),(1413,1860016886029533206),(1414,16711745608),(1415,9076816019291618558130),(1416,9187586561774139646105),(1417,65289410679057909309161617),(1418,11437553318590417354790),(1419,68010194893611054185111712),(1420,74357129233564152391721113),(1421,9371954918370892693659),(1422,628941247698974383220416757902),(1423,8560320698775009566884),(1424,9076816018191502762162),(1425,8560262140434176311432),(1426,8560262144832491298952),(1427,1121531562649387192),(1428,16711352344),(1429,169330361204789),(1430,1544788004810915872),(1431,9187311814706059346072),(1432,257520848090832965900827885576),(1433,257520848017045989606123896840),(1434,257520848090832965900962103304),(1435,3137847),(1436,38387896201690914952200230),(1437,31240779577655527425639675988981227375052806209540),(1438,7969961830873688367239),(1439,1139514621721690274),(1440,3449129),(1441,1040433780048076967),(1442,3137895),(1443,1387141674270367780),(1444,1135032463845400645),(1445,12618144956902162448454),(1446,2398355985746635202582),(1447,70124486732194071404748933),(1448,1117010918041362486),(1449,9335097462319832735940),(1450,11806488200064608370720),(1451,1396149973036736550),(1452,107598235332395619655786537),(1453,38387896215219308503482400),(1454,628940642424331266672850813070),(1455,2810165),(1456,9224412492627606724791),(1457,3514711),(1458,2810167),(1459,1261061226339966998),(1460,89464348029142593159110694),(1461,2150158272886700121074969509773318),(1462,11437553318590417379366),(1463,9335160511064878760114),(1464,1531277205324840989),(1465,169335864074290),(1466,1589806406750928928),(1467,29319919527907518889558048),(1468,63778253305456582278062212),(1469,1535780805556273184),(1470,1044961022799618244),(1471,1540282755446382662),(1472,1121500773102272665),(1473,2398355985748044693536),(1474,7748194942241065255946334895611948),(1475,28412966863738020437475350),(1476,154484940881956),(1477,1873533183275270176),(1478,4990042280206309504225034221305990),(1479,1108005919353659542),(1480,12544240884268099321929),(1481,1787965337157812228),(1482,4685909894469455093830),(1483,186923151433779),(1484,1955580071587937984520),(1485,609136020532996765652469596294),(1486,75264118746180302954217619),(1487,549700692219197857197966205078),(1488,9076816018191838306482),(1489,3210116313280386695193),(1490,99135643779503741924089881),(1491,1261048029985841157),(1492,1751936540138848260),(1493,1062977067220328529),(1494,1396149973036507155),(1495,8523368657784785150088),(1496,3481897),(1497,12987079838376621506589),(1498,9187586561773334503608),(1499,136901278285876),(1500,886458763938104537795170590758),(1501,99135754459968184181399577),(1502,14610298737421724516418),(1503,851279847053607069),(1504,972878684850626695),(1505,257520848017045989606124191776),(1506,9335178527112722612397),(1507,17047691390),(1508,2039934),(1509,3579051200253008281629),(1510,1139538264443338916),(1511,2531609),(1512,12545173125541533229092),(1513,1855536379099578400),(1514,124825428261900238379884582),(1515,1878047778421514276),(1516,3481929),(1517,2695449),(1518,71333560125763489279221905),(1519,180871810457608),(1520,136354073288905),(1521,1044961022799421613),(1522,1860038328989687830),(1523,229254349103172),(1524,1121499673590669476),(1525,1265564827779727392),(1526,3579082725447983898632),(1527,1121523864994226360),(1528,9335097462319832539309),(1529,186930197864530),(1530,14508622639546173476773896),(1531,864776896871931929),(1532,1720444882952634419),(1533,9187550532977523703905),(1534,2031680),(1535,1261048030589878297),(1536,2793753),(1537,154487088627780),(1538,3136315825085611188232),(1539,8560320698775009263749),(1540,12544222866021097775172),(1541,10330505466592283009046),(1542,12987079838376621940768),(1543,89464237222577360865640456),(1544,1481701871268839432),(1545,7674624745369370738828),(1546,2039872),(1547,13208332683068834390054),(1548,89464347903039054343880729),(1549,1121496924476006553),(1550,1121523316177813670),(1551,1121499673590669445),(1552,972895730301067411),(1553,1117010917370028164),(1554,423388948346871830),(1555,1026918033095172228),(1556,9076694401758298259591),(1557,314470321470415540720478142508),(1558,1062977070912282788),(1559,8560118013149324714119),(1560,8781695141208258961583),(1561,1121523315238314168),(1562,7969822193993922060423),(1563,2924825),(1564,1121523316177961144),(1565,9076653869361651925015),(1566,9224227824150620029085),(1567,9076811516241478590614),(1568,1121526065091354820),(1569,1022420481855627428),(1570,9076770979996407218326),(1571,9408911461862038323366),(1572,8302021240249378193558),(1573,1040457422434017446),(1574,99135754491495030840434705),(1575,12618036868861838041110),(1576,8191210148874247389329),(1577,855785096552300583),(1578,75566940325728392431321220),(1579,13208364209916567396390),(1580,8523251547150365401238),(1581,70126220906302428157116551),(1582,8191183131675536392342),(1583,1121527164602982497),(1584,6494006103054195196039),(1586,116558702772359),(1587,108202698242201285109932073),(1588,4021795574921199894565),(1589,465523892125557326400555437718122614956036),(1590,292768063391211537),(1591,1139528917520589001),(1592,136354408882380),(1593,9335169512216416821431),(1594,981897982156210240),(1595,14094708658021262041135),(1596,272378244514564324466885181462),(1597,136353871487108),(1598,53199119357155448965890183),(1599,999917878962102407),(1600,75264192600710592740270276),(1601,990910679573217349),(1602,3137817),(1603,972895730905170070),(1604,1720444884831576111),(1605,841831266974935055394060419076),(1606,4021795574921199894572),(1607,4021795574921199894577),(1608,200118431744049),(1609,9187586561773468721336),(1610,10293760624173689438274),(1611,13208337187768711176199),(1612,995412079304810661),(1613,1261030437799796741),(1614,1121522215726686392),(1615,13134568226422474448964),(1616,980480551227314684194674253890),(1617,968378385771675814),(1618,4021809092317285990449),(1619,4021732513529488326700),(1620,210015244607582),(1621,519972560299795235629690440237428496515116),(1622,945862663279975253389777682526),(1623,9076870067985376272585),(1624,13208337187768912502791),(1625,115465402853049207104331808),(1626,108312969494662),(1627,8449622216635707965641),(1629,1040449725718405270),(1630,169876694179862),(1631,31433842382078812738494472),(1632,4706083592785844862203511947985028),(1633,115465402853036562720612384),(1634,945862056898437423727169757278),(1635,1603340298196131908),(1636,1720444884026376251),(1637,932341890627543180),(1638,127008023109777),(1639,1531279404817883209),(1640,33551602663459632861003820),(1641,9224480049372071608498),(1642,9334908288592877338781),(1643,1589788262325731336),(1644,14905446628855839596585),(1645,9076843046387410460847),(1646,314473645684265489936201023517),(1647,74961075566961964667256977),(1648,990910679573217413),(1649,16711598134),(1650,2109610781212689651809977171755033),(1651,2089208),(1652,70126147119322284692897928),(1653,74961592143371466979074180),(1654,7969961829224622252167),(1655,3579051193653321211926),(1656,229253879316548),(1657,29319919527911915526553625),(1658,1531277205324726301),(1659,2398355985746635202568),(1660,103670074941846170930438166),(1661,74357719601440902302261449),(1662,8781695141208057897161),(1663,8523368657784919343254),(1664,3579091732647238639624),(1665,70126147164355531113824388),(1666,70126220906306276448305288),(1667,9335178530960543547549),(1668,13134550210372281212969),(1669,2924853),(1670,9076770979996205965462),(1671,123709488177287),(1672,27807507699143586353487898),(1673,4501446951832616607794),(1674,1950094376806252576),(1675,1445708812404686877),(1676,8560118005452541927560),(1677,11806353092076256960529),(1678,9187518998432538239112),(1679,15680200877151237996552),(1680,9076798002144061571207),(1681,999917878962151559),(1682,1121518367436087431),(1683,8560050449808729710728),(1684,75264155684704446714396840),(1685,74356870835014338048475289),(1686,574473397570472581674774593668),(1687,9076770979996205637767),(1688,14314894102872073764880),(1689,8560262141533687939208),(1690,4706083593994918282795631124742276),(1691,70126220906298579530875015),(1692,1130525566757953671),(1693,1040449724912705683),(1694,1040457422433755271),(1695,138553096519884),(1696,11437553318590417354774),(1697,9187586561223779877033),(1698,9224493560170953719986),(1699,75264155698215245596508328),(1700,7563957791726800871560),(1701,1031442526463713481),(1702,11806353092076257116189),(1703,1121523865061089433),(1704,9076622340864584368191),(1705,9076798003793396162710),(1706,70126147096801536703266948),(1707,11806208975238309609501),(1708,70126220762173494038659208),(1709,65289410679057909309161607),(1710,68009493773203469805756551),(1711,125907236135081),(1712,7932955736241568268438),(1713,1076487869660152004),(1714,70125667467947571225632921),(1715,8523224525002509721750),(1716,65289927187904617560219783),(1717,9076820502547864535190),(1718,169336803655733),(1719,762645420148292059988551499829),(1720,1121522214787014809),(1721,1076487869660151972),(1722,65289410679062857581273238),(1723,11806208975238309740589),(1724,1044961022799356068),(1725,1148518522240155798),(1726,65289853509024612403519621),(1727,12618036865012607426579),(1728,103367843513969610435764303),(1729,591805464962424588981524570308),(1730,31435797993673398306619428),(1731,1148545463832068262),(1732,71335183677961894102401192),(1733,8560118008751278293128),(1734,1040457421293019305),(1735,76473265944715673285705885),(1736,15237433991081979469849),(1737,828759099802173573),(1738,7140215348222189549069962446110726),(1739,945889557857517472536567668758),(1740,45640750174646680762785830),(1742,16913473632),(1743,107598235323386772274618404),(1744,8560118012049813192837),(1745,1261030437799796753),(1746,534855083523314630902685024391),(1747,8560320691628049768612),(1748,4686022490505305563183),(1749,1067469673342738564),(1750,9261373532570748764310),(1751,9076798001593970114583),(1752,1076477972109123718),(1753,609136625549358436973267959942),(1754,1121523865061089449),(1755,1950091627557437476),(1756,12618469232568678670418),(1757,2150165702038314504837535380291612),(1758,7748752081750438496603893685411872),(1759,9224227824150620070045),(1760,954875284611965093),(1761,9150490364358582894632),(1762,7564052382712339865754),(1763,123314344747336099095494722),(1764,238047958835236),(1765,108202919607636519910301769),(1766,108202919607636520111628361),(1767,1261055728110739464),(1768,12617996332616565071891),(1769,10773348932546904498180),(1770,8523368650087532626056),(1771,12618036865013211799574),(1772,1396163716931960851),(1773,999917878961578119),(1774,1720444884026613847),(1775,169328817692725),(1776,1585320401457225760),(1777,119311306506264),(1778,1116979029519417476),(1779,70124486763723117422649479),(1780,136349979189382),(1781,70125667490465569496432773),(1782,252559716987521837668862312452),(1783,1031448573777617060),(1784,75263048690887397167366297),(1785,1135017066924613713),(1786,628944875140655635248625090734),(1787,344404972012461013918664546596960299360406),(1788,15237452002731642806327),(1789,1071984268623061157),(1790,614083548268970816252791685136),(1791,1121514518205620393),(1792,38386973855493776128589856),(1793,3579078225700204462112),(1794,14093884489946423287870),(1795,3468379745757912367129),(1796,262470492037476332790507159556),(1797,210562651447381),(1798,1000352269719158943043713048608),(1799,99135754568063921825587268),(1800,999917878961954963),(1801,1387164214124494889),(1802,8560118009301034123397),(1803,9076622342514455814294),(1804,4503229787095005882048728666259588),(1805,846777347407683748),(1806,8560329705974398263431),(1807,119687567288493311217205314),(1808,1648378493358686257),(1809,75262642858011976906588310),(1810,11437373172956055117849),(1811,963883583378350217),(1812,7969822190145161552008),(1813,11437445230550093045801),(1814,38387195256937462955900969),(1815,1071984270166507591),(1816,103367843486942513972305945),(1817,116561924391109),(1818,5050909320894186727920939218616524),(1819,12617996332616565317651),(1820,65289927187904618030112904),(1821,896324638614970502),(1822,38386973832966430800666646),(1823,896305396825923718),(1824,15089914069593136472110),(1825,124826276812127629019258942),(1826,97020982960991158001016894),(1827,1391648023146627120),(1828,70125630574459423940616337),(1829,2150190453584401461496005454520324),(1830,881444743842984925567394422825),(1831,9076622340864583655447),(1832,11806353092076257017881),(1834,1035941177416278183),(1835,255945840795063414916854526541797718367937478883745798),(1836,11437733496661043765301),(1837,314473646016451012195346997273),(1838,5111721883152247919017177722159257),(1839,8215069155850231684807248299835396),(1840,11363649245956354228265),(1841,11474370266987869290534),(1842,1035941177416278159),(1843,1531279404348096585),(1844,1720480069539602523),(1845,1396149973305188390),(1846,14093884496543895789647),(1847,15385039467770274086965),(1848,3991977687542609296293890848450006720660520964),(1849,2150098845719447346883892655210500),(1850,89464348029149190027550728),(1851,107598235323386772274356229),(1852,871608923411475771952847912968),(1853,12130544221903226470881691335905116169),(1854,1720444884026400827),(1855,6896247072203837819586968520015876),(1856,122406174390860263425384454),(1857,17613609726801645310645872814238875652),(1858,15089828501747556081668),(1859,12986944723789992796192),(1860,1328620168083259436),(1861,262474118076930293647676858374),(1862,14905541226988472623148),(1863,11363464594523140005933),(1864,58488607950456210321547721726174265376),(1865,13208422760010325221414),(1866,119989097627488584571437060),(1867,13208337187768711503919),(1868,954875284611965065),(1869,17614238560735380151424580822902341649),(1870,520002970203373528736757681221962320642054),(1871,58491711424076173674999541803715395609),(1872,8191250673024153862279),(1873,247610980067397176060280905734),(1874,1387144422915080221),(1875,11363649248705133223965),(1876,224307687555116),(1877,1387164214929825837),(1878,9298064320797154025604),(1879,9298064336190786576516),(1881,9076820505846399418518),(1882,1134991228871426180),(1883,74357498236005667501957255),(1884,74356059178275094828253334),(1885,1387144422915153961),(1886,123315119627687931564097602),(1887,8276168942867201469388755357417534),(1888,1992356458997280194564),(1889,3456788386828252150479121295447848218536230916),(1890,7305658333200229924999),(1891,12986944728737727963168),(1892,129757876101316),(1893,76473302878739515617616004),(1894,122105418783589787358388268),(1895,981897982156128310),(1896,14905446628856040955950),(1897,69823436013043914066395305),(1898,1540340479806816278),(1899,15385039471619370270793),(1900,125909249401001),(1901,77075810226505036154028185),(1902,3914975526336708766734282332020891),(1903,13134568226422474448932),(1904,1148522920823586978),(1905,1139538264443093156),(1906,13134550211474074664996),(1907,783720904035377307),(1908,1031427681043259561),(1909,105015642783906),(1911,56494218272293882079912872692806729734),(1912,11363649248705133297709),(1913,8523287575947384266902),(1914,8523224525002711048342),(1915,571993889791979661215455789206),(1916,8560230603689764896904),(1918,136351724003460),(1920,1008906931979452512),(1921,69823915520285844989608071),(1922,1720444883288440894),(1923,5050929127632399317604550258770054),(1924,1474612),(1925,9187586560124268249257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713900,get4 s2713900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1974078881d0515 0x2fa4774888f03f6 0x29ec77a8299183e 0xd5c11981e107fe) (w 0x91e18682890e9e 0xd3c75c81fb17d1 0x45c1ab81e1048e 0x57c14082890e9e)) (q (w 0x1eb44c94117861a 0x45e08b8f0882bf 0xbc477b8e2704dd 0x1d8416585130516) (w 0xd4435c8a5d120e 0x1d3c1ab83130e86 0xa062dd8d74848f 0xafc6e180eb06a1))) (q (q (w 0x1b1c6d0826904da 0x2cfc1168203048a 0x28bc50a89e11dd2 0xd7c4ca428992e2) (w 0x45e08b829986da 0xd3e0998139139d 0x1a3a1aecdc508b5 0x17d447f43b78e0a)) (q (w 0x15a46008a5e8783 0x6fc4b943c38a8a 0xfb63668d8a87af 0x28241fcc7a7145d) (w 0x1d5631588fe882f 0x28c240ec7a71411 0x23c630d88b18f2a 0x40c4a980c91161)))) (q (q (q (w 0x186c67c8a409263 0x4944cec8b112e7 0x26a420b8931127a 0x1ea44dd4931945e) (w 0x45c4988bfc940f 0x300603f8c7c9263 0x307e37186c10ce1 0x24c24cec99d145d)) (q (w 0x20c4484c638f5a 0xda42c14c7d811e 0x2e4454b88b904ce 0x282c08189550bda) (w 0x24c42a28c6313c6 0x4ce09988889973 0x1b1458887350f89 0x1a0c32a87c49623))) (q (q (w 0x17b42b3889515ea 0x287c2318b111416 0x255408388911e06 0x31f413682150206) (w 0x285c362820301ee 0x24c42a28cb913c6 0x31f65c98e1e9623 0x90a65cc4c51a69)) (q (w 0x9b415e8acb00b2 0x16ec04d86cf1be2 0x12f2121cac10e96 0x282c5728651085a) (w 0x28cc50f80c90cae 0x10644aa89bd142e 0x16402b826f02d6 0x80436f8cb9091a))))) (q (q (q (q (w 0x1f14081824303ce 0x16ec39a87490e96 0x2c443678ac10136 0x45c2a285790abe) (w 0x90e49887a11262 0x373220cca991721 0x1d2c6a146518f3a 0x19c401b8daa8dbf)) (q (w 0x20e4664479d8ce6 0x24fa183c767060e 0x90e49887a10486 0x160c09289731415) (w 0x318c49881171356 0xbbc60042438486 0x24c412182668f8b 0x43407d88908487))) (q (q (w 0x2a6609289729073 0x12dc40b845d044d 0x2114216851d1b8e 0x235445b85690c92) (w 0x228c4538a4d152e 0x2b8c0fa8c8c844f 0x360459d843b15ca 0x380c30d85eb044e)) (q (w 0x7d632b81bd0a8a 0x89e49887a10485 0x2652121c97304cd 0x89c4cb415f82be) (w 0x89e11389950f42 0xfe240bc7a11329 0x3a82498c22706ee 0xadc3c24ae380ae)))) (q (q (q (w 0xddc4988a089623 0x339c5184931844e 0x26ec4ce89309803 0xdd449e812506e2) (w 0x89c1bb89a9048a 0x2646934931822e 0x28724cec2451246 0x38bc50e4c638d22)) (q (w 0x1e5c5184cb98dea 0x57e498815e9a6b 0x56a6a1c05d10a5 0x25cc5db43118622) (w 0x26541be898f024a 0x9141138375125a 0x57c08b8931131a 0x2354486878a822f))) (q (q (w 0x1bdc2bd88a716c6 0x1e720afc4690c42 0x118c50e865b0d5e 0x180c1e0422793c2) (w 0x1b9422286748783 0xa2c5a183b68c07 0x379c70a89ce8d5f 0xcb46b382f1062a)) (q (w 0xcb611a89710276 0x10323c5c1f715bd 0x3aac0fb88f907ca 0x242444f87d10652) (w 0x10362b489d710c2 0x1232496c1391d69 0x24c625c84bd0a12 0x91a4c6c6f50d21)))))) (q (q (q (q (q (w 0x23cc44a4b43846a 0x31e2479c56915ca 0x28ba310c62108d2 0x12c45804bb78f5a) (w 0x273a258cd5f03fe 0x1f441914c7982e2 0x1fe444e85c89aeb 0x172641d8843149a)) (q (w 0x388a6c0c2351e0d 0x35644984d8b9dd6 0x240409f8205089a 0x356604d86c706d6) (w 0x228a6cdc7350ce5 0x15142198a3513ae 0xa044f14da1942e 0xe040e08da11b57))) (q (q (w 0x194451a4da18c36 0x379e61484268ca3 0x30ac3288ac113c5 0x25546d083ad074e) (w 0x15142f685eb0bce 0x186c3a78a1713a2 0x2a2e2a28a8a9b43 0x26c565845d1729)) (q (w 0x368454589e30b76 0x186c09d8b43143e 0x15e42af8a330d96 0x25d45db8a0b022e) (w 0x1e6c5178381142e 0x3afc5534a8b945e 0x7dc4868a4d0f86 0x15a456f889d112a)))) (q (q (q (w 0x186c4e885450bd6 0x25cc094812707c6 0x32aa6d0c433022e 0x383c32182b70a46) (w 0x2c547788789158a 0x1f4453c8bd91172 0x225444d8a9710a2 0x10cc6d08b91113e)) (q (w 0x45c18089d10a8a 0x7046d583e30c36 0x25cc064811b12aa 0x285c5db8a0b1466) (w 0x2a2c4d58a2f0702 0x2dc456c8a7c9517 0x1e6c5454ad98602 0x186c5e44a8b945e))) (q (q (w 0x6f408d8a611b43 0x2edc5058a8b127e 0x2a0c51a4dab945e 0x395a541c5450866) (w 0x1fcc3f88a97149a 0x17ac0fa805d02ba 0x48c2a28e03048a 0x7d60de861b14c2)) (q (w 0x2a0c4f18df1833a 0x2d0c365861b143e 0x25d42a285791466 0x24fc0de8a1713a2) (w 0xce45db8a0b1516 0x1e6c6d58a2f06da 0x3aac4034dab945e 0x140c1ee83e115a6))))) (q (q (q (q (w 0x295c42387f309be 0x297c1e18ba31c0e 0x27446d589ab024a 0x45c2a28e03142e) (w 0x282c545893f037a 0x12c46c54503976e 0x9c402e896a8963 0xbc46af81ff085a)) (q (w 0x2a2e1d68c2a92d7 0x28cc30d896b1b15 0xdb44ba8a0b0d8a 0x25ae6b889e30f36) (w 0x4ec4b58b43143d 0x2edc28185450af2 0x25ae517836d12ea 0x5160a2814b1121))) (q (q (w 0x151451b886d003a 0x3b546c64dab93a2 0x29342b48dab143e 0x17ac3f987f1152e) (w 0x151408d884702ae 0x25d42584d8d8cbe 0x36343628db506da 0x16fc0de848f1c06)) (q (w 0x157c6da896b127e 0x140c36285450af2 0x12c65db8a0b145e 0x158a121c11b0485) (w 0x2b144178b6b1b8e 0x24341d683a710fa 0x2d8c6ba8851152e 0x49c09488ab1146)))) (q (q (q (w 0xf8c71e8aa702be 0x118c08b83010a8a 0x24242168cf092d7 0xf8c38987891882) (w 0x1bd42a28bc90c36 0x26ac517850318be 0x35d65db8a0b0962 0x35d450f896b1791)) (q (w 0x282c25889ab13a2 0x5aa6baca2f176e 0x278c2dd809b0382 0x28bc1c082431aea) (w 0x12c44d58ad912aa 0x151408b8bb71416 0x17ac01286588487 0x18643f88abb07ba))) (q (q (w 0x25cc2e48a57108e 0x297c1e18ba31c06 0x24fc0de812514c2 0x12c44d583010486) (w 0x140c32f8a0b13a2 0x26f45db81170a8a 0x17b40d88b7a8487 0x1ebc12143c396e2)) (q (w 0x141c3214243945e 0x140e1fe835a8963 0x11742318ef31439 0x1d3c6c045078af6) (w 0x186c6f845c98296 0x9a232cc1bd0a8a 0x9ba5bdc1df03c2 0x12be11a8907095e))))))) (q (q (q (q (q (q (w 0x11a623584691c11 0x90a5d1c45d1319 0x186c5414d75903a 0x360435a8a1c9b03) (w 0x35d412189e11162 0x36041968a1c9b1b 0x35d46c688b113c2 0x7726c0c93d0486)) (q (w 0x5ac6fe805d037e 0x254c4b9811b0382 0x77630d893d0192 0x37926c6c433140e) (w 0x4041a7816b0106 0x36ae56c89530382 0x18ec2de8d8d0f32 0x157c6c089a91aea))) (q (q (w 0x90c08b85450af2 0x2cb26c0c9e1127a 0x37f451a81bf0a4e 0x26ec19680c9143a) (w 0x151409d87a90d82 0x24f43d38a090c36 0x15e44f087a70b7a 0x3a72196c8b10abe)) (q (w 0x1e9c1214b2d9022 0x28742168a9a9b1b 0x27844e6896b03ba 0x26a46c685bd1412) (w 0x36041218a15065a 0x90c503855f0af2 0x28242de8daa83bb 0x77451887990f2e)))) (q (q (q (w 0x360450a832d1352 0x45c2a285790abe 0x273a0eec93d0486 0xcb608080f5185e) (w 0x1b3450480c912a6 0x5cc1ae45bd9b1a 0x1c845648059096e 0xfb4138826d077e)) (q (w 0x294c72c435d8d9a 0xc94178883b04de 0x273c1ae81e70426 0xc040e0810101ea) (w 0x254c36685bd1352 0x45c18d855f0192 0x197c04d89710486 0x90c5038d8d1412))) (q (q (w 0x29f4080895286bb 0xd044248ad3069e 0x35644d4830107c6 0x2a1c2db85790236) (w 0xcb21a7c7ab1376 0x282406489530d8e 0x1da4012856887db 0x16de5698a97064a)) (q (w 0x117437a867d18c5 0x16f65538789042a 0x21244518909067e 0x25cc09481270b6e) (w 0xfb44d4830107c6 0x123c4e685451376 0xd3c504861b0d8e 0x45c1ae87a9142a))))) (q (q (q (q (w 0x1ff4405434f8486 0xe9c0fc85e702da 0xc09380e9075a 0x16dc19183250ace) (w 0x2b641808ad3152e 0xd3c45840e98a8a 0x77649e824303ba 0x2cb21a7c98d1439)) (q (w 0x7dc4288a790f6e 0x15a456f889f112a 0x273412284331506 0x4a430d83e30a8a) (w 0x2b7a1aec973024e 0x307c33781e7085a 0x1b8c3608a1d0cb6 0x90c1ae8a1512d6))) (q (q (w 0x2b546ba89e1139a 0x9140ee80b9127a 0x7e21aec545022e 0x7e61918325075a) (w 0x22c21f6c5e70fa9 0x32e21aec24306ba 0x1e2a3b4c789042a 0x23c4121478b8876)) (q (w 0x2d945a547979aea 0x382c0af8ebf1d3a 0x45c12285450986 0x195c11182d48f57) (w 0x22e419f8ef10962 0x2a5c42887d1149a 0xb56180889f112a 0x2a9c3c4867d1d39)))) (q (q (q (w 0x2044258ca4d14f2 0x7dc42887b716da 0x15a456f889f112a 0x49c09483e30a8a) (w 0x6fc4ce467d92e6 0xabc19289d303ce 0x12c46f6883b0df6 0xc041228b6d042a)) (q (w 0x1edc40883e30d9a 0xa5455344b1939a 0x2b4c54b8b63121e 0x12c4424884f10a2) (w 0x151426187ab02be 0x20443e1843907c6 0x45c33e843b0f6e 0x49c4e68129048a))) (q (q (w 0xb542b3415f92e6 0x21e40af85e7052b 0x19f421d87c31726 0x273408b82450a8a) (w 0x49c09483e3091e 0x16f45b6415f92e6 0x3a442488a31212 0x25cc1f1812902be)) (q (w 0x90c3ca86cd1462 0x35d41ae848f139a 0x2e449e8ad5022e 0x57e3cb824503ba) (w 0x1cb439488f30819 0x19c3df8e8c83bb 0x159c21d86d685ab 0x191a1aec5450ad2)))))) (q (q (q (q (q (w 0x1f4445c84e10dae 0x6f41ae889f152e 0x16f616b89d28963 0x79c416899d0df6) (w 0xc8c1928e8d074e 0x3a7a3d5c6cd1d56 0x1fe445e8aa708ba 0x1eac41d8843149a)) (q (w 0x1b340fa8a1d046a 0x10cc21d89e10f7e 0x15142b48567085a 0x5542bc863b0b82) (w 0x28c470389a90abe 0x29842588123023e 0x35d40de82430f2a 0x45c4e6815f0f2e))) (q (q (w 0x1eae7638aa683eb 0x225454b8a4d1172 0x28c44e684b103ea 0x1e5c121879514c2) (w 0x45c0af8d75037a 0x199c18e840e83eb 0x24243708867148a 0x3bac5fc828d121e)) (q (w 0x1d6411a835b07b6 0x1b344728659143a 0x10e421d89e11d0a 0xbfc39681dd0866) (w 0x298408d812303ea 0x90c2a287951462 0x381c4d48971139a 0x57c3cb8d75037a)))) (q (q (q (w 0x45e1218a07022e 0xb9476e8a251151 0x71420d8aeb05da 0x29820e2c36507e6) (w 0x27820eeca07037a 0x117428e84970976 0x574553864900ba 0x2a5c3fd8a4d1172)) (q (w 0x18ec2e0889f112a 0x7d62af81550af2 0x1cd43a1822d06b5 0x357c3378eeb1b1e) (w 0x15a42b3842d0bca 0x1b043718a3103ea 0x6f44b885450f2a 0x28542a283c312a6))) (q (q (w 0x77409289a90236 0x26ec1e481c485db 0x46c09289a905da 0xf0c4a9811703ba) (w 0x15140af87971aea 0x132a08bc9710486 0x35020afc22508d6 0x293428341c58602)) (q (w 0x15142198569112a 0xf0e1ee8ecc83bb 0x1d0c18983b70515 0xf263ac8eeb06b6) (w 0x2a5c4eb8eef0651 0xeb4525450795a6 0xf741f08ad3105e 0x295c42387f31b8e))))) (q (q (q (q (w 0xdb45a146598c32 0x90c3d081168dc3 0x108e3e184228487 0x1e5e30d84330cf9) (w 0x21cc6e382950985 0x1edc3e18b930872 0x186c2a2878b0cfa 0x25cc093812907c6)) (q (w 0xdee1bd8a34852b 0x10f23dbcaf717f5 0x361441d843b15ea 0x7bc32b8695064a) (w 0x7b476147fd8602 0x57e094815e9017 0x20460f7843315b9 0x2d2c2b383ed0ad1))) (q (q (w 0x20ec4218a4d113a 0x37e440543ed8a8a 0x202e44f889510a2 0x202a43ccadb0acd) (w 0xc8c19281ed0846 0x108e180889f0fa2 0x12221acc35904b5 0x1064321405380a6)) (q (w 0x202e2938c4c8833 0xa6a454cdb110f5 0x368a14dcad3148a 0x1cb457248e58376) (w 0x7bc219881111e7 0x25ae1d283289023 0x1a424c6c41d16d5 0x198c2b4499d8e06)))) (q (q (q (w 0x2a0e151820c944b 0x3d4565847d139d 0x2a1e0b2810102d2 0x2a6e094821b170d) (w 0x19ca56ac5ed12a5 0x19ca56cc66f1d96 0x1a4a56dc44d0416 0x8141cd4adf80aa)) (q (w 0x39dc21e4aeb889a 0x21345228bb111aa 0xc040f786571092 0x2cb601a821095ef) (w 0x20425a1cbcf0651 0x11d44ce48118d3e 0x275c3318328933b 0x2dae45588a30fa2))) (q (q (w 0x30be3d487a11375 0x2d2a5a9c44516a5 0x7bc43c4c4d9d7e 0x2782631c5450602) (w 0xd7265cc6b10d66 0x2d2c65484371d8e 0x293453c889d117a 0xca4530883b1086)) (q (w 0x6f430d854503de 0x20b437d89d29ab3 0x10ec3df8cd91d1a 0x48c08f835d0ad2) (w 0x29841d683a703ea 0x288c2a28d59037a 0x1a4a6bac61b139a 0x240423e823d1ad6)))))))) (q (q (q (q (q (q (q (w 0x1d6454381011bd2 0x3244a989e10abe 0x1e545188d75127a 0x32e450a87a71412) (w 0x3132480c7a1185e 0x1f0c41d8a4d14f2 0xc042a2878b064a 0x186c1f1895d024e)) (q (w 0x318c54d85eb0f17 0x151448089a90602 0x186c0f789cd1446 0x1e9c50487951462) (w 0x1e846178995142a 0x2a1e3818cfa9203 0x38aa626c1bd0339 0x318e1f1869b15ee))) (q (q (w 0x211265cc69b1dbd 0x2ef445b88a711aa 0x15145c9827b1676 0x7c421d8ae484f7) (w 0x48c08f85eb04f6 0x15145308e03033a 0x2fe213dc6570d36 0x1e844584aad955a)) (q (w 0x232c6468cb899f7 0xc9443c88410bce 0xeb41d38255060a 0x7bc57284390876) (w 0x1a2212ac69b0cae 0x30ac52d87bf19b2 0xeb41d38123023e 0x6f46ac8a611c06)))) (q (q (q (w 0x2b9421c843b0c36 0x1a6c32b854503de 0x159c2f38c8c94b7 0x2b4c54b8a4511d6) (w 0x28dc02282551036 0x7bc57284391696 0xeb434d86570a8a 0xc145d44255985e)) (q (w 0x235419288df192e 0x228c45387d10536 0x195c34d81ef1156 0x10540df80788537) (w 0x323465287d71cea 0x21e465c87651b8e 0x2ec446588611a26 0x2abc4208ad3060a))) (q (q (w 0x28dc12a80450652 0x10e421d829b1696 0x195c2a281ef15ca 0x1e66178a5b0d36) (w 0xe9c61586211919 0x29141948ebb11d6 0x22ac45185e70fa2 0x10e403c8a41184a)) (q (w 0x7bc617854515ca 0x282430d86570d36 0x33ec4e68a230f4e 0x287450a89950672) (w 0x22c203cc9010f42 0x26a410e8af716da 0x285450e869b00f2 0x30bc48087a1132a))))) (q (q (q (q (w 0x9560d7895080f3 0xa6e6c4829d0ce1 0xa763b785fb0ef9 0x1d0c1458eeb0745) (w 0xa6c17582f50312 0x30404b80df01b2 0x6b40df893d1246 0x18340ce8c4d11fe)) (q (w 0x1afc4b885e50ef2 0xa745f087a71412 0x173444a41898dc6 0x10b46fd85690dea) (w 0x1d8c6c4866f0ce2 0x2f840c4877d0e76 0x28c435f86e3053a 0xe2c61d41898f2a))) (q (q (w 0x101c0aa81bd14c2 0x1c8c0ba8be08b9b 0xaf416382c91566 0x173449e813b06b6) (w 0x362439a87431dd6 0x15140c483d1077e 0x186c35f89710dc6 0x1e5451880c912a6)) (q (w 0x6263d38a09185e 0x2e8a163c2bd0e45 0x1da45a545cd842a 0x228c4848e2b16ae) (w 0x16dc1f1861b1092 0xc044b98a9b024e 0x28c430d81891352 0x1afc3d387951412)))) (q (q (q (w 0x1e844e6899513c2 0x30bc2a280790cbe 0xc8c5af8a3680f3 0x261a0c4c5450962) (w 0x1e603c84b18f42 0x17ee3c383db1701 0x1f3a1fdc3fb1dc1 0x854348462188c6)) (q (w 0x1e2422e8b150dea 0x293453c8b4b17f2 0x186c44f889510a2 0x336c145476987c6) (w 0x21e639d87710faf 0x2042453ceeb0351 0x33c448448118a8a 0x183439186f5195a))) (q (q (w 0x10b401c845709ce 0x19bc338829b07a2 0x157c354865b1b12 0x186c371848f0a8a) (w 0x24062f28b9491bf 0x3aec2f585e71955 0x1be452dc61b172a 0x1b8c4808cad0dee)) (q (w 0x243445587d108c6 0x237c50e8a3516c6 0x285461780c912a6 0x27344ca89871022) (w 0x1e54518861b1446 0x151403c87a11412 0xc8c3948e6c9203 0xe941df82ad14b6)))))) (q (q (q (q (q (w 0x2d8c3e8890d1202 0x28742318a351156 0x186c064895311be 0x151450487951462) (w 0x30bc4b889cd1446 0x26544c38811142a 0x1e63d387a100f2 0x1eda408c6a91859)) (q (w 0x1ff23dbc73b0ec6 0x3bac46c47fd8d36 0xdbc09d816a91b3 0x1c40dc8cbe91bf) (w 0x206c45180469203 0x296e4158e8c808f 0x56a557c5b71091 0x1dc6804ab380c6))) (q (q (w 0x28d25c0c1bd16bf 0x8ec2814b6596ca 0x309622b8ad88a07 0x13e253ec30114f9) (w 0x11143068535015a 0x29e45fc4c2d8dde 0x2ab65568b829877 0x1572281c7590a05)) (q (w 0x2d841d180f30bc2 0x1d5c65740f38626 0x22862d088a08bc3 0x180a3a8c36b0ea1) (w 0x1acc4ce46038d7e 0x2d6634d8b58933b 0xa020e3c1c70b35 0x1d6466d42818702)))) (q (q (q (w 0x2a1e3598a868b37 0x329a4d6c4211359 0x10743984b618526 0x325e34f8e4c8e63) (w 0x3a8a127c757049d 0xdac76d4ca5883e 0x21b620e886c994f 0x1f52237c41f08dd)) (q (w 0x4406247d5883e 0xa261af8288818b 0x11a2257c6bb095d 0x1c141664469883e) (w 0x32be2a58e02859b 0x3312344c69b0d11 0xf9c1834cc58e7e 0x10f60f7843c860f))) (q (q (w 0x2e1266dc41f1d7d 0x1a646e64b859952 0x1060208ca499e3 0x215a3e2c1c30f89) (w 0x133c06248578866 0x2bde34d8af6818b 0x336a166c2c90599 0x151459d4ca59952)) (q (w 0x336e03b8dce9677 0x33ee216845d0965 0x1032689ca971ccd 0x62459d87290876) (w 0x31342f58caf16d6 0x6f453081230a8a 0x12fc3c541898c36 0x10dc14a867d0cc6))))) (q (q (q (q (w 0xa564b981290c36 0x2a5c2db8a250649 0x103645588a30fa2 0x12fe0dc807302b9) (w 0x15143b48bf30735 0x2bd45d8843c8737 0x3a344868bf88cc7 0x28dc1d68b63081a)) (q (w 0x1efc46e86a50312 0xbb41ae843b1d0a 0x7d408f81230ad2 0x1e54518861b14c2) (w 0x1a5c12289cd0a8a 0x123c3d08a23022e 0x28c20c4cc2f037a 0xd764b089071b72))) (q (q (w 0x1e8449e81891411 0x1e844ca80790f4e 0x1ccc39f835a8313 0x1d5631287548cfb) (w 0x186c0fa8e6705d9 0x151450481bd1162 0x30bc03c81170d2e 0x6244f08a23127a)) (q (w 0x2c020c4c7a70f42 0xc9c4e781e7011e 0x1f443a882ff062a 0x227c2008ca7152a) (w 0x3245b883af1462 0x1514504832d12a6 0x45c34b899512e2 0xdac3d08a23185e)))) (q (q (q (w 0x1e9c0c4813b00f2 0x123c14a88b08313 0x6244d48995048a 0x28245118079022e) (w 0x22c214acc2f0f42 0x273414a89e10f2e 0x26a45048079048a 0x1e844ca8c2f0312)) (q (w 0x85433d834e852b 0x2d2c5b6878908ba 0x3a420688491212 0xc0434b89cd0a8a) (w 0x49c094861b07c6 0x1cec3be40e992e6 0x2e543718c1f0bca 0x79c1cd8a1d08c6))) (q (q (w 0xfb41918325074a 0x27344b9812701d2 0x288c08b8697048a 0x1e8450a8c2f0602) (w 0x265450482951162 0x1e840c489a900f2 0x46c5f240798f4e 0x151473381dd112a)) (q (w 0x2f8438d829c81d3 0x17422e856e8313 0x10b40c484bd0966 0x1acc1e781f50ad2) (w 0x9ec0648a1d12a6 0xc6c4e68a230a8a 0x30bc0de861b00f2 0x3cc14541dd8f42))))))) (q (q (q (q (q (q (w 0x2fc459f88791dd6 0xc3432d87590a06 0x159467d8a5881e7 0xb24163427b8a8a) (w 0x2fc4775828b0cfa 0x17943be873b0ee2 0xf3c14e8be104f6 0x1b8c03c87a112e2)) (q (w 0x239449142958d7e 0x9ec460853f0ff6 0xa544a985ed06d2 0x77450a86bf03ea) (w 0x30bc0de861b1352 0x1aa407941dd8f42 0x399c51a8a15143a 0x1fcc3f88a97149a))) (q (q (w 0x7744f0807702ba 0x25c42a2855f0af2 0x6f430d89a900f2 0x298408d87a1185e) (w 0x15e449e85c1037a 0x28c4504861b0abe 0x254a079cc2f0f42 0x28c403c81030192)) (q (w 0x7d661787a103bb 0x15c6fb871d04dd 0x273c0fd8acb0466 0x43407d8e1b1b86) (w 0x6744a985e5079e 0x123c144865f0192 0x186c4b885450abe 0x45c34b807906be)))) (q (q (q (w 0x1e845118c2f130e 0xf3c56a8a58822f 0x28541018ee9044e 0x15142af89e101d2) (w 0x24f40de8a310c36 0xd7c61787a103ea 0x6f44c3811700f2 0x7d449e85c101e6)) (q (w 0x30bc2af85791412 0x1e9c3d089a91462 0x3bac6288b9e80f3 0x4944b9881c81d3) (w 0x1e4617893d1462 0x30bc3d081dd0f42 0x1a0a03cc7a1103a 0xe440b640f3868a))) (q (q (w 0x1e63ca8078822f 0x1fc20b6c1af02ad 0xec4e741dd9616 0x89e556840e83eb) (w 0x9ee0db81bd124d 0x19a213ec38d04f9 0x20645228a791e0a 0x215443e42899036)) (q (w 0x115a14ac3e30df2 0xd52163c4a909ce 0x1e22176c7350e86 0x1d0c37a835b07b6) (w 0x117408d86930d22 0x293453c8b4b0afa 0x311a193c61b0eb2 0x7840f289770e02))))) (q (q (q (q (w 0x64007842a865b 0x2f24518434f802a 0xe6e3d0895286bf 0x36521f6c7a11411) (w 0x210c74688bd10ee 0x23641138329051a 0x261c50a83af03de 0x19dc511838b132a)) (q (w 0x94420a440d880e 0x1e844ca8987075e 0x22ac43387fb02ba 0x7bc3da4503837a) (w 0x378429486488acb 0x1fe445e8cb311ca 0xc9441d884314f2 0x26544c38a1503de))) (q (q (w 0x152c3d0856f9446 0x170639787270842 0x1c4c39d83bf0ef9 0x11f434886930e0a) (w 0x3f408789cf047a 0x1e8435987590c16 0x46c091840c8d07 0xe6c281857d1696)) (q (w 0x6f43d089f10d06 0x1e541af861b091e 0x6f430d85c100f2 0x140e3ca835f091e) (w 0x140c2e0c7a707d9 0x1c063d089708a07 0x103238ec7a11279 0x11c2be8b4b0236)))) (q (q (q (w 0xca441d8ad3149a 0x27c43808682808f 0x11a206c7a100f2 0x140c206839b075e) (w 0x265450a898703de 0x123c38e81bd0f42 0xd7c3d383ed0c36 0x15ba023c7010f2a)) (q (w 0x11c39787270a96 0x27341f681bd0c36 0x1c741af87a10f4e 0x2d82023c48f0f2a) (w 0xca44758e79074e 0x2b4c5228bd91182 0x1fcc3fb87fb05a6 0x7bc34f815d197e))) (q (q (w 0x262c50c899900ee 0x2a421cdc1bd13ca 0x32a452187831966 0x1c9c460890f1bc2) (w 0x1ca45c2440d8842 0xb645698a79064a 0x147c65f87f30fe2 0x2e0434f81ef02ba)) (q (w 0x261c50a89e100ee 0xe6c30d87a1132a 0xe6e3ca8677037a 0x1702281c1ef1731) (w 0x11e38e80470736 0x11c1cdc7a11351 0x15be5318156808f 0x32f419245c18236)))))) (q (q (q (q (q (w 0x15ba341c305023e 0x55a2b7c54d023e 0x7dc47c4751948e 0x1c2a3b4ceab0652) (w 0xfc115470b95a6 0x2c7c01a8ad8807f 0x147c52d422b8892 0x37745c087891bc2)) (q (w 0x23043f88a790c36 0x6f403b815d0ff6 0x196c3568a9c8f17 0x2e023cbc07913e2) (w 0x28c430d878b1756 0x1aa437187950536 0x3aec4e68a230cb6 0x1dc0ae87f315a6))) (q (q (w 0x1e2e0de879713c2 0x1e5e32d86ad0455 0x11c3d0878b1039 0x11e38e88170962) (w 0x762258c76f0411 0xabc5b041d99182 0xc946078e790606 0x1c2c5d88bd91182)) (q (w 0x1fcc3fb87fb15a6 0x7bc03b815d197e 0x206651d81568f17 0x281a40dc035180d) (w 0x2d2a023c7a1008e 0x1c243c848558a96 0x266243bc4010e13 0xf6c20089bf1aae)))) (q (q (q (w 0x236617f835a90f3 0x23ae32d86ad163d 0x3040d4850b01bd 0x25866708114924f) (w 0x25de03c87a113e1 0x91a46cc3db11b1 0x8d435c836d15e2 0xc8c46c840e9317)) (q (w 0x1744c589bb1472 0x1d6443387fb02ba 0x78c12348d9846a 0x78e11a867706da) (w 0x78c47f88771461 0x230432386130c36 0x46c3bc877b11b2 0x17dc2f287590af2))) (q (q (w 0x91e3058bf70c0e 0x1c2651888790e11 0x1de45e4895311fe 0x230432386130c36) (w 0x55c3fc87fb10ca 0x17dc3038bf7048e 0x91e3ac85e50c16 0x1efc0fb86e31429)) (q (w 0x1bac14582ad1da2 0xc4c3be83250646 0x1d641ad867d05fe 0x26ec4b889cd1446) (w 0xaac3978b7290ef 0x23fc45280b106ba 0x1a3c3c385131216 0x1cec3b1876f120e))))) (q (q (q (q (w 0x2b241d7877d12a6 0x186c11386eb0d6a 0x100477583f71462 0x47c091887707b6) (w 0x25c411a87590236 0x10321aec9bb037a 0x186c2be88778a96 0x1e544dd8a3110f3)) (q (w 0x55c3f887fb149a 0x1e844dd81bd06ba 0x11c4bb8677048e 0x17dc30388fe848f) (w 0xf6c1138a3086bb 0x1cbc2e0835b1af6 0xa2a2e0c32305fe 0x25141cb88d9857e))) (q (q (w 0x172414f874303ca 0xdb40f18bb504d2 0x251611a87590d72 0x8d43ac88f10b81) (w 0x79c4a289bb037a 0x15e412383a50652 0xc9a123c04712ee 0x1e641ed861b1486)) (q (w 0x55c3a181bd06a6 0x78c5da811b0b92 0x1d642bc86b906da 0x1c220f1ca79046a) (w 0x191c4a986130c36 0x1794305877906ba 0x21dc19345c18eb2 0x8d433b8a310d6a)))) (q (q (q (w 0x25822e4c7951376 0xa8c13586bb0b86 0x1bac3be83d1053e 0x1d1418983150516) (w 0x28c43b68d7b0806 0x17042e486130c36 0x5740ab805d0236 0x78c4b889bb037a)) (q (w 0x1f443fc88bd10c2 0x91c41d884315a6 0x11c4bb82350af2 0x1b720f1c81707da) (w 0x78c1cd42478bca 0xb946c941e38f4e 0x19941a98efd0626 0x8d43ac836507e6))) (q (q (w 0x26a2151c7a512e2 0x11c0f182a30f4a 0x5b4727840e808f 0x78e1d78d6d035e) (w 0x1bd43488a5d0f65 0x1c9c521878307b6 0x29343ac861b064e 0x18144a642a394f2)) (q (w 0x3b443b442e58bfe 0xea41d8882c864f 0x8d435a82a286cb 0x11e023871c8737) (w 0x2a921f9c54d1bd9 0x100e718886b0b9a 0x349a2e0c0fd139d 0x3f446285c9846e))))))))) (q (q (q (q (q (q (q (q (w 0x1ae419281e7021e 0x282448f895115a6 0x7145b3816d1092 0x4940ac805d0602) (w 0x3f42e4888e8b9b 0x1ae419281e7021e 0x15f41f483f28b93 0x10dc5268d9110d6)) (q (w 0x20ec2e443f3824a 0x246430d8bf707e6 0x19dc2e689bb136a 0x56402e8301048a) (w 0x26c21f9c12502ae 0x1cc1f989e9037a 0x5640ab806500da 0x2a921f9c12500f2))) (q (q (w 0x1ae430d8e311746 0x71410a89bb136a 0x294c5268a790686 0x4943d383f30fe2) (w 0x28321f9c0470602 0x2d9c50485ff8f26 0xfcc4584605824a 0x119426f84a08ccb)) (q (w 0x204c29182290c96 0x185430c8829100e 0xca414784148c2b 0x18544ab428f875a) (w 0x204c11480010ba2 0x8a609284371052 0xa3c11487951455 0x4941a18677037a)))) (q (q (q (w 0x38941f083dd0602 0x219446086650bfe 0x2b4c5298a4d17b2 0x1fc43fb87f90ff6) (w 0x1e9c12286050fe6 0xfcc3cc804707e6 0x12f422187548453 0x1ad42d6853d0ca6)) (q (w 0xb944f889e11246 0x17344f442e58f46 0x5b4114807905ca 0x6b40ac805d16ce) (w 0x11c09281570372 0x8a43d386048453 0x7144584229808e 0x8a4172c7f114a6))) (q (q (w 0xd7a1f9c047024a 0xfcc3c98125038a 0x11c11487f114a6 0x293453c84028453) (w 0x24621f9c61b024a 0x1745fb81bb0b92 0x1fc441d815902ae 0x1ae44da879907e6)) (q (w 0x8a44dd89b10f4e 0x11c1808079024a 0xb3c77381a68453 0x8a2201c50d0a16) (w 0xfcc54242298f52 0x263c4c98b670fe2 0x265435c87a50f4e 0x8a602381250452))))) (q (q (q (q (w 0x27843cb8e131429 0x213c56987f919b6 0x1e44f883011092 0x71469a453d930e) (w 0x2d9a29ec1250a7a 0x26ec29e8a0905ca 0x1adc5da42e5824a 0x11c3d082e48a7b)) (q (w 0x24f440b87a90452 0x6421240478f42 0x115422784d3002a 0x1942328a488453) (w 0x113e389877c85cb 0x377456283e511d1 0x115628f8c6b0a96 0x1152232ce8d1ca1))) (q (q (w 0x48c55944558c36 0xb9609182e48b93 0x2f4a2e6c1251b2d 0x115432445d18c36) (w 0x32a444188bd1cf2 0x10845a544558c36 0x2cdc581441f883e 0x186c1f181c519f2)) (q (w 0x103c1ef8cd88843 0x152c2be45ff882a 0x153471b46058c3e 0x19245d98ca08c2b) (w 0x85c5ab46659bc2 0x2ec06c46dd87d2 0x139c28680148e13 0x1db61c086de8a1b)))) (q (q (q (w 0x15da3bcce471cc1 0x1e5e2fb87938aa6 0x2b4c5268a690645 0x1e8e0ab87f30fe2) (w 0x249c0d08b1b0351 0x1cc4f047a5817e 0xebc4a347b39246 0x20ec709486b9336)) (q (w 0x32e42b288ce90ef 0x2d2a474c30103de 0x1f445268e610e5e 0x3662478c8cf118e) (w 0x249e1a98355042a 0xebc4a2cb4302b9 0x255e60884a4929b 0xc041d78ad716cd))) (q (q (w 0xd0c39580f292c3 0x342c19440f38996 0x25de07581148997 0x262e0d781ef1299) (w 0x3832269c4d30851 0x17bc325498f86ca 0xb4c20949938a46 0xf864c783e11333)) (q (w 0xa2a4c7c3e51331 0x6c452f499985d6 0x11242d985769337 0x209e41385f0937f) (w 0x29e45268dbd0c91 0x28366548a2a940f 0x28961d882d90829 0x1e0a22cc0a508b1)))))) (q (q (q (q (q (w 0x11423742b98572 0x128a2bec57b0afa 0x28d423185431906 0x1e9617587a48947) (w 0x12f2515c5230985 0x11242d9809b0d8e 0x296e0938e94948f 0x286e3698cf11435)) (q (w 0x305c41282b70dfd 0x110215bca1b19e2 0x1106252849f0046 0x1bfe27584e70cdd) (w 0xd6a50dce8f0829 0x1d0c39a82ed04ba 0x1cec4b5877c84bb 0x298e2318bba92d7))) (q (q (w 0x3552542c54d1d81 0x154c3184a918212 0x12f402784b28c63 0x1efc52d8920952b) (w 0xf761ee83c31052 0x24862958533001d 0x11ae091846b0b01 0x205254ec54d1ba1)) (q (w 0x372a40ac4631afe 0x99425e4aa5968a 0x2ace5d387be955b 0x1a1a564c4ef0ef9) (w 0x22c256ac3af036e 0x27844c38a1d0c42 0x2b5e61787a11412 0x1604658806f1509)))) (q (q (q (w 0x390c204825b146a 0x23c44118a4d15ea 0x1a6c0f788cf118e 0x2f522c0c61b08c6) (w 0x89c41d83db18a6 0x1a6c2bb81691d4e 0x5a60db83af0c36 0x22ac37b8c8f1a29)) (q (w 0x29645a586510bd2 0x23c60db861b08c6 0x150c190824702d1 0x6dc09d88f10e5e) (w 0x1a6c0f78437075e 0x4144a941698c36 0x10b42188169048f 0x28c42c086691972))) (q (q (w 0x195c0f7869b0f2a 0x261c50e89951352 0x55450489e1142a 0x5a66178ad70f42) (w 0x2052190c1250841 0x1b445b8a4d15ea 0x118c59a864900ca 0xb843e588328b03)) (q (w 0x261c34d878a8cd3 0x1c740de87a1142a 0x28720b4c169185e 0xfb40b4878b8f42) (w 0xfb63d089e082d3 0x5a63d3881702d2 0x128a40ac1251c79 0x1fc43fb8a4d17b2))))) (q (q (q (q (w 0x1dc0ae87fb03b2 0x42c49e85c3037a 0x261c518869b0c36 0x1e843ca8a09142a) (w 0x5a661781690af2 0x1e2a0ecc51f1955 0x33e455c416982d2 0x128e30d81251cb6)) (q (w 0xfb23c5c3df100d 0x19220b4c7a702d2 0x10321acc07506b2 0x21e2206c72f1b6e) (w 0x56c3f887fb149a 0xb7c2938358902f 0xeb47444359837e 0x2da420a83df007e))) (q (q (w 0x208c0f7841304b6 0x384a01fc867131e 0x1f4430d840917f2 0xca445b8a791182) (w 0xfc46087d103de 0x91a419c8c10d3e 0x20cc3244879836e 0x1d9465548338c36)) (q (w 0x263c16c88f1970a 0x22dc433803f14f2 0x4140234a599182 0xc0c3434a858636) (w 0x1a1e16c8cd91d1a 0x22ac47a84911695 0x1a1c20a803f10c2 0xebc5d9840d1056)))) (q (q (q (w 0x148c52c8a8512a6 0xce443c88330a3e 0x11c51189cd0cee 0x1a7c30d81ef0636) (w 0x91a01fc9e1142a 0x26a41f1830115aa 0xc6c0f78047007e 0xfe4c38a1502d2)) (q (w 0x219c53c898f11e1 0x22dc218845f048f 0x19245988b351182 0x22da206c61b0d3e) (w 0x103a123c8c1048e 0x762218c98f06ca 0x264c3248bb305a6 0x2d0445e825b1cea))) (q (q (w 0x217c431886514f2 0x10c20ecc1b70d3e 0x91c5d9882b1d1a 0x186c206851f0a46) (w 0x1152123ca25036e 0x7645268a7903e2 0x186c34f885f10ca 0x47c1238077036e)) (q (w 0x42c49e8077102e 0x19dc0888953036e 0x278451189cd02d2 0x26545188987142a) (w 0x1e546178a31007e 0x244a01fc7a11412 0xfa0b4c1b7037e 0xf9c3c3403f8f4e))))))) (q (q (q (q (q (q (w 0x1aec34941d98ece 0x16ac6a7424788f2 0x36143978ae484b7 0x10360f7869f0866) (w 0x289a218ce5506a1 0x1a1e51184558f42 0x23ea40bc433198d 0x2cac2b348338e06)) (q (w 0x23c635b868c90f3 0x131429987111bf5 0x85c74148f584fe 0x244e548857691f7) (w 0x19224cac14306b5 0x18cc2454a59837e 0x30a42444a858b2a 0x1a4c1ab87030b16))) (q (q (w 0x16411f458b8d1e 0x30f211fc68f0d1a 0x572548c7330e72 0xb2c2024ab9807a) (w 0x2b5e02c835a880b 0x223256cc433193d 0x122a572c9fd00f2 0x335a578c509002a)) (q (w 0x8c2b64b0180ee 0x2a5c46087fb02ba 0x17e43184b039172 0x112436386748c63) (w 0x5440a484249617 0x14fc17a80e09637 0x57401e8c8a966f 0x9aa4eac9d502ae)))) (q (q (q (w 0xb61028673005a 0x1d2c32d86ab0d19 0xf401189ac9677 0x55c0ae856d0ace) (w 0x2d1616b85289687 0x2da621384290b1d 0x26864d180791341 0x2cd25b5c6ab0ce5)) (q (w 0x6e41d04b958a4e 0x13142738df49733 0x293453f8dd6973f 0x5b43f987f115a6) (w 0x2e9e00289809747 0x2eae206872b1ccd 0x2eee0f081e50d25 0x2f4e4b1875708f2))) (q (q (w 0x25d25f2c6bd1a05 0x1c4c34747018e02 0x2fce371881097e3 0x7940f080131b65) (w 0x2f4e3598bd28027 0x303e0f281df0ce1 0x1d6c0a18a851141 0x127a542c5a10aa2)) (q (w 0x68a24fc94108c2 0x77c6f7417982f2 0x184c3ed494183ca 0x3046284848a8fb7) (w 0x2ac60f281df1561 0x190a60bc5d91d19 0xf9c66448c99192 0x20ec3318840983f))))) (q (q (q (q (w 0x6e46d146638602 0x91e3ab82469853 0x2bca623c14f01d1 0x21ea579c5a5027a) (w 0x15da626c74b0d6e 0x16d472e4c518b62 0x18ac0e680c498a7 0x31ae29a84b6818b)) (q (w 0x13b639d84ed1591 0x4d609a813f1169 0x1e3632b8e970f19 0xe82564c0810e11) (w 0x2a4c2b143a1837e 0x34622b1ca97148a 0x1d2c29e4a938d96 0x320e23f88328a7b))) (q (q (w 0x8424a6c1af1299 0x323e2bb8ce10892 0x3552596c6c31659 0x8446478b2d0892) (w 0x1af45be4b2d806a 0x328649084bc991f 0x3ce10e846301e5 0x19411281dd02b5)) (q (w 0x329e3718d8e83bb 0x1d5c34685170b1d 0x2b7e56f887a9963 0x32f630485f9001d) (w 0x65e06d819701c1 0x3692663c6571b09 0x7bc6634cc986ce 0x335e3118d52998f)))) (q (q (q (w 0x26425b5c65b16d5 0x18bc1144cf18b56 0x340e38d84bc99f7 0x342e18081af1705) (w 0x20b268ac6291c31 0x1842416c98f0bb2 0x3a693c4c5099e 0x192219dc33b08e6)) (q (w 0x1dc4e34b019602 0x1174577835a9a6b 0x19fe340867f042a 0xc42340c5390141) (w 0x16ac3b64aef8236 0x5340a38b688edb 0x2408a4b698eba 0x21444698bb89aaf))) (q (q (w 0x291414b8e669773 0x7c465f4297952e 0xbde17b8b4e9ab3 0x242a5a7c4851679) (w 0x1e163c2890f1772 0x1d1a5dcc5210c85 0x3ac07785930bba 0x196c3ab855101df)) (q (w 0x320e3ab8c828bbb 0x8a46b5c6e51d91 0x206640c864a9adb 0x35d60a7875b0b31) (w 0x35ee03680651725 0x16a458cc75b1631 0x167c2a8858e9aff 0x1b9c7644d818e9a)))))) (q (q (q (q (q (w 0x35963668d649b13 0x1d0467e873d089d 0x2de60488b7899fb 0x2be22380af09f1) (w 0x367c56c8a2918d1 0x10bc6044a29948a 0x320e3548c829813 0x1c2215cc2b90f0d)) (q (w 0x70c623478780fa 0x187428f8642988f 0x33fe2428cfe8c87 0x1d6c18a814906ad) (w 0x11743098b349b1b 0x109a6c8c5950b26 0x3604692883101d6 0x364e0a68cfe9a4b))) (q (q (w 0x446ab4d958aa2 0x15dc71d85e29aaf 0x36664dc86649b2f 0x34926d1c5390e11) (w 0x36962a8859f19c2 0x2dc268dc3e31a35 0x23043e88b2b9656 0x32ea6d5c8b9152e)) (q (w 0x115a58dc44b1636 0x24fa019c03309e2 0x2daa6d8c9890702 0x97c1328693095a) (w 0x12b63a5865b0d86 0x2362503c61b140d 0x2b2214fc397053e 0x19dc15b45358a6a)))) (q (q (q (w 0x2541c08d18856f 0x34660a78d6691b3 0x2a622880a909f1 0x15a42b384df0e61) (w 0x359e3958d8488a3 0x36ce3ac847d1d6d 0x2c82587c55b161d 0xb2c1ad4b218ab6)) (q (w 0xb2e3ac823b1862 0x19c42778a870031 0x3164199879d0ce6 0x1dd41ce80ff01d6) (w 0x196c3ac80f10e8e 0x2f8c14540f1861a 0x3c400b865b0476 0xa2c1998d789863))) (q (q (w 0xc3407582cb06ae 0x196c61880f1002e 0x2b6c3ce40f18eb2 0x77c5f94c318416) (w 0x30c42134c5992ea 0x1a3c34681e1047a 0x30c6078865b0eb2 0xdc3ce8db30849)) (q (w 0x3c432d82070ce6 0x132422b8d629af3 0xd6c1ce87470aba 0x36cc11e890300ae) (w 0x3c4186865b0eb2 0x10946b1455d9862 0x30c4078865b0aba 0x35ca2aecd790516))))) (q (q (q (q (w 0x30c432d855d0416 0x109c56d84888abb 0x1c34165890300ae 0xc3432d855d0476) (w 0x35ca165cc3101e2 0x196c61882cb03be 0x15764a080128597 0x154c1148b7d0029)) (q (w 0x15c1ad839d0e8e 0xa2c186868b0912 0x157432d859b17c6 0x1c3638187590596) (w 0x240e3398c070849 0x8f44818cb51ac5 0x3c432d870d0d26 0x1c363ac82cb0aba))) (q (q (w 0x8f4213820b1205 0x3c432d868f0d1a 0x15763ac82cb0aba 0x157438684491ac5) (w 0x1a32165c65b0596 0x32d4213866f0e26 0x196c07889030416 0x2fc4607455d8eb2)) (q (w 0x1d6432d855d03c2 0x1d642428eb68abb 0x114c381800e8e1b 0xa2c5d08d63084a) (w 0x1a345dd823b1af2 0x3c418687590d26 0x196c165870d0aba 0x3c5d087d69207)))) (q (q (q (w 0x109c105867308a6 0x3c418687591af2 0x11fc32d870d0aba 0x34b2078c2cb1206) (w 0x3c400681df1562 0x1c342ae890308f2 0x2dba078c65b0596 0x1aa407842cb8aae)) (q (w 0x25fc03c898081e3 0x19ce114866e8abb 0x1f5e4f8807913fd 0x154c2bb85f91aad) (w 0x19cc3798b6a9207 0x1bce355865b0452 0x13c627b84f11881 0x13de5bf8ac71555))) (q (q (w 0x2724bfc31315a1 0x12cc25c853f0052 0x3622563c5b10d66 0x10946ea4b6f8892) (w 0x132431c4b7d884e 0x17245c94bf1898a 0x32645f94c079936 0x19c2618c6e31d92)) (q (w 0x77c64cc6e30d7e 0xad41a141e583ca 0x16e446f42b58682 0x17f447f4343839a) (w 0x5cc0d345b98be6 0x33c63a68cf09a5b 0x2aa209ac1430269 0x1d2c4784aa98b5a)))))))) (q (q (q (q (q (q (w 0x26563ad899491e3 0x2362419c6a91065 0x16c459648d98d96 0x32c623f8cb0965b) (w 0x298a5b4c75716d1 0x4fc6644a638d3a 0x33263698cd0827f 0x3a221ec3010879)) (q (w 0x13bc5cf40e98386 0x158e2198562973f 0x2402663c69b198d 0x13646dd490185be) (w 0x9e613c8b4489b3 0x100a079c69d01e5 0x1d642c544038a1e 0x77609081dc8a1f))) (q (q (w 0xb722c5c06b1ab1 0x1d6c33f427984f2 0x19fe2228d6a85bb 0x1c8c34782bd047d) (w 0x130c30f82b8847f 0x57215ecebd11de 0x3a1a30fc9b91af6 0x1fac3e148ef8a46)) (q (w 0x1fae0ae806d00ca 0x2d1605886ed09f1 0x323c00a84831065 0x14d2647c74b0cb6) (w 0x8c6c24535815a 0x1a545a382570cc6 0x7bc32b8301043a 0x80c163823e968f)))) (q (q (q (w 0x196c3ab868d0416 0x8fe3548ec91022 0x3452163c3770dbd 0x734468816b009e) (w 0x73609e8af30b4a 0xa2a1a6c5410699 0x1d0c189868d9db2 0x34561df8d0699a3)) (q (w 0x384a6acca451b3d 0x31926b1c84915a6 0xd5c1208eeb0796 0x25d408d8a3f07fe) (w 0x1ed26bcc0f1061a 0x2eac206889f0e5a 0x18ec6ce440d83de 0x23ce4798adc8f6b))) (q (q (w 0x178a5d5c0711249 0x32da2fac1750bea 0x51265bc5530be6 0x12bc2874d898116) (w 0x229451b44af846a 0x1f7470282791216 0x287c34c8c2b13a6 0x274451382430dc2)) (q (w 0x28cc30d857912ea 0x143e2a287b51416 0x2296035843b1809 0x1fc43fd88c1140d) (w 0x22ac46087aa980b 0x384c4cb47ab8c36 0x28bc228807b14f6 0x1ca41ed85690046))))) (q (q (q (q (w 0x2d8c4868cb31c0a 0x148428f8895154e 0x192450384fd0a02 0x1f4430d854513a2) (w 0x384c4c4407b8f56 0x28bc53d86e1132e 0xf6c39485690082 0x141450f87dd0f06)) (q (w 0x29e45538a3709fa 0x22e445b8a97149a 0x25d43d587d100f6 0x10630d85450af2) (w 0x70c6c580ab166d 0x278c4c48925145e 0x3a146bd806b00ce 0x25540208dc7177a))) (q (q (w 0x289c2f385ed0bd6 0x26ac02e897513a2 0x48c08f811b14be 0x186c0ce8a3302ae) (w 0x224203dca330a8a 0x1cc227ec10701ee 0x55c2e48c9b023e 0x218c54b87bb0ad2)) (q (w 0x28ba3d5c54510c2 0x340259bc77f1792 0x2eae28e853f1756 0x228c64d8469154d) (w 0x301464d44698fe6 0x3aec22883a7100e 0x11a45698a970a0e 0x17ac09187ab131e)))) (q (q (q (w 0x6746578a610ade 0x11a630d8545037a 0x282c4e88a27132e 0x2982283c93f176e) (w 0x6f428383631af2 0x35c449f87af137a 0x1a6c34e8a1713c6 0x28cc30d89890abe)) (q (w 0x1d3c5db8a0b166e 0x34444f4507945e 0x6f453085691d0a 0x1a846b888dd127e) (w 0x282c2a289d113c6 0x1eae50b8a2f176e 0xbfc3948a790bf5 0x16fc2b48add112a))) (q (q (w 0x10b40f387ab091e 0x30e43898c411022 0x26242a2855f0af2 0x317c59b8a330c36) (w 0x265c5db8a0b145e 0x141c50f8a1701e2 0x126460145fb9356 0x6f403b8b8102ba)) (q (w 0x1cc400e8be49807 0x48c60187ab085a 0x674530856f0bd6 0x17ec1b7893f037a) (w 0x151450b865b01e2 0x287c30d8989145e 0x2cdc51989ab0a0e 0x57200ecbb71416)))))) (q (q (q (q (q (w 0x46c2b78c050082 0x282c30d8a610246 0x3444554041976e 0x104261857d1d0a) (w 0x6746578a610bd6 0x15144e88a27037a 0x3465db8a0b0c36 0x24fc2bec5bb1a9d)) (q (w 0x3464f18a2f01a2 0x2cdc51986971312 0x262400e869f0a0e 0x7651785831356) (w 0x2a9a283c7af145d 0x293453c87c3194a 0x2b7441d843b0872 0x7bc30d85451c26))) (q (q (w 0x49c4c889970602 0x24fc4ae85bb0252 0x141c4de8a9907c6 0x1a7c50f89e30e96) (w 0x262451789d10d36 0x2cdc519861b0d2e 0x17ee00e8bb71416 0xc0434e8aaf1c55)) (q (w 0x10b40808be48f57 0x287c211865b0ad2 0x24fc09389550f56 0x2a641f184210192) (w 0xc0454d8507137a 0x15144e88a27132e 0x28cc30d8989145e 0x745db8a0b166e)))) (q (q (q (w 0x3712211c5fb142e 0x121c4aa8bbf02e6 0x22f422b8d1b06d2 0x243c486803910ce) (w 0x1e241458c411022 0x1c145f187130b76 0x317c32d8c390dea 0xf8c30d855f12ea)) (q (w 0x282c54c893f06f2 0x2c4a3d5ca2f176e 0x346c1b48925090e 0x243c4868867117a) (w 0x19e44f187890b76 0x1eac50f87cf0d3a 0x25cc49f811b06f2 0x1a5c5178a9907c6))) (q (q (w 0x160c5db8a0b0c36 0x28bc2fd8a170846 0x7459b8a331312 0x5641248aba803b) (w 0x2e1c45587fb0fa2 0xc042a281251482 0x108e244887a86d3 0x1142243c43b0cc5)) (q (w 0x22746ec82570046 0x21044218a531762 0x87456e83251076 0x11462a2830102be) (w 0x2e1c244c61b04cd 0x28bc5db8a0b0a8a 0x21f41ee45fb843a 0x1ebc42489bd1c56))))) (q (q (q (w 0x7b42a2815f0b6e 0x27442fd812703d2 0xc0451781ef144e 0x28cc1f383ea87bb) (w 0xc045138e2b0f36 0x27440f681ef03d2 0x302470f8a3483d3 0x21244278a9716c6)) (q (w 0x49c52d83dd03d2 0x57c4e88a270bf6 0x15145db8a0b0602 0x265c4c48a2f03da) (w 0x10bc63e8bd483d3 0x8c21e43dd886a 0x2ec41ee825708a2 0xc9441d884115ea))) (q (w 0x744e88a2715ba 0xc040af8989043a 0x15145db8a0b132e 0x2bdc228415f83d2) (w 0x57c0938dd901e6 0x744c4821d03d2 0x79c9970602 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412530502476195242009),(3,1805979735667294212),(7,119860593524869),(9,9076843046386605293731),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1134999472121241685),(19,6493974569610130817159),(22,70126147164344535259332741),(24,98967322140813),(25,116561655931021),(31,9335079439123485098071),(32,5111620344561204285098026298769433),(35,1139537711398584407),(41,963883583378350223),(60,16979255381),(61,5679703638728330387816715747794953),(76,1117003217700716560),(80,936844940499099788),(81,9150557956290641444996),(84,71334740884036637108084869),(87,71334740861516989435453573),(92,101709120864280),(98,1013423726082072711),(99,131401304367238),(100,4685909891720541642781),(103,15237582613718174720022),(104,41875387839377338720757874188911910953),(110,16711860310),(115,1531274456545288211),(116,67102135271651103778979985),(119,74357276821028091041824915),(120,127008962437301),(121,76168968220249541531312183),(139,1270064577035599899),(153,8412404431376664789092),(154,824242854582845526),(159,65289927228437014676447367),(162,138550747259012),(180,702640713217089569),(182,1261043631738003478),(187,1121523314164293729),(188,549711270762787296477539614862),(190,1139547059999326365),(196,9335169508917076525213),(197,7674638254518985408648),(203,8228184702363708260488),(206,3579091739247865643040),(226,11437553318590417379350),(227,1013428127954239645),(229,7969862735735947444360),(230,68010010381126072934875289),(235,29319919527907518755242016),(236,1720444882952609847),(237,12986944723789791100945),(238,31132533327436932286980103),(241,53175367506875337320618076055888175129),(242,139103590490275),(250,136349240819719),(252,762659319474267695125717385220),(260,9224480046622218576019),(262,810742502202318980),(263,1026915284316102788),(264,1026919682362613892),(265,1026919682631049348),(275,38386863053418398359134240),(276,1031444175731146949),(277,626467786025566783977328902312),(287,589330793846625478553500041397),(288,1035923583082487942),(289,761166618121920597),(291,8523413693780588830886),(295,70126220933327874010955926),(298,8264843959344669401113),(301,1121523864993980569),(302,8375677594009993519254),(307,16913473662),(316,17614096561584327188257083269163991089),(317,702645111263600673),(318,7748194937404919070959372553519132),(320,9187383865151929393302),(323,138555311251631),(324,735374770567666330341938282532),(325,102266259734690),(327,11807303351597028188192),(330,38387195225417763256680495),(331,1032552008850969758149064073284),(332,101717107875892),(333,71335183677961894102442152),(334,1139540462795194525),(335,105016045478050),(337,1022608598670481767612419940439),(346,767611684168060962188527058950),(347,59485508650031222213458178638443257922),(348,115465919361883271307444302),(349,124825649438156246720233486),(350,8276168942867201505423600160178242),(352,68009752131199995640807559),(353,945882303675396962261567692846),(355,1121523315305259177),(357,9335160511064878801074),(358,72241213829253783685759111),(362,172881056005580874663032708443925809012742),(365,1139536613296603300),(366,59487334344221021694586083048166318178),(369,32038895664264827462058000),(370,3468379739159299039239),(372,869296994543485073),(374,1022421581367271574),(377,14647012062339038109700),(379,70124818809616195195641989),(387,4685968444562810036279),(389,15237452008780970213426),(392,257515709381282286892631638024),(396,102266998014131),(399,227799103071384261606997467148),(400,38386973832963681350492185),(403,8194856082979735404887902930714630),(406,127558852305022),(413,8043748802220925706402),(414,16711975012),(417,1121520014555553928),(418,2941239),(422,8301823051074750234764),(423,124809201172684),(424,855785096552431766),(428,257520848090801436303577874449),(430,1139547059999383758),(431,2080894),(434,14905446628856040898589),(436,28412966877248819520938009),(442,101715093651496),(445,13023865238483448250441),(447,4685909893919564873760),(454,1720444882952626235),(455,1396149423549374502),(460,19647332235249081641074710),(461,124830114095224165166227543),(463,1108009767241474203),(464,11806353092076122742801),(473,1387137825308483613),(475,9076843046387410395302),(476,869298643609600157),(479,1139514621251829917),(480,1117016417478754461),(481,14905446628856175190060),(483,9187586560124268388536),(484,70126220757663846895992982),(485,8449437548707872874653),(489,864795044384989340),(490,1135012671898681500),(491,12986944727637813633041),(492,19647332212727234408218646),(496,1000352269719158940293994381341),(502,16980181064),(503,106115691282594),(504,455616342612931225477283119236),(505,1022608598670229528097451335705),(506,13208364209916567396422),(508,2031841),(509,140200551743650),(511,9076626847213997645974),(513,4239536171769933726358021562695837),(514,9372022455321329352886),(517,70125667467949770584162437),(518,454910296507981865),(523,2031712),(524,250093207855174734044971270217),(527,1540300898059345987),(528,38386973832963681350492182),(529,40878466961410820634118651451989622918),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(536,569514685130579030131716055190),(539,67),(543,11953940561512800755716),(544,6653432566578965862614287772098630),(551,1139548160719028412),(554,2039915),(555,954875284611965060),(556,68916298890444174362026125),(557,1026937276964839556),(562,8194885799887723414043628885344281),(564,11601851326022516525251366961453565203333840707609),(565,12618036868861837647879),(566,12027664488512367419398),(567,262474119257666047147497807878),(568,12027736550504854511622),(576,74357129229057803783684231),(579,765078077844845233383405953065),(580,1135044001805361239),(581,1035941177416278150),(582,1035945575865442438),(591,886464203882927368394676707396),(593,38387195238940657437827097),(595,99135754491495030840434713),(598,75264155698207547941265545),(599,4706091024657652907960252706980009),(600,76473634906643487004221587),(607,1261048032200433681),(609,15053020595190753755202),(611,923326993851793540),(613,196266852524068),(614,932334193106534532),(616,986377388634980484),(617,65894242622850078675615876),(620,262471399174598938578800623644),(621,8560262140434175893637),(624,1387164214124494853),(630,1139535514053419196),(632,1121523316177870989),(635,314473645684364581773125361719),(638,138550613057670),(641,30527332525343723378384904),(643,2064577),(646,1076480171736342663),(647,12756615668151566677719828239158969881781834121929889600077856),(652,138555311210687),(660,262470492148165809933201719312),(662,25994340335139282386731012),(666,7564070381717485133959),(670,1121523315104096440),(679,89464348038143194538647559),(686,1139528367697362984),(689,126034354072506568654004260),(690,1950114167545806889),(693,1607835650211070020),(695,423386195876323347),(702,1121523864054456473),(704,9500909264435399924634438776051276005724219768857),(705,16913473600),(709,31435797768478572121628677),(712,999917878962077846),(715,1148536666665328775),(717,1044962122311065775),(732,1117016417478811854),(734,314470018906806646047871598609),(736,1117009816113430660),(740,10330568516987066195975),(742,945889557857517472536567668761),(743,12986944727088527310875),(744,15200689127221835259936),(745,84118277095452),(748,122408425186410819356295234),(750,69823915677937673894011027),(752,1071983720276877513),(762,9224385468831423414429),(767,1000352270494106844473351020576),(768,12618144960200965808201),(769,125907840344228),(770,1540300897656692758),(775,5132068671078403787905528015323292),(778,1540282755446136851),(783,381137354596059771687952786718106994286610),(784,314467903397401870129397424169),(792,140202431127709),(801,12987079838376689000521),(808,272378244514577835265767391305),(812,210278847096134445764877484664558861518613615036538902),(814,15436906723),(816,38386973864503724162400288),(818,65803925514002631188525785215066701853),(820,32038674262801896899411984),(821,9076770979996205965513),(825,71335183677961896652873934),(830,1130507972356915350),(831,127008962617545),(832,923334141616988300),(833,3209972179399069605907),(835,107),(836,33249260523574189116170278),(838,8449626701541020082338),(840,1071984270166769830),(842,89767428043307229095829545),(855,609136625549358421578226147490),(875,17614238568164834107961725334996574212),(876,846777897297813668),(877,1139542110049312935),(878,11437553313092724973609),(879,1121523315305283753),(880,75264155630643656852258966),(889,41376907172466382389112919395623305348),(894,1648378493358686254),(895,1044961022799651021),(896,163),(900,7674566190327542120583),(901,15385071003414905135145),(902,8560329705974398378119),(904,1144045712428351662),(910,16979787800),(920,30225949719762040749342724),(936,3468379737510031597590),(938,136354543165644),(942,69823657410009289765077124),(943,16711843924),(948,6247244631740855199448113017634822),(949,9408695262138332397718),(950,1121523315238051993),(953,153940822065177),(955,1013428127551529110),(956,250083535267882063511752671273),(960,99135754568056224505602065),(962,314473646274736963220564008998),(963,7674566194725924208775),(965,21103644591356310488466182758950354988),(966,886461786031288140784654999584),(967,12986944728737324933137),(969,990912329042010308),(971,1139531116745236676),(972,1032256),(974,8560320698774942449828),(977,28412966764657727915630614),(978,5152286701149666038394332898271368),(981,343043178153987383421503589210282902609961),(984,1135043460573167743),(985,1117002668414541833),(986,16913473761),(987,945862059296734858826667008094),(988,2031809),(989,3449113),(990,15237379927543069720595),(991,1823994134176776196),(992,3318039),(993,1842008532686258180),(994,779215654804922503),(995,194065949990920),(996,12544920962997009686610),(997,1751958533056086060),(998,1445708812874547232),(999,314467903397401868480129982505),(1000,3547445),(1001,16711581748),(1002,262470492369558262365773406226),(1003,139104865665236),(1005,9076770979996205047879),(1006,38387453493361538668937248),(1007,3350799),(1008,138552760770694),(1009,1769972931565568044),(1010,1860056472475123774),(1011,25994340200031293565616132),(1012,3252503),(1013,123622995561076170835623961),(1014,3514653),(1015,3350807),(1018,2629913),(1020,3514649),(1021,3547417),(1022,38387195256953955764576297),(1025,3350811),(1027,262470492037476332793191841836),(1028,3547421),(1029,99135754568056224505733137),(1030,3252517),(1031,3350821),(1032,129757876101284),(1033,3252519),(1034,38386973832966430800666649),(1035,13134563722822712729673),(1036,3579082725447983898646),(1037,1044961022799683717),(1038,16980574304),(1039,9187586561773334241433),(1041,3547433),(1042,14499618272979467206722),(1043,262471399174598936929398964252),(1044,1783483730447679532),(1045,14942340130748496445506),(1046,3568292112821534112498423335988793390680842272),(1047,1842030525603495980),(1048,1121518367436087446),(1049,1108012517295775942),(1051,11252991316006586122306),(1052,138550613090438),(1054,1134992874514653269),(1055,3449141),(1058,886471457437845056170932953120),(1059,3394583760613008416790),(1061,1585320401323024416),(1064,3547447),(1065,18740379517029239962648584),(1066,12618144956902430924870),(1067,31133566511758590756855849),(1069,3187007),(1070,756685010740740136),(1075,3547457),(1076,9076838537839242788999),(1077,7084369465202650300469),(1078,262473514794756239832910438404),(1079,3285317),(1080,3318085),(1082,3252585),(1083,1855538575371026473),(1084,12545173129390964834357),(1085,609136625549358428175966994566),(1086,11437445232199360462895),(1087,3449161),(1088,1121523864859762841),(1089,3514697),(1091,3318109),(1092,1026900988382969956),(1093,10330424401798990340103),(1094,981901280825409620),(1095,864771401797632064),(1096,138548264091780),(1097,1040453574143418569),(1099,176473763946518),(1100,29319587378409656904007692),(1102,3514709),(1104,999917329071923353),(1106,30528513261079628865544197),(1107,67102135271651103980306574),(1108,40878608940755437874414784485063458950),(1112,16980574334),(1114,963850593599782998),(1118,3514721),(1119,819735405523927094),(1121,815235104430587928),(1122,1008886589873487968),(1124,3579091739247865626692),(1125,3481957),(1128,7969822190145161576581),(1129,3449191),(1130,3481959),(1132,1121489227089125521),(1135,9187451426842921345160),(1136,10367462027677024051225),(1138,1261061224729354257),(1140,3984960646211910934569),(1141,1040457422299799716),(1143,12986944723789791436832),(1144,9187550532427432140998),(1145,31435797935134300738854948),(1146,76775349870719781553152165),(1147,1134992872366907445),(1148,6247244621162532862840330510188548),(1149,2150098843603716459575852614696964),(1150,8449581680390435315848),(1151,136354073264332),(1152,3837215523849770311697),(1153,66196658576715274691739783),(1154,8560262142083443769477),(1155,8560329705973257527465),(1161,4706086071084070274140598082797721),(1162,756683907134595081),(1168,119860794826885),(1171,40877614983828106289944744062851145801),(1172,38387453493357689371549721),(1173,3449173),(1174,138548733993092),(1175,227806659927749087301925576716),(1176,574473699433001609407595872390),(1177,119302649348120),(1184,125908377215139),(1186,2213847999418753818632),(1189,574473094970082798742581878982),(1190,2398315440155648008200),(1195,257515709381291294091886379016),(1199,8560262138234951311495),(1200,29318849450111458238210070),(1203,11806208974138261053457),(1205,93096623225802064879067172),(1206,19647258416744840498020384),(1207,1121522215793647785),(1209,38386973832974677137874966),(1211,810733705035440260),(1212,8191327264457543041159),(1214,846777897163571333),(1215,860288146155643045),(1221,30527775260712291088408584),(1222,262470492295739760873408970758),(1223,11806488200064071442464),(1224,9187586561773535666329),(1225,12986944719391476154397),(1226,7932955736241568268441),(1228,837766849014022289),(1229,10330613578273650876441),(1230,127007486189734),(1232,1139528367697477686),(1238,32039670540121858879045636),(1239,38386973832963681350451225),(1244,119688342092277903713206338),(1247,8449599694789079015577),(1249,3394583752916427022358),(1250,3394583752916427022344),(1251,3579051193653321211912),(1253,257520848017045989605989679112),(1255,136349240836228),(1257,38387453479834795660148768),(1258,6896712543703828633564471602970649),(1259,1878047778421571637),(1270,140204444541154),(1271,1121522215726538905),(1278,981902380337037398),(1281,136903559987286),(1283,124834577955048838641868832),(1286,210023767433310),(1287,1035950524204638342),(1289,1026940575633997924),(1293,792374714829100677082189766688),(1296,8523368657784315240595),(1298,11806208965891655467037),(1300,567608270077408843649317672512805564653634),(1301,1010191112170163810792387452994),(1302,8523224525002509566087),(1306,12618036868861838114889),(1307,12618036870511105556559),(1308,626473226892776360596723966005),(1309,2892057),(1310,9076843046387410083975),(1311,9076653869361651949718),(1312,1540282755446382614),(1313,1720444882952806462),(1314,3416421),(1315,8449568166842304110745),(1316,28412966809682178847457288),(1317,169328817659957),(1318,3383639),(1319,2810185),(1320,31133308234815862091358230),(1321,3383607),(1322,2547993),(1323,2287643992258695602198),(1324,12986944728737795022865),(1326,1071984270166614182),(1327,1261055728110796825),(1328,3468379745756368805910),(1329,99135717629532080812924953),(1330,13023973324872827199510),(1331,12655038443398636167190),(1332,1540282755446104086),(1333,1044961021390258340),(1334,1396149973036736534),(1335,186923151450197),(1336,1148536666665402518),(1337,1148536666665402521),(1338,8560320698774472663204),(1339,136893560250423),(1340,3383679),(1341,1121500773102297238),(1342,1387144423049437213),(1343,1387154319325175837),(1344,981885336094474395),(1345,851279296895164548),(1346,69521167687169556727668870),(1347,1108012517094449353),(1348,977386677893398592),(1349,21103746035594396545697033529974014005),(1350,2531613),(1351,2629941),(1352,1112493574183149725),(1353,9187307303958666682504),(1354,8560262142083443753095),(1355,3416405),(1356,38386973832974677137874969),(1357,28412966863738020437499911),(1358,1540282755445891091),(1359,8707894651363880632489),(1360,2892097),(1361,8523368657784919367830),(1362,115758705980227952252215369),(1363,12618144956902162473030),(1364,1013427028241260745),(1365,14093884496543291547703),(1366,574469467897426503481458761893),(1368,127558718431395),(1369,1002816059322052936641384955910),(1370,176475643224100),(1371,8191061518541202309262),(1372,1261025489527693319),(1373,169328482099236),(1374,16711680064),(1375,959376134184910982),(1376,1121531560635736217),(1377,7933005284632488460420),(1378,1720444883154198590),(1379,5050891983990132158666993392877702),(1380,7674750846158937096327),(1381,70126110225840184923570312),(1382,1139540462862303419),(1383,8560262140434176327816),(1384,105015844151461),(1385,3416373),(1386,29318849481636657039179805),(1387,74356280566225577106915463),(1388,107598382910852910686052425),(1389,8560320698774204096645),(1390,3136315825087020679204),(1391,609136625549358428175966994583),(1392,119307279974472),(1393,999908529421893767),(1394,9335034403677772824780),(1395,3579082728199984545824),(1396,9076770979996205916295),(1397,1040457421494231173),(1398,139102919516317),(1399,373889326887302675329947213832),(1400,8486484173537817460935),(1401,123709488152729),(1402,3383655),(1404,65289927250955564112724121),(1405,9335052421375286984858),(1406,38386973864499874327928857),(1407,9224371956933029240979),(1408,240188780329932554224498057238),(1409,13023815693936053395461),(1410,7932928714643804045462),(1411,29319919527919614859411478),(1412,38385793119740276106379296),(1413,8707894644217054830756),(1414,16711745608),(1415,9076816019291618295955),(1416,14093884496541143916583),(1418,11437553318590417354790),(1419,68010194893611054185111712),(1420,8191327264458147291289),(1421,69823399142073764716929186),(1422,628941247698974383220416757902),(1423,8560320698775009566884),(1424,9076816018189959184531),(1425,8560262140434176311432),(1426,8560262144832491298952),(1427,1121531562649387192),(1428,16711352344),(1429,102770058298488782059905053),(1430,75263749797780331957649573),(1431,9187311814706059346072),(1432,257520848090832965900827885576),(1433,257520848017045989606123896840),(1434,257520848090832965900962103304),(1435,2089212),(1436,38387896201690914952200230),(1437,1121527164602982598),(1438,7969961830873688367239),(1439,1139514621721690274),(1440,3449129),(1441,6896712543703496560642099014533145),(1442,8117504253867792375965),(1443,314468205850280745918492221481),(1444,1135032463845400645),(1445,12618144956902162448454),(1446,2398355985746635202582),(1447,8523368657785120546951),(1448,1117010918041362486),(1449,9335097462319832735945),(1450,11806488200064608370720),(1451,1396149973036736550),(1452,13134545706772720951337),(1453,38387896215219308503482400),(1454,628940642424331266672850813070),(1455,29319919473868719998107673),(1456,490934144717955118),(1457,3514711),(1458,11474338736291845914697),(1459,1261061226339966998),(1460,8523395679932774629508),(1461,1121523316177797284),(1462,11437553318590417379366),(1463,1040457422299799725),(1464,1531277205324840989),(1465,169335864074290),(1466,1589806406750928928),(1467,29319919527907518889558048),(1468,7785431311701242953865),(1469,1044936280432255139),(1470,571993587560425658023180025988),(1471,1540282755446382662),(1472,29319919473868721608794137),(1473,2398355985748044693536),(1474,945824577910268267328631742508),(1476,154484940881956),(1477,1873533183275270176),(1478,4990042280206309504225034221305990),(1479,1108005919353659542),(1480,12544240884268099321929),(1481,1787965337157812228),(1482,257520848090801439051752808456),(1483,186923151433779),(1484,11806208974137992618001),(1485,609136020532996765652469596294),(1486,75264118746180302954217619),(1487,76775349870719781284741294),(1488,9076816018191838306482),(1489,255041944922882352690147565590),(1490,99135643779503741924089881),(1491,68916667739741308687400985),(1492,1751936540138848260),(1493,623984953589934541398429925401),(1494,1396149973036507155),(1495,8523368657784785150088),(1496,3481897),(1497,12987079838376621506589),(1498,9187586561773334503608),(1499,2064609),(1500,12986944728738600443921),(1501,1108013067185733795),(1502,14610298737421724516418),(1503,851279847053607069),(1504,972878684850626695),(1505,257520848017045989606124191776),(1506,9335178527112722612397),(1507,17047691390),(1508,2039934),(1509,3579051200253008281629),(1510,1139538264443338916),(1511,2531609),(1512,12545173125541533229092),(1513,127007083225174),(1514,124825428261900238379884582),(1515,1878047778421514276),(1516,3481929),(1517,2695449),(1518,71333560125763489279221905),(1519,180871810457608),(1520,136354073288905),(1521,1044961022799421613),(1522,75264081897717705106325636),(1523,229254349103172),(1524,1121499673590669476),(1525,1265564827779727392),(1526,3579082725447983898632),(1527,1121523864994226360),(1528,1144037465621446861),(1529,139103724937380),(1530,14508622639546173476773896),(1531,864776896871931929),(1532,1720444882952634419),(1533,9187550532977523703905),(1534,2031680),(1535,1261048030589878297),(1536,2031742),(1538,10367642179909597126688),(1539,983009019209995691255138557970),(1540,12544222866021097775177),(1541,10330505466592283009046),(1542,12987079838376621940768),(1543,129757943210147),(1544,1035942826683719814),(1545,7674624745369370738828),(1546,2039872),(1547,2576128492272046993798201755557932),(1548,89464347903039054343880729),(1549,1121496924476006553),(1550,1121523316177813670),(1551,1720444884026351671),(1552,972895730301067411),(1553,1117010917370028164),(1554,42041541452770861791971978035911262340),(1555,1026918033095172228),(1556,1261043632543309841),(1557,314470321470415540720478142508),(1558,9335083938325132976273),(1559,2072640),(1560,9335092958719869878472),(1561,1121523315238314168),(1562,7969822193993922060423),(1563,2924825),(1564,1121523316177961144),(1565,1860056471401119795),(1566,9224227824150620029085),(1567,9076811516241478590614),(1568,1121526065091354820),(1569,1022420481855627428),(1570,9076770979996407218326),(1571,67103315912816914985099409),(1572,8302021240249378193558),(1573,1040457422434017446),(1574,616563963369035775440288284806),(1575,12618036868861838041110),(1576,9187469457737461080260),(1577,5111783781967674704429161278636185),(1578,75566940325728392431321220),(1579,13208364209916567396390),(1580,15504023715),(1581,70126220906302428157116551),(1582,8191183131675536392342),(1583,1121527164602982497),(1584,6494006103054195196039),(1585,314467903544966811121101479977),(1586,116558702772359),(1587,108202698242201285109932073),(1588,4021795574921199894565),(1589,70125261608051102956265608),(1590,292768063391211537),(1591,1139528917520589001),(1592,136354408882380),(1593,9335169512216416821431),(1594,981897982156210240),(1595,14094708658021262041135),(1596,1116979029653635204),(1597,136353871487108),(1599,999917878962102407),(1600,75264192600710592740270276),(1601,127008962699471),(1602,3137817),(1603,972895730905170070),(1604,1720444884831576111),(1605,841831266974935055394060419076),(1606,4021795574921199894572),(1607,9187519006129992007815),(1608,200118431744049),(1609,9187586561773468721336),(1610,10293760624173689438274),(1611,107598198429891477224464425),(1612,1139536614974365860),(1613,1261030437799796741),(1614,1121522215726686392),(1615,13134568226422474448964),(1616,70125741290952663082532997),(1617,968378385771675814),(1618,123324527485173324740878398),(1619,76473007690298641351983261),(1620,210015244607582),(1621,519972560299795235629690440237428496515116),(1622,945862663279975253389777682526),(1623,436899197473169440),(1624,70126220951342823417462991),(1625,115465402853049207104331808),(1626,108312969494662),(1627,1031448024424554697),(1628,13134568225872583925796),(1629,1040449725718405270),(1630,995412629462950021),(1631,31433842382078812738494472),(1632,4706083592785844862203511947985028),(1633,115465402853036562720612384),(1634,115461676867485035196833886),(1635,3800484180133484576809),(1636,4095636594410358423596),(1637,932341890627543180),(1638,127008023109777),(1639,1531279404817883209),(1640,8449433042908752453794),(1641,9224480049372071608498),(1642,9334908288592877338781),(1643,9076811514592278274198),(1644,14905446628855839596585),(1645,10330568534580795875353),(1646,314473645684265489936201023517),(1647,74961075566961964667256977),(1648,990910679573217413),(1649,16711598134),(1650,2109610781212689651809977171755033),(1651,2089208),(1652,70126147119322284692897928),(1653,74961592143371466979074180),(1654,7969961829224622252167),(1655,3579051193653321211926),(1656,1121523864993964185),(1657,29319919527911915526553625),(1658,1531277205324726301),(1659,2398355985746635202568),(1660,103670074941846170930438166),(1661,8449613206687674122437),(1662,626467786099326739774585774268),(1663,8523368657784918950023),(1664,3579091732647238639624),(1665,8744801644812623708296),(1666,70126220906306276448305288),(1667,9335178530960543547549),(1668,13134550210372281212969),(1669,19647332235249081842376729),(1670,9076770979996205965462),(1671,123709488177287),(1672,27807507699143586353487898),(1673,1878056575655624777),(1674,76473782525628771802038429),(1675,1445708812404686877),(1676,8523364137141049639081),(1677,96718751479049957876768785),(1678,9187518998432538239112),(1679,15680200877151237996552),(1680,9076798002144061571207),(1681,999917878962151559),(1682,9187478466036428456068),(1683,1135030266232430748),(1684,75264155684704446714396840),(1685,74356870835014338048475289),(1686,8191210155471317213326),(1687,9076770979996205637767),(1688,14314894102872073764880),(1689,8560262141533687939208),(1690,29319587400947447055491097),(1691,70126220906298579530875015),(1692,1130525566757953671),(1693,1040449724912705683),(1694,1040457422433755271),(1695,138553096519884),(1696,11437553318590417354774),(1697,41407996965785061592080406),(1698,9224493560170953719986),(1699,75264155698215245596508328),(1700,7563957791726800871560),(1701,1031442526463713481),(1702,11806353092076257116189),(1703,1121523865061089433),(1704,9076622340864584368191),(1705,9076798003793396162710),(1706,70126147096801536703266948),(1707,98966516727943),(1708,126034354072509867188887588),(1709,65289410679057909309161607),(1710,68009493773203469805756551),(1711,125907236135081),(1712,7932955736241568268438),(1713,1400675013006606377),(1714,7969930299079092674713),(1715,31435797926119403896061988),(1716,65289927187904617560219783),(1717,127008962617540),(1718,8523427206229543993549),(1719,762645420148292059988551499829),(1721,1076487869660151972),(1722,999917328870719671),(1723,11806208975238309740589),(1725,14647043593583743614985),(1726,65289853509024612403519621),(1727,8191322758109136871577),(1728,1121518367436087494),(1729,591805464962424588981524570308),(1730,31435797993673398306619428),(1731,1148545463832068262),(1732,9297983264800289988745),(1733,9187302802008508219542),(1734,968375087236694163),(1735,76473265944715673285705885),(1736,334873742567327685716693612576679005519880),(1737,1040450275608510599),(1738,1040450275608535175),(1739,41542878107970445643222130851709206662),(1740,65803925514002631188444720421774032925),(1741,1112516666678870180),(1742,16913473632),(1743,107598235323386772274618404),(1744,136895707996247),(1745,7563885725885284810887),(1746,9187478468785342161058),(1747,8560320691628049768612),(1748,4686022490505305563183),(1749,13023838211936069525533),(1750,9261373532570748764310),(1751,9076798001593970114583),(1752,1135044007710490648),(1753,8560329705973458854023),(1759,9224227824150620070045),(1760,954875284611965093),(1761,9150490364358582894632),(1762,7564052382712339865754),(1763,123314344747336099095494722),(1764,238047958835236),(1769,10773348932546904498180),(1772,1396163716931960851),(1773,999917878961578119),(1774,1720444884026613847),(1775,169328817692725),(1776,1585320401457225760),(1777,119311306506264),(1779,609126650177158998776142250116),(1780,136349979189382),(1781,70125667490465569496432773),(1785,1135017066924613713),(1786,628944875140655635248625090734),(1789,1071984268623061157),(1791,1121514518205620393),(1792,38386973855493776128589856),(1794,14093884489946423287870),(1795,3468379745757912367129),(1800,999917878961954963),(1801,1387164214124494889),(1802,8560118009301034123397),(1803,9076622342514455814294),(1806,8560329705974398263431),(1808,1648378493358686257),(1812,7969822190145161552008),(1813,11437445230550093045801),(1814,38387195256937462955900969),(1817,116561924391109),(1818,5050909320894186727920939218616524),(1820,65289927187904618030112904),(1821,896324638614970502),(1822,38386973832966430800666646),(1823,896305396825923718),(1824,15089914069593136472110),(1825,124826276812127629019258942),(1826,97020982960991158001016894),(1828,70125630574459423940616337),(1829,2150190453584401461496005454520324),(1832,11806353092076257017881),(1839,8215069155850231684807248299835396),(1841,11474370266987869290534),(1842,1035941177416278159),(1843,1531279404348096585),(1844,1720480069539602523),(1845,1396149973305188390),(1847,15385039467770274086965),(1848,3991977687542609296293890848450006720660520964),(1849,2150098845719447346883892655210500),(1850,89464348029149190027550728),(1852,871608923411475771952847912968),(1853,12130544221903226470881691335905116169),(1854,1720444884026400827),(1855,6896247072203837819586968520015876),(1856,122406174390860263425384454),(1861,262474118076930293647676858374),(1862,14905541226988472623148),(1864,58488607950456210321547721726174265376),(1865,13208422760010325221414),(1868,954875284611965065),(1869,17614238560735380151424580822902341649),(1874,1387144422915080221),(1875,11363649248705133223965),(1876,224307687555116),(1877,1387164214929825837),(1878,9298064320797154025604),(1879,9298064336190786576516),(1881,9076820505846399418518),(1885,1387144422915153961),(1888,1992356458997280194564),(1890,7305658333200229924999),(1892,129757876101316),(1895,981897982156128310),(1896,14905446628856040955950),(1897,69823436013043914066395305),(1899,15385039471619370270793),(1900,125909249401001),(1905,1139538264443093156),(1906,13134550211474074664996),(1908,1031427681043259561),(1909,105015642783906),(1912,11363649248705133297709),(1916,8560230603689764896904),(1918,136351724003460),(1920,1008906931979452512),(1924,1474612),(1925,9187586560124268249257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713900 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186c22e8d871465 0x376430a857f042a 0xc9441d8a53149a 0x2edc5058545024e) (w 0x57e51786b10602 0x29043ea861908dd 0x282a0f4c5450afe 0xf765178bb70912)) (q (w 0x278c2dd87170965 0x2dfc22e87d50d22 0x17ac0f48125127e 0x293444e85670bce) (w 0xc94216883b1086 0x282c2a28a2715ba 0x28bc3588301176e 0x57e50f815f07ba))) (q (q (w 0x7a64cb82150436 0x12544f185bb0971 0x2ec45bf825700ba 0x20ec4208177149a) (w 0x2b74192815f085a 0x28bc358801d03d2 0x24fc18085451536 0x3cc50f83dd06d2)) (q (w 0x2edc5058989132e 0x317c389881082bf 0x79c0f78a1703d3 0x265c0798a1f02be) (w 0x26245178bb71416 0x214447d8b1481e7 0x13dc45587290ece 0x57e4b98127154e)))) (q (q (q (w 0x22542918a791949 0x117c6e38b910832 0x7c40f587c302be 0x49c09483e30a8a) (w 0x148c15e415f92e6 0x371c2b184191212 0x1bd418341eb8a8a 0x1a4c348882f0caa)) (q (w 0x95c73a8215042e 0x117c0f587c300de 0x49c094854508ba 0x3562037c15f12e6) (w 0x2a9c27b88a30e4a 0x2d240af828900de 0x26f43d583e3142e 0x16ec51987af13c6))) (q (q (w 0x274451389910f36 0x744c48bb71416 0x28bc358874b01e6 0x26f2037ca1f07ba) (w 0x282c5e487af1532 0x24fc093ca2f176e 0x1114635406f80de 0x57e08187c88253)) (q (w 0x57a0f5c0911d59 0x3cc093893f112a 0x57e2a28bb71416 0x224404286c91595) (w 0x16ec2af810701ee 0x2f545bf89e308ba 0x49c49f815f149a 0x262410e80f3145e))))) (q (q (q (q (w 0x72a0afc01d00de 0x3244aa41cb9d5e 0x2edc505810303e3 0x28cc0e589bd042f) (w 0x264439a874915b6 0x24fc1bc85bb0d86 0x57c0798a2f024e 0x1f3c13341cb8236)) (q (w 0x118c5178bb71416 0x1bc0e589e30b06 0x28ba0e5ca2f1312 0x16ec1e3421b8b06) (w 0x294451989e30e92 0x57c0e5821b12e6 0x1bc4c48bb71416 0x28bc093893f06f2))) (q (q (w 0x2edc505848901e6 0x179c514406f945e 0x194442b88a30dee 0x287c50b8657146a) (w 0x15144e886b10d7a 0x186c00e8989145e 0x16fa079cbb71416 0x278c0798761042e)) (q (w 0x86c3a7855f0af2 0x1bc4d587d306c6 0x49e5db8a2f1792 0x23043fd807b02b9) (w 0x86c49f81bd0c8e 0x2b2203dcbb71416 0x2fa449282a50386 0x2efc6368bab1122)))) (q (q (q (w 0x43407d83db1dd6 0x25d408d8a7b07fe 0x86c49f81bd1312 0x16ec03d85ed12aa) (w 0x1f4c1b186c90ec2 0x49c03789ab0e9e 0x28bc3cd8bc90c36 0x6f45308bb71416)) (q (w 0x1b243b085bb127e 0xd8c5e4861b024e 0x1d3c5db8a0b0fa6 0x86c517806f1356) (w 0x229402086d680f7 0x3440ce84690bd6 0x6f4530879b1466 0x15144e88a27127e))) (q (q (w 0x1bc4d58bb71416 0x123c4c4821b00f6 0x26ac2be8a2f0d92 0x368451786c900de) (w 0x3465178bb71416 0x24fc0de83dd14c1 0x49e10d8bb71416 0x1bc4d5811b0276)) (q (w 0x2ac02680d682bf 0x3bac120805105ea 0x196c17683571836 0x72e1b7874f0e86) (w 0x38465a8a3d173d 0xa6c3388c5d01ea 0x115c2778bf109ce 0x1d3c0e58be50066)))))) (q (q (q (q (q (w 0x23ca0e5c36f0202 0xa2650b8b4903de 0x6fc4aa89250396 0x15e44ba81ad036e) (w 0x2edc50585450abe 0x1bc4d5801d145e 0x262410d807b0636 0x287a14dc15f01a2)) (q (w 0x79c231842d16d6 0x1d41ac8b351662 0x2edc50589251be6 0x262410d801d145e) (w 0x72a152c0d113c6 0x157c2bc8975039e 0x57c14482a50636 0x1bc4d5807b01a2))) (q (q (w 0x15145178989003a 0x282c30d877f0536 0x2edc50581f1176e 0x765178bc90436) (w 0x28cc02085e71319 0x1e6c604856914de 0x47c09187f3152e 0x49c0de807702ba)) (q (w 0x1514513801d127e 0x26ac5178bb71416 0x278c4c4821b00de 0x28dc15b401d81a2) (w 0x179c2f58a4d15ea 0x285c64b8857118e 0x1ac435e80f3143e 0x1ec06889e3003a)))) (q (q (q (w 0x2edc505854513a2 0x1d8200ec989145e 0x1efc193406f86c6 0x30d401b889080f7) (w 0x16ec29f8d651c52 0x236404a82451b62 0x3d40f840d1927e 0x3ce49f8bb71416)) (q (w 0x36c417d803504e1 0x1b2c49f8095048a 0x2db2093ca2f003a 0x8dc4d58a1f16ca) (w 0x3cc09388910466 0x236410a80d113c6 0x26f449f801d0a8a 0x28bc5e4861b0f5e))) (q (q (w 0x15a2068cbb71416 0x2a5c5268aa70926 0x149c32488b9116e 0xa044f1861b0a8a) (w 0x2edc50584210236 0x1922079c01d145e 0x278c6f98a1f06f6 0x15e44ba82810dc2)) (q (w 0x28bc5db8a0b0a8a 0x3cc4d5813b003a 0x26f430d80d1124a 0x289c3d78bc90486) (w 0x7449f8bb71416 0x7044aa40d1945e 0x24fc5db8a0b0192 0x2cdc51987af137a))))) (q (q (q (q (w 0x24b2064ca2f01a2 0xbdc49240d18202 0x6dc0da8035137a 0x38a406889550232) (w 0x26c36785bb0502 0x1b2c51740d1835a 0x6dc2c140f3803a 0x2edc5058a2f0192)) (q (w 0x8dc08088908233 0x255449f801d01ea 0x2db44d541198232 0x7fc428892d1b16) (w 0x28d450b88ab040a 0x186c08c8a1f0d32 0x3444f1854512ea 0xc6c49f82451b62))) (q (q (w 0x74121855f145e 0x2edc50580c9144e 0xbec1388267042a 0x6fc492809511b2) (w 0x7449f82451b62 0x3245db8a0b145e 0x28bc3658a2f0b06 0x196470340c9803a)) (q (w 0x6f42a2812514be 0x143c24786a681a3 0x89c3b083a70b7e 0xa3441588db1d1a) (w 0x46c2f58d8b0082 0x186c6578a61033a 0x1d3c1b6879b1466 0x90c0de80d11356)))) (q (q (q (w 0x15e44ba89d1144e 0x2edc50585450abe 0x55400e8245145e 0x28bc2c180c901e6) (w 0x17b441c89548083 0xd5c1ed82331c02 0x28cc5db8a0b147e 0x1d3c00e83770f36)) (q (w 0x28bc02087d3061a 0x25540868144803b 0x7408d8b070bda 0x1e6c519861b0a8a) (w 0x141c4de81bd0fa6 0x28bc0208bb71416 0x32610b893e803b 0x28cc28389bd003a))) (q (q (w 0x28bc02087d30f36 0x26ac54c80c8803b 0x1f4c3cd8a33003a 0x2edc5058a2f0082) (w 0x334a00ec507137a 0x34fc18987750aa6 0x1d642cd8a870516 0x19fc5b7865b12ea)) (q (w 0x50409b88908083 0x41c07b8de68193 0x1b2c67840d1861a 0x27cc00e8a01145e) (w 0x15244c640f38216 0x4662b685670a8e 0x49e0a085a91ab5 0x2d220a2c30d1609))))))) (q (q (q (q (q (q (w 0x184c464815f8d7a 0x25546ed8df30bda 0x40c27e807d03d6 0x3dc3da8a0b02d6) (w 0x28bc67885ab06f2 0x42c4f9801d1402 0x27cc00e8a01027a 0x57c4e5419d8216)) (q (w 0x7244928df300ea 0x262408189550bda 0x282c0ce81ad01e6 0x280467886970f6a) (w 0x278c08589f3003a 0x28bc67886c9145e 0x42c4f9801d1402 0x57e358887a81e7))) (q (q (w 0x26620cec6b71901 0x11ec71f41b585ea 0x31445968da68397 0x219445e8a0683d7) (w 0xf8c6a641f190be 0x86e3f584c2842f 0x90e28f845f1669 0xa0628f84611785)) (q (w 0xaaa144c0ab1825 0x147c32440338066 0xabc15986848537 0x148c21784a6854b) (w 0xbde28a8e64856f 0x2e12183c7750745 0x27f2193c7650c2e 0xda627583598a12)))) (q (q (q (w 0x2f8a1bcc3c51e11 0x27ca1bdc65b0d52 0x61c05043c58bda 0xf7605f81c3034e) (w 0x2222099c1390265 0x284a09cc0fd0296 0x284a1f3c6310c6e 0x284a1f5c6250c56)) (q (w 0xe6220cc6330c5e 0x6f467c861b14d2 0x34e069851a887b 0xb0629782c101bd) (w 0x1c3c16780d50a35 0x13c06944519432 0x15420180de81a7 0xe1a201c8890096))) (q (q (w 0x106c3d7871f04d6 0x2ac109818d0316 0x10844db80550096 0x281409c89a5020a) (w 0x3c241f38a1907d6 0x27e40d0811b0222 0x222405d81a70832 0x6140e180a501fa)) (q (w 0x10844db82fd015a 0x286450289f9134a 0xfac20c811b0272 0x70c0d381a107ce) (w 0x4447848185015a 0x29407e88890176 0x28144d789f88273 0x28520c6c3eb0832))))) (q (q (q (q (w 0x26bc50286530b5e 0x6340d1814d13f2 0x2b40e182d101aa 0x41449d8185031e) (w 0x29407e88890176 0xfec50c83ef136e 0x25a409c8eeb134a 0x150450240d58156)) (q (w 0x21445b1890f0b9a 0x29b44fc818b109e 0x68c08d814d0096 0x41449d81850386) (w 0x222405d81111e12 0x26dc1ed80a501fa 0x26941fd8a1907de 0x2ac4b481391dd6))) (q (q (w 0xc844fc40d581aa 0x3541f58419140a 0xfec4db89a51432 0x3c2409c83ef1dd6) (w 0x25a408281111276 0x285a06ac0ad0156 0x106409cc9f900f2 0x63606a89eb015a)) (q (w 0x5c417484031425 0x69c69681a902ea 0x63405280ad0386 0x84e4b480ab07de) (w 0x22243ba83171879 0x2ec509828b0772 0xfbc10980c1017e 0x29405680ab12d2)))) (q (q (q (w 0xc5c0c88c3c8427 0xa2c444877515fe 0x30405f80bb1426 0x29405680ab12d2) (w 0x25cc2284191831a 0x26944fc82c1140a 0x534025805700aa 0x46c50988890296)) (q (w 0x6a40ba81710516 0x25a40c881a71a5a 0x29405680ab0386 0x26dc0c680d513d6) (w 0x2a644fc40558426 0x2814099814d1276 0x37c284852f00b6 0x101416282bf01a6))) (q (q (w 0x3bac4d289b70516 0x16e4b483fb1432 0xa145ae814d0271 0x25a41fd8eeb00b6) (w 0x28143d68a1480b7 0x26dc50c80d39532 0x269406a89eb0426 0x2ac02a83fb1dd6)) (q (w 0x53449d89f912d2 0x284c0ba81a30266 0x29405681c300b6 0x84c0c680d513d6) (w 0x26da02dc0ab00aa 0x28644d2893b01a6 0x68c099814713f2 0x70c02d888902e2)))))) (q (q (q (q (q (w 0x63405280d513d6 0x1541fd8eeb0426 0x178a02dc9690156 0x22242ad839d031e) (w 0x2ec0cd8a130516 0x15402d80c1017e 0x2ac05680a5031a 0x79c155405592d2)) (q (w 0x14e437484f880b7 0x34e0a08cfe814b 0x356500801d13e5 0xc047098487198d) (w 0x4e603882e28267 0x112458f803517c9 0xe3c09c418d8d92 0x95c36882930dba))) (q (q (w 0x38b434a8d63168e 0xc040f7869b11d2 0x358c7154139843a 0xbcc4dc418f8602) (w 0x69e39788468323 0x186c583872716b5 0x95e31285f48427 0xa163a9862d1aa5)) (q (w 0x2752149c4770965 0x11e448242bf9096 0x12c1a842c18d66 0x3cc49f42e3809a) (w 0xbf619d859885d3 0x33fa1c3c0290999 0x2e021dcc48515be 0x263c41688070a3e)))) (q (q (q (w 0xe9c6ef43e7837a 0x23bc60683e707d7 0x2b4c43288c11d76 0x5743f987f90ff6) (w 0x20ba1f3c077037a 0xaf475d8e7d131e 0x148c5698a7910ca 0x1fcc3f887f9180a)) (q (w 0x1dc0de815d1702 0x3b442ff42bd8c36 0xaf450043ef931e 0x27441f389f30b3e) (w 0x169c51043fb944e 0x1046d980d5084a 0x10662c86ab0cb6 0x32d415e870d1401))) (q (q (w 0xf9c4aa89f301fa 0x1bd433b8077129a 0x27b45198a2713a2 0xe402089e303ce) (w 0x2fec389866f0ce2 0x3c478486ab0cb6 0x16ac06a40419312 0x12ba201cd4f1102)) (q (w 0x1041b6896f19a2 0x316438c8403127e 0x196c355859b17f6 0x106659080188083) (w 0x3412201c403127d 0x1e84020441b8b4e 0x1652020cc1519c6 0x114c007434b8696))))) (q (q (q (q (w 0x117e03c89f688a3 0x11a63ba85d71a89 0x104237c7a11b39 0x11de44b8e508083) (w 0x28b2243ca9d180d 0x122618683630296 0x46c58087db12ad 0x3c22249c0771b22)) (q (w 0xf7c3bc4495800a 0x2a8a257c303074e 0x2ad45cc44ef8e82 0x13e60398d0089ef) (w 0x11bc3a581770695 0x7bc65f434b99c6 0x371a27ec0770d3e 0x159c4c78cb3105e))) (q (q (w 0x29e443288c11d76 0x1fe43fd8ad3152e 0x1cbc18187f30fe2 0x6f4281815d0e52) (w 0x14be65e8ce08a1f 0x1516381847f0d21 0x1c3438c8e15084d 0x11bc3588bfb120e)) (q (w 0x151e671836d1b1a 0x96a0cec4470339 0x151a223cce30d62 0x22422a3cd190e86) (w 0x2d3c2a2852f01fa 0x2fbc2cf85510696 0x262c206895513e6 0x1ac400280771e12)))) (q (q (q (w 0x24fc0208a1719c6 0x1e844f18a01088e 0x8d42a3434b88de 0x28041a5898906da) (w 0x30543d08ce312ea 0x24946c48a928697 0xe6c37088b70f1e 0x4c30d836d046a)) (q (w 0x15e420189e30e96 0x1e8467186b10696 0x12243f0439b88de 0x338c1a5857901aa) (w 0xf7c5c144478f42 0xb4c6648303074e 0x3c241fd84fd05b2 0x1d2c33b8761088e))) (q (q (w 0x10450b869f0486 0x262403b8c15037a 0x338c35884030736 0x1e844f1834b0c36) (w 0xc0c66443fb88de 0x1a7c12182bd0a06 0xb6430d8077037a 0x3c240de84fd05a6)) (q (w 0xe6c4c483fb06c6 0x274451389e30806 0x1ac40208677142e 0xd2c60a87a119c6) (w 0x14f406a42bd88de 0x1e8467183631866 0x2b846a7434b857a 0x14fc492439b926e)))))))) (q (q (q (q (q (q (q (w 0x143c02e8071175e 0x285c4e884031312 0x1e8423786b10082 0xaf46ff86870b4e) (w 0x30541a58f0919c6 0x1c5c0ce842887f7 0x18cc5fd870d111a 0x2a8c5c785910e82)) (q (w 0x2f4c61083fb029e 0x3542bc85a708f2 0x338c23786b10e96 0x2b1a0cec2bd0f42) (w 0x11e45a78bd31636 0xdb42d888810af2 0x338c3a586b1176a 0xfee15e819d01ba))) (q (q (w 0x1c5c223c7730975 0x11f415186910fe2 0x6742d88ce3047a 0x30540de82bd0d62) (w 0x1ea11ec46f07f6 0x263c03589d1144e 0x186c0de856f1e12 0x250c07e885c80f7)) (q (w 0xf478481e300f6 0x1ee0de815702ba 0x28444c28e8107dd 0x12f4225807b1392) (w 0x15bc0ab805d007a 0x22dc324851d02ba 0xa8c42f87f11076 0xd2c78487a10082)))) (q (q (q (w 0x6745da836d0b62 0x338c3a582bd0d62 0xfec60a81bd0c36 0x111a03dc23d08de) (w 0x1fc445b86490a3a 0x78e35885b108de 0x2cc1d182ab0515 0x1c6c07e80ed07aa)) (q (w 0x9e2059c53f0e42 0x10546f0832707be 0x2194460828d081e 0x1fe43fd8c050516) (w 0x34041ea88f70746 0x17407e80ed02ba 0x28343db80b30976 0x78c5268a79083e))) (q (q (w 0x112c2218211084a 0x5dc1a48347158e 0x8f403d81e10476 0x1e840208677037a) (w 0x123c60a879b0f5e 0x16c4440834b1e12 0x1ac40ce8bb506da 0x186c671874b057a)) (q (w 0x220449f83fb08de 0x1e8467186b1033a 0x1e400e40419792 0x1ee3a58b26803b) (w 0x134059c7170975 0x10419c8c1d189a 0x8c41db419d8cb6 0x78e25680b283c3))))) (q (q (q (q (w 0x8c622184e91da5 0x8ee18081ef1b09 0x8f608481130705 0x15da151c37d0dbd) (w 0x5b215ec5510b3e 0x143425d4327824a 0x317c1018d72868f 0x207c59443498cb6)) (q (w 0xd2e3af86b90e96 0x3520fcce6703f1 0xe8e2af837d8f42 0x3724487434b8696) (w 0xede3ae86130f12 0xd2e1a5876d1651 0x27a21eac45f13d1 0xba21fdc03f00f2))) (q (q (w 0x26f2223cf090f42 0x4f4643445f80f2 0x11fc3198d808913 0x140e0078c2489fb) (w 0x32c411480ef0849 0x154415e881b0772 0x10419c874b1bc6 0x3be355865b0696)) (q (w 0x11ba286c1c90f0d 0x29d45b541e983d2 0x14f651e8c5a8a1f 0x151e60a8a770081) (w 0xce42d384ef1a51 0xcbc3be44ef8082 0x1dbc2fb855319a6 0x1c0c62f833c865f)))) (q (q (q (w 0x13cc629456388de 0x8a433985510ef6 0x1c04237863b01de 0x1d7c2bc86ab0cb6) (w 0x3be19e85631652 0x219c2868d1b1235 0x3814620890f09ce 0x3544f3855d0dde)) (q (w 0x2ca460a8bc907c6 0x108c2378c5f0dea 0x158c1a5865b0d56 0x13c43a580410672) (w 0x16d44c886f289cf 0x108c004801509ce 0x10419c874b01de 0x196c2b18b290696))) (q (q (w 0xe8c077c33d0d56 0x3240f383b689cf 0x35ac38984530ce2 0x1041f187010f42) (w 0x1bd432d8c151792 0x3c242d5846f18be 0x3263558b2919e2 0x33c406485031a7d)) (q (w 0x1aac077855f09ce 0xd2c2b1833d0cb6 0x8ac57240c99652 0x674289867f1a7e) (w 0xce432d8c5f1a8e 0x1adc237834b0082 0x1adc2dd8991067a 0x326594874b0192)))))) (q (q (q (q (q (w 0x16ec4c8818d06f9 0x196c594834b0e96 0x2492077c33d0d56 0x243c4338d1b0a1a) (w 0x7a470287170062 0x26443d08a011312 0x2ca460a8bc907c6 0x108c2378c5f0dea)) (q (w 0xcf432d86ab01de 0xce41a580c9099e 0x3102018c74b0082 0x16d406a84570dc6) (w 0x3bc21180090062 0x1041a583390e96 0x32426484cf1652 0xc619e86ab0cb6))) (q (q (w 0xe465a85dd08ad 0xee438986711882 0xc42d58d470aae 0xcf432d86ab18be) (w 0x1d2c59480c90992 0x11bc1a580410672 0x41420689f28063 0x151c56a895513c6)) (q (w 0x1041808c1508de 0xc40798f0903de 0x2f2a064c34b1312 0x182c4a740ef836e) (w 0x2ca43d080c8831b 0x2b5408289548193 0xc0460a846f0a8e 0x3cc78481ef0082)))) (q (q (q (w 0x1e844c48031127e 0x4f427740318696 0x3241a5893f01aa 0x2cea018c7a10062) (w 0xb02064c6b7033a 0x51c31788c51242 0x34a43a0858f029a 0x13bc3a584790672)) (q (w 0x144c4419d8082 0x15e43d0803103d3 0xb1c02083391a8e 0x8ac3d6819c8457) (w 0x67678482c706fa 0x8ae23e8a3d0971 0x1adc29987171c69 0xcf600784d28583))) (q (q (w 0x2340ea80c716b9 0xc402081550672 0x1adc5fd87051122 0x554020833902a6) (w 0xcf43048d9d0062 0x1e6c31c82c1097a 0x8ac62684750f42 0x154c2a885550ae2)) (q (w 0xb1c02083390e82 0x1d2c35b876106e6 0x22d440a832c811b 0x2afc063c88f118a) (w 0x109a0a9c45d01fe 0x54a063c45d018e 0xc4020847908fa 0x1d2c35b876106e6))))) (q (q (q (q (w 0x17dc6ce41538226 0xb063d08d268457 0x1742109c3e30425 0x1045e4832d87e6) (w 0xd2e35b85e50062 0x175434883470835 0x13bc4498d2f0096 0x324002898110ba)) (q (w 0x1d2c08982c70062 0x4445fb40c98d6e 0xdcc01880c90696 0x2343a586b70ec2) (w 0x6743d680ff02a6 0x14ac00a408d9e12 0x521a3c4e90193 0x110c026834b933a))) (q (q (w 0x1adc1a384b30976 0x3fc04688c50456 0x674784811302a6 0xf8c636408d8f5a) (w 0xc4020891f1792 0x11f44c186b712be 0x3fc3c98113084a 0x1d841b989b512ca)) (q (w 0x54e163874b0d6e 0x1d042bb84430695 0x1adc0a9874b0d26 0x12ec56780c88457) (w 0x54c35b822b009a 0x32408988c48193 0x3fc462847d01fe 0x1adc3b08373047a)))) (q (q (q (w 0x10419c82c70e96 0x1fc41f987988193 0xccc47580051336 0x1044bd81111292) (w 0x1d841b982c70062 0x2f220a9c74b0d6e 0xd1e3f8822b87e6 0xc4020812516ce)) (q (w 0x266a1a5c031000a 0xd1e0188041068e 0xd1c4c0855115d1 0x444475834b1286) (w 0x1d8416381530666 0x2f220a9c6b70e96 0x54c06443479252 0x3242158c4c8193))) (q (q (w 0x1d841b9823d01fe 0xce4163874b0d6e 0x11f406340c98082 0x3fc11e80c908f2) (w 0xdcc0ce87ad011a 0xce43a586b70ec2 0x3c2416380310082 0x1c4c6078004811b)) (q (w 0x1ac4009868f0af2 0x2174215842702ee 0xb1c018874b118a 0x57a009c0ff0226) (w 0x1d2c00981130856 0x3fc16380410672 0x27dc1fd8d9c8027 0x302c4f140c9858e))))))) (q (q (q (q (q (q (w 0x2f2409283f30fe2 0xb1c0208ba7007e 0x1d2c3b0837317ee 0x2e9c01f89890062) (w 0x4440a9c2c70062 0x4c6ca86b10192 0x1d841998d728193 0x323a0afc65b0e96)) (q (w 0x2daa0bbc7030452 0x57c59d419d8666 0x672064c6b10192 0x336a0cecc390452) (w 0x260c4ee89f711c2 0x67408886b102a6 0xc402085430aa6 0x1214241845d058e))) (q (q (w 0x2e920cec0130192 0x27dc5028cdb17b6 0x54a11ec98313ba 0xc4020823d0d62) (w 0x324242845d058e 0x4442bb842d0026 0x57c3474153833a 0x1640a9865b0d56)) (q (w 0x4e3a580130192 0x4a064c4850d21 0x4e0468f090f5a 0x37c06c82a10169) (w 0x2d606787f0811b 0x19cc145832b08d1 0x1c143898c0f1022 0x3661bd865b0d62)))) (q (q (q (w 0x349c06c8c5f1b39 0x2fdc19681e881b3 0x1e845e480d91b3a 0x1eb42f2807b0d62) (w 0xb1c01880130f5e 0x84a009c0411e12 0x4a03dc125037a 0x2daa009cf090222)) (q (w 0x1f7206cc20b08a2 0x187c26181538a3e 0x57e1bf84370fd6 0x1e2472882d91059) (w 0x1fe453c8865183e 0x6f41f184370fe2 0x302c08e815e833b 0x6760de83e3033a))) (q (q (w 0x3542bc81e91b39 0xb1c01887a10026 0xccc40840139e12 0x1d842378c5f0e26) (w 0x3c24009874b0d62 0x1aac32d850e8027 0x8f66d788528427 0x16fc150c1111e11)) (q (w 0x4c01881550af2 0xb1e247846f0c76 0xcae2bc81110b7d 0x154c187839f060d) (w 0x1c140bb8bbf0516 0x196c1bd8c5f1152 0x1d2c2cf8963174e 0x3c2401880410672))))) (q (q (q (q (w 0x5de358846f0026 0x24540ae8c850f05 0x371430981ad0386 0x1d1c1cf85990ec6) (w 0x546478bbf0dea 0xa2c1878ba11906 0x317c3828f0906f6 0x5542df848515be)) (q (w 0x11bc31d80130062 0x1d2c0208339091e 0x30f2183c65b0d62 0xc3c5df83070e7a) (w 0xa2c24782c702ee 0x317c3828f0906f6 0x3ec213430788de 0x2e8406c830710f6))) (q (q (w 0xce43a5828b061e 0xdec32d86b10082 0x5dc2df8c831e12 0x4c0188155058e) (w 0x317c382848f0c76 0x115c5b540d988de 0x36400681df1562 0x123c16381770d62)) (q (w 0xc42378f0903d2 0x365e487a1058e 0x2fec21582370191 0x184c3f240c98d72) (w 0x12c0ae824f0fe2 0x8dc242826f00ba 0x1bd438c889101b3 0x43407d85bf0192)))) (q (q (q (w 0x18ec00981550222 0x3c241bb87a1091e 0x30541f18031037a 0x3435c8bc90082) (w 0xd24237400d88de 0x16fa0bbc6b91e12 0x44408680fb0192 0x4c784803102aa)) (q (w 0x3152064c46f0c76 0x43407d85bf01b2 0x2dec187839d0222 0x32437a8719080a) (w 0x55419c879b1792 0x1ebc247863b0026 0x3c241bb800d07b6 0x6f402086b90e96))) (q (q (w 0x326018846f182a 0x3662a985570b7d 0x1064088c0150679 0xe745d084d51a8a) (w 0x1bd4202819d061e 0x320c32d8c5f13e6 0x289c50080050b3e 0x4c784874b1312)) (q (w 0x1ebc01880c9001a 0x2f2460a80410672 0xcac3d0846f0f36 0x4c784803102aa) (w 0x36247846f0c76 0x302c3f886b10455 0x11bc3d7800d17ee 0x3260208031024a)))))) (q (q (q (q (q (w 0x293453c85cd1791 0x25ec020803108de 0x1fc419341df8f5e 0x25ec020803103be) (w 0x32400689430f5e 0x10bc0ce40c981ba 0x255451389f3138e 0x340208bc900ee)) (q (w 0x11bc62f86f50062 0x14009859f0f42 0x3c2401880c90af2 0xc3c5d0419d88de) (w 0x1c146b58c750516 0x10b45b582070e06 0x256c4a489b1138e 0x1432d8c5f033a))) (q (q (w 0x34784874b00ee 0x15e423780310f5e 0x1600980c90b3e 0x14064c7a11311) (w 0x205c4dc8646800b 0x127446588b91af6 0x226c54b811d0a46 0x333c4e189c515ce)) (q (w 0x2fdc0cec433086e 0x26f20efca17107a 0x56c32484971c7a 0xfcc30d87f1116e) (w 0x1d7c2cf8a01024a 0x5dc3d08bc903be 0x345fb80130082 0x1ae423780310f5e)))) (q (q (q (w 0x16c44f14005800a 0x27cc0028013001b 0x169c4f141778f42 0x157c3d081df81aa) (w 0x160bb8013000a 0x4e2d8859f13b5 0x279a0bbc8671ca1 0x4e00989d90b4e)) (q (w 0xafa006c00d03bd 0x3a2a0efc1b10bda 0x5741d68c770496 0x2c5420783a716aa) (w 0x7a618081bd07c6 0x2e22115c3af1a15 0x2a5c08c424f8602 0x5745e784e0857f))) (q (q (w 0x344c42442c780da 0xbcc5c982b50a92 0x2b7215ac4371026 0x1bec3ee43079ace) (w 0x20a4195c51f064f 0xc1a196c9b9177a 0x1fe40ac430783ee 0xad40e28065109e)) (q (w 0x1034180843705e6 0xad61d38b8282b3 0x7a219ece8b16d9 0x7a653c87f910c2) (w 0x11e46a381e30bc1 0x30e435b80410672 0x1adc6818c4083c7 0xce43d78383095a))))) (q (q (q (q (w 0x554002831b0082 0x2cea1a4cc390062 0x10621a5c4a90e2e 0x5c3578317862e) (w 0xd2c29e84bb018e 0x12b45758ed90692 0x1ebc33f8a870706 0x1d2c32d8c3903c6)) (q (w 0x1418d81550672 0x78e35b80310082 0x2fdc092861b0ea1 0x3f46ce83499402) (w 0xc4020845d08f2 0xd2e5e487af0f42 0x23c4349825f0165 0xce43d783830696))) (q (q (w 0xc6c01881550082 0x1adc3a58761000a 0x2e00581e308b6 0xce46288319161d) (w 0x1adc3a587610082 0x97c20d40b38ab6 0xe0c1be86b7048e 0xc40aa80410672)) (q (w 0x2cc3d780050636 0x1d8400c83170016 0x252a005c6b70e96 0x2ce35b88f10e2e) (w 0x78c059847906f9 0x1c5c5fd8d9c8167 0x31c049844b097a 0x2c3d0847908fa)))) (q (q (q (w 0x10419c87af0706 0x1d2c3b080050636 0x2cc01881550d6e 0x97c6f58b7c818f) (w 0x31c5dd8693046e 0x2c3d783830166 0xc40aa80410672 0x1d2c3b080050636)) (q (w 0x2e3a58a870d6e 0x1a4425d825f165d 0x55419c85170a16 0xc402080050636) (w 0x11e42c786b70ec2 0x18bc1a740b38e96 0x1d2c23c858f0166 0x10845e440b38e82))) (q (q (w 0x494063c7af137a 0x2c0598d9d1402 0x1e8400280310082 0x11e41a48bc88017) (w 0x3144118860908ba 0x1e846ce80310082 0xd1a059c00b0886 0x15445fd8a010dea)) (q (w 0xc402080b30e82 0x1e844de8d9d0d6e 0x1d040a38aa28167 0x24c0438247098e) (w 0x2cc06a8d1d04be 0x2c35b874b0ec2 0x352005c7a112ea 0x2c1c18c33176a))))))))) (q (q (q (q (q (q (q (q (w 0x55402083390e96 0x1e84002831b0062 0x343d687af0d6e 0x8aa005c48f0f42) (w 0x1ebc5e489bd07c6 0x1e840188041000a 0x167c27e852e8167 0x364c44841e38aa2)) (q (w 0x15442cf87a101fa 0xce459741e383c6 0xc6c01881550082 0xf8c0af422b800a) (w 0x84c0f38bc9049e 0x143a5831709aa 0x317c37a865b0082 0x1a340718031037a))) (q (q (w 0x38744de889103c2 0x1d2c658822b0546 0x289c00589e312ea 0x1aac32d87a113e6) (w 0x34f4115415f9872 0x25d40af85590852 0x30e20afcc390f42 0x8146b941e18456)) (q (w 0x1aac62f815f03c2 0xeb4196415f8cb6 0x2e0c1bf85eb074e 0x10dc1f18159033a) (w 0x2f2418081bd058e 0x289c020867702b3 0xc43d0800b13c6 0xa8c4de419d800a)))) (q (q (q (w 0x285c2068989033a 0x1e84002800b13c6 0x57e3d089f302be 0x278c5138159142d) (w 0xc400287a10016 0x1e844de86770082 0x78c3d089f30f5e 0x2b4c52981e882b3)) (q (w 0x16620cec83b1086 0x364317802d0d16 0x19c422b8d3f0e2a 0x2aec0f38b6b0426) (w 0x46c0908989033a 0x2f241f18a5707ce 0x10dc3a586770e06 0x289c31d804102aa))) (q (q (w 0x1e844f9800b13c6 0x1aac32d815f000a 0x26f401881bd18be 0x25540f181590f5e) (w 0x37423780b30f42 0x140638d9c8017 0xc400581250f42 0xddc78440058082)) (q (w 0x15640a385928017 0xc041f18b82805b 0x111455686028063 0x17dc6cb40418a66) (w 0x2b8c24640b38ede 0x3664288b56818f 0x56621d81f71b09 0x12220afc97d1e11))))) (q (q (q (q (w 0x244a0cec4730b52 0x3b220f0c5b30892 0xa6a0f1c6e30452 0x40c78441e98c32) (w 0x7de53d8f088207 0x60e0d581830351 0xefa102c1af051d 0x3c22109c0ad0142)) (q (w 0xcdc78441fb83f6 0x4360868f088457 0x3c22118ca3f1e11 0x42c784424786c6) (w 0x45618d81148217 0x3c2207dc0fb1e11 0x3fc78440f781ee 0x41e0838f0881ff))) (q (q (w 0x3c22089c1131e11 0xdc4784424f8666 0x8061008f0884bf 0x3c22151c3611e11) (w 0xc3c784430d861a 0xc5e1dd8f08861f 0x3c2218cc3bd1e11 0x81c78442038406)) (q (w 0x82e1058f08840f 0xe0a196c31b0715 0xc6c1c243338636 0x83618d820c866f) (w 0x3c22108c31b0421 0xcd478443318662 0xd1e1e78f08866b 0x3c221a4c3cd1e11)))) (q (q (q (w 0x2fa4784434b8db2 0xd8e5df8f0886c3 0x3c221b8cb3f1e11 0x310c784437387fe) (w 0xe0e5a88f0886ef 0x3c221c2c6db1e11 0xc6c6aa438b8796 0xede70b8f08873b)) (q (w 0x3c221dcc31b07a5 0xc6c1f843bb9186 0xf2e7748f08877b 0x11a1e6cadb1e11) (w 0xc6c5f240478636 0xf4e18d8976879f 0x3c221f3c31b1505 0xc6c48140f181e2))) (q (q (w 0xfce18d8d5687e3 0x3c2211fc23f1e11 0x3cc7844145828a 0x7ae18d81ea81e7) (w 0x3c22068c0d11e11 0xba4784406f80de 0xfee3f08f0885d3 0x3c221bdc37b1e11)) (q (w 0xc6c0f0432f865e 0x8c0108bd083c3 0xffe5ff89e08637 0x8c2202c10f0b81) (w 0x1eec24342318546 0x106642f8863149a 0x10646a68a251d19 0x186c0db882b177a)))))) (q (q (q (q (q (w 0x2e4a20dc5ef0bd2 0xf7c41485c90ade 0x3534512898f1936 0x6dc20d81f1180a) (w 0x3784655441b8c36 0x301453c88c11766 0x263c51287f10ff6 0x288c20c8c071802)) (q (w 0x2aa220cc56f139a 0x33841e944218aa2 0x15442d18c3f0847 0x5c6cb80188887) (w 0xf4c08a87770b22 0x15442d1873319c2 0x1eb44e740178842 0x1ddc62480148897))) (q (q (w 0x354a229c47b0b46 0x1ddc00c8623002e 0x168c00880ff01d6 0x33844e740178842) (w 0x343c2a885a30e9a 0x44c22540eb802e 0x18a407584431a1e 0x5042294017802e)) (q (w 0x3e43808577084a 0x10842a885a30212 0x5c29d81c681d7 0x51c3bb401781d6) (w 0x5c2fe85f30032 0x12d46ed838681d7 0x168c4b884730aea 0x1eb429d80eb002e)))) (q (q (q (w 0x5c3d685b90c4e 0xcfc3968c66802f 0x2a5c43c40eb95ea 0x1afc337414795a6) (w 0x131a0e3c4450dca 0x253a19fc10101ea 0x3be21c3c1b7020a 0x260452383810136)) (q (w 0x27ec5848215043a 0x280c1c386c3000a 0x8321c3c9e70602 0x366c3378035054e) (w 0x63450042a78e6a 0x360c6fd418d875e 0x21845cc891d0a7e 0x79c106832915a6))) (q (q (w 0x1dec50044219302 0x11243618675084b 0xd4210444393ce 0x123c00980050886) (w 0x1b0c22481eb031a 0x10942bb442193ce 0x1cd439b866f084b 0x1b0c2478013176a)) (q (w 0x1092221c9e70892 0x109658f86750e82 0x123c0098443049e 0x110e4f384490d86) (w 0x1b0c24780130849 0xd62009c9e70892 0x12f425c83f109d2 0x1456082651262))))) (q (q (q (q (w 0x19344fb43598ec2 0x5944d184bd070e 0xd6421089370736 0x1d843d789b3031a) (w 0x4c4f38449091e 0x12e41b4866e831b 0x31441328741097a 0x4c0c681eb0f26)) (q (w 0x110c4f384490ec2 0x1b1c10186748027 0x7ae35f8ca0831b 0x1e141acc8d51d25) (w 0x1e844ff4369909a 0x232c77243879402 0xfc61808e128737 0x35344c78a250f15))) (q (q (w 0xd644264421836e 0x8741b48e2a86b3 0x10964d68e6686d3 0x25045bc85b311f9) (w 0x13a4308444381f2 0x78635f81e08897 0x110c274852b0221 0x7860f080f90aa6)) (q (w 0x12e427585090221 0x16cc22486c7153e 0x25045bc85530e82 0x42c0f0844301f2) (w 0x7863568d368223 0x12f42598085084d 0x12e404d83ce8887 0x250421389cf0856)))) (q (q (q (w 0x424224810b01f2 0xef21e7c6bf0b66 0xef66af83810e42 0xa9c3b08161018d) (w 0x17540f0810b077a 0x14ac27480150bb6 0x250407c81090886 0x16423d8111137e)) (q (w 0x1afc2d980850972 0x542fb8a2f0892 0x14ac4df84e9079e 0x44408486bf0886) (w 0x250422480f90b66 0xd3c371867280b3 0x1c6c54f40858c22 0xf1c51740c78892))) (q (q (w 0x44638d8b0b04ca 0x4e2af801313fd 0x27406387350221 0x14ac04285f70052) (w 0x12cc274853b0a7e 0x1afc02c84490972 0x31bc3cb8084813b 0x31e6a586bf0892)) (q (w 0x832088c64f0345 0xd4674416184c6 0x78635f84490052 0x25040f08d25145d) (w 0x23d4020820c83c3 0x180c35f879b0ec2 0x180c25e802b145e 0x17542c686110896))))))) (q (q (q (q (q (q (w 0x5c23c80c703c2 0x5e04e86bf0892 0x24c46fd81610e45 0x11c5f080350a26) (w 0x28bc3cb86e306ba 0x16404e86bf0892 0x442015c01713fe 0x349c21383d301da)) (q (w 0x283c24680290a2a 0xac47582db1262 0x1afc02c84491282 0xb02015c017013a) (w 0xac002848d0f5a 0x1641f9809d002e 0x155440d8114802f 0x112400b85770e82))) (q (q (w 0x5200bc6bf00b2 0x10a40e380871a66 0x3f43a08553073a 0x11244a08577021e) (w 0xa4a015c0170d7e 0x19ba020c0150a56 0x10ac259809d8e36 0x1044a080fd084e)) (q (w 0x5c01586090bf2 0x7aa063c4490d7e 0xac2fc80c70052 0xa8400bc449002e) (w 0x15dc29d80848057 0x131c26684290966 0x3fc35f8941084e 0x2160158449002e)))) (q (q (q (w 0x21402085331529 0x1afc00b81130892 0x192c51d899a8083 0x24f450489a90362) (w 0x379c02c801312a6 0xac38d8675049e 0x2a5428e85e5196e 0x134439a8d210e86)) (q (w 0x3fc4a086bf0226 0x112400b85770baa 0x19d2009c0410aa6 0xae3b0871b049e) (w 0x134454a87350026 0x10407f89410226 0x4e22486bf002e 0x2392042c1ad0345))) (q (q (w 0x2824491808517d6 0x12c0248dc3127a 0x1cd401580130972 0x17542f28cb700b2) (w 0x14742a985770bb6 0x1042688a950a7e 0x5c07f89410226 0x2a5404e84490d7e)) (q (w 0x3fc089804109a2 0x1afc2248941002e 0x5e02b8ad68027 0xae37382070ce9) (w 0x3532020c3350ef9 0x263c41483df071a 0x29e46178a250832 0x191c46088b710ce))))) (q (q (q (q (w 0x1e540d88a310c36 0x1042f2860b12a6 0x19bc0c6873b130e 0x112451786e305b6) (w 0x157c24789330d7e 0x27fc2d68a091446 0x106009859d0b62 0x23043e88ea5185d)) (q (w 0x6c4518861b0c8e 0x182c0f389530f2a 0x123c499844905b6 0x27fc2d68a090abe) (w 0x104009859d0b62 0x4c2d88a2f0bca 0x15e13c84148093 0x3bf420783db04b9))) (q (q (w 0xd443089a907ce 0x2b4c251877d1472 0x25ac50e8a310e76 0x1b8c02387950cde) (w 0x112454481bd145e 0x123c49986bf00b2 0x27fc2d68a090abe 0x104009859d0b62)) (q (w 0x16c43dc81e70092 0xb6c51740358026 0x112401a80130b62 0x92472583248027) (w 0x1062938a58806b 0x1ba024c0c9130d 0xc8c1a340598e9e 0x1e0c6568729074a)))) (q (q (q (w 0x216078823e80df 0x19c421681e717a1 0xabc749409d8cde 0x71c17e40c79912) (w 0x32639d873d0ede 0x462076c3af0061 0x5242cc41118076 0x2d5a0b0c75b0ab2)) (q (w 0x85a0c6c3e90442 0x135c5a141e19a2e 0x33420a41eb8ada 0x313c4ff40cb8196) (w 0x25c01f422193c2 0xe6c44d403f812a 0x8fe66784330d32 0x15e44f08ae112f1))) (q (q (w 0x387402442498282 0x2d5a12ec6970d3e 0xfa45298a791622 0x326c3df83ee84c7) (w 0x22c03f89ce8527 0xff46b042a78092 0x12211cc1510472 0x1a6456c42c18796)) (q (w 0xd3e1e28954866b 0xe6e007845114d5 0xa4a1cec06b1289 0x219c3fd88230a9e) (w 0x30ac62b843e877b 0x92c43885eb15ba 0x15241ef82d904a2 0xfbc606830501ce)))))) (q (q (q (q (q (w 0xe74149840f082a 0x2bd44a2807700c6 0x218445e889d1076 0x210c3fc815715a6) (w 0x3662125c1bd0652 0x55c4c9806d05e6 0x9463fc88bd02ba 0x2d3421c843b0321)) (q (w 0xf1630e8bb88323 0x2822138c2710091 0xbe402443c78b56 0x80e101804885f3) (w 0x3ca1e5cbd316f9 0xd1463343cf8f52 0x49c07b89ce868b 0xede0a183b6824f))) (q (q (w 0x50609b8141139d 0x1221e9c53111fd 0x20c02443e79e16 0xfa636580488107) (w 0x16ac00281371739 0x9b61368048826f 0xfbe30385f70029 0x16a42bc8d3b0795)) (q (w 0x31bc059833a8797 0x20ba059c47b0aa2 0x103c20a83df05b2 0x31e2213c98f1c82) (w 0x6960d481a50176 0x6e46281b70035 0x95613d82551271 0x1d3c4a981b31245)))) (q (q (q (w 0xc3403e804d06ae 0x28ba13dc2a30276 0x9ec1a1810b0fae 0x6b40628d5d039a) (w 0x23fa062c7010546 0x131c26684d10f5a 0x314380810701ee 0xf5407940c58206)) (q (w 0x3dc00d8bc1078e 0x25440d9891f0216 0x41c06282a30206 0x16ac00e894e81e7) (w 0x5a400d8bc112a6 0xa8c08180f70ba6 0x3cc0db8107018a 0x31602687088037))) (q (q (w 0x3ce48881bd123d 0x5a60dc81bf1271 0x23141b08ad118c1 0x43407d83630156) (w 0xd5c1b98eeb07ee 0x2594504874f03ee 0x309c1b041b3861a 0xe2c05587c518c2)) (q (w 0x3bac08683bb06c6 0x1d3c0fb835706e6 0x6cc0de8701127a 0x3cc0bd81ad061a) (w 0xeea079c01b02d2 0x434780416982f6 0x3cc0a58169037a 0x1eb477e40f38036))))) (q (q (q (q (w 0x24f20a5c0f3021a 0x5a6079801b0f5a 0x5a40dc87ad1245 0x1eb4079416981e6) (w 0x1d5405687088367 0xa2477580e905c6 0x3a62a089710176 0x3a408680fb139d)) (q (w 0x3cc0a581690366 0x6bc49e40e9835a 0x9543d680f392a6 0x3ca074c01b01d2) (w 0x52e07482470036 0x24f20b4c2f50555 0x6e07482470036 0x273a0d7c10d0349))) (q (q (w 0x1d54056810d018a 0x1504186835b035e 0x66c1e08192818b 0x2ac17a82891996) (w 0x15041fe8eeb06c6 0x2b4050828a8337 0x3143aa82891522 0x273c77e81a50176)) (q (w 0x3160cd8541021a 0x2fc1a680ad0ea9 0x6962a0836307ba 0x66c0d280fb0189) (w 0x3a412381ad1246 0x25c400d81b90296 0x6f450480e9048e 0x6e07482470036)))) (q (q (q (w 0x6140b981b501ad 0x22fc03e80bb156e 0x256407a81cf0202 0x73c6d140c5827a) (w 0x18cc767807d015a 0x3b3c4ac833f15da 0x26840628aed0c66 0x1e844e740c5820a)) (q (w 0x3a63ad8d5081af 0x1e3206bc0d71121 0x1220a5c86715ea 0xa5476841738d9a) (w 0x66e3198d22830b 0x35b20d2c1c30a69 0xa8c06841af898a 0x6ce1f1843c81a3))) (q (q (w 0x31a0dcc6190485 0x79406440c78566 0x7360de84768193 0x1220f2c3810091) (w 0xbc4024424385de 0x7f60fe804884ab 0x1220fdc1fb0091 0x1b3c024427b8d8a)) (q (w 0xbbe360804885c7 0x122178c6b50091 0xdb402442f58d76 0x97e12f80488687) (w 0x12217dc2fb0091 0x25402442e785ce 0x26e04d8048812b 0x122047c08f0091)))))))) (q (q (q (q (q (q (w 0x1fc024408b8116 0x21e043804880ff 0x122100c2010091 0xa64024434d86d6) (w 0x98613080488533 0x122116c22d0091 0x8dc024422f845e 0x8d611a8048846f)) (q (w 0x1220ffc1ff0091 0x99402440938126 0x8ce119804884cb 0x122005c00b0091) (w 0x9bc024426984d2 0x126135804884df 0x83a120c2450481 0x914106420f848a))) (q (q (w 0x8461228210841b 0xcb2135c2450711 0x914199432d848a 0x91612283368667) (w 0x1d8219bc1bd0831 0xd6e3a685ab03ca 0xd862d4809b0971 0xd8e3ad834d1a55)) (q (w 0x29c121808b01c1 0xdae11980d6814f 0x31c42cc84ab0b25 0x19d433884450e6a) (w 0xdb633a844d18f6 0x14b21c0c2ef0e45 0x574182803d0042 0x55c52583290646)))) (q (q (q (w 0x1fec03c83a5068e 0x85c45843898fa2 0x14b452583791376 0x7c3e8886700f2) (w 0x20240bf80e50302 0xf44a985ed074a 0x1fec1c4815702ba 0x322c24d873080f3)) (q (w 0x20040b784c10b9e 0x1e072803d000e 0x9d43228521013d 0x138c4d680071372) (w 0x210c44e8cf516e2 0x2ea45c98a4b0fb2 0x1fcc0ae803d0a5a 0x1e0728dab028e))) (q (q (w 0x14b40c08a8d1495 0x1fcc0ae803d000e 0x24ba003c0e5028e 0x8c00f831f0e5e) (w 0x20fc595401f8042 0x1c0bf88051256 0x51c3f9815d003e 0x192430e8dc6800f)) (q (w 0x2b842c840218c96 0x1bdc1fa4023827a 0x60612a8270813f 0x9d612a82e70515) (w 0x37a423d823315f1 0x101218fc34d0b52 0xde62a8859d19da 0x35a1c4c10f13e1))))) (q (q (q (q (w 0x3e00c8015001e 0x268c4d38c4f133d 0x6607a80d6802b 0xd9c0e888d1027e) (w 0x5441a8413f8286 0x343421843678466 0xf1e3ad8551188a 0x50c0b58d690031)) (q (w 0x63a1eac8d10033 0xc920c7c13907c6 0x21c06b43dd860a 0x50c1e340878126) (w 0xf1e17d82708127 0x38aa1facb8d1889 0x23d41064345868a 0x9bc1898274880b))) (q (q (w 0x2c8a20cc34d06c6 0x41a214c4450d7e 0x282a215c16b048a 0x2cf406b44318f42) (w 0xb8c3b0443d9bce 0x8540f38048887f 0x10fe1a1843e8887 0x31121fac55107e9)) (q (w 0x15445cd804f809e 0x13a224c74d000a 0xb14120404b8096 0xc540a48d8d06aa) (w 0x3bac0cf8288809f 0x67e1ed82268293 0xd441ab897f04dd 0x112e116828a858b)))) (q (q (q (w 0x2822228c3e90301 0xbc413744538862 0xf0c7354469846a 0x2ed21e1c2d919b2) (w 0x1fc013447385c6 0x9b6162826c804f 0xa7e1a9829f04d1 0x10fa1a9c08b078d)) (q (w 0x35a1e3c74f0b62 0x186c235443f821e 0x11d6490840a88d7 0xcd4772849f18d1) (w 0x7ec13844778cae 0x11f6117804d0516 0x21208cc2250231 0x80c33a40858dc6))) (q (q (w 0x11f4134422585de 0x120e18a811488fb 0x121637881ff0ce1 0x20e041808f01ad) (w 0xb1616281fd06d5 0xd2a1b5c3150105 0x5440a2448783f6 0x121a244c2990466)) (q (w 0x130a1a4c2990692 0x172c18544879c82 0x12361a68e388617 0x3a24dc0c1001d) (w 0x16a40ce813d050a 0x6060fd8180850b 0x26c1b0844d0795 0x312c11b847905ea)))))) (q (q (q (w 0x8d452e836283f7 0xd8629b800e85eb 0x382187c30f0455 0x2ae0e180ab0486) (w 0x1e443b582c90481 0x2d4a00bc745002e 0x1e72121c65b0d5a 0x1bc45ee43cb86ee)) (q (w 0x164224ec347040e 0x50c3a98d7f002e 0x8c60a18230802f 0x10dc3df811d16cd) (w 0x12a6057820c893f 0x39ea240c14d0901 0xd3404944ab80e6 0x60c1f944ad8b42))) (q (q (w 0x35c05680268307 0x9e0e1810f001e 0x29e053819501b5 0xd4206dc10901ad) (w 0xd340a184ad046a 0x129422e8160832b 0xf720b0c05d0106 0x10944068d7b1ba6)) (q (w 0x19418d861d1372 0x10646c6808287bb 0x37a212c2f1046a 0x126e0e18d490936) (w 0x12ce04a84ad85f6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2040039),(3,11601851317854410268041595779293731041195445133335),(5,136901613223976),(6,138555176984648),(7,14631420108),(9,15369674953),(10,846820508001935232743575568406),(11,347129557299729430860924514370621873004585),(12,534855083523314630902953484420),(13,100609676443681),(14,712789),(15,227806659116024778670930468869),(16,8276094666464844360088008698380320),(17,8191322751508845084744),(19,539806240029171557083785601064),(21,1044961020786090036),(22,1108007568621101203),(24,4685765761687045447712),(25,584371778990724007074964283556),(26,51177428028172845508226540979454287876),(31,76472970765273749857050711),(32,12986944728737325260817),(35,1139537709519003701),(36,8560081975006121230376),(37,9076770979996406718599),(39,609136020495963651069638131753),(41,963883583378350223),(42,1026907036435193956),(43,3568263526443932201454041125649878832506159136),(44,1121523865061089332),(45,8707709976289488240677),(55,7748643116132403840903512268324958),(60,8782909831001425818251027334561817),(61,38386973855493774786355225),(63,79723788034088),(65,84122438541352),(66,76473339781261803480842292),(67,110510717607976),(69,79723788017704),(70,515044717463179285298995593348),(71,84121834528808),(73,4665489063924477499872734055162009),(74,84122371432488),(76,1117003217700716560),(77,110511187370024),(78,841892322710077077191563845685),(79,108203546796935026236317766),(80,936844940499099788),(81,9150557956290641444996),(82,9335043405928150999180),(83,4219177004745136744132275436822568),(84,71334740884036637108084869),(85,7674624743720103247912),(87,71334740861516989435453573),(89,626464763231352861892042875042),(90,10367642178258853093398),(92,101709120864280),(98,9334872242751146172470),(99,115465624213968196416708655),(100,626473529050412767719657644182),(101,11806281034482084618249),(103,15237582613718174720022),(104,9076694401207132954676),(105,8523368657784918974599),(106,16913187028),(107,9798992004),(108,1950092727203307558),(109,117108257210502),(110,16711860310),(115,1531274456545288211),(116,7932924208294592167999),(117,8377402720568368475406257415856166),(118,4685765758938131988509),(119,3579051200253008551965),(120,127008962437172),(121,1116978479695929377),(123,10268860468),(125,10537295924),(127,14295392308),(129,10537345076),(131,10268745780),(133,14295441460),(134,10537181236),(136,102763675765575525170004041),(137,14295277620),(138,702645114552483893),(139,1270064577035599899),(140,6896281739663130883595462037135399),(147,614083246664772770601980952628),(148,70126147069782688925884552),(153,3800484189479467655209),(154,824242854582845526),(155,1121514518138265747),(156,314467903544872230031234244633),(159,7969961819877565243545),(160,1117010915356762244),(162,7932928714642998607924),(163,1878051627853119541),(164,552184128711380047282132197521),(165,1072180899449401222147835551776),(169,314470019017617724226916565024),(172,31435797993682744155455493),(175,846777896961876020),(176,54502851054483092354171830136692351016),(180,8707709974639616860300),(182,1261043631738003478),(185,15638011944),(187,15975317252734615683097),(188,549711270762787296477539614862),(190,1139547059999326365),(192,8560118007649551155240),(193,67102393435989545088770101),(194,67128589915632336980422446196904599602),(196,9335169508917076525213),(197,7674638254518985408648),(198,11437553313092724973575),(199,38387195256937462955843609),(200,95042366040471626455577920363799373042387783174586393),(202,64987622018086109770358824),(203,8228184702363708260488),(205,118761685901447),(206,118211393167513),(207,57730893782967368446025760),(210,923348435066822791),(211,3394583743570578186262),(215,1040457422635442381),(217,314466089639638480372145266710),(218,102266460979345),(220,31435650370187261385113608),(226,11437553318590417379350),(227,125909249663177),(229,7933005284632488550553),(230,3578961118363513987094),(235,29319919527907518755242016),(236,1720444882952609847),(237,12986944723789791100945),(238,31132533327436932286980103),(239,7140250064340820585500926894383129),(240,314466089565865017625304031261),(241,9335092958719668560078),(242,136901614051368),(244,12986944724889437282336),(245,6896712543703496560643748416192537),(248,11843381705806361255968),(250,136349240819719),(251,1121500773102043188),(252,462835200212988108429935360616131656482820),(253,8523427204579470811176),(254,95118829854760),(255,125905692565544),(256,90718635196456),(257,125905154768936),(258,96725429056282854917644313),(259,125905692565556),(260,9224480046622218576019),(261,125905155432500),(262,774709854475821097),(263,1026915284114505769),(264,1026911433608568873),(265,626460531585038719437711319185),(267,96718751479049958212427805),(269,46525130010742826557783018533422366745),(272,103372308125991632708026390),(274,1062975419294580776),(275,38386863053418398359134240),(276,1031444175731146949),(277,846777896962129972),(278,100617059360808),(279,96218475716648),(280,9076766462650870865972),(281,100616522227752),(282,127005875298344),(283,127004801294376),(284,968374537145409671),(285,31435797993673398440861737),(286,334874739488324538909158410131055864651784),(287,3800484193329771782180),(288,1035923583015108649),(289,1139537714687353033),(290,9150449853405432553513),(291,136901614297140),(292,9150584977884982599752),(293,1416241616946047097328129009699623623763197977),(295,12416491572),(296,71282427402458384919758670520266235929),(298,11879686184),(299,1126023616599310493),(301,1121523864993980569),(302,69823804979414295523401801),(303,106115287646248),(304,128105521143848),(305,15237582629110666403887),(306,101715899654184),(307,16913473662),(308,8560118009300832780328),(309,9150449853405433364521),(310,609136623815170812868958421032),(311,8560118009300832550952),(312,8560118009300698333224),(314,102266460979240),(316,17614096561584327188257083269163991089),(317,136904835899432),(318,7748194937404919070959372553519132),(320,257522661590296898781246423072),(322,1148536116171317401),(323,138555311251631),(324,7674624745370176069774),(325,102266259734690),(327,11807303351597028188192),(329,3568500369119495685656052648375407914512433158),(330,38387195225417763256680495),(331,1032552008850969758149064073284),(332,101717106917416),(333,12986944728737727979552),(334,1139540462795194525),(335,40878466857411162469216502701664518184),(336,14295474228),(337,101717107744820),(338,13208337187766832341039),(339,1116972981668618280),(346,2398355985198288879648),(347,812120101421570639296444309529),(348,115465919361883271307444302),(349,124825649438156246720233486),(350,1121517267924459716),(351,126034427818946618085416966),(352,1031427681042202664),(353,945882303675396962261567692846),(354,40878466845031459475914359228731555880),(355,30528070408622418444886021),(357,9335160511064878801074),(358,72241213829253783685759111),(362,172881056005580874663032708443925809012742),(365,1139536613296603300),(366,59487334344221021694586083048166318178),(369,136904835670056),(370,3468379739159299039239),(371,11879702568),(372,16911859736),(374,1022421581367271574),(375,15638241320),(376,15638257704),(377,14647012062339038109700),(378,71939646596770360831713320),(379,126457260597391),(380,12953460776),(381,11879456808),(382,4990022473770143847950149580243094),(387,31435797935126603150802949),(389,1860040528415645746),(390,12282388532),(391,846779546632224820),(392,257515709381282286892631638024),(395,103916399468596),(396,139100906020916),(397,12545173125540526235653),(399,74961333821382844891734056),(400,38386973832963681350492185),(403,314466089897960461844319952928),(405,314466089897955954946157699104),(406,9150449853403419287593),(407,5132058767558347808823805551616052),(408,103916265316404),(409,7084382990301290471465),(410,13134568225872584286281),(411,8052730660229118212312928069328921),(413,8043748802220925706402),(414,3456788386828982334556920073784169579965382662),(415,923326994590146694),(417,136901614297128),(418,257522661627091298389806456873),(419,139100905775156),(420,1139511322648936488),(421,846777897297674292),(422,101717107744808),(423,1135023664799686749),(424,855785096552431766),(425,8560118002702353473576),(428,11474428817081627369510),(429,1121523864993734696),(430,1139547059999383758),(431,2080894),(432,123709689569486),(433,7932924208294592192552),(434,14905446628856040898589),(435,7932955736791659372584),(436,314470019275912664308439752745),(437,824257148368265256),(438,614089594669226572198767567012),(440,1139514621251829812),(441,9076626847213594787892),(442,101715093651496),(443,1022420481855488052),(444,9150553451591300997277),(445,127008962355252),(446,16711860436),(447,4685909893919564873760),(448,8781713154505847472168),(449,1117010918040322100),(450,1139542110049198132),(451,1753174),(452,136349979025492),(453,8449437548707335872564),(454,1720444882952626235),(455,1396149423549374502),(460,19647332235249081641074710),(461,8560320694376492990597),(462,18135842833758628912242693),(463,1108009767241474203),(464,11806353092076122742801),(465,16711860309),(473,1387137825308483613),(475,9076766458802043297844),(476,864795044049289269),(477,684620814129266712),(478,39553304301884672546131437626621137573016617820178),(479,1139514621251829917),(480,1117016417478754461),(481,1000349247404609903721594560550),(482,12987079838376689000465),(483,1121513418693992488),(484,70126220757663846895992982),(485,574473397053909695618211938356),(486,8560320698774203703348),(487,12953264180),(489,1117012568382734481),(490,534855083523314630902953484438),(491,12986944727637813633041),(492,19647332212727234408218646),(494,2084424420141660699288849713443125230917396862883810451465),(496,1000352269719158940293994381341),(499,9187586560124268249128),(500,16712015912),(501,169329153237045),(502,16980181064),(503,1139532216055480455),(504,1387164214258737193),(505,85772108619829),(506,609136020532996767301737037958),(508,2031841),(509,138552760385588),(511,10331293683938851291161),(513,1135044010865778712),(514,5152306513026551402355797151621161),(517,70125667467949770584162437),(518,454910296507981865),(523,2031712),(524,574469164743476751457884110888),(525,172881056634404904272801227475779668123673),(527,1540300898059345987),(528,3568292112821534100119627774984186879459794973),(529,544758907139085328025174335541),(530,69823399011459477569478696),(531,1012731670886960647221872500768),(532,1031443075682607240),(533,41210449345230767934855319466225475625),(536,16711942240),(539,67),(542,40878142403239150834437712644406395012),(543,117108525645958),(544,6653432566578965862614287772098630),(545,8560081958505124519973),(547,16710533144),(548,75263602232841539947774089),(549,6863013048720970498088),(551,1139548160719028412),(552,9187307306157555646504),(553,1835104),(554,2039915),(555,954875284611965060),(556,68916298890444174362026125),(557,1026937276964839556),(559,105558955434048),(562,8194885799887723414043628885344281),(564,8523224525002375233576),(565,103367843513969610435272711),(566,12027664488512367419398),(567,2039904),(568,12027736550504854511622),(569,9187586551327168593960),(570,70125741290954862441332869),(571,3992318007127934411533372769555606571399544898),(574,4705979597358883394684320961953832),(576,9076798001593970188423),(577,6752314561083103805493),(578,9335097462319832473640),(579,2150158270771006118245676865724462),(580,968374534258720808),(581,1035941177416278150),(582,65289927183388373549121576),(585,334873742567327671813788356026367459196953),(586,8412152194057900466201),(589,8043717261627418091656),(590,76473007492139706985095220),(591,1002816060207492161224199684100),(593,38387195238940657437827097),(595,99135754491495030840434713),(596,39216688520812842825494848264185749545),(597,1480779323962796200058800211902473),(598,8043717251181252247592),(599,38387121307833780555612201),(600,76473634906643487004221587),(601,8043717251181789192232),(607,1261048032200433681),(609,15053020595190753755202),(613,196266852524068),(620,262471399174598938578800623644),(621,8560262140434175893637),(630,1139535514053419196),(635,19647258416739891890298897),(636,29319919473868719394070545),(643,2064577),(646,936832844864520327),(652,138555311210687),(660,262470492148165809933201719312),(662,25994340335139282386731012),(674,1044962121573064870),(690,1950114167545806889),(693,1607835650211070020),(695,423386195876323347),(704,9500909264435399924634438776051276005724219768857),(705,16913473600),(709,31435797768478572121628677),(712,999917878962077846),(715,1148536666665328775),(734,314470018906806646047871598609),(748,122408425186410819356295234),(768,12618144960200965808201),(769,125907840344228),(770,1540300897656692758),(775,5132068671078403787905528015323292),(784,314467903397401870129397424169),(801,12987079838376689000521),(814,15436906723),(816,38386973864503724162400288),(818,65803925514002631188525785215066701853),(820,32038674262801896899411984),(821,9076770979996205965513),(825,71335183677961896652873934),(830,1130507972356915350),(831,127008962617545),(832,923334141616988300),(833,3209972179399069605907),(835,107),(836,33249260523574189116170278),(894,1648378493358686254),(895,1044961022799651021),(896,163),(901,15385071003414905135145),(902,8560329705974398378119),(904,1144045712428351662),(910,16979787800),(936,3468379737510031597590),(943,16711843924),(948,6247244631740855199448113017634822),(960,99135754568056224505602065),(966,886461786031288140784654999584),(971,1139531116745236676),(977,28412966764657727915630614),(978,5152286701149666038394332898271368),(984,1135043460573167743),(985,1117002668414541833),(988,2031809),(989,3449113),(990,15237379927543069720595),(991,1823994134176776196),(992,3318039),(993,1842008532686258180),(995,194065949990920),(997,1751958533056086060),(998,1445708812874547232),(1000,3547445),(1003,139104865665236),(1006,38387453493361538668937248),(1007,3350799),(1009,1769972931565568044),(1011,25994340200031293565616132),(1012,3252503),(1013,123622995561076170835623961),(1014,3514653),(1015,3350807),(1018,2629913),(1020,3514649),(1021,3547417),(1022,38387195256953955764576297),(1025,3350811),(1027,262470492037476332793191841836),(1029,99135754568056224505733137),(1031,3350821),(1036,3579082725447983898646),(1038,16980574304),(1042,14499618272979467206722),(1043,262471399174598936929398964252),(1044,1783483730447679532),(1045,14942340130748496445506),(1047,1842030525603495980),(1048,1121518367436087446),(1049,1108012517295775942),(1051,11252991316006586122306),(1058,886471457437845056170932953120),(1064,3547447),(1065,18740379517029239962648584),(1066,12618144956902430924870),(1069,3187007),(1075,3547457),(1076,9076838537839242788999),(1077,7084369465202650300469),(1078,262473514794756239832910438404),(1079,3285317),(1082,3252585),(1083,1855538575371026473),(1086,11437445232199360462895),(1087,3449161),(1088,1121523864859762841),(1089,3514697),(1091,3318109),(1093,10330424401798990340103),(1097,1040453574143418569),(1100,29319587378409656904007692),(1102,3514709),(1104,999917329071923353),(1107,67102135271651103980306574),(1112,16980574334),(1118,3514721),(1125,3481957),(1128,7969822190145161576581),(1129,3449191),(1135,9187451426842921345160),(1138,1261061224729354257),(1143,12986944723789791436832),(1147,1134992872366907445),(1148,6247244621162532862840330510188548),(1151,136354073264332),(1152,3837215523849770311697),(1154,8560262142083443769477),(1171,40877614983828106289944744062851145801),(1172,38387453493357689371549721),(1186,2213847999418753818632),(1199,8560262138234951311495),(1200,29318849450111458238210070),(1203,11806208974138261053457),(1206,19647258416744840498020384),(1221,30527775260712291088408584),(1222,262470492295739760873408970758),(1223,11806488200064071442464),(1225,12986944719391476154397),(1226,7932955736241568268441),(1238,32039670540121858879045636),(1239,38386973832963681350451225),(1244,119688342092277903713206338),(1250,3394583752916427022344),(1251,3579051193653321211912),(1255,136349240836228),(1257,38387453479834795660148768),(1259,1878047778421571637),(1271,1121522215726538905),(1283,124834577955048838641868832),(1293,792374714829100677082189766688),(1301,1010191112170163810792387452994),(1306,12618036868861838114889),(1308,626473226892776360596723966005),(1313,1720444882952806462),(1314,3416421),(1316,28412966809682178847457288),(1318,3383639),(1319,2810185),(1321,3383607),(1322,2547993),(1323,2287643992258695602198),(1326,1071984270166614182),(1329,99135717629532080812924953),(1330,13023973324872827199510),(1331,12655038443398636167190),(1336,1148536666665402518),(1337,1148536666665402521),(1340,3383679),(1342,1387144423049437213),(1343,1387154319325175837),(1344,981885336094474395),(1346,69521167687169556727668870),(1349,21103746035594396545697033529974014005),(1351,2629941),(1355,3416405),(1360,2892097),(1361,8523368657784919367830),(1362,115758705980227952252215369),(1365,14093884496543291547703),(1369,1002816059322052936641384955910),(1372,1261025489527693319),(1373,169328482099236),(1374,16711680064),(1377,7933005284632488460420),(1378,1720444883154198590),(1381,70126110225840184923570312),(1382,1139540462862303419),(1383,8560262140434176327816),(1385,3416373),(1392,119307279974472),(1395,3579082728199984545824),(1396,9076770979996205916295),(1398,139102919516317),(1399,373889326887302675329947213832),(1400,8486484173537817460935),(1401,123709488152729),(1402,3383655),(1405,9335052421375286984858),(1406,38386973864499874327928857),(1409,13023815693936053395461),(1412,38385793119740276106379296),(1414,16711745608),(1418,11437553318590417354790),(1419,68010194893611054185111712),(1420,8191327264458147291289),(1422,628941247698974383220416757902),(1426,8560262144832491298952),(1428,16711352344),(1433,257520848017045989606123896840),(1434,257520848090832965900962103304),(1436,38387896201690914952200230),(1440,3449129),(1442,8117504253867792375965),(1444,1135032463845400645),(1445,12618144956902162448454),(1446,2398355985746635202582),(1450,11806488200064608370720),(1451,1396149973036736550),(1452,13134545706772720951337),(1453,38387896215219308503482400),(1455,29319919473868719998107673),(1456,490934144717955118),(1460,8523395679932774629508),(1462,11437553318590417379366),(1465,169335864074290),(1466,1589806406750928928),(1467,29319919527907518889558048),(1468,7785431311701242953865),(1472,29319919473868721608794137),(1473,2398355985748044693536),(1477,1873533183275270176),(1479,1108005919353659542),(1481,1787965337157812228),(1482,257520848090801439051752808456),(1483,186923151433779),(1484,11806208974137992618001),(1487,76775349870719781284741294),(1489,255041944922882352690147565590),(1494,1396149973036507155),(1495,8523368657784785150088),(1496,3481897),(1497,12987079838376621506589),(1498,9187586561773334503608),(1502,14610298737421724516418),(1504,972878684850626695),(1506,9335178527112722612397),(1507,17047691390),(1508,2039934),(1510,1139538264443338916),(1514,124825428261900238379884582),(1515,1878047778421514276),(1516,3481929),(1519,180871810457608),(1520,136354073288905),(1523,229254349103172),(1526,3579082725447983898632),(1527,1121523864994226360),(1528,1144037465621446861),(1529,139103724937380),(1530,14508622639546173476773896),(1531,864776896871931929),(1532,1720444882952634419),(1534,2031680),(1536,2031742),(1538,10367642179909597126688),(1539,983009019209995691255138557970),(1541,10330505466592283009046),(1542,12987079838376621940768),(1544,1035942826683719814),(1546,2039872),(1547,2576128492272046993798201755557932),(1548,89464347903039054343880729),(1551,1720444884026351671),(1553,1117010917370028164),(1556,1261043632543309841),(1557,314470321470415540720478142508),(1558,9335083938325132976273),(1559,2072640),(1560,9335092958719869878472),(1563,2924825),(1565,1860056471401119795),(1570,9076770979996407218326),(1571,67103315912816914985099409),(1585,314467903544966811121101479977),(1586,116558702772359),(1590,292768063391211537),(1591,1139528917520589001),(1592,136354408882380),(1593,9335169512216416821431),(1595,14094708658021262041135),(1597,136353871487108),(1599,999917878962102407),(1601,127008962699471),(1606,4021795574921199894572),(1608,200118431744049),(1609,9187586561773468721336),(1610,10293760624173689438274),(1612,1139536614974365860),(1613,1261030437799796741),(1614,1121522215726686392),(1615,13134568226422474448964),(1617,968378385771675814),(1619,76473007690298641351983261),(1620,210015244607582),(1625,115465402853049207104331808),(1628,13134568225872583925796),(1629,1040449725718405270),(1631,31433842382078812738494472),(1632,4706083592785844862203511947985028),(1633,115465402853036562720612384),(1634,115461676867485035196833886),(1635,3800484180133484576809),(1638,127008023109777),(1639,1531279404817883209),(1642,9334908288592877338781),(1643,9076811514592278274198),(1644,14905446628855839596585),(1646,314473645684265489936201023517),(1647,74961075566961964667256977),(1648,990910679573217413),(1649,16711598134),(1650,2109610781212689651809977171755033),(1651,2089208),(1653,74961592143371466979074180),(1654,7969961829224622252167),(1655,3579051193653321211926),(1657,29319919527911915526553625),(1658,1531277205324726301),(1659,2398355985746635202568),(1661,8449613206687674122437),(1662,626467786099326739774585774268),(1664,3579091732647238639624),(1667,9335178530960543547549),(1668,13134550210372281212969),(1670,9076770979996205965462),(1672,27807507699143586353487898),(1674,76473782525628771802038429),(1677,96718751479049957876768785),(1679,15680200877151237996552),(1687,9076770979996205637767),(1688,14314894102872073764880),(1690,29319587400947447055491097),(1692,1130525566757953671),(1693,1040449724912705683),(1696,11437553318590417354774),(1697,41407996965785061592080406),(1700,7563957791726800871560),(1702,11806353092076257116189),(1712,7932955736241568268438),(1719,762645420148292059988551499829),(1722,999917328870719671),(1723,11806208975238309740589),(1725,14647043593583743614985),(1726,65289853509024612403519621),(1735,76473265944715673285705885),(1737,1040450275608510599),(1742,16913473632),(1743,107598235323386772274618404),(1746,9187478468785342161058),(1748,4686022490505305563183),(1749,13023838211936069525533),(1750,9261373532570748764310),(1752,1135044007710490648),(1759,9224227824150620070045),(1760,954875284611965093),(1761,9150490364358582894632),(1763,123314344747336099095494722),(1764,238047958835236),(1774,1720444884026613847),(1775,169328817692725),(1776,1585320401457225760),(1777,119311306506264),(1780,136349979189382),(1785,1135017066924613713),(1786,628944875140655635248625090734),(1800,999917878961954963),(1801,1387164214124494889),(1808,1648378493358686257),(1812,7969822190145161552008),(1813,11437445230550093045801),(1817,116561924391109),(1821,896324638614970502),(1824,15089914069593136472110),(1825,124826276812127629019258942),(1826,97020982960991158001016894),(1828,70125630574459423940616337),(1832,11806353092076257017881),(1839,8215069155850231684807248299835396),(1841,11474370266987869290534),(1843,1531279404348096585),(1844,1720480069539602523),(1847,15385039467770274086965),(1848,3991977687542609296293890848450006720660520964),(1849,2150098845719447346883892655210500),(1852,871608923411475771952847912968),(1855,6896247072203837819586968520015876),(1861,262474118076930293647676858374),(1862,14905541226988472623148),(1864,58488607950456210321547721726174265376),(1868,954875284611965065),(1869,17614238560735380151424580822902341649),(1875,11363649248705133223965),(1876,224307687555116),(1877,1387164214929825837),(1881,9076820505846399418518),(1885,1387144422915153961),(1888,1992356458997280194564),(1890,7305658333200229924999),(1892,129757876101316),(1896,14905446628856040955950),(1899,15385039471619370270793),(1905,1139538264443093156),(1909,105015642783906),(1912,11363649248705133297709),(1918,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713900 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x352424d8531001d 0x130657684b985f6 0x3164d580c5122d 0xd5418a810101ad) (w 0x131e1a6875b06ce 0x377a260c0950981 0x3bac6b7438d871a 0x1326380828d075a)) (q (w 0x2fe2266c4851b1d 0x3a074c2ff01d2 0x68431981870d02 0xf441fe80bf188e) (w 0x2bb40e1814f077e 0x18cc45340bf8e02 0x53c29880c10512 0x371a0c3c7010386))) (q (q (w 0x187431f8289884e 0x179c75d8c2a89a3 0x109c26144d38bd6 0x138630b85230c82) (w 0x14e4271c50d067d 0x1c3419f44e7815a 0xcfe380865b0d52 0x1b8c19f8dc11d91)) (q (w 0x138c007433f97e6 0xcfc0c38aed00aa 0x45c19140558e02 0x1f0c09783050f7a) (w 0x129421a856108ce 0x200c2f380751016 0x3a08bc5270fde 0x1c04576818709ce)))) (q (q (q (w 0xd0c1a6893c825f 0xad618182b489c7 0xd4414683130895 0x125c152430386aa) (w 0x201c3fd88d302ba 0x1e2428f890f1216 0xeb461587dd13a6 0xa960de82b5044e)) (q (w 0x1d6c17183431925 0xb8c18f893c85c7 0x70409e816a863f 0x4de09b80830897) (w 0x125e3f58a5510f9 0x18742ec8dc71da2 0x179c0de82a50062 0x139e1f183010bd6))) (q (q (w 0x19a2274c02510d9 0x1f7414a89d30a42 0xa3a275c3e30c3a 0x12e2277c8670fa2) (w 0x13ce02e84f18386 0x176428f8d7b1a01 0x6f476888071052 0x11c468f44fd875a)) (q (w 0x1fac4398d7b0fee 0x371c4128bbd131a 0xcaa238c5eb0bce 0x139c27e84710c3a) (w 0xc045c185eb0bce 0x295c090811d056a 0x562195c1bd07c6 0x2ce450a8e8b0cae))))) (q (q (q (q (w 0x1df439d8763038e 0x56637483011446 0x23fa183c43b060d 0x17643df84fb02b2) (w 0x27345118ed1100e 0x5661d683a507c6 0x30ac43e82231cc5 0x28541218c708877)) (q (w 0x33f418387570b32 0x11b421d8a1d08f2 0x371c41287c310e6 0x17ac2f385e50af2) (w 0x278418089cd1446 0x243c15780d88487 0x187437d878913a6 0x56412180d987c6))) (q (q (w 0x2bb419589e102e6 0x47409083a5075a 0x295c5c182b50236 0x27345118579037a) (w 0x17942f385eb0f42 0xcf20acc3e30602 0x299459a8851007a 0x8461585051182)) (q (w 0x201c2ec851f0fba 0xf8c15a8e411da2 0x36a2121c031075a 0x30ac43e822306b2) (w 0x2a5c0fc42238602 0xb5c209886115a6 0x152404184b91246 0x70409680e30006)))) (q (q (q (w 0x1332001c93d0602 0x1c0417886e30cb6 0x11468f884c825b 0xa022c18d007a) (w 0xf8c2bc804515da 0xa5c42440038866 0xc0421980030682 0x4b450a400387c6)) (q (w 0x238c1118a1d0006 0x371c415880f0fde 0xeb412182ad01b2 0x27345118031056a) (w 0x17942f385eb0f42 0x248a001c15907c6 0x1160d681bf0982 0x2b2a096cc2b09d5))) (q (q (w 0x26c0b9847903f6 0x2db42218324831b 0x243c16888510fa2 0x3b442ec878913a6) (w 0x63450e8c2b0446 0x288c01882b5075a 0x5cc1f18301139a 0xc57089e10136)) (q (w 0x15e40ac893d008a 0x179c2f587a10abe 0xe3d089a91162 0x12fc0ae84f31245) (w 0x79c1778ee282b3 0x275c1948a15085a 0x820c6cad31cde 0xa3c403882f0a3e)))))) (q (q (q (q (q (w 0x1fec56988651182 0x2bb40ac87f30ff2 0x864e68a2307be 0x636207818d10c1) (w 0x1cc46082e102ed 0x147c41a8d010c92 0x3b4440387e30bb2 0x8415a818d075a)) (q (w 0x1292010c9cd1446 0x2b4c54b8bd907ba 0x16443f987f708ba 0x184c31e814f02b2) (w 0x1ce4e68a230bd6 0x29e41558bf916e5 0x1fc412a80b115a6 0x53c0ac83c90fe6))) (q (q (w 0xbc411a854511fe 0x151447f86e90e02 0xa9450e82f1046a 0x63415683bf00e6) (w 0x1e54518802107ca 0x1e8451189cd0006 0x2bb438085e70bd6 0x157c31d81550b8a)) (q (w 0x131a039c7a113c2 0x201a0bbc14307b6 0x218430e8ad30992 0x2734511840f044e) (w 0xbc417a418d856a 0x1f7437a8c2b143a 0x3b4440385d90a3e 0x2734511818d075a)))) (q (q (q (w 0x63615a81430eb6 0xcd420c82ef1429 0x11a46f48a1d0466 0x22f4324861302c2) (w 0x218c4328a4510fe 0xfdc209827510c2 0x248c263852705ae 0x1c040bb8143025e)) (q (w 0x7e6380842482c3 0x9cc4e68c8d02c1 0x1e545188177031a 0x179c2f587a10006) (w 0x58430e815282c3 0x28c40bb818d0df2 0xc0fc8a1d0f2a 0x54e2f385eb0f42))) (q (q (w 0x187428f86f70fb9 0x5de39f877c82c3 0x5dc1b182331bd1 0xff477583bf0dd6) (w 0x6363808143098e 0x1cc27181531279 0x1ce3d089e10006 0x1160de80451279)) (q (w 0x275c1948eab09d1 0x126c491415395a6 0x259c16881fb8132 0x39040a98861082a) (w 0x17ac2f38dc7100e 0x2f8424789cd1446 0x243c66188448447 0xf22121c8c111ae))))) (q (q (q (q (w 0x8d404c89230156 0x90c3248a1d0a42 0x1c0430e81731182 0x8cc07180d68157) (w 0x328c3e0813104e7 0x55c0bb8e8d007a 0x1fec03c84ef02ba 0x23fc37480af0156)) (q (w 0x2bb45f0822309f6 0xf6c1ef83e5029e 0xce44e68a230af2 0x1cc18f87951462) (w 0xc2f287a1008a 0x39040a98b8a852f 0x17ac2f38dc7100e 0x1bd43ee4153856a))) (q (q (w 0xb4417087230a42 0x2ac37488670826 0x53c5768be111fe 0x187427d8173008a) (w 0x1f8c41a87951462 0x54c30e8227075a 0x1e5451889cd1446 0x1cc14b82b5091e)) (q (w 0x2ae00187a1008a 0x218c09887bb1571 0x2e0c2078b4d060a 0xb4416b81fa854b) (w 0x1ba405741fb97c2 0x10b425b833b1586 0x4c44d680e30ad2 0x57402e803d0636)))) (q (q (q (w 0x218c5698a970f76 0x7ec72881cd10c2 0x288c2bc8aed17c2 0x1fbc3808173008a) (w 0x288c2f585e51b8e 0x38e18f8339139a 0x274c098caed03f5 0x38e071861d0df6)) (q (w 0x11403982970156 0x1e8400187951462 0x29e45218e668007 0x1a8c45c88b7152e) (w 0x176428f812d0c92 0x3904768880711ba 0x288c01882b5075a 0x1ce1f18301139a))) (q (q (w 0x1d8c50a8bc5194d 0xab41df8da90d32 0x12cc49140ab8e02 0x399a0e6c51d0a4e) (w 0x21841318a970e4e 0x248c16b841310be 0x1a8c07a80830972 0x236c57681c10156)) (q (w 0x24f403980d91056 0x273451185eb0bce 0x1e5451883e3008a 0x1ce4d485e50006) (w 0x1f0c46d82c70d45 0x3640558dc71056 0x295c010811d0242 0x1e5451883e300e6))))))) (q (q (q (q (q (q (w 0x17ac2f389a90602 0xc02289cd1446 0x63449e40738bca 0x17ac2f380210157) (w 0x1e5451885e5008a 0x1794055402180e6 0x1cec24240ab80e6 0x2854371877d1b1e)) (q (w 0x2f5a0c6c701077e 0x1bac3f980b100b6 0xf240ac88ff04aa 0x8d42a2814f15da) (w 0x1cc02280ab0e02 0x1a6450e8433077e 0x1a5c01082ad031a 0x8638080030bca))) (q (q (w 0x201c46e812d0d49 0x288c2f585e71c82 0xe9c1d68301139a 0x4c4209405b8062) (w 0x1a9443e8a5310be 0x16c06c882b11b6 0x1e541808a3107c6 0x288c2f585e71352)) (q (w 0x27840018045139a 0xeb4334405b8042 0x1f7411389d30a42 0xad40a9861d0dee) (w 0x264256892280e7 0x9cc651409997c2 0x1e40ab81770a5a 0x230402f80670ff6)))) (q (q (q (w 0x26429086491a02 0x187447f86e9015e 0x2bb45f0822309f6 0x27342bc83db07be) (w 0x28c419c85e5008a 0x278402d831f0f2a 0x390446e40798042 0x1cc30e86a5044e)) (q (w 0x2734511807902a6 0x1e545188003008a 0xf9407140038042 0x16c3ca8a310006) (w 0xe022802113c2 0x1a1c0b08c950549 0x1fe418d815c8043 0x213c3e18ad3152e))) (q (q (w 0x36443e8dc71092 0x295c039811d0242 0xe3d0800280b7 0x2b1448787fb02b1) (w 0x27840de83e30b8e 0x3bc42558e7880e7 0x22f4209887d175a 0x219c42887d11106)) (q (w 0x6f464f88cf119a 0x1ccc51c40798602 0x46c4338599081e 0x1ecc3c08311110a) (w 0xe042988af11246 0x2bb463888ff0e0e 0xbbc371818d05ce 0x137c2728079142a))))) (q (q (q (q (w 0x1cc41384d909aa 0x288c0bd8a1d02c2 0x27840de8551139a 0x28c41f18105127a) (w 0x179400189f10f2a 0x19247208b7480f3 0x187428f80d91166 0x2ae1f188270be2)) (q (w 0x11fc3d98aef0b31 0x2bb463888ff199a 0x148c058c75713c2 0x1cc05584d509be) (w 0x2734511817b00f2 0x1e5451881bd0aa2 0x27c4082893d13c2 0x27c22040798006))) (q (q (w 0xa341e4409f88c2 0x288c2078e8d029e 0x3a3419340d98e02 0x8d406c83ad1c82) (w 0x27c50e82f101b3 0x22ec4338af510fe 0x192443788c1116e 0x147c45788b3110e)) (q (w 0x288c41385f10c3a 0xe9c334409f939a 0x103c2098041075a 0x243c4868867117a) (w 0x9a071c617158a 0x9e07e82fb030e 0x248c3d985271a01 0x185c013812d93c2)))) (q (q (q (w 0x1e5451881bd0b8e 0x4c64f88105127a 0x31c447f8481087d 0x1d6c2a88aed01fa) (w 0x4c404f84d513e2 0x5ec4f080791352 0x28c4082893d037a 0x1e600189f10f2a)) (q (w 0xc425d83a50311 0x3f46e18ac31352 0x1674087817306f2 0x27e38087951462) (w 0x3a341618e411435 0x219c0b086f707ca 0x22dc53c88c10fa2 0x4c628f861d0c92))) (q (q (w 0x219c09880d91439 0x221c324885b1182 0x187428f88ad1166 0x2ac41385f11352) (w 0x1282055c9cd1446 0x103c33d886310fe 0x31ea06cc3e31612 0x16645e6866f0072)) (q (w 0x36451c87330e76 0x1c8c2988af10f66 0x63437182e70e0e 0x154450e8699142a) (w 0x1e545188105127a 0xc0434b809f13c2 0x36657688ff18e2 0x1d5c3d982150479)))))) (q (q (q (q (q (w 0x364666847f0a8a 0xf8c5768c7111fe 0x1e5404f8a310aa2 0x1a5c082893d037a) (w 0x1c1c284872281b3 0x53c63888ff0b32 0x63437182e715da 0x1a5c2a88699142a)) (q (w 0x2bb447f41318eb6 0x4c450e82350a8a 0x137c29180d91352 0x1e434b89e109aa) (w 0x41449e81bd013e 0x3662f2800313e2 0x1d0c33984c50261 0x8b407183db1946))) (q (q (w 0x28540c686e3055a 0x27845188a230d32 0x24f40de8795013e 0x4c62e38697020a) (w 0x9fc12e873b1a29 0x285407e83c901ae 0x1ba41c481af1846 0x287411a854511fe)) (q (w 0x171c03989a90262 0x1e434b80d90156 0x1e54518809f13c2 0x24f40de817b0bca) (w 0x1c0400189f1020a 0x94443240038f42 0x37d2039c1b7042e 0x19f41aa822d04c2)))) (q (q (q (w 0x1974104822707b6 0x113a03cc3151462 0xe0439d87110772 0x3b1204fc2ef0ce6) (w 0x1e2055c07f0466 0x254c1d78407013e 0x8d40cf8ca280f3 0x2ac06b831500f2)) (q (w 0x1ba429c82fb0152 0x18cc2c28589025a 0x184c63885870c5e 0x378c03989a9036e) (w 0x1e5451889e10af2 0x254c51189cd075e 0xa2c1168d6080f3 0x6ac1468a81073e))) (q (q (w 0x197401083db1d1a 0x1d6c0db83af0af2 0x28744a989a9029e 0x273427d882b099e) (w 0x229a04fc7011446 0x1c0417d825503aa 0x36637183808157 0x122c6088513013e)) (q (w 0x26a46ba82f713c2 0x18ec17b80ab07e6 0x1cc4d48d75029e 0x27341d7840713c2) (w 0x1e5451885511446 0xc54651409f92a6 0x14e405483db01ae 0xa92054c12d044e))))) (q (q (q (q (w 0x17644dc8e8d0fd2 0xaa404580a68157 0x29740bb80d70e2e 0x23fc6518afb062a) (w 0x4b411380a907b6 0xa3412a86eb0156 0x8d4434847f0792 0x53c6ba809f05e2)) (q (w 0x1cc4d480790eb6 0x288c2bc8de30b42 0x15440db83af139a 0x27844a987951462) (w 0x66424640798e02 0x27e01889a9032a 0x27c67580311351 0x6dc1d780f90106))) (q (q (w 0x1ba4054409f8aa2 0xfd43098c71046a 0x1cc4d4875b1c22 0x27c49e83f3022a) (w 0x278403c8ce118f6 0x6dc1d789cd1446 0x254c3ca8a310aa2 0x31c405980a280f3)) (q (w 0x29e2ce8c6f19c2 0x27c4380855100f2 0x3e406980d680f3 0x17a403c40a98aa2) (w 0x17944a985ed0bde 0x28bc001c7a10006 0x24fc2d5813680f3 0xc0c74640ab9b62)))) (q (q (q (w 0x19d2069c70107b6 0x95437381ff0066 0x18bc26a800e8067 0x58407188270c66) (w 0xc0407683e3052a 0x2fbc30983431356 0x27442f2855f1b4a 0x6f40028a1f144e)) (q (w 0x17422840e38e02 0x35c1458d0103fa 0xc54189822d0a3e 0xd541a885d91056) (w 0x1d341ed80d306ce 0x34e3808343037a 0xcd4467814b118d 0xa2c18983548263))) (q (q (w 0x4c209bc7011dd6 0x4dc0198a170d32 0xeb46468807055a 0x840b082b5074a) (w 0x26ac1a1814f01a6 0x27441f4874d0af2 0x6f40028a1f144e 0x201a010c9f313c6)) (q (w 0xad41d68dc7092e 0xc041f1803102c2 0x27cc2f385eb0042 0x27441f481bd01c6) (w 0x278c0028a1f144e 0x2ac1a740219792 0xfa40108db117de 0x20ec5b980488043)))))))) (q (q (q (q (q (q (q (w 0x46c25d80cf0e42 0x35c622804b1a5e 0x3b44aa80fd1586 0x184c5e489ab0602) (w 0x15446d28ce1078e 0x6f42d383e90e9a 0xf8c02d40338e02 0x2f2417189ab0602)) (q (w 0x17940de803313e6 0x1450f8a2713a2 0xd3a025c021091e 0x24fc239809b0896) (w 0x842d3804b1b62 0xe00180790e9a 0x8664181af11fd 0x12e0f784cb16b1))) (q (q (w 0x12a202dc62f001d 0x180c3728079968a 0x18cc67d40ab888a 0x209c28f8b5e81a7) (w 0x157c0de89cd1446 0x7bc4a240e38006 0x1dc0de8021142a 0x292098caed13c2)) (q (w 0x28520a5c0ad0ae6 0x3112010c69f0042 0x64c2bb8d931c76 0x4b40e180ad0296) (w 0xe2463d8131074a 0x15442af81bd18e2 0x184c50e875712a6 0x1c042f28003145e)))) (q (q (q (w 0xc0406788768263 0x32ec50a89a90236 0x28c4098801306f2 0x28bc00186130f2a) (w 0x2da2098ca1d12a6 0x3334007810f0296 0x224c57681bd025a 0x137c058414b8e02)) (q (w 0x18f430e882709aa 0x1e54518814b0c2e 0x224c4f08aed0042 0xc2f28a1d0262) (w 0x157c0de89cd1446 0x864a98a2f0aa2 0x2c643387fb0525 0xefc6c7821102d1))) (q (q (w 0x29405080d30263 0x43c05686e90a72 0x184c0968c710386 0x254c51781bd0bca) (w 0x39a20a5c7010006 0x1fc405d818314f2 0x3f40ae8c7b01ae 0x38a0a9c155021e)) (q (w 0x4b40a98b810a46 0x28c403b8953037a 0xc4f0814b19ce 0x137c5ef84a681c7) (w 0x185c31e861d104e 0x1a746738a3101c6 0x288c00189e100ee 0x842af81bd139a))))) (q (q (q (q (w 0x195c216823a81c7 0x28544d485770d36 0x38c00983790b3a 0xc2f289530042) (w 0x2fcc50a40218aa2 0x1dc4a2898b03ce 0x38e1d781bd13c2 0x38c2ce84231975)) (q (w 0x38e0bd855102aa 0x219451882430841 0x5743fc87fb0f2a 0x288c4f080770d3a) (w 0x12a096c1bd139a 0x28542bb814b885a 0x287409680130b3a 0x17bc2f483af01c6))) (q (q (w 0xc2f285510042 0x1b8c04e4021945e 0x2a5c04ec65b0d52 0x10343f98a1515a6) (w 0x38e0de89e107fe 0x2b405780a10261 0x70c66688ff0dd2 0x197c0f789011246)) (q (w 0x4b63808aed17c2 0x285433f8833001d 0x11e43ab8aed025a 0x5c406b412d81c6) (w 0x2b40d280af0326 0x2bb40e188ff0dd2 0xa7400740af8a7e 0x3a6a098c6e30cfe)))) (q (q (q (w 0x12bc1d68d0107ca 0xb7c27b807118da 0x3a0a9c1ef037a 0x333405781c30426) (w 0x5a63808aed17c2 0x1a8429088751779 0x248c03881531a02 0x6f44e68a2302d2)) (q (w 0x38c3ca8a31091e 0x248a096ca1d025a 0x218c3dd81691852 0x1e54518812d09a2) (w 0x17ac2f389cd1446 0x287407185ed12a6 0xc517802113e2 0x134403740e38bca))) (q (q (w 0xfac75d8a311856 0x29e443287950dc6 0x1fc43fc8a1515a6 0x27841ff840d0fe6) (w 0x6f44e68a230bca 0x17b44a985eb0bce 0xe940c380ae825b 0x54c12589a91246)) (q (w 0x1e5451881ef031e 0x180a0a9ca23139a 0x1ba03cc44500f2 0x2b4c1c68ebb1856) (w 0x109c42f886114f2 0x1e447f84fb1b8e 0x17940a98a150dc6 0x28c45768be1037a)))))) (q (q (q (q (q (w 0x27342f385eb0f2a 0x4b42f689531446 0x28bc01089f101c6 0x2dc15d406f8006) (w 0x201c7468063006a 0x5746148c2b19b2 0x1f7c1f58ebb1936 0x218c6e38ad30f76)) (q (w 0x18742ec885f10c2 0x1e54518806f09a2 0x28bc4e68a230006 0x27c42f585e7037a) (w 0x2c22010c0e30042 0x2c644d48301043a 0x15443ca8a3101a6 0x10b40258a15036e))) (q (q (w 0x28bc0828953075e 0x33842bb80a9143a 0x15e44f885511bc6 0x8449e80030bca) (w 0x2aac02a89a880c7 0x134402087631246 0x242437f83d1178a 0x115c10688611172)) (q (w 0x28c4216803917ae 0x1e543718ec903ce 0x285432d8bf30d52 0xc2f289e1081a) (w 0x24f451789cd1446 0x17b44a9855f0042 0x2de45d7403980c6 0x2bb409e8be11546)))) (q (q (q (w 0x28bc01c8d3b0b52 0x17b44a98021127a 0xe63808a1d00c6 0x230423088670511) (w 0x1d434e8041166a 0x21fc08b40558a4e 0x21844318dc715a6 0x154268861d10be)) (q (w 0x15e419c812f1246 0x8449e89cd1446 0xe434e85ed12a6 0xc03187951462) (w 0xad45454055945e 0x26a41f183690062 0x17ac2f389cd00aa 0x1e5451880390d3a))) (q (q (w 0x156517800300c6 0x21243b38ad309a5 0xf8c5ab83691672 0x4bc4d48301043a) (w 0x1540df863f1246 0xc34e87951462 0x8449e8a2f139a 0xe403185ed12a6)) (q (w 0x235c17f856480ab 0xf6c10a82dd132a 0x195c34d89d30d12 0x3aac547842680df) (w 0x179c37b8c2b1b8e 0x92406b40b78bd6 0x2dc037861301ea 0x248c0df82df095e))))) (q (q (q (q (w 0x285409989a9025e 0x3c08086e900f2 0x2bb409e819d17c2 0x278457087951462) (w 0xc2f2857900aa 0x24f451789cd1446 0x18c2f689530042 0xdbc1ea40218072)) (q (w 0x1e8450f40398b56 0x18e0108055800a 0x70401cc1430071 0x30ac16c8d7680df) (w 0x243c26881d90f12 0x2db4529885110be 0x201a03cc21d07c6 0xd410c87d10486))) (q (q (w 0x7bc2c58cbf0d12 0x1e2201acc2b0d36 0x10242ec870b1212 0xd41698cd916c2) (w 0x92c1d683a71856 0xd634d81ef037a 0x1fec43282430511 0x3a205bc1bd0ff2)) (q (w 0x54469788c714f2 0x35c4d58cc716b2 0x3f40c78613085a 0x369415e859f19c2) (w 0x1d344f9893f0aa2 0x17945e487a10e02 0x38e03180030042 0x8407181050ebd)))) (q (q (q (w 0x369406982bc81c7 0x1794074c9f3142e 0x38c01087a10e02 0x1c043d080e881c7) (w 0x23dc0a582bc81d3 0x38c07487a113e6 0x18c01080030bca 0x1dc05b815c81c7)) (q (w 0x3a05bc1bd0d3a 0x249402e81870852 0x3a074c8e502ba 0x201c28e84fb0156) (w 0x3aec4c784d10c92 0x2b4c43288c107d6 0x3a43f987f90ff6 0x3274199814f171e))) (q (q (w 0x179405b89e3001a 0x17ac2f3874d080e 0x6f450b8a2713a2 0x2ae5e487a1127e) (w 0x289c49f803504cd 0x179c05587a113a2 0x1e451940358bd6 0x179c4f7879b1356)) (q (w 0x289c01a84370bd6 0x1bc4d540798f42 0x1e450b826718c6 0xd3a01ac0350f42) (w 0x38c2af80350f42 0xe001802100c6 0x1fd45cc402188de 0xc540a48ca2806b))))))) (q (q (q (q (q (q (w 0x28412080d71c22 0x3c05684db034a 0x1c0429f81870386 0xd601a8c2880c7) (w 0x140a78b8f00c5 0x13a031c6c90e9a 0x463a680050022 0xd44242822d026d)) (q (w 0x1fd41ff404f85da 0xc40e406f8826 0x1fc06b40038042 0x840018a2e80f3) (w 0x335c39982568007 0x194c58b83610aae 0x16943148af3027a 0x138c00c402183a6))) (q (q (w 0x138c0a188d102aa 0xc61740ab82aa 0x149c0dd84f8816f 0x2dc001858281c7) (w 0x4dc11683508007 0x1c042a880a681d3 0x45e63f80d6814f 0x278449187b31729)) (q (w 0xc05b8a2e825b 0x2de2038c2e8007 0x2cc5f089050145 0x2ce0538c710bee) (w 0x4ce21a806d138d 0x2ce3808c6f0165 0x52630485f9001d 0x248c3d9852717d9)))) (q (q (q (w 0x2a5c73f414b93c2 0x30020a8c8b91606 0xebc4e68a2300e6 0x54e49e89531376) (w 0x35343238993182d 0x2b4c43288c1040a 0x6f43f987f90ff6 0x3946884169875e)) (q (w 0xf4036852d060a 0x6f40b4816d02ba 0xc2bc8c01075e 0x54c4dd89cd1446) (w 0x282449e87b912a6 0x148c243415393c2 0x2d543258643055e 0x23045b68ac5081e))) (q (q (w 0x1fec5298a7910ca 0xf8c0de87f10ff2 0x22f4291864a82db 0x2ddc17988651372) (w 0xf8c0de8399081e 0x28bc576815882e3 0x2734511800302da 0x28244dd8c01037a)) (q (w 0x2bb4013415993c2 0x6f4001814b145e 0x5644d48a091376 0x271421680a4804f) (w 0x5f447f805d015a 0x2e3c0e181870972 0x17140a58a2f029e 0x6f4001802713e2))))) (q (q (q (q (w 0x26a43ad8a091376 0x24f43dc815302b2 0x46c5388a30804f 0x15442ce89610062) (w 0x7aa052c1bd075e 0x210c3f984ff113a 0x29f40a386470c96 0xc05289f11b56)) (q (w 0x26ec1d781bd1446 0x26a46398a2e814b 0x13bc47c40a5814a 0xac401e801f0fa2) (w 0x10540ab815d113e 0x1fcc27f81eb1a9a 0x51c323864b10c2 0xc05289f11b56))) (q (q (w 0xebc0de89cd1446 0x2cc517401f9376 0x26b201ec1730b3a 0x15b4325802509ae) (w 0x2a5c4608abb0ace 0x963f987fb15a6 0x7ec29287cd1ca1 0x19c1798829177a)) (q (w 0x187404c802502ba 0x19841d68aed0242 0xc41bf8a57056a 0x2734511800307c6) (w 0x1192052ca2f037a 0xf1426b85d904f2 0x15b4323864b181a 0x2194460828f07d6)))) (q (q (q (w 0x1fe43fd8ad3152e 0x1192059c1bd0fe6 0x33443384ef0bb2 0x191c325889f0a4a) (w 0x19c296815101ce 0x2cc0ab815d00be 0xc2bc8aed0132 0x123c0de89cd1446)) (q (w 0x1e5451880a5145e 0x26ec01e89f1145e 0x24f4013801f12a6 0x55a013c7b91412) (w 0x6c40a380070fe6 0x2a5c5cb8e12800f 0x5a4617403d95a6 0x5746738a31145e))) (q (q (w 0x288c00189e100ee 0x28240d88027139a 0x4e450e405f927a 0x31cc63889a91126) (w 0x9c6378013142a 0x28c44a9805f127a 0x31cc4d440a58f2a 0x28c405283af0062)) (q (w 0x24f450481b10f2a 0x17e517895300be 0x154407e8ced087d 0x138451840a58b3a) (w 0x39e32587950a3e 0x1fec43288c1145e 0x1dc679815d0ff2 0x2734511800313c2)))))) (q (q (q (q (q (w 0x182c0534139837a 0x24f45fe8139145e 0x17e02f80271412 0x152424c84911ce1) (w 0xeac3258a1d0e56 0x230404e83b30ace 0x2b4c54b814715ea 0x1fcc3f887fb142a)) (q (w 0xffc2068d350266 0x6c44e68a2313c2 0x101c00f409d945e 0x9c001809d17fa) (w 0x24f402f89f11412 0x2765c7800e803f 0x39a053c75b030e 0x1fe43fd88651182))) (q (q (w 0x288c4f083ff19e6 0x39e51781bd139a 0x61c057c17d015d 0x26a449180bf817e) (w 0x1e545188031006a 0xc940f3836c806b 0x2a5c2b3872f0a86 0x26a209cc00315a6)) (q (w 0x248c17980af030e 0x326c0ab88e51052 0x288c43087f3131e 0xe943ca8a31139a) (w 0x39c01a83a7075a 0xd60de8a2f0006 0x285435f86e30271 0x39c5178035007a)))) (q (q (q (w 0x7c4a98bfd0006 0x282449e805f13e2 0x1c04145401f804e 0xd638083be804f) (w 0xcea01ec70106e1 0x1c046c7405f8e02 0x4e63808eea81cf 0x6d20a5c70116f1)) (q (w 0x1c040e541538e02 0x34638080d082b3 0x2b0a0b4c70105f9 0x1c0421e417d8e02) (w 0x61e38084188307 0x11f20c4c70104e9 0x1c0414f418f8e02 0x28bc3d3801e8327))) (q (q (w 0x2a667080a8803f 0x8e2bc86130045 0x5a0cacdab0c95 0x18d42008a730e7a) (w 0xd7405440178b52 0x15e40aa8de30aa2 0x3b60db80ec8153 0x254c0cfc7951462)) (q (w 0x105c5fe81a5945e 0x34c0258a148357 0x28c42bb842d013e 0x2ff41d7879507de) (w 0x5546f1855112a6 0x28bc0048579003e 0x15e40aa8de31a1a 0x22843ad81430aa2))))) (q (q (q (q (w 0x6ac4d4801f150a 0x327a004ca09143a 0x232c45c85231d22 0x226c54b8ae70502) (w 0x333c219869903e6 0x2e7c22b404b847e 0x7fc1388675011e 0x13c1fe813904aa)) (q (w 0x13e371834d05de 0x191c321886109c1 0xebc6d58147032a 0x12c50a408f836e) (w 0x28744f089cd009e 0x28bc027ca3113e2 0x27345118a31011e 0x1e544f089f1036e))) (q (q (w 0x6ac4d4875b0286 0x2ff45048003003e 0x2651789530012 0x282204fc0311461) (w 0x28bc5fe8953033e 0x6561a681f8828f 0x2400f81471352 0x311428880a8833f)) (q (w 0x23c4f885a11142 0x288c4e680031462 0x28244a98bfd13c2 0x50c0cf80090eae) (w 0x1e5400f81471352 0x2651787a7145e 0x1c4437682550e45 0xd340c3822d026e)))) (q (q (q (w 0x67409e81730136 0x24420240a98eb6 0x24635f84290c06 0x353420a839516c1) (w 0x21843c68cb902fe 0x2b4c57a88cb0fda 0x3a9c41d88411086 0x24450a81ef0d36)) (q (w 0x2f8447f84d50152 0x6944d4875b171e 0x16a4001813d033a 0xebc50e801f0012) (w 0x273a054c953036e 0xa1401685330816 0x1d4c2d486350b2e 0x7c004809b02e6))) (q (q (w 0x51e5048bfd0152 0x51c0d280171351 0x7c0048bfd0152 0x52c5d740179412) (w 0x4f45c78aa317c2 0x2a669d87570b52 0x1e9c00f8009002e 0x4446f44009945e)) (q (w 0x3d404140179446 0x4040a0408382d6 0x7c00481d10106 0x2db40b081188107) (w 0x1d6c027411187c6 0x214454b81111352 0x73432588c11172 0x288c001804515da))))))))) (q (q (q (q (q (q (q (q (w 0x2ff451889e1143a 0x4f400485a113e2 0x5a027ca2f003e 0xda442486f7152e) (w 0x87418083e3162a 0x7c0018a310012 0x118415f40178d3a 0xf5c59988b908ce)) (q (w 0x1a7403a8527037e 0x5c09789a88233 0x4644918009003e 0x5e51780031446) (w 0x7c2d089f1009e 0x13e50e8bfd13c2 0x4be0048105003d 0x22e44288a970221))) (q (q (w 0x2bb40e6864b1182 0x2ac4d48a2f008a 0xc09789f10382 0x2784004801f1446) (w 0x4bc00b89f08157 0x2874518804f0156 0x28246738bfd13c2 0x55405c8082802f)) (q (w 0x2852027c9bb003e 0x5f43fe80a30122 0x40408280f513e2 0x13c09f89a91462) (w 0x16a400489bb143a 0x26ec3cf801f002e 0x5f456780a28107 0x16a4004810101ea)))) (q (q (q (w 0x7c0b9809b003e 0x12ec080817c8147 0x25c29f81cf1c52 0x346c50a89230d7e) (w 0x294c569885f07e2 0x8741228b151092 0x16a400483390602 0x2d62055c407003e)) (q (w 0x12d42a1842d0ad6 0x3d46f4817d19da 0x640488165142a 0x4044f88be111fe) (w 0x7040ce80a5171e 0x50c2d480090006 0x2ac4d4875b003e 0x5c04180a31462))) (q (q (w 0x37a200cca1d1412 0x7c2d480090b2e 0x5e1fc8019002e 0x59c6f4823704dd) (w 0x55405c89bb05f2 0x2400b82f1009e 0x10c7454019803e 0x104c0e28b1518ee)) (q (w 0x22dc433885114f2 0xe9c0e6864b1182 0x11404f8aed075a 0xc51883e3145e) (w 0xc0433b80091446 0x6544d489e10032 0x2824673801f002e 0x10b444f856c8033))))) (q (q (q (q (w 0x26a40f38ec91b92 0x285419f8bf30dc6 0x4144f880170006 0x62021c01f0012) (w 0x27c402189e1081a 0x28bc004801f020a 0x2bcc23f83c08033 0x5c004801f0042)) (q (w 0x2a400b40098032 0x1a004c01f0012 0x1940a84007875e 0x1fec54b811102ba) (w 0x192c46088b910a2 0x96200bc1bd1032 0x138200cc219018e 0x73c01c401f8fea))) (q (q (w 0xe61d782168043 0x26ac492802112a9 0x19d45cf8e988043 0x95437381ff04e2) (w 0x3054004404384fe 0x1efc3098184808b 0x474036883102e2 0x5b452b815d0236)) (q (w 0x7745198a2707c6 0x10dc4d58301037a 0x3674027c005143e 0x2fbc3d0834313c6) (w 0x1fac51540658d7a 0x5b400b837f02c2 0x27cc5198a2707c6 0x1543d08437037a)))) (q (q (q (w 0x4e40a780e8802f 0x144d583430086 0x5c3d086bd0e9a 0x11bc58680650af2) (w 0x7c0ae40179652 0x147c03b81bd19e6 0x1dc0de8bed003f 0x28cc036c9d100cb)) (q (w 0x2c3400b86870f42 0x278a00bcb2908de 0x2fbc3d08343009e 0x2744025404f87d2) (w 0x6f402a89f3142e 0x13c3d089e31466 0x12e594846f002e 0x7a027c7a10011))) (q (q (w 0x287c34e849313a2 0x1d3400280030d0e 0x242cf8551037a 0x24025804f13c6) (w 0x245e380450006 0x278c343806c803f 0x24022804b009e 0x103450c406d8006)) (q (w 0x7c03689e513ea 0x24022804b002e 0x13c6ce40178006 0x24fa00bc0170012) (w 0x243cd8017009e 0x52447b8030802f 0x1e8451980331356 0x169c33583c7037a)))))) (q (q (q (q (q (w 0x11d200fc74d0aa2 0x57406b805f00ba 0x9463f802d0b22 0x484309861d171e) (w 0xf8c52b86610236 0x1d344f98a33144e 0x1e840de85a70d92 0x9417189aa804b)) (q (w 0x1e846ce87a1003e 0xa1c1208d60803f 0x45424182090a32 0x2e3c0078b250052) (w 0x53c33580a51062 0x14009865d0f42 0x1b245da833319da 0x15442d387af0e9a))) (q (q (w 0x2cc4724029803e 0x1c4aa8063124a 0x123c4e889f31466 0x15e4343801f0b4e) (w 0xa43d080251356 0x1e8400180451b3a 0x245948009002e 0x1d82003c0090f36)) (q (w 0x16ac3a681e507d2 0x237c0cc8092802f 0x3b44aa401f86de 0x7c51989ab004b) (w 0x20c422481050f42 0x4f460a85ab000a 0xd143928b38803f 0x164c2ca861308ba)))) (q (q (q (w 0x159a014c21d0602 0x1a7454b80290a86 0x38ac4f989e31092 0x28cc4d583e3143e) (w 0x16ac3a680050f42 0x7c09e8c15002e 0x23c08c80208053 0x287c343843713c6)) (q (w 0x28cc3af8339000a 0x5c00f80290f42 0x5e3cd846f182a 0x7e00b86c906b5) (w 0x3922010c6c904b5 0x24944aa853f02b2 0x294c42f8d1b0072 0x287c519821d16da))) (q (q (w 0x5c36487a1000a 0x844d5801f182a 0x1e6c23780170f42 0xe0018009000e) (w 0x1e49181bb0259 0x260de83af0f45 0xc4ff8047145d 0x7e00e89f0802f)) (q (w 0x2b4c5268a7f1469 0x390a010c7f30fe2 0x230445b84ef1d1a 0x5745598d7b0cca) (w 0x48c0de861b0042 0x22c4010cba3023e 0x27845fe8a23139a 0x28bc00189ff127a))))) (q (q (q (q (w 0x2f3439a8eb28053 0xb3c1a882cd04ca 0x35c1fe822d0186 0xbbc087818d1dfa) (w 0x1f5c30580fd0cbe 0x352422c87968063 0x1474153849b01c2 0x195c00385810386)) (q (w 0x27340188a150d32 0x3f44ff89e108c6 0x36fa003c9a90fae 0xd43b8803187ee) (w 0x26a400382e70312 0x6f44ff84a30c36 0x1eca003ca2f1162 0x13c2019c05d09e2))) (q (q (w 0x1c4a94035854e 0x2ff450485c30052 0x5c0018a1d127a 0x5e26c8cf2800f) (w 0x5c30080b11155 0xb945248b35023e 0x6e4231801d0c36 0x5e0de80770d3a)) (q (w 0x11c50e80291162 0x27fc51189cd145e 0x24f400189e117fa 0x1e1fc80071412) (w 0x105a014c3df1ce5 0x22c400189ff0c36 0x2ecc02b4039945e 0x21843248de1140e)))) (q (q (q (w 0x20ec4218ad3117a 0x89c1f283df0ed2 0x28544588045875e 0x288c4e687d70026) (w 0x48c0798007091e 0x2ff44a980390012 0x28bc49e800313fe 0x262025ca2f103a)) (q (w 0xa4c06588270b8e 0x19246f08647140e 0x1fe445e886102ba 0x1da441d884315a6) (w 0x1e8c113812307ca 0x12c0bd8a23139a 0x1f5c0098a15003a 0x2ff40de856f000e))) (q (q (w 0xc4ff8a2f127a 0x3aa4333404f8072 0xc7437c86791c82 0x152c1858ddd0af6) (w 0x29e44608647104e 0x1fc43fd8a45149a 0x57429085250fe6 0x6f432b801d1a02)) (q (w 0xbec66f4057875a 0x15c28e892300c7 0x4c50a80391a02 0x3f402781bd000e) (w 0x12c4e68a2302f6 0x28bc0238a1d0fae 0x24f45fe800313fe 0x2b1416a809880af))))))) (q (q (q (q (q (q (w 0x378432388270b8e 0x293453c88c108d6 0x27343f887fb180a 0x6f400e817b1446) (w 0x3a3437c85bc80db 0x19c5c987bf1052 0x248c29f806280cf 0x1b40ab812300ce)) (q (w 0x6f42b7800700ae 0x13c1d383ad0072 0x12c4e68a2301fa 0x28bc0238a1d0fae) (w 0x24f45fe800313fe 0x54c662803080af 0x14fc0878cdf1dfa 0x24041de8923121e))) (q (q (w 0x15c19681ef0d36 0x26a402783a501fa 0x101c51189cd0946 0x4c50a8a1d0096) (w 0x6f42b780070fae 0x28bc023893d17fa 0x22c401c800313fe 0x1e517881d145e)) (q (w 0xc658e851500a5 0xe6231869d1669 0x1f5a023c69d17a9 0x254c025ca2f020a) (w 0x28c45fe800301da 0x39146a6404f800e 0xdac13640538c36 0x1d64178823506ae)))) (q (q (q (w 0x3e406d4057869a 0x25406f80bb00c7 0xb44491851d0392 0x22dc20880410c92) (w 0x28c430d8e4310be 0x8cc031406793c2 0x287403383db06a2 0x744f8813b00ae)) (q (w 0x27fc5fe81b7075e 0x13c4d4834d0006 0x4144f84057800e 0xc0254067803a) (w 0x15c025c953000e 0x1d4293803880af 0x177c1e9808c8073 0x2ec0d481a117e2))) (q (q (w 0x72407c8109139e 0x7b466c896c80db 0x15340958ec10f82 0x28d403ac21f0e5e) (w 0x288c5268bd50442 0x13c30d800702aa 0x14c1ef869d036e 0x27fc4f08057075e)) (q (w 0x20e5188bfd0006 0x264c5d981e90985 0x6dc42f88b7084e 0x10455083a0811b) (w 0x2b4c39483228083 0x108447388610572 0x264c5d981e9104a 0x29e41d781b70c36))))) (q (q (q (q (w 0x5ec036408f811a 0x35341ed801d13e2 0x20c04788c110ce 0x4ec4e68a23011a) (w 0x104491804f1352 0x186c4f08057075e 0x1c5188bfd13fe 0x35a036c0030c76)) (q (w 0x196c41982290962 0x22403e86e31d92 0xf6c018806d007e 0x23c46088671a9a) (w 0x1d6402089230392 0x4ec0468083143a 0xebc00e89f1145e 0x186c0038a23139a))) (q (q (w 0x278402789a91462 0x15c31d800313fe 0xff43d2403197fa 0xc6018804a807f) (w 0x11201cc1bf0071 0x285407c810903ea 0x6dc00e89f10026 0x28c430d8a23139a)) (q (w 0xc4247800313fe 0x254a018c00717fa 0xc4ff803100ce 0x105c5178795000e) (w 0xc60f6839c800f 0x2ddc0eb81230051 0xc06e80068053 0x11660a80068083)))) (q (q (q (w 0x9c401f82c5026d 0x22c03c403f85f6 0xc846ce403f807e 0x1043d080451356) (w 0x12e0038bc9000e 0x24940e180fd007d 0x3543a880e30236 0x844aa861b037a)) (q (w 0x3541e389e308c6 0x367450f8a2713a2 0x1141f480050006 0x1043d687a10f36) (w 0x1c02583430e9e 0x1a010c0071792 0x154003403f8f42 0xebc20d80648097))) (q (q (w 0x293c5314017802e 0x32a2027c41d083e 0x15636986d5154a 0x1a7430d804f002e) (w 0x13e01f8d9c802f 0x12c0228017000e 0x35a00bc0410042 0x15e29f8d7d12be)) (q (w 0x15bc20d80310051 0x186c0de83af0012 0x117442a85288013 0x90c02b86491bc2) (w 0xef449288ab1182 0x7bc34d86831202 0x1b240098a1701fa 0xfc4f1800d12aa)))))) (q (q (q (q (q (w 0x12c01080070012 0x10430d81bd002e 0x1a6c6844009808a 0x4c45189c9148a) (w 0x22014c9c1083e 0x104010802908aa 0x13c00380170096 0x743af4009800e)) (q (w 0x240208007002f 0x863af80068013 0x26004803f1465 0x26004879b000d) (w 0x26ac012c1050049 0x245e4893f0806 0x11400387a107d2 0x24fa014c0070ebe))) (q (q (w 0x2d2a018c009007e 0x2934023801500ea 0x6dc029808d07be 0x14062894710d6) (w 0x101c2478437000e 0x15401c862108c6 0x241c3861b0d3a 0x2f0403140158006)) (q (w 0x541b787a1124a 0x186c01c80070b6a 0xa40258003070e 0x1c3af8031008a) (w 0x545e48006802b 0x24fc0128a32802b 0x260048045007e 0x278c4d586c91101)))) (q (q (q (w 0x1c0188009007e 0x84003879b002a 0xe1c00e800708de 0x6c412840038006) (w 0xbcc3ff4007886e 0x176414d882a8013 0x560db89931766 0x328a010cc8303c5)) (q (w 0x320c09840258272 0xc605d80d68053 0x27201cc63300b5 0x71c2d4813d033a) (w 0x108201fc65b0eae 0x42a020c01506ca 0xd1c68340458006 0x1341fd40478006))) (q (q (w 0xbbc17c826904e2 0x26f4001825f0406 0x1362ba877c8097 0x122408980ff01ad) (w 0xcbc5f9404f8006 0xc37187570042 0xc00583e68043 0x3c27a82bc80a7)) (q (w 0x112468680d3032e 0xb4408d8b8f1062 0x3394429851d1be6 0x278c03b869d0926) (w 0x1d34029821d0aa2 0x6f40028a1f0b3e 0x28bc6ce8045127e 0x99c4de801307c6))))) (q (q (q (q (w 0x440c1400f945e 0x26ac18682470226 0x1d340298507001e 0x3e0018a2f0b3e) (w 0x378c008c74d00a5 0x1562bc8045127a 0x1344a983a500e5 0x8945e6873b008e)) (q (w 0x288c4dd86e305de 0x4c1f684370406 0x167c00840478006 0x1e540238a308023) (w 0x15402780111352 0x207400787a9001e 0x1c72008c00f0022 0xa82023c00f008a))) (q (q (w 0x264c020404d8006 0x230412180191766 0x2bd453c8bb110ca 0x1fc43fb87f90ff6) (w 0x254c0ae80198d3a 0x845188a1d009a 0x2734511800f0f2a 0x26ec0de801100ee)) (q (w 0x207400989e1008e 0x4600787a1001e 0x3e00880b7001d 0x3fc173818f139d) (w 0xbbc089803d0632 0x128c4d482990582 0x2872008c0030406 0xc101801117e6)))) (q (q (q (w 0x27fc022893d103a 0x26ec6008a2f001e 0xcdc3e386648023 0x1dc4e68a230c36) (w 0x1344a988b1037a 0x11449e801313c2 0x26ec517800f13fe 0x2dc517881d0022)) (q (w 0x8cc1fd4011945e 0x1d3c18682c10326 0xc13d800b0406 0x287c25182668043) (w 0x26ac0258d9d000a 0x24fc00780dd0042 0xaa010c011008a 0x46c1b981370ae6))) (q (q (w 0x16423180771492 0x8400986bd13c6 0x91c3a7861b037a 0x3c06e84a31356) (w 0x24fc6ce8005143e 0xc00889bd008a 0x4e3cd8010801f 0x4c51987af001d)) (q (w 0x1e84008400f8022 0x128c4cf400f801e 0x302a008c9df13ba 0x294c0754013816a) (w 0xc1ba893c8043 0xeec28e80ee8057 0xe1407b80d9126a 0xb9c0c7826901ae)))))))) (w 0x10b401e8319006e 0x1b8c5e6822506ee 0xc1778203001e 0xae001802b05d2)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,2040039),(3,1062190941012775673265891024921),(4,10441154413533260341252),(5,136901613223976),(6,138555176984648),(7,1876181),(8,4665508866430490215450297879765017),(9,2576098774456442327750068270211094),(10,8215247437653889348809568935223325),(11,16711843927),(12,3133427581450308660646952202471494805883166728),(13,100609676443681),(14,712789),(15,16644735063),(16,1022569908321378652671854321702),(17,968382781804240968),(18,968374537145385126),(19,12483674284),(20,76473081517829874771263645),(21,9150616438205281796120),(22,1108007568621101203),(24,80274080784516),(25,74961444497329386017726473),(26,9150566931600166232104),(28,14967038156),(30,139100905914420),(31,1040457422434017433),(33,5152306513027436895630176055304232),(34,1745049),(36,8560081975006121230376),(38,1745053),(39,118211795673128),(41,1121531562515169320),(44,1121523865061089332),(45,122609976590540),(47,981902929958609095),(55,614078708174885326958870396953),(57,21103644608685959512247600497935228953),(61,38386973855493774786355225),(63,79723788034088),(66,76473339781261803480842292),(67,110510717607976),(74,84122371432488),(76,9150566955790159380496),(77,110511187370024),(80,936844940499099788),(83,65289927277976610376171665),(84,1117019715610943641),(87,626472621212246329839670501521),(95,76473708644070288323223697),(100,626473529050412767719657644182),(103,15237582613718174720022),(104,1107994922022281268),(106,16913187028),(107,9798992004),(110,16711860310),(113,436900845800595473),(115,9335115471767049961629),(119,3579051200253008551965),(120,127008962437172),(123,10268860468),(125,10537295924),(127,14295392308),(129,10537345076),(131,10268745780),(134,10537181236),(137,14295277620),(139,8191327264457543008388),(147,614083246664772770601980952628),(148,70126147069782688925884552),(153,3579051196402100281349),(154,824242854582845526),(155,9076626847213527859350),(156,12819292332),(160,1117010915356762244),(162,7932928714642998607924),(175,846777896961876020),(176,38387195238936259928244256),(180,609133602755144512689227243670),(185,15638011944),(187,1139540462862303411),(188,549711270762787296477539614862),(190,968384434159108228),(192,8560118007649551155240),(196,12483698728),(197,7674638254518985408648),(199,574460400068223070638363279400),(200,95042366040471626455577920363799373042387783174586393),(201,4990047223805073543605530114949160),(205,118761685901447),(211,3394583743570578186262),(217,314466089639638480372145266710),(227,125909249663177),(235,29319919527907518755242016),(236,1720444882952609847),(237,12986944723789791100945),(239,7140250064340820585500926894383129),(240,314466089565865017625304031261),(245,6896712543703496560643748416192537),(248,11843381705806361255968),(251,1121500773102043188),(256,90718635196456),(257,125905154768936),(259,125905692565556),(261,125905155432500),(263,1026915284114505769),(269,46525130010742826557783018533422366745),(274,1062975419294580776),(277,846777896962129972),(278,100617059360808),(279,96218475716648),(280,9076766462650870865972),(281,100616522227752),(284,968374537145409671),(288,1035923583015108649),(291,136901614297140),(295,12416491572),(296,71282427402458384919758670520266235929),(308,8560118009300832780328),(309,9150449853405433364521),(311,8560118009300832550952),(317,136904835899432),(318,7748194937404919070959372553519132),(332,101717106917416),(334,1139540462795194525),(337,101717107744820),(347,812120101421570639296444309529),(351,126034427818946618085416966),(352,1031427681042202664),(357,9335160511064878801074),(365,1139536613296603300),(371,11879702568),(372,16911859736),(375,15638241320),(377,14647012062339038109700),(381,11879456808),(390,12282388532),(391,846779546632224820),(395,103916399468596),(408,103916265316404),(410,13134568225872584286281),(411,8052730660229118212312928069328921),(419,139100905775156),(420,1139511322648936488),(421,846777897297674292),(424,855785096552431766),(425,8560118002702353473576),(431,2080894),(434,14905446628856040898589),(438,614089594669226572198767567012),(441,9076626847213594787892),(445,127008962355252),(446,16711860436),(447,4685909893919564873760),(449,1117010918040322100),(451,1753174),(453,8449437548707335872564),(455,1396149423549374502),(461,8560320694376492990597),(465,16711860309),(475,9076766458802043297844),(481,1000349247404609903721594560550),(483,1121513418693992488),(485,574473397053909695618211938356),(486,8560320698774203703348),(487,12953264180),(491,12986944727637813633041),(492,19647332212727234408218646),(496,1000352269719158940293994381341),(500,16712015912),(508,2031841),(511,10331293683938851291161),(525,172881056634404904272801227475779668123673),(533,41210449345230767934855319466225475625),(536,16711942240),(539,67),(547,16710533144),(553,1835104),(557,1026937276964839556),(559,105558955434048),(571,3992318007127934411533372769555606571399544898),(580,968374534258720808),(586,8412152194057900466201),(590,76473007492139706985095220),(591,1002816060207492161224199684100),(593,38387195238940657437827097),(597,1480779323962796200058800211902473),(609,15053020595190753755202),(630,1139535514053419196),(632,981871040161447976),(660,262470492148165809933201719312),(695,423386195876323347),(704,9500909264435399924634438776051276005724219768857),(712,999917878962077846),(748,122408425186410819356295234),(770,1540300897656692758),(775,5132068671078403787905528015323292),(801,12987079838376689000521),(816,38386973864503724162400288),(821,9076770979996205965513),(835,107),(894,1648378493358686254),(943,16711843924),(984,1135043460573167743),(988,2031809),(989,3449113),(991,1823994134176776196),(997,1751958533056086060),(1003,139104865665236),(1011,25994340200031293565616132),(1013,123622995561076170835623961),(1020,3514649),(1021,3547417),(1027,262470492037476332793191841836),(1044,1783483730447679532),(1045,14942340130748496445506),(1051,11252991316006586122306),(1064,3547447),(1065,18740379517029239962648584),(1075,3547457),(1087,3449161),(1093,10330424401798990340103),(1100,29319587378409656904007692),(1118,3514721),(1125,3481957),(1143,12986944723789791436832),(1171,40877614983828106289944744062851145801),(1172,38387453493357689371549721),(1222,262470492295739760873408970758),(1223,11806488200064071442464),(1239,38386973832963681350451225),(1244,119688342092277903713206338),(1250,3394583752916427022344),(1251,3579051193653321211912),(1271,1121522215726538905),(1314,3416421),(1321,3383607),(1322,2547993),(1330,13023973324872827199510),(1331,12655038443398636167190),(1340,3383679),(1355,3416405),(1369,1002816059322052936641384955910),(1374,16711680064),(1378,1720444883154198590),(1381,70126110225840184923570312),(1382,1139540462862303419),(1396,9076770979996205916295),(1398,139102919516317),(1402,3383655),(1406,38386973864499874327928857),(1409,13023815693936053395461),(1414,16711745608),(1418,11437553318590417354790),(1440,3449129),(1444,1135032463845400645),(1450,11806488200064608370720),(1453,38387896215219308503482400),(1479,1108005919353659542),(1481,1787965337157812228),(1494,1396149973036507155),(1497,12987079838376621506589),(1502,14610298737421724516418),(1508,2039934),(1510,1139538264443338916),(1516,3481929),(1520,136354073288905),(1523,229254349103172),(1527,1121523864994226360),(1529,139103724937380),(1530,14508622639546173476773896),(1531,864776896871931929),(1534,2031680),(1536,2031742),(1539,983009019209995691255138557970),(1542,12987079838376621940768),(1546,2039872),(1548,89464347903039054343880729),(1551,1720444884026351671),(1558,9335083938325132976273),(1560,9335092958719869878472),(1563,2924825),(1565,1860056471401119795),(1586,116558702772359),(1590,292768063391211537),(1591,1139528917520589001),(1592,136354408882380),(1595,14094708658021262041135),(1597,136353871487108),(1599,999917878962102407),(1608,200118431744049),(1612,1139536614974365860),(1614,1121522215726686392),(1617,968378385771675814),(1625,115465402853049207104331808),(1632,4706083592785844862203511947985028),(1642,9334908288592877338781),(1644,14905446628855839596585),(1646,314473645684265489936201023517),(1647,74961075566961964667256977),(1649,16711598134),(1650,2109610781212689651809977171755033),(1655,3579051193653321211926),(1658,1531277205324726301),(1659,2398355985746635202568),(1677,96718751479049957876768785),(1688,14314894102872073764880),(1692,1130525566757953671),(1696,11437553318590417354774),(1697,41407996965785061592080406),(1742,16913473632),(1743,107598235323386772274618404),(1750,9261373532570748764310),(1763,123314344747336099095494722),(1776,1585320401457225760),(1785,1135017066924613713),(1808,1648378493358686257),(1817,116561924391109),(1825,124826276812127629019258942),(1832,11806353092076257017881),(1839,8215069155850231684807248299835396),(1899,15385039471619370270793),(1918,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2713900 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xf8201bc00305d1 0x40a020c1b7002a 0x2b3401340478006 0xdec38283310097) (w 0x3c618808517e6 0x5f202ac0030dc6 0x11340a0859501ee 0x326416d87350e82)) (q (w 0x1f9a02bc0030b52 0x94c184806100d2 0xf645298b41162a 0x346c16f885f10c6) (w 0x93c02b40619246 0x10bc5f340638006 0xf84020882b1172 0xf8c0db837f0bda))) (q (q (w 0x19415f886080cb 0x41c07b80d70076 0x6dc0b080030bda 0xf8c511804712a6) (w 0xee4f0800f13e2 0x28c40318055143a 0xac21b80371352 0x1543ca82e880ab)) (q (w 0xf402540558006 0x724030404b8e0a 0x2874093821d035a 0xfc0f3820b07c6) (w 0xba43ca80571462 0xec518403f8006 0xdec025403b8f2a 0xec50e8c31010a)))) (q (q (q (w 0x26a401f80370dc6 0xac21b800f00aa 0xae49e89ff0006 0xac49e83cf1375) (w 0x3c00f402b8006 0x62a015c02b0077 0x32cc710403f8102 0xf0c1c98c1f043a)) (q (w 0x1a1c5aa840f19b2 0x12e47681bd07c6 0x38ca02acc0d0435 0x8943a084ed06da) (w 0x27fc3718347179a 0x80c177801d145e 0x15e001800f13e2 0x9f201fcbe1007d))) (q (q (w 0xb6467b861314f2 0x1bc03b8d390fe2 0xfc4f085c507fe 0x248c15682eb017a) (w 0x81c06b8c6d01ce 0x5dc1f1822b021a 0x3ec518829d0efa 0x27fc3ca86e3068e)) (q (w 0x18ec2f2801d145e 0x288c00789f102aa 0xfe00181bd02f6 0x17c06087190a35) (w 0x248c61680af19be 0xf8c323861318da 0x2f840de87951462 0xc1a386e3053a))))) (q (q (q (q (w 0x222c24f83c280bf 0x219c42887fb16aa 0x87402f88c11606 0x288c4f88029143a) (w 0x1e545188347037a 0x12a014c003001e 0x1fe45298a7910ca 0x23bc02a85d90fe2)) (q (w 0x12e0de86470c86 0x9340ec82b71371 0x127c1e18cd91726 0x21fc5aa8bad1116) (w 0x219c42887fb14f2 0x230445b88bb1606 0xf8c01489e10096 0x27fc3ca80fb1462))) (q (q (w 0x9ac01f801d145e 0x3c4f88407037a 0x10dc4d480571446 0x2ff4001802b02aa) (w 0x32643a0836c8053 0x80c517803f8dc6 0xc35f807b13fe 0x5bc03580088097)) (q (w 0x33bc0f0839101ca 0x137426b8899138e 0x191c325861d0a52 0x31b40d8837f0bda) (w 0x2eb472f400987c6 0x219c42887fb07c2 0x12c00488c11606 0xf8c0d88a23091e)))) (q (q (q (w 0x2600789f10bda 0x20a417981a71a81 0xec41d48b5518ee 0x1cc432884f121a) (w 0x244f0813304a2 0x3c4f885ed1446 0x26a45fe8c010362 0xac0148953086e)) (q (w 0xa600184468013 0x66c02d402b8012 0x71c1e680d718fe 0x3c3af404b8006) (w 0x46c6a184bc80af 0xe6c33a8b8f0e36 0x19ac06b820b089a 0xc025874115d2))) (q (q (w 0x25543098afc8097 0xf8c02580fb005a 0x2c5198a1f043a 0x1e842d3879b037a) (w 0x37460a874d193a 0x1af40028057003a 0xac0048ce30006 0x201c10a838e805b)) (q (w 0xb4463b829104d2 0x29e44328e51081e 0x1fac3f887f914a6 0xf8c0de85eb1b8e) (w 0xc18b830e8097 0x63c08680d680b7 0x80c07d805b0312 0xe941e5405b8006)))))) (q (q (q (q (q (w 0x3402d895500e6 0x14c3d08bc9144e 0x3c35e82030016 0x15c00e80dd0e9a) (w 0x29541e140538006 0x17ac6e3882b0fd6 0x4844c689c5037a 0x5844298ce5023a)) (q (w 0x287c513821d0d3a 0xf8c0de837f00ee 0x2f2458680050f42 0x1ebc55e805300ae) (w 0xac21b802d19c6 0x23bc02a40098012 0x21943dd88bd0057 0x3da016c1bd10c6))) (q (q (w 0xc07f40538006 0x16e001810680ab 0x93a02fc0030225 0xc1da40618006) (w 0x196001830c80c7 0x82a033c003040d 0xc19840698006 0x1b6001834680d7)) (q (w 0x7da039c0030695 0xc01e40758006 0x1e60018372807b 0x3ea03dc0030705) (w 0xc24a407d8006 0x20e001815e8103 0x3c2042c0030715 0xc0a240898006)))) (q (q (q (w 0x23600180d08117 0xa8a02cc00300b1 0xc123408f8006 0x24e001810c8123) (w 0x80a005c0030015 0xc100409d8006 0x6e001801a813f 0xeda051c0030531)) (q (w 0xc16040a58006 0x2be00183488157 0x1222058c0030301 0xc24e40b38006) (w 0xe0018230816b 0x82004c00908a5 0x1eb41fc4021843a 0x35a004c009016f))) (q (q (w 0xe8c3eb40b98126 0x14c06b40bd81aa 0x30e11681928183 0xbbc5e6803d0e6a) (w 0x274032800f13e6 0x31600480ab0146 0x28bc17780c30079 0x2ac051809d00ca)) (q (w 0x53c03a40c38012 0x8b40218027072e 0x9ec64e81930f36 0x194007875b0186) (w 0x2ac051809d0112 0x3c06280bd0012 0x1cc03381368087 0x23c09a80a5007a))))) (q (q (q (q (w 0x243ad857900b6 0x22dc0f5864a813b 0x902055c7f1112a 0x2fc39182c918ca) (w 0xb4416f89230a7e 0x10c0048089001e 0xfa05ec6bf0dc6 0x3354013403f8d7e)) (q (w 0x19403e80d70472 0xb2c064860e804f 0x12dc094866d18e2 0x9c35f86e3001e) (w 0x1d6c032835500d6 0x19c0348139029e 0x9e29f8009007e 0x90417582c90e45))) (q (q (w 0x248c29f802708f6 0x10c044805d00e2 0x19c01286bf0dc6 0x2fd40048065007e) (w 0x19c0128215017a 0x10c032803f03ce 0x27449e80090036 0x2b405080e6804b)) (q (w 0x70c05a85390c1a 0x240a786e3014e 0x254c00c83fe804f 0x24f44f08077139a) (w 0xb7c01389228033 0x1ba013c04305a2 0xfe02180090036 0x306441087f907fd)))) (q (q (q (w 0xfc1ed8ca3042a 0x171434e8019004e 0x194007802513c2 0x2874343801b0086) (w 0x24f450480090112 0xfe46008a2f013a 0x319404281388033 0x9044f78009001e)) (q (w 0x53c03a808b00f2 0x2443ad80430112 0xe1c0048019004b 0x7402b803b0033) (w 0x1ec4ff40198032 0x6400483391376 0x9400fc00f003e 0x117c00c89b30012))) (q (q (w 0x1ebc00c800f1362 0x167408b4009803e 0x5d4278400f80be 0x53405d807f0346) (w 0x11449e40198386 0xe4007401f93e2 0x3e5178c6f00aa 0x2acc0ad800105e5)) (q (w 0x31dc1b284ab1052 0xa4442887fb175a 0xf8c20783a916aa 0x31dc003884e8003) (w 0x4460801506ca 0xf8c0de840f16aa 0x4003890c8003 0x2784511804d12a6))))))) (q (q (q (q (q (q (w 0x1344a94001801e 0x44328007002b 0x26a4511800f13c2 0x2400f8081086e) (w 0x28244dd89ff13e2 0x15404180d68003 0x15402f80d6800f 0x24f4040804e801f)) (q (w 0x2400089f1008a 0x8cc01e80068003 0x2bc09c8351045a 0x27fa003c0a300ca) (w 0x2b2a000ca090002 0x26c029805b02fa 0x9600485a902e6 0xc2013c43317cd))) (q (q (w 0x14fc06f842b00a6 0xb4449181c9012e 0x26a41f184131a36 0x30ea018c13d0b52) (w 0x8458a845d0046 0x874018885f14a6 0x26a41f180a9143a 0x24f4012848f1412)) (q (w 0x11c4a940218abe 0x2a450e4023836e 0x157c01280210d36 0x282449e8023142a) (w 0x11c49e40218012 0xc601388b8804b 0x38405d802f0181 0xbec0e4809501be)))) (q (q (q (w 0x192c1eb851d1246 0x944a985ed0062 0x8c004893d142a 0x1c9c76b4023927a) (w 0xbe5ad86471172 0x102013c5ed004d 0x254c01388611172 0x26a45118437004a)) (q (w 0x27840048023142a 0x8650480010042 0x8e004817d1981 0x5dc3748c7102d1) (w 0x39a013c7390e8a 0x62402482ab045e 0x116c374877d0ee2 0x5f406b8023096e))) (q (q (w 0x1b40b980610126 0x2bb45f08009010e 0x3340ad402380fa 0x217c3f886490826) (w 0x6f41f180cf14ca 0xb9c117826e8063 0x12dc22d86e901ce 0x20c058817d01ae)) (q (w 0xc408d80270046 0x2bb4043809917c2 0x5cc4d4855f00fa 0x28bc03685e513c2) (w 0x1ccc6d640398012 0x12dc22d86e90efa 0x9c011808302fa 0x1f4043806d02e6))))) (q (q (q (q (w 0x8e0048aed17c2 0x184c011809318f5 0x157c2f28a2f0072 0xf8c330402793c2) (w 0x183422d4039837a 0x31ec0be8023096e 0x2f8403e808702e6 0x1ec4049800915da)) (q (w 0x157c01380390c26 0x8e4f089a91412 0x2bb407180351245 0xcd437e402780fa) (w 0x291453c8277183e 0xa443f987f100c6 0x104c20787eb1922 0x371c42c88e311da))) (q (q (w 0x9c30e85d9005a 0x285451185eb145e 0x240bd81bd07c6 0x2bb401989c4804f) (w 0x6f421b8027145e 0x2854219848f1352 0x8e50480230012 0x201c3df8b0303b5)) (q (w 0x17b40de83a906ca 0x6f40c881e0804f 0x33ba016c3e315fa 0x9c40381210872) (w 0x77a013c3b10752 0x219454b87bb117a 0x34c2019c86110c6 0x104c63b87cb004e)))) (q (q (q (w 0xb41d483b10066 0x2ac5298a79175a 0x254c2f68afd0c3a 0x2040de837f0046) (w 0x285450483e30042 0x10dc00089a91446 0x35a010c9bb0012 0x8e059805300b6)) (q (w 0xa0c0b1855702f1 0x83c2c8859900a2 0x16c046807301ae 0x2940458053007a) (w 0x9e004875b011e 0x1982011c0231279 0x50c01b80270c26 0x17b43ad800307b6))) (q (q (w 0x24f4011802512a6 0x28ba001c9bb0036 0x53c1aa8139015e 0x282400180810146) (w 0x401080650eb6 0x2e2000c9ff0012 0x1ea4000400380fa 0x1a6423b4001945e)) (q (w 0x35c04f83528037 0x2450b40198032 0x1fac61b8d9e8043 0x12c6e3802383ce) (w 0x289c32b869902c2 0xdfc01789bd143e 0x26f2012c021086e 0x27cc006802507c6)))))) (q (q (q (q (q (w 0x41f4800b000a 0x940de89bc804b 0x2c3a6876117de 0x96000803707d2) (w 0x26aa001c0b30005 0x1d82012c003004a 0xfa4005874d001a 0x1a64011804a801b)) (q (w 0x287c51384c30cae 0xaa011c9bd0bd6 0x289c5f387f31172 0x10dc010800d0866) (w 0xfa45f7803713e6 0x8400680230016 0x185c30e8bef13e6 0x2c01b8437004a))) (q (q (w 0x36000800507d2 0x6ec48c807d0031 0x344d54019837a 0xc01286130032) (w 0x41f4800b006e 0xc06e80008007 0x22e45d9801a8007 0x148c57a8bd91196)) (q (w 0x3bc44a889b152e 0x287c4aa8bf719ea 0x2d2450b89e313a2 0x1401b875f182a) (w 0x2fbc3b085a70012 0x41f4800b0e9a 0x367400080dd0006 0xe00087a10002)))) (q (q (q (w 0xe00187af0001 0xc0048081006d 0x2001c0010f42 0x7a000c0030862) (w 0x20da001c001003a 0xb846f086050a02 0xacc5328a670c92 0x6f40d980310522)) (q (w 0x26ec4d7892907c6 0x49421b861b1446 0x1f5a006c0010006 0x3bf40008579000e) (w 0x42bc87d700be 0x1e0068a2f1352 0x128c50f400d8052 0x3400cc7a1137a))) (q (q (w 0x3600380050002 0x3c119807f04dd 0x1a642c08df305f6 0x6f41e3865713c6) (w 0x285c4d589d1143e 0x2c002861b137a 0x43d0800907d2 0xdf4003800d0052)) (q (w 0x1e00380010af2 0x6f46f08c071779 0xec420d81d68017 0x360de861b05b2) (w 0x3e1f283df1051 0x2a00dc76719b9 0x29e43dd88bd158a 0x217c431886503e2))))) (q (q (q (w 0x15bc00d8829131e 0x3c00681bd0c36 0x273430d8337001a 0x26ec00080151446) (w 0x744f880070006 0x2e01480038002 0x16467180050031 0x42006c5b10d92)) (q (w 0x186c19c81250026 0x1fc2007c1bd0002 0x249c0ae83db1c86 0x1943a7809100ee) (w 0x285c50f89ab13c6 0x240de80050c36 0x2c006800f0f42 0xc00280070002))) (q (w 0x2002c003157a 0x60028003002e 0x114c00087af0f72 0xe6008001816e) (w 0xc3cd800106bd 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h15 h28 h44 h58 h59 h62 h64 h74 h79 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R Z4131 u62 62),Z923,Z923⟩,(R u79 Z1598 79),Z2368⟩,⟨⟨Z174,Z3656,Z174,Z174⟩,(R u85 Z1061 85),Z1809,(R Z2616 u59 59)⟩,⟨⟨(R u74 Z496 74),Z3871,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u57 Z1239 57),(R u37 Z1961 37),(R u120 Z2837 120)⟩,⟨⟨(R Z697 u10 10),Z4024,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1440,(R (R Z2195 u44 44) u59 59),Z3231⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3514,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z953,Z4153,Z953,Z953⟩,(R u37 (R u1 Z1677 1) 37),Z2399⟩,⟨⟨(R Z271 u5 5),Z3716,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1105 85),(R Z1840 u44 44),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z520,Z3913,Z520,Z520⟩,(R (R Z1310 u28 28) u58 58),Z2020,(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u79 Z771 79),Z4054,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u85 Z1493 85),Z2253,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R u1 Z92 1),(R u1 Z92 1)⟩,Z985,Z1737,Z2444⟩,⟨⟨(R u79 Z335 79),Z3764,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1158 85),(R u37 Z1879 37),(R u120 Z2686 120)⟩,⟨⟨Z547,Z3942,Z547,Z547⟩,(R (R Z1364 u28 28) u59 59),(R u120 Z2057 120),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z804 79),Z4079,(R u79 Z804 79),(R u79 Z804 79)⟩,Z1537,Z2272,Z3326⟩⟩,⟨⟨⟨Z147,Z3615,Z147,Z147⟩,Z1024,Z1771,Z2551⟩,⟨⟨Z405,Z3813,Z405,Z405⟩,(R Z1205 u56 56),(R u37 Z1911 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u74 Z603 74),Z3996,(R u74 Z603 74),(R u74 Z603 74)⟩,Z1423,Z2122,(R Z3102 u122 122)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4111 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1558,(R u101 Z2320 101),Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,(R Z4138 u60 60),Z928,Z928⟩,Z1608,Z2373⟩,⟨⟨Z178,Z3663,Z178,Z178⟩,(R u85 Z1069 85),Z1813,Z2636⟩,⟨⟨(R u74 Z500 74),Z3882,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u57 Z1251 57),(R u101 Z1985 101),Z2849⟩,⟨⟨Z706,(R Z4032 u62 62),Z706,Z706⟩,Z1445,Z2203,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3521,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z959,(R Z4159 u62 62),Z959,Z959⟩,(R u101 (R u65 Z1703 65) 101),(R u79 Z2415 79)⟩,⟨⟨Z286,Z3722,Z286,Z286⟩,(R u85 Z1110 85),Z1845,(R u120 Z2674 120)⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R Z2034 u56 56),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z775 79),(R Z4062 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,Z1503,Z2258,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,Z992,Z1752,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z353,Z3776,Z353,Z353⟩,(R u85 Z1168 85),(R u101 Z1891 101),(R u120 Z2690 120)⟩,⟨⟨Z554,Z3946,Z554,Z554⟩,Z1372,(R u57 Z2074 57),(R u121 Z3026 121)⟩,⟨⟨(R u79 Z808 79),Z4087,(R u79 Z808 79),(R u79 Z808 79)⟩,Z1542,(R u37 Z2278 37),Z3333⟩⟩,⟨⟨⟨Z153,Z3620,Z153,Z153⟩,Z1037,Z1782,(R Z2565 u58 58)⟩,⟨⟨(R Z429 u10 10),Z3821,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1216,(R u101 Z1933 101),(R u120 Z2793 120)⟩,⟨⟨(R u74 Z607 74),Z4002,(R u74 Z607 74),(R u74 Z607 74)⟩,Z1427,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z894,Z4115,Z894,Z894⟩,Z1571,Z2333,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4142,Z933,Z933⟩,(R Z1630 u64 64),Z2379⟩,⟨⟨Z182,Z3670,Z182,Z182⟩,(R u21 Z1078 21),Z1819,Z2643⟩,⟨⟨(R u74 Z504 74),Z3895,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u121 Z1271 121),(R u101 Z1995 101),Z2858⟩,⟨⟨Z717,Z4039,Z717,Z717⟩,(R u21 Z1455 21),Z2218,Z3263⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z4166 u60 60),Z969,Z969⟩,Z1724,(R u79 Z2424 79)⟩,⟨⟨Z293,Z3747,Z293,Z293⟩,(R u21 Z1131 21),Z1859,(R u120 Z2678 120)⟩,⟨⟨(R Z538 u15 15),Z3927,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1325,(R u120 Z2047 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z790,Z4068,Z790,Z790⟩,Z1514,Z2263,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1008,Z1756,(R u128 Z2481 128)⟩,⟨⟨Z379,Z3784,Z379,Z379⟩,Z1182,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z558,Z3952,Z558,Z558⟩,Z1388,(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨⟨Z815,(R Z4099 u62 62),Z815,Z815⟩,Z1546,(R u37 Z2287 37),Z3339⟩⟩,⟨⟨⟨Z158,Z3639,Z158,Z158⟩,Z1041,Z1791,(R Z2589 u122 122)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3830,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u120 Z1221 120),(R u101 Z1938 101),Z2797⟩,⟨⟨(R u79 Z645 79),(R Z4012 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1431,Z2148,(R u121 Z3138 121)⟩,⟨⟨Z899,(R Z4121 u60 60),Z899,Z899⟩,Z1584,(R Z2354 u62 62),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z4147,Z943,Z943⟩,(R u128 Z1652 128),Z2387⟩,⟨⟨Z186,Z3710,Z186,Z186⟩,(R u21 Z1084 21),Z1830,Z2650⟩,⟨⟨(R u74 Z510 74),Z3903,(R u74 Z510 74),(R u74 Z510 74)⟩,Z1282,(R u101 Z2000 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u79 Z760 79),Z4049,(R u79 Z760 79),(R u79 Z760 79)⟩,(R u85 Z1482 85),Z2222,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,(R u65 Z71 65),(R u65 Z71 65)⟩,Z979,Z1729,Z2429⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3759,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1144 21),Z1868,Z2682⟩,⟨⟨(R u79 Z543 79),Z3931,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1341,(R u120 Z2053 120),(R u121 Z2938 121)⟩,⟨⟨Z794,Z4074,Z794,Z794⟩,Z1529,Z2268,Z3321⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1014 u28 28),Z1761,Z2511⟩,⟨⟨Z401,Z3795,Z401,Z401⟩,Z1193,(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z3986,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1392,(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4103,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1552,(R u101 Z2310 101),Z3372⟩⟩,⟨⟨⟨Z163,Z3651,Z163,Z163⟩,(R u21 Z1052 21),Z1799,Z2600⟩,⟨⟨(R u74 Z489 74),Z3854,(R u74 Z489 74),(R u74 Z489 74)⟩,(R u120 Z1226 120),Z1957,Z2824⟩,⟨⟨(R Z669 u69 69),Z4017,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1436,Z2170,(R u128 Z3187 128)⟩,⟨⟨Z906,Z4125,Z906,Z906⟩,Z1592,Z2362,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z4132,Z924,Z924⟩,(R u79 Z1599 79),Z2370⟩,⟨⟨Z175,Z3658,Z175,Z175⟩,(R u85 Z1062 85),Z1810,(R Z2618 u59 59)⟩,⟨⟨(R u74 Z497 74),Z3875,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u57 Z1242 57),(R u37 Z1969 37),(R u120 Z2838 120)⟩,⟨⟨(R u74 Z698 74),Z4025,(R u74 Z698 74),(R u74 Z698 74)⟩,Z1441,Z2198,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3515,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,(R Z4156 u60 60),Z954,Z954⟩,(R u37 (R u1 Z1678 1) 37),Z2409⟩,⟨⟨(R Z272 u5 5),Z3718,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1107 85),(R Z1842 u44 44),(R (R Z2669 u56 56) u60 60)⟩,⟨⟨Z521,(R Z3915 u60 60),Z521,Z521⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2022,(R u120 Z2908 120)⟩,⟨⟨(R u79 Z772 79),Z4055,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1496,Z2254,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,Z1749,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u79 Z343 79),Z3773,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1159 85),(R u37 (R Z1888 u5 5) 37),Z2687⟩,⟨⟨Z548,Z3943,Z548,Z548⟩,(R (R Z1365 u28 28) u59 59),Z2064,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z805 79),Z4082,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1538,Z2274,Z3327⟩⟩,⟨⟨⟨Z149,Z3616,Z149,Z149⟩,Z1027,Z1773,Z2557⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,(R Z1206 u56 56),(R u37 Z1912 37),(R u120 Z2790 120)⟩,⟨⟨(R u74 Z604 74),Z3998,(R u74 Z604 74),(R u74 Z604 74)⟩,Z1424,(R (R Z2138 u44 44) u58 58),Z3105⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4112 u62 62),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1560,Z2325,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R Z4139 u62 62),Z929,Z929⟩,(R Z1627 u28 28),Z2374⟩,⟨⟨Z179,Z3665,Z179,Z179⟩,(R u85 (R Z1075 u69 69) 85),Z1814,Z2639⟩,⟨⟨(R u74 Z501 74),Z3883,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1256,(R u101 Z1986 101),Z2850⟩,⟨⟨(R u74 Z708 74),Z4033,(R u74 Z708 74),(R u74 Z708 74)⟩,Z1446,Z2205,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z962,Z4160,Z962,Z962⟩,(R u101 (R u65 Z1704 65) 101),(R u79 Z2417 79)⟩,⟨⟨Z287,Z3724,Z287,Z287⟩,Z1128,Z1846,Z2675⟩,⟨⟨(R Z533 u15 15),Z3922,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1316,(R u120 Z2043 120),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z776 79),(R Z4063 u62 62),(R u79 Z776 79),(R u79 Z776 79)⟩,Z1506,Z2259,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,Z1753,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z371,Z3780,Z371,Z371⟩,(R u85 Z1170 85),(R u101 Z1892 101),(R u120 Z2691 120)⟩,⟨⟨(R u79 Z555 79),Z3948,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1375,(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨⟨(R u79 Z809 79),Z4088,(R u79 Z809 79),(R u79 Z809 79)⟩,Z1543,(R u37 Z2281 37),Z3334⟩⟩,⟨⟨⟨Z155,Z3632,Z155,Z155⟩,Z1038,Z1785,(R Z2567 u58 58)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3823,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u120 Z1218 120),(R u101 Z1934 101),(R u120 Z2794 120)⟩,⟨⟨Z616,Z4004,Z616,Z616⟩,Z1428,(R (R Z2142 u10 10) u58 58),(R Z3129 u62 62)⟩,⟨⟨Z896,Z4116,Z896,Z896⟩,(R Z1579 u15 15),Z2340,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,Z4143,Z934,Z934⟩,(R (R Z1631 u28 28) u64 64),Z2382⟩,⟨⟨Z183,Z3689,Z183,Z183⟩,(R u21 Z1080 21),Z1821,Z2644⟩,⟨⟨(R u74 Z505 74),Z3896,(R u74 Z505 74),(R u74 Z505 74)⟩,(R u121 Z1274 121),(R u101 Z1996 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z721,Z4041,Z721,Z721⟩,(R u21 Z1456 21),Z2219,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R Z4167 u62 62),Z970,Z970⟩,Z1726,(R u79 Z2426 79)⟩,⟨⟨(R Z295 u69 69),Z3749,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1133 21),Z1865,(R u120 Z2679 120)⟩,⟨⟨(R u79 Z539 79),Z3928,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u74 Z1328 74),(R u120 Z2049 120),(R u121 Z2935 121)⟩,⟨⟨Z791,Z4069,Z791,Z791⟩,Z1517,Z2264,Z3317⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1010 u28 28),Z1757,Z2483⟩,⟨⟨Z392,Z3787,Z392,Z392⟩,Z1187,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z562,(R Z3958 u60 60),Z562,Z562⟩,Z1389,(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨⟨Z816,(R Z4100 u62 62),Z816,Z816⟩,Z1547,(R u37 Z2291 37),Z3341⟩⟩,⟨⟨⟨Z159,Z3644,Z159,Z159⟩,(R u21 Z1044 21),Z1796,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z450 65),Z3833,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R u101 Z1939 101),Z2798⟩,⟨⟨(R u79 Z647 79),(R Z4013 u62 62),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1433,(R u74 Z2158 74),(R u121 Z3143 121)⟩,⟨⟨Z901,(R Z4122 u62 62),Z901,Z901⟩,(R u79 Z1585 79),Z2356,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3509,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z944,Z4148,Z944,Z944⟩,Z1653,Z2388⟩,⟨⟨Z187,Z3712,Z187,Z187⟩,(R u21 Z1085 21),Z1831,Z2651⟩,⟨⟨Z512,Z3907,Z512,Z512⟩,Z1288,Z2009,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u79 Z764 79),Z4050,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u85 Z1487 85),Z2250,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,Z980,Z1732,Z2435⟩,⟨⟨(R u79 Z331 79),Z3760,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1154,Z1869,Z2683⟩,⟨⟨(R u79 Z544 79),Z3932,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1355,(R u120 Z2054 120),(R u121 Z2939 121)⟩,⟨⟨Z795,(R Z4076 u60 60),Z795,Z795⟩,Z1532,Z2269,Z3322⟩⟩,⟨⟨⟨Z139,Z3606,Z139,Z139⟩,(R Z1015 u28 28),Z1763,(R u121 Z2516 121)⟩,⟨⟨Z402,Z3799,Z402,Z402⟩,Z1194,(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3988,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1393,(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4104,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1553,(R u101 Z2311 101),Z3380⟩⟩,⟨⟨⟨Z164,Z3652,Z164,Z164⟩,(R u21 Z1057 21),Z1800,Z2604⟩,⟨⟨(R u74 Z491 74),Z3861,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u120 Z1227 120),Z1958,Z2826⟩,⟨⟨Z671,Z4019,Z671,Z671⟩,Z1437,(R (R Z2191 u44 44) u59 59),(R u128 Z3198 128)⟩,⟨⟨Z920,Z4126,Z920,Z920⟩,(R u79 Z1595 79),Z2365,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3454,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,Z4133,Z925,Z925⟩,Z1601,Z2371⟩,⟨⟨Z176,Z3660,Z176,Z176⟩,(R u85 Z1066 85),Z1811,(R Z2619 u59 59)⟩,⟨⟨(R u74 Z498 74),Z3880,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u57 Z1245 57),(R u37 Z1970 37),(R u120 Z2839 120)⟩,⟨⟨(R u74 Z702 74),Z4026,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1442,Z2201,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z956,(R Z4157 u60 60),Z956,Z956⟩,(R u101 (R u65 Z1692 65) 101),(R u79 Z2412 79)⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,(R u85 Z1108 85),(R Z1843 u44 44),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z522,(R Z3916 u62 62),Z522,Z522⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2026,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z773 79),Z4057,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1500,Z2256,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,Z1750,(R Z2457 u44 44)⟩,⟨⟨(R u79 Z344 79),Z3774,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1166 85),(R u101 Z1889 101),Z2688⟩,⟨⟨(R u79 Z550 79),Z3944,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1366 u28 28) u59 59),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z806 79),Z4084,(R u79 Z806 79),(R u79 Z806 79)⟩,Z1539,Z2275,Z3328⟩⟩,⟨⟨⟨Z150,Z3618,Z150,Z150⟩,Z1029,Z1774,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z417 1),Z3817,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,(R u37 Z1913 37),(R u120 Z2791 120)⟩,⟨⟨(R u74 Z605 74),Z4000,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1425,(R (R Z2139 u10 10) u44 44),(R u57 Z3117 57)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4113,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1562,Z2329,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z4140,Z930,Z930⟩,(R (R Z1628 u28 28) u64 64),Z2375⟩,⟨⟨Z180,Z3666,Z180,Z180⟩,Z1076,Z1817,Z2641⟩,⟨⟨(R u74 Z502 74),Z3885,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u121 Z1265 121),(R u101 Z1987 101),Z2851⟩,⟨⟨(R u74 Z714 74),Z4034,(R u74 Z714 74),(R u74 Z714 74)⟩,(R u21 Z1449 21),Z2213,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,Z4161,Z967,Z967⟩,Z1712,Z2420⟩,⟨⟨Z288,Z3742,Z288,Z288⟩,Z1129,Z1848,Z2676⟩,⟨⟨(R Z534 u15 15),Z3923,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u74 Z1317 74),Z2044,(R u57 Z2927 57)⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,Z1511,Z2260,(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,Z996,Z1754,(R u128 Z2475 128)⟩,⟨⟨Z372,Z3782,Z372,Z372⟩,(R u85 Z1171 85),(R u101 Z1894 101),(R u120 Z2692 120)⟩,⟨⟨(R u79 Z556 79),Z3950,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1378,(R u57 Z2080 57),(R u121 Z3028 121)⟩,⟨⟨(R u79 Z810 79),(R Z4097 u60 60),(R u79 Z810 79),(R u79 Z810 79)⟩,Z1544,(R u37 Z2284 37),Z3335⟩⟩,⟨⟨⟨Z156,Z3635,Z156,Z156⟩,Z1039,Z1787,Z2577⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3824,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1219,(R u101 Z1936 101),(R u120 Z2795 120)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4008,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1429,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z897,Z4118,Z897,Z897⟩,Z1580,Z2342,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z4145 u60 60),Z936,Z936⟩,(R (R Z1632 u28 28) u64 64),Z2383⟩,⟨⟨Z184,Z3707,Z184,Z184⟩,(R u21 Z1081 21),Z1822,Z2645⟩,⟨⟨(R u74 Z506 74),Z3900,(R u74 Z506 74),(R u74 Z506 74)⟩,(R u121 Z1277 121),(R u101 Z1997 101),(R u120 Z2889 120)⟩,⟨⟨(R u79 Z752 79),(R Z4047 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u21 Z1461 21),Z2220,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3546,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z971,Z1727,(R u79 Z2427 79)⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),Z1866,(R u120 Z2680 120)⟩,⟨⟨Z541,Z3929,Z541,Z541⟩,(R u74 Z1331 74),Z2050,(R u121 Z2936 121)⟩,⟨⟨Z792,Z4070,Z792,Z792⟩,(R Z1525 u62 62),Z2265,Z3318⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1011 u28 28),Z1758,Z2488⟩,⟨⟨Z395,Z3789,Z395,Z395⟩,Z1188,Z1905,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z565,(R Z3959 u62 62),Z565,Z565⟩,Z1390,(R u121 Z2100 121),(R u121 Z3038 121)⟩,⟨⟨Z829,Z4101,Z829,Z829⟩,Z1549,(R u101 Z2304 101),Z3351⟩⟩,⟨⟨⟨Z160,Z3645,Z160,Z160⟩,(R u21 Z1046 21),Z1797,(R Z2593 u122 122)⟩,⟨⟨(R u74 Z486 74),Z3835,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u120 Z1224 120),(R u101 Z1940 101),Z2806⟩,⟨⟨(R u79 Z648 79),(R Z4014 u62 62),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1434,(R u74 Z2161 74),(R u121 Z3150 121)⟩,⟨⟨Z902,Z4123,Z902,Z902⟩,(R u79 Z1587 79),Z2359,Z3434⟩⟩⟩,⟨⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨Z945,(R Z4151 u60 60),Z945,Z945⟩,(R u37 (R u1 Z1666 1) 37),Z2390⟩,⟨⟨Z188,Z3713,Z188,Z188⟩,(R u85 Z1103 85),Z1837,Z2657⟩,⟨⟨Z515,Z3908,Z515,Z515⟩,Z1293,Z2011,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u79 Z766 79),Z4052,(R u79 Z766 79),(R u79 Z766 79)⟩,(R u85 Z1488 85),Z2251,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,Z1734,Z2437⟩,⟨⟨Z332,Z3762,Z332,Z332⟩,(R u85 Z1156 85),Z1870,(R u120 Z2684 120)⟩,⟨⟨(R u79 Z545 79),(R Z3937 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1358,Z2055,(R u121 Z2940 121)⟩,⟨⟨Z796,(R Z4077 u62 62),Z796,Z796⟩,Z1533,Z2270,Z3323⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,Z1017,Z1765,Z2537⟩,⟨⟨Z403,Z3800,Z403,Z403⟩,Z1196,(R u37 Z1909 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z3992,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,Z1421,Z2112,(R u128 Z3096 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4105,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1554,(R u101 Z2316 101),Z3384⟩⟩,⟨⟨⟨Z172,Z3653,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),Z1801,Z2613⟩,⟨⟨(R u74 Z492 74),Z3866,(R u74 Z492 74),(R u74 Z492 74)⟩,(R u120 Z1228 120),(R u37 Z1959 37),(R Z2829 u56 56)⟩,⟨⟨(R Z693 u10 10),Z4021,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1438,(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z921,Z4128,Z921,Z921⟩,(R u79 Z1596 79),Z2366,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3456,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z927,Z4136,Z927,Z927⟩,Z1606,Z2372⟩,⟨⟨Z177,Z3661,Z177,Z177⟩,(R u85 Z1068 85),Z1812,Z2630⟩,⟨⟨(R u74 Z499 74),Z3881,(R u74 Z499 74),(R u74 Z499 74)⟩,(R u57 Z1248 57),(R u37 Z1972 37),(R u120 Z2842 120)⟩,⟨⟨Z705,(R Z4031 u60 60),Z705,Z705⟩,Z1444,Z2202,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3519,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z957,(R Z4158 u62 62),Z957,Z957⟩,(R u101 (R u65 Z1698 65) 101),Z2413⟩,⟨⟨Z285,Z3721,Z285,Z285⟩,(R u85 Z1109 85),(R Z1844 u44 44),(R (R Z2673 u56 56) u60 60)⟩,⟨⟨Z528,Z3918,Z528,Z528⟩,(R (R Z1313 u10 10) u58 58),Z2029,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z774 79),Z4058,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1501,Z2257,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R u1 Z104 1),(R u1 Z104 1)⟩,Z990,Z1751,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z349 u69 69),Z3775,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1890 101),Z2689⟩,⟨⟨(R u79 Z551 79),Z3945,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1369,(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z807 79),Z4086,(R u79 Z807 79),(R u79 Z807 79)⟩,Z1540,Z2276,Z3331⟩⟩,⟨⟨⟨Z152,Z3619,Z152,Z152⟩,Z1036,Z1775,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z421 1),Z3820,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1215 120),(R u101 Z1932 101),(R u120 Z2792 120)⟩,⟨⟨(R u74 Z606 74),Z4001,(R u74 Z606 74),(R u74 Z606 74)⟩,Z1426,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z883,Z4114,Z883,Z883⟩,Z1566,Z2330,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,Z4141,Z932,Z932⟩,(R (R Z1629 u28 28) u64 64),Z2377⟩,⟨⟨Z181,Z3668,Z181,Z181⟩,(R u21 Z1077 21),Z1818,Z2642⟩,⟨⟨(R u74 Z503 74),Z3886,(R u74 Z503 74),(R u74 Z503 74)⟩,(R u121 Z1268 121),(R u101 Z1988 101),Z2852⟩,⟨⟨(R u74 Z715 74),Z4035,(R u74 Z715 74),(R u74 Z715 74)⟩,(R u21 Z1452 21),Z2217,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3525,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z968,(R (R Z4165 u60 60) u62 62),Z968,Z968⟩,Z1723,(R u79 Z2421 79)⟩,⟨⟨Z291,Z3746,Z291,Z291⟩,(R u21 Z1130 21),Z1853,Z2677⟩,⟨⟨(R Z537 u15 15),Z3925,(R Z537 u15 15),(R Z537 u15 15)⟩,Z1319,Z2046,(R u57 Z2928 57)⟩,⟨⟨Z789,Z4067,Z789,Z789⟩,Z1512,Z2261,(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1001,Z1755,(R u128 Z2477 128)⟩,⟨⟨Z378,Z3783,Z378,Z378⟩,Z1180,(R u101 Z1895 101),Z2693⟩,⟨⟨(R u79 Z557 79),Z3951,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1384,(R u57 Z2083 57),(R u121 Z3029 121)⟩,⟨⟨Z814,(R Z4098 u60 60),Z814,Z814⟩,Z1545,(R u37 Z2285 37),Z3337⟩⟩,⟨⟨⟨Z157,Z3637,Z157,Z157⟩,Z1040,Z1788,(R Z2588 u122 122)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3825,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1220,(R u101 Z1937 101),Z2796⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4011 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1430,Z2145,(R u121 Z3137 121)⟩,⟨⟨Z898,Z4119,Z898,Z898⟩,(R u79 Z1582 79),Z2344,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R Z4146 u62 62),Z941,Z941⟩,(R u128 Z1636 128),Z2385⟩,⟨⟨Z185,Z3708,Z185,Z185⟩,(R u21 Z1083 21),Z1825,Z2647⟩,⟨⟨(R u74 Z507 74),Z3902,(R u74 Z507 74),(R u74 Z507 74)⟩,(R u121 Z1280 121),(R u101 Z1998 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u79 Z759 79),(R Z4048 u62 62),(R u79 Z759 79),(R u79 Z759 79)⟩,(R u85 Z1475 85),Z2221,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3551,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z972,Z1728,(R u79 Z2428 79)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3758,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u21 Z1142 21),Z1867,Z2681⟩,⟨⟨Z542,Z3930,Z542,Z542⟩,(R Z1336 u122 122),(R u120 Z2051 120),(R u121 Z2937 121)⟩,⟨⟨Z793,Z4071,Z793,Z793⟩,Z1527,Z2267,Z3319⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1013 u28 28),Z1760,(R u57 Z2490 57)⟩,⟨⟨Z400,Z3792,Z400,Z400⟩,Z1190,(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z3982,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,Z1391,(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4102,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1550,(R u101 Z2307 101),Z3359⟩⟩,⟨⟨⟨Z161,Z3649,Z161,Z161⟩,(R u21 Z1050 21),Z1798,Z2594⟩,⟨⟨(R u74 Z488 74),Z3841,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1225,(R u101 Z1941 101),Z2823⟩,⟨⟨Z651,Z4016,Z651,Z651⟩,Z1435,(R Z2164 u122 122),Z3155⟩,⟨⟨Z903,Z4124,Z903,Z903⟩,(R u79 Z1591 79),Z2361,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z946,(R Z4152 u62 62),Z946,Z946⟩,(R u37 (R u1 Z1672 1) 37),Z2394⟩,⟨⟨(R Z270 u5 5),Z3715,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1104 85),(R Z1839 u44 44),Z2663⟩,⟨⟨Z516,Z3909,Z516,Z516⟩,(R (R Z1309 u10 10) u28 28),Z2016,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u79 Z770 79),Z4053,(R u79 Z770 79),(R u79 Z770 79)⟩,(R u85 Z1490 85),Z2252,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,Z983,Z1735,Z2439⟩,⟨⟨(R u79 Z334 79),Z3763,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1157 85),(R u37 Z1873 37),(R u120 Z2685 120)⟩,⟨⟨Z546,(R Z3938 u62 62),Z546,Z546⟩,(R (R Z1363 u28 28) u59 59),(R u120 Z2056 120),(R u121 Z2941 121)⟩,⟨⟨Z797,Z4078,Z797,Z797⟩,Z1536,Z2271,Z3325⟩⟩,⟨⟨⟨Z146,Z3614,Z146,Z146⟩,Z1023,Z1770,Z2541⟩,⟨⟨Z404,Z3810,Z404,Z404⟩,Z1199,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u74 Z593 74),Z3995,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1422,Z2117,(R u128 Z3097 128)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4107,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1557,(R u101 Z2317 101),Z3390⟩⟩,⟨⟨⟨Z173,Z3654,Z173,Z173⟩,(R u85 Z1060 85),Z1808,(R Z2615 u59 59)⟩,⟨⟨(R u74 Z495 74),Z3868,(R u74 Z495 74),(R u74 Z495 74)⟩,Z1235,(R u37 Z1960 37),(R Z2830 u56 56)⟩,⟨⟨(R Z694 u10 10),Z4023,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1439,(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨Z922,(R Z4130 u60 60),Z922,Z922⟩,Z1597,Z2367,Z3445⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
