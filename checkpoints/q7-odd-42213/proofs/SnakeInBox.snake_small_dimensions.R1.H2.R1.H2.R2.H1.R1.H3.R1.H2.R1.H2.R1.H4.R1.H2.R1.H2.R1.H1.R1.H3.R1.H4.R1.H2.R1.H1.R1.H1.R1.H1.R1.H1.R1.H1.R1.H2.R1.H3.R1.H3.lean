import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 57349) (lf 57349)) (lf 1324114368224616454) (lf 118210990497927) (lf 59930162274341)) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 647239) (lf 68726792429645)) (node (node (lf 10182981059645083369476) (lf 117658348077086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1466535) (lf 119311307530437) (lf 1007667)) (node (node (lf 88521357615255) (lf 131956697071716) (lf 88521357615255) (lf 88521357615255)) (lf 4228341791) (lf 53332555817045) (lf 141304224768189))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 43985364631560) (lf 61029808365639)) (node (node (lf 112161729912964) (lf 3187075) (lf 112161729912964) (lf 112161729912964)) (lf 62125695672361) (lf 53331750395977) (lf 1135039063399170220)) (node (node (lf 47830433718279) (lf 136350717116456) (lf 47830433718279) (lf 47830433718279)) (lf 12148088985) (lf 119311441748167) (lf 2056371)) (node (lf 35736342700049) (lf 35738289143840) (lf 139103322218701) (lf 8188182590))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (lf 163831125229612) (lf 647245) (lf 8781695141208057757862)) (node (node (lf 2951623176328392572936) (lf 1245208) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 106114751766673) (lf 123709085556937) (lf 131957436039342)) (node (node (lf 14429708439) (lf 125357211287616) (lf 14429708439) (lf 14429708439)) (lf 16845889723) (lf 136903762043081) (lf 16712130775)) (node (lf 864779649745617040) (lf 55531042021381) (lf 745503) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 3293515) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 3984911095072614285324) (lf 136904835899593)) (node (node (lf 12013707411) (lf 1474612) (lf 12013707411) (lf 12013707411)) (lf 1466515) (lf 5839151123) (lf 132507191877809)) (node (node (lf 7969714099905612644488) (lf 126458065109076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472891) (lf 9150593986187843141784) (lf 1007675)) (node (lf 125905692598437) (lf 1026937276964839556) (lf 123709622460577) (lf 3227925)))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (lf 11342766215) (lf 127007486173319) (lf 59380406452260)) (node (node (lf 110512261111941) (lf 3309923) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 16040730831) (lf 13429788191944442740780)) (node (node (lf 117110136316053) (lf 131951999451166) (lf 117110136316053) (lf 117110136316053)) (lf 1368215) (lf 119311307415701) (lf 67076786634802)) (node (node (lf 87421577519247) (lf 136354877866086) (lf 87421577519247) (lf 87421577519247)) (lf 12953575599) (lf 68725987057749) (lf 141304224653533))) (node (node (node (lf 10000375941) (lf 3260721) (lf 10000375941) (lf 10000375941)) (lf 26391030841352) (lf 119311039013063) (lf 60480052543558)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (lf 62125695639569) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 10268893331) (lf 116560312827956) (lf 10268893331) (lf 10268893331)) (lf 1116998272785121432) (lf 972895731106496662) (lf 9224480056518695862450)) (node (lf 10625612834976808763408) (lf 12953575585) (lf 1135028616763703500) (lf 141304224686305))) (node (node (node (lf 10134560903) (lf 3260741) (lf 10134560903) (lf 10134560903)) (lf 12483674284) (lf 1695949) (lf 132506789404901)) (node (node (lf 7674638247921714299016) (lf 105563317338136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 18143619768341) (lf 138551351017536) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 136904298930389) (lf 2023639)) (node (lf 1351717) (lf 117111747322053) (lf 647199) (lf 3260675))) (node (node (node (lf 40133852209157) (lf 3244369) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 14027432077) (lf 132506789159081)) (node (node (lf 12013756563) (lf 1753174) (lf 12013756563) (lf 12013756563)) (lf 29140480991253) (lf 14295916691) (lf 141303419347153)) (node (node (lf 120407194820755) (lf 123159664394326) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 6241869907) (lf 138555311210682)) (node (lf 125905692565637) (lf 56630687899719) (lf 1153045214430625952) (lf 3211543)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (lf 15503581351) (lf 1035945575865442438) (lf 130307497435301)) (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715618958) (lf 16040714383) (lf 139104396091597)) (node (node (lf 954862087250813074) (lf 105564391079976) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482905) (lf 9002984002601856041108) (lf 2007251)) (node (lf 855771350710796430) (lf 864796144299262110) (lf 12839492374438441861204) (lf 9445872513900345131196))) (node (node (node (lf 13221666949) (lf 3227955) (lf 13221666949) (lf 13221666949)) (lf 11342766217) (lf 128106595147913) (lf 135805726957799)) (node (node (lf 783713206245908614) (lf 109960827043856) (lf 783713206245908614) (lf 783713206245908614)) (lf 91882494649641645491191824) (lf 101553310987325458780586000) (lf 7449927759)) (node (node (lf 10268893319) (lf 126455917625396) (lf 10268893319) (lf 10268893319)) (lf 4094124059) (lf 1108003719927611542) (lf 16980549861)) (node (lf 106113677910169) (lf 9445602264933595480224) (lf 6510272591) (lf 141303956250817))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 1679437) (lf 136905372803303)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 8855446076609906966728) (lf 508967238280806448)) (node (node (lf 144128933447761928) (lf 125357748158536) (lf 144128933447761928) (lf 144128933447761928)) (lf 35738221977645) (lf 136903762026649) (lf 16712114393)) (node (lf 55528894308389) (lf 117111478853765) (lf 6510321697) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3178845) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 15906611405) (lf 9150666052578913616040)) (node (node (lf 29138736029715) (lf 1966192) (lf 29138736029715) (lf 29138736029715)) (lf 29140413874196) (lf 981902380739747986) (lf 9445818464107210014928)) (node (node (lf 119857371898002) (lf 136353804124246) (lf 119857371898002) (lf 119857371898002)) (lf 1135011022429913260) (lf 745499) (lf 68726792364093)) (node (lf 1026915284316102788) (lf 56630687883271) (lf 6913040483) (lf 3326231)))) (node (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 44535120453641) (lf 9003056068993060733092)) (node (node (lf 1207006484530044932) (lf 3285391) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 62125695688745) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 17044108140563) (lf 123156577386536) (lf 17044108140563) (lf 17044108140563)) (lf 2040001) (lf 5839151175) (lf 2023635)) (node (lf 53328528793625) (lf 35738356162593) (lf 139103322218715) (lf 9445872510601273245884))) (node (node (node (lf 1543577607) (lf 3309885) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 127008828350631)) (node (node (lf 1187857) (lf 125353990062096) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (lf 12819341499) (lf 119311441764505) (lf 16443547829)) (node (lf 123708011454623) (lf 55531042054213) (lf 6510207007) (lf 1157563659344150720))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 6241755205) (lf 128108608430249)) (node (node (lf 5570224147) (lf 136349643374616) (lf 5570224147) (lf 5570224147)) (lf 1378133375302656018) (lf 5839167571) (lf 141303419363565)) (node (node (lf 17593863929864) (lf 138551887888456) (lf 17593863929864) (lf 17593863929864)) (lf 11658630518499585720364) (lf 136903761928345) (lf 1024123)) (node (lf 55528894275589) (lf 125908377182341) (lf 123709890961617) (lf 3260685))) (node (node (node (lf 84122371432583) (lf 3342685) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 1695823) (lf 62129722662957)) (node (node (lf 46730922074117) (lf 98966650126366) (lf 46730922074117) (lf 46730922074117)) (lf 12148056213) (lf 50583239802948) (lf 9445818464106941382832)) (node (node (lf 2214846491) (lf 131956428636256) (lf 2214846491) (lf 2214846491)) (lf 4362592315) (lf 14698569883) (lf 563017030879117372)) (node (lf 56628003282983) (lf 118211393167559) (lf 1876069) (lf 3178785))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (lf 1324114368627269638) (lf 127007083520135) (lf 59380406698052)) (node (node (lf 92918464454789) (lf 3342687) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 7449731143) (lf 68726792429613)) (node (node (lf 117108257235091) (lf 123155906297886) (lf 117108257235091) (lf 117108257235091)) (lf 1466519) (lf 121510330785941) (lf 811091)) (node (node (lf 88521357615247) (lf 136354743648356) (lf 88521357615247) (lf 88521357615247)) (lf 4228243487) (lf 68725987057755) (lf 139105067180253))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (lf 216195324652584968) (lf 43985364615176) (lf 61029808365607)) (node (node (lf 9961593097067841052678) (lf 3219847) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 62126769446957) (lf 62127843418185) (lf 1135037413527748780)) (node (node (lf 47830836371463) (lf 138549740404776) (lf 47830836371463) (lf 47830836371463)) (lf 16711590041) (lf 119311441649815) (lf 1859795)) (node (lf 53328528744465) (lf 35738289045536) (lf 139103053717709) (lf 141304224751857))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 745549) (lf 9076843046387410583718)) (node (node (lf 97317584773257) (lf 86871619387416) (lf 97317584773257) (lf 97317584773257)) (lf 132504104607917) (lf 132505178579145) (lf 131407076245678)) (node (node (lf 14429642887) (lf 126456722931776) (lf 14429642887) (lf 14429642887)) (lf 12550824091) (lf 119311441666201) (lf 2040055)) (node (lf 1008894837821472912) (lf 11953868503918762827780) (lf 712783) (lf 3195139))) (node (node (node (lf 40134925950983) (lf 3342667) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 14027432133) (lf 136904835899561)) (node (node (lf 14161191059) (lf 1572928) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 12470404365078758055954) (lf 141303419347177)) (node (node (lf 1270064574955216914) (lf 131955623329876) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 139100906021045) (lf 9150593986187708924056) (lf 16980599003)) (node (lf 125906229469349) (lf 1630279) (lf 1153045214430691536) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (lf 15503532199) (lf 127008023044231) (lf 130307766132933)) (node (node (lf 110511187435657) (lf 3342691) (lf 110511187435657) (lf 110511187435657)) (lf 12819226767) (lf 14027448463) (lf 139104396091621)) (node (node (lf 117110136283269) (lf 136350046027806) (lf 117110136283269) (lf 117110136283269)) (lf 1107989973884518550) (lf 9003002018649834406084) (lf 2023669)) (node (node (lf 720663361889681550) (lf 138553901154406) (lf 720663361889681550) (lf 720663361889681550)) (lf 12953575583) (lf 68725987057741) (lf 141304224653501))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (lf 26391030824968) (lf 128107132035271) (lf 60480052543526)) (node (node (lf 96217938911367) (lf 92368640737296) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446929) (lf 53331750363153) (lf 62129856897071)) (node (node (lf 87421443301511) (lf 117659824472116) (lf 87421443301511) (lf 87421443301511)) (lf 1531963) (lf 1108004270019068054) (lf 16980582645)) (node (lf 10625756950164884619280) (lf 12953559201) (lf 6510305367) (lf 141304224686273))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 1794253) (lf 136904835916005)) (node (node (lf 7674638256168252850316) (lf 109961363914776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 123709085524113) (lf 62129722499121)) (node (node (lf 13745439023113) (lf 116561655005256) (lf 13745439023113) (lf 13745439023113)) (lf 35738222026805) (lf 123709622493337) (lf 2039929)) (node (lf 29140078370853) (lf 125907840344261) (lf 12913153246644708950046) (lf 3293443))) (node (node (node (lf 40134925950981) (lf 3293521) (lf 40134925950981) (lf 40134925950981)) (lf 15906218125) (lf 14832738501) (lf 8855486620552901755048)) (node (node (lf 14161240211) (lf 1835104) (lf 14161240211) (lf 14161240211)) (lf 33538661720085) (lf 14698602707) (lf 141303419347121)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 864795044787683500) (lf 8255152219) (lf 2072701)) (node (lf 125906229436549) (lf 47833655336967) (lf 1153045214162190496) (lf 3227927)))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (lf 127005338427527) (lf 1646665) (lf 9003074085041039229124)) (node (node (lf 7379454317793297612932) (lf 3342701) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1450033) (lf 1071971074416623758) (lf 139104396091565)) (node (node (lf 954862087049461892) (lf 109962437656616) (lf 954862087049461892) (lf 954862087049461892)) (lf 2039989) (lf 9003002017000365523092) (lf 2007219)) (node (lf 1318945) (lf 1581121) (lf 12839492374438441861196) (lf 9445872513900345000124))) (node (node (node (lf 13221798021) (lf 3309875) (lf 13221798021) (lf 13221798021)) (lf 15637749927) (lf 119311039013061) (lf 131407277777095)) (node (node (lf 927828394321764486) (lf 116557896908816) (lf 927828394321764486) (lf 927828394321764486)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 7449927727)) (node (node (lf 118207768879239) (lf 131953475846196) (lf 118207768879239) (lf 118207768879239)) (lf 8254890043) (lf 123709622509781) (lf 16980549845)) (node (lf 123705863954585) (lf 1613893) (lf 794711) (lf 141303956119745))) (node (node (node (lf 13355835527) (lf 3227975) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 5436448837) (lf 132506789404873)) (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 8855378520966094717072) (lf 62129789599792)) (node (node (lf 17593863946260) (lf 126457259802696) (lf 17593863946260) (lf 17593863946260)) (lf 68723839311925) (lf 136904298930377) (lf 17249018073)) (node (lf 55528088969221) (lf 125907571875973) (lf 6510223393) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3244381) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 14832738445) (lf 1941613)) (node (node (lf 46730922074131) (lf 2031736) (lf 46730922074131) (lf 46730922074131)) (lf 32988905898004) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 119859250970779) (lf 138552827412566) (lf 119859250970779) (lf 119859250970779)) (lf 1135012671898681516) (lf 14832853203) (lf 68727664902236)) (node (lf 1026919682631049348) (lf 12027664488512367419398) (lf 194620404039779) (lf 3162395)))) (node (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 44535120437257) (lf 9003074083391570215076)) (node (node (lf 94567664820356) (lf 3309935) (lf 94567664820356) (lf 94567664820356)) (lf 62126769446959) (lf 44535523123217) (lf 130307497500845)) (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 1384601) (lf 5839151127) (lf 2023603)) (node (lf 35736342749201) (lf 35738221944865) (lf 139103053766869) (lf 8255299647))) (node (node (node (lf 2617319431) (lf 3326269) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 44532435656713) (lf 131951059927056) (lf 44532435656713) (lf 44532435656713)) (lf 132503030849681) (lf 114912858284177) (lf 132507191861423)) (node (node (lf 14429642899) (lf 116561118134336) (lf 14429642899) (lf 14429642899)) (lf 12685107355) (lf 123709622509769) (lf 16443416757)) (node (lf 123705863905425) (lf 46734143692805) (lf 794655) (lf 1157563658807279808))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 7315497029) (lf 136905372803301)) (node (node (lf 3025491222364862709779) (lf 138548666662936) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1482931) (lf 6107603027) (lf 132507192107217)) (node (node (lf 14563877015) (lf 117661971955796) (lf 14563877015) (lf 14563877015)) (lf 11658900736126696767532) (lf 8265118743802991411352) (lf 8389615707)) (node (lf 10773348923201055662084) (lf 1026937276964864197) (lf 141302345474265) (lf 3244303))) (node (node (node (lf 110510650499207) (lf 3211615) (lf 110510650499207) (lf 110510650499207)) (lf 7449600047) (lf 5436465223) (lf 68727060930637)) (node (node (lf 46732801155093) (lf 105563719991326) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 50583239802900) (lf 9445818463007429755056)) (node (node (lf 2214846487) (lf 136354475212896) (lf 2214846487) (lf 2214846487)) (lf 35738356146207) (lf 16846119067) (lf 68726725247036)) (node (lf 56627600613383) (lf 127007486189767) (lf 59930162520133) (lf 3211553))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 127008023109831) (lf 59380406698020)) (node (node (lf 110510650499205) (lf 3162467) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 909391) (lf 13429734148748914294828)) (node (node (lf 117110136283283) (lf 125354929586206) (lf 117110136283283) (lf 117110136283283)) (lf 1564839) (lf 121510599237829) (lf 811059)) (node (node (lf 105014166282395) (lf 138553766936676) (lf 105014166282395) (lf 105014166282395)) (lf 11732417495893935505438) (lf 68725718605909) (lf 139105067180221))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (lf 26391030841380) (lf 114912455614661) (lf 56631493189671)) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (lf 35737416572945) (lf 44535388905489) (lf 1957999)) (node (node (lf 10256524826167014998022) (lf 105565196386356) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16711688361) (lf 118211661586583) (lf 1859763)) (node (lf 53330676293657) (lf 35738154827808) (lf 1008927827197329612) (lf 141304224751841))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 745551) (lf 9076870068535266164902)) (node (node (lf 6493974569610265067656) (lf 92369177608216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 132506252353741) (lf 1974385)) (node (node (lf 7895918115861830975622) (lf 131954281152576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845856923) (lf 136903762043033) (lf 16577781975)) (node (lf 1008911880453079192) (lf 11953940561512800755716) (lf 5839118367) (lf 3227907))) (node (node (node (lf 13745036271621) (lf 3178833) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 14832771277) (lf 128108474212521)) (node (node (lf 10403111059) (lf 1638472) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 14430150867) (lf 132507057856721)) (node (node (lf 1270064576834289691) (lf 136353669906516) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 139101174472885) (lf 1794139) (lf 16980598971)) (node (lf 125905424130181) (lf 47834058006599) (lf 1013430876934635680) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 963883583378350214) (lf 130307766132901)) (node (node (lf 110512261177481) (lf 3178861) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 16040714439) (lf 132507057823949)) (node (node (lf 810731505810817156) (lf 138549069316126) (lf 810731505810817156) (lf 810731505810817156)) (lf 1581237) (lf 8117540287063797563540) (lf 2056437)) (node (node (lf 855771900802187414) (lf 136355548954736) (lf 855771900802187414) (lf 855771900802187414)) (lf 12819325087) (lf 68725718556749) (lf 139104127525053))) (node (node (node (lf 13221601413) (lf 3326257) (lf 13221601413) (lf 13221601413)) (lf 11342766245) (lf 114912455614601) (lf 56631426072614)) (node (node (lf 113810124955783) (lf 98965710602256) (lf 113810124955783) (lf 113810124955783)) (lf 91880723694654925561987088) (lf 62127843385361) (lf 7584211023)) (node (node (lf 10671562903) (lf 123157382692916) (lf 10671562903) (lf 10671562903)) (lf 4228358203) (lf 9076770979996205891734) (lf 16712114405)) (node (lf 10625756967207516225552) (lf 106115557105825) (lf 794715) (lf 141304224555201))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 1794255) (lf 128108608659657)) (node (node (lf 7674638256168252850312) (lf 116558433779736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 132505178546321) (lf 62129789829200)) (node (node (lf 18143619768329) (lf 117661166649416) (lf 18143619768329) (lf 18143619768329)) (lf 68723839311931) (lf 136903762026697) (lf 16712130777)) (node (lf 55528357437477) (lf 112713432342661) (lf 1843297) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 15906480325) (lf 9150634525732254580904)) (node (node (lf 7748434236364146507923) (lf 1867876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012708) (lf 14430134419) (lf 132507057660081)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 1135012671898730676) (lf 745555) (lf 68727732019293)) (node (lf 810742502202318980) (lf 56629748359175) (lf 9445746396616225063072) (lf 3277079)))) (node (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (lf 15503515783) (lf 44535120453701) (lf 9003074085041039229092)) (node (node (lf 7379454317793767399558) (lf 3211631) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 35737416622121) (lf 1712209) (lf 132507057627309)) (node (node (lf 954862087250813060) (lf 116559507521576) (lf 954862087250813060) (lf 954862087250813060)) (lf 1581225) (lf 9003002018649834291348) (lf 2056439)) (node (lf 18144022437905) (lf 35738356260913) (lf 12839492372788973043788) (lf 9445872513899808129212))) (node (node (node (lf 7231862348606289805445) (lf 3178813) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121808009) (lf 8560262142083443769540) (lf 131407277777063)) (node (node (lf 927837190414786694) (lf 117657408552976) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849705) (lf 101553901350691461298487312) (lf 13503521126143398363182)) (node (node (lf 14429659287) (lf 136351522422836) (lf 14429659287) (lf 14429659287)) (lf 4228341811) (lf 119311441764553) (lf 16980549813)) (node (lf 106113677910161) (lf 46734412161093) (lf 6510272543) (lf 141303419248833))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 6241787981) (lf 132506789404841)) (node (node (lf 5570207763) (lf 126454038577176) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 8855446076609906966672) (lf 62129655382064)) (node (node (lf 13745371906056) (lf 131954818023496) (lf 13745371906056) (lf 13745371906056)) (lf 68723839311917) (lf 123709622395033) (lf 9445854497302812360920)) (node (lf 29140078338053) (lf 125908377247941) (lf 53332555735073) (lf 3293449))) (node (node (node (lf 79791760533807327459983364) (lf 3277149) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449485359) (lf 15906480269) (lf 68727060930661)) (node (node (lf 46732801122323) (lf 2064508) (lf 46732801122323) (lf 46732801122323)) (lf 12685058213) (lf 51132995624981) (lf 8892402629997261095088)) (node (node (lf 119859250946194) (lf 125359358771296) (lf 119859250946194) (lf 119859250946194)) (lf 1564735) (lf 16846135515) (lf 68727664902204)) (node (lf 1368103) (lf 12027736546106405347334) (lf 15504023779) (lf 3195163)))) (node (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 43985364631620) (lf 9003074085041038983332)) (node (node (lf 112159850864772) (lf 3342703) (lf 112159850864772) (lf 112159850864772)) (lf 35737416605737) (lf 62128917192783) (lf 139104127393965)) (node (node (lf 17044108140551) (lf 126455112319016) (lf 17044108140551) (lf 17044108140551)) (lf 2039977) (lf 5839052823) (lf 2056419)) (node (lf 53328528793617) (lf 292768064666468384) (lf 123709890928845) (lf 1007679))) (node (node (node (lf 4764803079) (lf 3211583) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 8560262142083443769480) (lf 9076870068535266394310)) (node (node (lf 44533509398537) (lf 136349106503696) (lf 44533509398537) (lf 44533509398537)) (lf 97318390276241) (lf 132506252353743) (lf 131407143362735)) (node (node (lf 10671546503) (lf 117660629778496) (lf 10671546503) (lf 10671546503)) (lf 16845873339) (lf 136904298930391) (lf 9298276040562678857908)) (node (lf 123708011454617) (lf 55530236715013) (lf 745559) (lf 1157561459784024256))) (node (node (node (lf 13745036271623) (lf 3244363) (lf 13745036271623) (lf 13745036271623)) (lf 11879686285) (lf 7315628109) (lf 132506789388489)) (node (node (lf 10134659219) (lf 1294366) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 5704933395) (lf 132507192107185)) (node (node (lf 10805780629) (lf 123159530176596) (lf 10805780629) (lf 10805780629)) (lf 11658900734477227950124) (lf 9150593986187843240088) (lf 8389615675)) (node (lf 10773348927599370608644) (lf 954875284611965060) (lf 123709890961569) (lf 3178773))) (node (node (node (lf 110511187370119) (lf 3244383) (lf 110511187370119) (lf 110511187370119)) (lf 4058562945784431820814) (lf 663631) (lf 68727060930605)) (node (node (lf 46732801122309) (lf 109961766567966) (lf 46732801122309) (lf 46732801122309)) (lf 9002857884217955877012) (lf 46734747664404) (lf 1007715)) (node (node (lf 4228128799) (lf 138553498501216) (lf 4228128799) (lf 4228128799)) (lf 4362592303) (lf 1126020867820241050) (lf 141304224768237)) (node (lf 56628003266567) (lf 113812943986823) (lf 59930162520101) (lf 3244321))))) (node (node (node (node (node (lf 141838207991812) (lf 3227941) (lf 141838207991812) (lf 141838207991812)) (lf 127005338443943) (lf 118211393151111) (lf 55531914428452)) (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (lf 11745419407) (lf 14027448519) (lf 13429788193594314162220)) (node (node (lf 117108257235077) (lf 126454441230366) (lf 117108257235077) (lf 117108257235077)) (lf 1564823) (lf 121510599237781) (lf 679987)) (node (node (lf 88521357582479) (lf 131956831289446) (lf 88521357582479) (lf 88521357582479)) (lf 12953575611) (lf 53332555767885) (lf 139105067049149))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (lf 22542538801160) (lf 119310502125765) (lf 61029808136231)) (node (node (lf 96217938927759) (lf 1179664) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 62128917192781) (lf 7584211047)) (node (node (lf 10256777031044682629126) (lf 109963242962996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711688345) (lf 1108004270019068102) (lf 1728691)) (node (lf 53330676293649) (lf 12953575601) (lf 1135030266232520908) (lf 141304224751809))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 181425459019852) (lf 9076870067985174806694)) (node (node (lf 7674566190327676371080) (lf 98966247473176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 123709085556881) (lf 62129856946225)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 123709622493385) (lf 2023655)) (node (lf 1008911880453030032) (lf 11953940565911115702276) (lf 712735) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 3211601) (lf 22541666164741) (lf 22541666164741)) (lf 12684992653) (lf 15906513101) (lf 136905372803273)) (node (node (lf 14161207443) (lf 1736788) (lf 14161207443) (lf 14161207443)) (lf 33538661834773) (lf 14698586323) (lf 132507057856689)) (node (node (lf 102815008776339) (lf 138552693194836) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 761947) (lf 16846119099)) (node (lf 125906229502117) (lf 56630151028807) (lf 1153045214430691488) (lf 3162391)))) (node (node (node (node (lf 9798992004) (lf 3211559) (lf 9798992004) (lf 9798992004)) (lf 11745419399) (lf 1035941177416278150) (lf 128108474179749)) (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (lf 16040452239) (lf 13893165199) (lf 132507057823917)) (node (node (lf 954846693886673028) (lf 98967321215016) (lf 954846693886673028) (lf 954846693886673028)) (lf 1482921) (lf 9003002018649834406036) (lf 2007267)) (node (node (lf 855771900802154638) (lf 138554572243056) (lf 855771900802154638) (lf 855771900802154638)) (lf 12819226783) (lf 12839366271999406669900) (lf 9445872513900345131228))) (node (node (node (lf 11074183301) (lf 3162419) (lf 11074183301) (lf 11074183301)) (lf 11879653543) (lf 119310502125705) (lf 60480052314150)) (node (node (lf 113811198828687) (lf 105562780467216) (lf 113811198828687) (lf 113811198828687)) (lf 91882494582086001678942224) (lf 62128917192721) (lf 7584210991)) (node (node (lf 118208171548823) (lf 125356405981236) (lf 118208171548823) (lf 118208171548823)) (lf 4094124083) (lf 1108004270018969750) (lf 16712114389)) (node (lf 88521357598865) (lf 12953460897) (lf 6510305311) (lf 141303956250849))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 14631420108) (lf 128108608659625)) (node (node (lf 7674638256168252833928) (lf 117657945423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320616) (lf 132506252353681) (lf 62129789829168)) (node (node (lf 18143619751945) (lf 123158724870216) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860085) (lf 119311307448473) (lf 17249018101)) (node (lf 29139809902597) (lf 125908377215173) (lf 6510321745) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 13758931085) (lf 9150666052579047833768)) (node (node (lf 1220629) (lf 1884262) (lf 1220629) (lf 1220629)) (lf 32988906012692) (lf 14698569875) (lf 141303419314353)) (node (node (lf 102265185853586) (lf 131955757547606) (lf 102265185853586) (lf 102265185853586)) (lf 1135012671898730668) (lf 1007707) (lf 68727731888189)) (node (lf 1026919682631073957) (lf 56630687948871) (lf 1859683) (lf 3293463)))) (node (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (lf 1035923583082487942) (lf 40136939708425) (lf 8707908163813707907236)) (node (node (lf 7379454317793767399556) (lf 3244399) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 26941189333009) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 1581209) (lf 1761367) (lf 2023651)) (node (lf 35736342749209) (lf 35738356260897) (lf 123709890978005) (lf 9335178535360133824700))) (node (node (node (lf 1105927) (lf 3244349) (lf 1105927) (lf 1105927)) (lf 11342749833) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 927837191354310790) (lf 123154966773776) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783057) (lf 123709085573321) (lf 132507192058063)) (node (node (lf 10671546515) (lf 138550545711156) (lf 10671546515) (lf 10671546515)) (lf 4501284810151336230938) (lf 136903762043093) (lf 16443547861)) (node (lf 123705863954577) (lf 55530505183301) (lf 794703) (lf 1157563659344281792))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 7315529805) (lf 136904835915977)) (node (node (lf 3422740499) (lf 131951596797976) (lf 3422740499) (lf 3422740499)) (lf 3959840787) (lf 1728595) (lf 132507192107241)) (node (node (lf 17593863946248) (lf 136352864600136) (lf 17593863946248) (lf 17593863946248)) (lf 68723570810925) (lf 136904298930329) (lf 2056315)) (node (lf 55528894341157) (lf 125907840311429) (lf 53332488618016) (lf 3178765))) (node (node (node (lf 79791760605864921497911300) (lf 3293533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 8707854109071898083468) (lf 62129722662989)) (node (node (lf 29138736029701) (lf 92369580261406) (lf 29138736029701) (lf 29138736029701)) (lf 12685058197) (lf 51132995510293) (lf 9445818464107209818288)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 35738356244511) (lf 14832853147) (lf 68727664771132)) (node (lf 25841275035655) (lf 12027736550504854511622) (lf 15436906723) (lf 3326235)))) (node (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 40136872591368) (lf 1892455)) (node (node (lf 112161729937549) (lf 3252619) (lf 112161729937549) (lf 112161729937549)) (lf 26941055115281) (lf 62127843434513) (lf 1080994217999302828)) (node (node (lf 47830836387863) (lf 131952670539816) (lf 47830836387863) (lf 47830836387863)) (lf 2039961) (lf 47834259308566) (lf 2056403)) (node (lf 53330676293663) (lf 35738289143856) (lf 139103322218709) (lf 909375))) (node (node (node (lf 1543626759) (lf 3277119) (lf 1543626759) (lf 1543626759)) (lf 483375) (lf 8560262142083443753096) (lf 9076870068535266394278)) (node (node (lf 44533509529617) (lf 138548129792016) (lf 44533509529617) (lf 44533509529617)) (lf 132503030833321) (lf 123709085573265) (lf 131957436235982)) (node (node (lf 118208171532423) (lf 123158187999296) (lf 118208171532423) (lf 118208171532423)) (lf 12819325083) (lf 123709622509721) (lf 16712130791)) (node (lf 123708011454609) (lf 55531042086981) (lf 6107619359) (lf 3162371))) (node (node (node (lf 22541666164743) (lf 3260747) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 6241755149) (lf 132506789388457)) (node (node (lf 10403094675) (lf 1376296) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 6107619411) (lf 141303419363537)) (node (node (lf 10268876937) (lf 125358553464916) (lf 10268876937) (lf 10268876937)) (lf 11658900736126696718380) (lf 9150562459341049888920) (lf 1007707)) (node (lf 95119098552453) (lf 1026932878649892996) (lf 141302345474209) (lf 3195157))) (node (node (node (lf 110512261111943) (lf 3293535) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 7449747535) (lf 62129722466349)) (node (node (lf 10182836929063844724740) (lf 116558836432926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1564851) (lf 50583239688212) (lf 1007699)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (lf 4362592287) (lf 1810525) (lf 141304224768221)) (node (lf 1324083581899038726) (lf 127008023060679) (lf 55531981545509) (lf 3293473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x264603c8081001d 0x264e3b986ff09f1 0x265603e8087001d 0x1e563cc870d0f29) (w 0x54a3ccc0fb05dd 0x19c003499781f6 0x1c3c30e499980be 0xa3c05a46178c2e)) (q (w 0x1c6c392863e8c3b 0x267635387a09337 0x143c345803107bd 0x1ccc3b1878f0a16) (w 0x37c0b7499f89ce 0x268e03781569343 0x143628a87110a19 0x1ccc3c7871f0a1d))) (q (q (w 0x269626c84fa8a2b 0x14a42958745081d 0x26a63ac8776934f 0x14a629487190a5d) (w 0xf44288452f87f2 0x1e9449f49ab8216 0x1ecc4a449ad8f4e 0x1e3a4d6c9ad12fa)) (q (w 0x17c431449af8e2a 0x15642ab894e9363 0x25ec2aa89568aaf 0x154c46845578aae) (w 0x155e2ab88d91196 0x216a4d9c1090a1d 0x6c448149b59146 0x1cac3aa41b1837a)))) (q (q (q (w 0x26e63978754936f 0x26ee4a7854f12b9 0x26ec2aa854b1295 0x26f645188189377) (w 0x184a4dfc7030c0d 0xc6c48849c18cca 0xc5446449c3862e 0x190a4e2c9c3118a)) (q (w 0xffc29649c787fe 0x272e1e4850a9393 0x1e824e6c4d909f9 0x1cec4d949cf8eb2) (w 0x274620085289367 0x1fd24e9c765068d 0x275643d87f59146 0x275e470810911cd))) (q (q (w 0x17b24ecc3c90a19 0x1a2c3ca49db8992 0x1f363e687ee93bb 0x1fbe395873312c9) (w 0x277e39a87331251 0x21824f0c6a70da5 0x904223881f1102 0x2796082800e93c7)) (q (w 0x233a4f3c401001d 0xd943c949e98b66 0x1f4441049eb8e6a 0x1c4429648218482) (w 0x27be382860693db 0x1faa4f8c7650491 0xc6c48747eb913e 0xc6c46f49f38622))))) (q (q (q (q (w 0x1fc63e887f093eb 0x24924fbc6910f29 0x14b24fcc92d037a 0x19cc3ca49fb8e4e) (w 0x27fe34586f093fb 0x178a500c7630af9 0x1c1c27e4a038b42 0x207e40f8240940b)) (q (w 0x113a503c48d0d85 0x1c4c3c74a0988d6 0x283638082f09417 0x283e34982bf0df5) (w 0x284620283fb1299 0xbca4f2c10b13c9 0x15d43944a1383a2 0x41c081800e942b))) (q (q (w 0x22e0458160942f 0xe9250cc35305d9 0x1dd250dc2930326 0xd4c4d44a1d8eb2) (w 0xc7c18988c6943f 0x288e1e786189443 0xbba512c7670e51 0x3740074a278e0e)) (q (w 0x28ae12387689453 0x28b622389b51129 0xecc20e4a2f8d6a 0x28ce1bf83a29463) (w 0x1f1251ac0711149 0x9943504a37913e 0x92251cc6130c32 0xbc0f64a3b86d2)))) (q (q (q (w 0x28ee1b18a3a947b 0x111c0038a3710b9 0x28fe1a08768946f 0x2172520c3d91471) (w 0x1bf43024a43913e 0x291e34b8612948b 0x181a524c6970c29 0x1f443e74a4b83a2)) (q (w 0x1f4616e80ec8f9f 0x111c3eb88a110b1 0x1c0c30147d78132 0x1ca2527c4f9149b) (w 0x1ad43d04a5185be 0x1ca42bd876894a7 0x295e042843e94ab 0x1dca52cc1d10449))) (q (q (w 0x1d8c3944a5b8eb2 0x297e0e8860894bb 0x24e2530c70709f1 0x175a531c9410772) (w 0x1a542274a658952 0x299e37c86f3090e 0x29a637c825f0de1 0x29ae39785370ea9)) (q (w 0x29b63788a690d45 0x694537c3530749 0xc4c49e892b14e3 0x29ce37c82930632) (w 0x1cc53ac2a70451 0xc6448b893d14ef 0x7d4539896f0416 0x29e6254842094e7)))))) (q (q (q (q (q (w 0x121c5394a7b80e6 0x256c2a6840d129a 0x1cfc3aa863b00ae 0x1cc2104a738c6e) (w 0x29fe33e877494fb 0x239a539c5b314e5 0x18dc39f8a7314d6 0x29cc39788e694e7)) (q (w 0xee427c4a739182 0x185433987729503 0x2a1637f84fa9507 0x1624543c3530eed) (w 0x206c1204a898eb2 0x1c3e287c71037 0x1f1c3e280069517 0x2a0e3968a82951b))) (q (q (w 0x24f2547c72d0c25 0x1c1c27d4a918632 0xec254ac2f11527 0x2392142c28504fe) (w 0x162454a4a9780e6 0x2a6653988c101f6 0x250254dc07302b1 0x7240e88a830632)) (q (w 0x18dc3bb83531532 0x1d6453985890c72 0x3b2539c20b11be 0x29dc4c04a998af6) (w 0x107a54ec91b1282 0x19d43b94a9f8772 0x2a8e039841e9543 0x2382552c4950df1)))) (q (q (q (w 0x29ce5398aa78626 0x2aa62d985bb1201 0xcc555c46307b9 0x2892556c6150dea) (w 0x9242278aaf89d6 0x184a558c68f0d1a 0x8441808ab1155a 0xcc0f64aad89e6)) (q (w 0x184c18982591563 0x1cfc55686eb0c2a 0x17343b583930f76 0xee4497474f8e9e) (w 0x249c5518aad924e 0x162454383e3121e 0x2ad6410889c9567 0x2aca55bc11702a5))) (q (q (w 0x18ec31b874f0626 0x10141ff87590c72 0x1d3e1058a731182 0x13fa559c45b0ee5) (w 0x81c1244ab981de 0x19d43d88932840f 0x16243b9892f124a 0x3ec2c484fe9577)) (q (w 0x255255dc7591576 0x298c1dc87b11542 0x29cc3ac85891576 0x1d3c1ff88ed1182) (w 0x2a0c0e48a9494c7 0x243a541c75901f6 0x1ec4192893314f6 0x298c5418927124a))))) (q (q (q (q (w 0x230431c863707c6 0x1d3c2c483ff14e6 0x1d3e23683dc864b 0x88a192c3130649) (w 0x1cc53a88bb054a 0x3ec38082ee8447 0x1dca531ca8706a6 0x180a541c4fb0dfe)) (q (w 0x1ec44714abb8dfa 0x2af60c981588f63 0x1dda42ec85d088d 0x294255fc4f90dfe) (w 0x29a413f82490eca 0xcc1ee4a698df2 0x2b0e13081ec9583 0xf74235879505ea))) (q (q (w 0x88a562ca8f0066 0x1e5437984650192 0x2b1e1dc8aa28447 0xac11186911302) (w 0x29dc0e481f1004a 0x2b1634b8ac48447 0x247c15584af0da9 0x9406482231156)) (q (w 0x9240f8828704fe 0x1a443c2847508ce 0x1d940fa86730d3a 0x1bc453288f08447) (w 0x7ba564c57f08ca 0x1e54565c2f504c2 0x113c56282231592 0x69418087290ec6)))) (q (q (q (w 0x1cac11684f307c6 0x2b1618c88e28447 0x2b12564c3010e51 0x1d5429088e50446) (w 0x18e431d86370e7e 0x1cac460840507fe 0x244453d89448447 0x3ec0ac4acd9272)) (q (w 0x15c18489a6959f 0x88c3a9840507fe 0x2b4e532891295a3 0x2b4c56aca7711c9) (w 0x1e5c478857f034a 0x3c0198a8f1596 0x15c568871f09da 0x2b3439586390c6e))) (q (q (w 0x88c3d387a3045a 0xf8c0fa88c107fe 0x1a5c18981ee9597 0x99439484eb089e) (w 0x8b41808acb0efa 0x1cac20286390e7e 0x29dc46f42238446 0x2a765638a9c9597)) (q (w 0x238a566c0fb05e1 0x3ec4704ad1834a 0x12a425788b095a7 0x7d456588e295af) (w 0x22aa565c20b1182 0x56456cc07300de 0x2b2e18c8aca95b7 0x1f163e387c51331))))))) (q (q (q (q (q (q (w 0x23923e3c6990c29 0x1e524cccacb07fe 0x299e2328a6704b6 0x1d9422782490d22) (w 0x84418087290ec6 0x1e8c3aa852114d2 0x18ec31b873f12aa 0x1cac20283ff0c72)) (q (w 0x1a745338a689597 0x299c54e891e94cf 0x1d9422782491492 0xc6418087290ec6) (w 0x1cac0fa83e30ea6 0x18dc02b873f134e 0x10141ff86390c76 0x292454e49a78422))) (q (q (w 0x1e9c3d1891f089e 0xf8c27585210eaa 0x185454e4a498e56 0xc0448f87290efa) (w 0x7d43aa87a70f46 0x148c4d347a78e56 0x1cfc1f18a490f4e 0x101431c863703ea)) (q (w 0x88c10589991596 0x161c27c42239182 0x1f043df80068c73 0xc9411188f48f4f) (w 0xc962d988e88447 0xb7c1a342238446 0x1f06134836a8f7f 0x239a4ccc0f702b1)))) (q (q (q (w 0x74411342238446 0x29262cd844e934f 0x299e288850f08d6 0x142c524c5a31491) (w 0x299c06e800f0062 0x101429b84e50a56 0xc9439580570e7e 0x29a653d893894cf)) (q (w 0xc92533ca670445 0xf6430c4a9d87fe 0x1cc15389549597 0xcc0074add874a) (w 0x2b86039815695bf 0x2b8e134833d06dd 0x1dda572c1170a55 0x2ba61778ae78e02))) (q (q (w 0x23d23f9c8a10fe5 0x2a6c46f4aeb94ce 0x1394184852a95db 0x88e111873f0a6e) (w 0x1dd2577ca1311d9 0xe9414986f50ce6 0x1eec3ac81a506a6 0x121c2e68a670726)) (q (w 0x2bac31b863b1182 0x2bc603989a695d7 0x1ca2579c5b3122d 0x238257ac4e905c2) (w 0x2bae562831315d6 0x23d257bc20b1221 0x299e5338aeb14e6 0x15c53382230819))))) (q (q (q (q (w 0x299e15388f08447 0x31a111ca9d0445 0xc7c1114a738102 0x2a7655886128447) (w 0x23a2575c02b03d9 0x14ac4744af987fe 0x228c40c824095f7 0x2ad655a86b49033)) (q (w 0x23a257ec58911cd 0x13942954aff8a8a 0xd141a187289603 0x19f41ab8774868b) (w 0x111c4da887a9607 0x26d614380b490f7 0xdca582c2a50749 0x13f21b6c36d048a))) (q (q (w 0xecc28643738dfe 0x2c2624385e4960f 0x1442585c6730d9d 0x64c1d04b0d89ca) (w 0x2c463828604961f 0x1cc1144b1385e2 0x147c3818628962b 0x2c662568420962f)) (q (w 0x80c12089bd101d 0x90c1228390937b 0x192c2fa86429637 0xce41b74b1d8e7e) (w 0x2c862758526963f 0x4ec591c4ed0a59 0x4ec0074b258e92 0x2ca637e8772964f)))) (q (q (q (w 0x1b44584b2b8c06 0x1a9c3174b2d80e6 0x2cc62f8862a965f 0x211643388a31089) (w 0x278a599c48d0d81 0x18fa59ac6b10d66 0x1a9c3154b378bea 0x1a9c3144b398be2)) (q (w 0x2cf635386ce9677 0x17b259fc6fd0c51 0x2d0e2d08b418982 0x1dd25a2c4bd0bd5) (w 0xf8c3234b478cea 0x2d2e33a86089693 0x1c45a6c4ad0845 0x2d460538290969f))) (q (q (w 0x181a5a9c5331601 0x24421e4b558766 0x2d66345879096af 0x14425adc04d0c85) (w 0x191c3374b5d8212 0x197426486f896bf 0x2d8e23a80a096c3 0x190a3e7c7cf000d)) (q (w 0x2d962fa86490e8a 0x147a5b3c0710845 0xfa43174b6987d2 0x2db6201843c96d7) (w 0x22ea5b7c37f0739 0x1ca25b8c2a7054a 0x17c43164b73867a 0x1e425bbc3e916eb)))))) (q (q (q (q (q (w 0xb3a5bcc6730eae 0xaa446b4b7b84b2 0x2a42494b7d914a 0x2e061e781f096ff) (w 0x2e0e26486530879 0x2e164c082a91171 0x143a5c3c4ad1149 0xf2c3094b898b3e)) (q (w 0xd841244b8b8d1a 0x17d430d4b8d86ce 0x90c1238370971f 0x22bc154894486e3) (w 0x2e4e305878e9723 0x211a5c1c4031705 0x290e1e284471486 0x1e3c5cac71d0c35))) (q (q (w 0x2e664f88792972f 0x2e6e015826303e1 0x26d230ec4910c39 0x14ec29749b580a2) (w 0x29ae3a08a6a8a5f 0x288a571c78515c5 0x1cc43e34a238e6e 0x2b2e39b8aca8f8f)) (q (w 0x2e5a5aec73b16b9 0x1cdc5204b978e62 0x1f2e3e580069483 0x1a3e1c7c3000d) (w 0x205c12040078f92 0x90640e82408f93 0xb6240bc83105b1 0x20bc16c481d9066)))) (q (q (q (w 0x20be42c844685b3 0x111a418c85b088d 0x2184223483390be 0x111e431844690b3) (w 0x138a42dc86f09c5 0x221c2f944e390da 0x218644585f290bf 0x17ca431c8890be5)) (q (w 0x22843f345f3910a 0x2036450880c8fcf 0x1f22427c8a1109d 0x228416c47c99142) (w 0x20be450882e85b3 0x17ca271c8a109c5 0x228c3ef45f39142 0x201645188048fbf))) (q (q (w 0x20c23e1c8a30f85 0x227c3f048319146 0x201e44f88068fc3 0x211a408c89f1021) (w 0x227c4294847913e 0x205e44f881690a7 0x212242fc89f10bd 0x22643ec48499132)) (q (w 0x20a644c88288fb3 0x902003c899000d 0x226441942419132 0x1f5644087d49067) (w 0x212a3ffc8810ffd 0x220442a484b9102 0x21ae440886a90ab 0x21fa436c88110ed))))) (q (q (q (q (w 0x22043e5486f9102 0x216644088588f97 0x1fda405c8411015 0x210440a47f79082) (w 0x1f9642087e4902b 0x200241dc8411075 0x210441648019082 0x2106225899e905b)) (q (w 0x2c4a43bc70505e1 0x27bc176487f83a2 0xf44007488183a2 0x167c287850d09d2) (w 0xd4c47a48858e66 0xb541698a8a910f 0xbcc17781cf1113 0x19741e7843e9117))) (q (q (w 0x1d1c32148998992 0xdaa450c20b113f 0x1e3c37d8765057e 0x197c398868b0f2a) (w 0x1a7c13487929147 0x1434236871f133f 0x167c28a87330a1e 0x2e761bf83a09627)) (q (w 0x9445cfc45b13c5 0x24c25d0c6050c0e 0x2a325d1c92707d2 0xaac1d14ba587d6) (w 0x2ea61a988e0974f 0x178a4cfc99f0f1d 0x12b436a4bab897a 0x2ebe0e882ec975b)))) (q (q (q (w 0x2eba5d8c3b30a25 0x1e825d9cb470e02 0x1d5c3238bb58d4a 0x6945324bb78e3a) (w 0x74c42183c29773 0x2eee3028603105e 0x18125dec2a70749 0x136c51b4b299652)) (q (w 0x12a42114bbf89ba 0x2f0e1b288e29783 0x1a7a5e2c4a70bad 0x28141774bc784ca) (w 0x1e4c12f89f09793 0x7ec54549f18f2a 0x1a943674bcb83f2 0xb0415b8248979b))) (q (q (w 0x8ac02d80ce979f 0x2e6e10c81c91736 0x2f4624e84a7088d 0x1c225e9c677088d) (w 0x19dc366479b8f36 0x2f5e38f852c97ab 0x2de63668b790f41 0x2f663e4883506b9)) (q (w 0x2efc27d4bdb839a 0x53c2ea849d094e 0x22e22eac06700be 0x1fb25eec905036a) (w 0x2f860938bdf800e 0x8a407c80f30082 0x1a225f1c15902ae 0x111a5f2c8591122)))))))) (q (q (q (q (q (q (q (w 0x2f442eb85870b6e 0x1744530833697cf 0xd7c3b0800502c6 0x205441d88210406) (w 0x19dc30084470fee 0x8ac11482550b5a 0x298608e87ce86bf 0x55c5f180f901e6)) (q (w 0x64c55b4be982b2 0x2fae2c084f8956f 0x2a3407985cf09f5 0x2fa4033805f177e) (w 0x129c24e8be710ba 0x15fc4fe4be78b5a 0x2fb62eb86d517d3 0x54a5f7c5ff0e11))) (q (q (w 0x13f25f8c0f30232 0x18043568bf3977e 0x175436a86d30cee 0x8a400b805f029e) (w 0x17c10145d5844a 0x19dc223835f102a 0x1b542db86a70d5e 0xdd42d685d316f2)) (q (w 0x5042ea81f50616 0x250447d874905b6 0xb8c0d28199127a 0x2fb21afc7350ed6) (w 0x17343de835f17ce 0xd7e18688e70d8a 0x2f122eac28316f5 0x4e40074b798b0e)))) (q (q (q (w 0xc345684be7827e 0x2fde00387e297eb 0xb74295813f001d 0x9640f842dd8e36) (w 0xf4416e82fd1736 0x14d427282190a22 0xb7623780a083e3 0x180c30281d30785)) (q (w 0x20bc43885948e37 0x279c2964b9b8ace 0x7c40a081050216 0x1d2429a8a3311ba) (w 0x1cd445388e511c6 0x12bc254849509ca 0x23ba0f8cbf517da 0xc2c1ff81f51672))) (q (q (w 0xb6c0a085350a5a 0x139447688e50e92 0x71447183a306ea 0x1ef45f684a903e2) (w 0x2fd436285cd028e 0x2f620f8c30d06be 0x7c4474435f84ae 0x279e1fe843683e3)) (q (w 0x2cea59cc5a31395 0x180436a4bed8be2 0x12a4211822b17f3 0xe944714bfb80e6) (w 0xd945688bfd8692 0xffc47741f183e2 0x30061dc842297ff 0x19cc3664c0380e6))))) (q (q (q (q (w 0x301e18688e2980b 0x4740ab4c09854e 0x30240f84c0b80be 0x3026080815483e3) (w 0x14ac1f1853514d1 0x23ea534c4e50a62 0x16ec5348c0d8282 0x2392534c749054e)) (q (w 0x45c4e84bff97fe 0x4140858153001e 0x29a2607c50f01de 0x1a9c3664a69861a) (w 0x304e09f89d09823 0x2d1a60ac58914b5 0x19d460a4c178eb2 0xc344a489411276))) (q (q (w 0x20d41ac4c15854e 0xccc4108bd086b3 0x1dec3b985d70eb6 0x19d42c48b289833) (w 0x30560f88c149837 0x1d6c199882f06b1 0x1dec3b9849d094e 0x306c33a81cd0daa)) (q (w 0xb8c4768c1d8b12 0x1b4a60fc8f50726 0x2f442238c21890a 0x30540f88c1e9847) (w 0x1bf43ad8bba983f 0x2eec2e787729777 0x2fec36a849d094e 0x259c4af8bbb8cea)))) (q (q (q (w 0x2fee60a81f1183e 0x307e0d28c1d1281 0x1b3c1d1827b1831 0x306c33a8c1d039a) (w 0x23d460f88ed0b12 0x160c6114c1b85c6 0x129c13d88211832 0x1b54367834d06aa)) (q (w 0x19d40d283a50746 0x306c4b3895f1276 0x2fee0f88c1517f6 0x216440f832d0f41) (w 0x29a65348bfa982b 0x8ac30480670785 0x306e3ae87769833 0x29a447a8bbb11d9))) (q (q (w 0x23a40f88bfb09e6 0x26ae39d89aa83e3 0x2c9a534c67514b5 0x9d43d04bbb8286) (w 0x1d5c5da4bfb84e6 0x1e4437b8375176b 0x1eac1b284cd0762 0x68c4788ad1114e)) (q (w 0x1cd433982930326 0x89c02087a6983b 0x3e4079860102ae 0x12cc27d84f900da) (w 0x2244417886b09b6 0x115c23e8687111a 0x307447a4c1f8bae 0x30762098251183e)))))) (q (q (q (q (q (w 0x308e3d086a50ded 0x89a612c2db05f9 0x309e02f81570082 0x12cc614c83110cd) (w 0x30ac15288e29857 0x175c23e830d0b5a 0x293c1df841317ea 0x300a60ec1f1183a)) (q (w 0x1a1a616c8e50ba6 0x115c617c82f111a 0x136c5404c3184a2 0x11f41288c31183e) (w 0xee44724c1f8bae 0x30b460f8a4f1867 0x30ba60ec1f1183a 0x1f244114c1f84a2))) (q (q (w 0x182261ac2b1185b 0x2ed437b4c37803a 0x149a61cc791176b 0x1a1a61dc74507fe) (w 0xfe42274c3d84a2 0xf0c3e7884c987f 0x14d42954c41803a 0xe3c5a84c4389ca)) (q (w 0x92435c821111fe 0x310c459896312c2 0x30941b483630e92 0x5640ab80ef022e) (w 0x18242f881c90442 0x30ac22984570c06 0x2d4620987350526 0x24ec08b87491885)))) (q (q (q (w 0x2d4403682a502ae 0x2d4623e85bb0b5a 0x2d42622c01d02b1 0x175c60e81f1061a) (w 0x10142274b5197ea 0x17c439489530ec6 0xb6c30185310bde 0x50422884530e92)) (q (w 0x23f46158c3109ca 0x111a615c7351296 0x1fc661381270fe2 0xe8422383791041) (w 0x9bc1584c47852a 0x311c41782491046 0x30941a4836906c6 0x34c3f881c9049a))) (q (q (w 0x12840ac815701de 0x11f40f88c2b00e6 0x30ae2d685bb0e6a 0x311e15284ab1271) (w 0x182409383bd17bd 0x55c0ac80d3184e 0x311c6154bdf80e6 0x175c60e8b51061a)) (q (w 0x1d845294b5197ea 0x86c316889506f2 0x2f7c2ff883113c6 0xf8c4ac8aa30942) (w 0x1d240a085311886 0xa54618890d09ca 0x16b41868949053a 0x2d444b3847d0b76))))) (q (q (q (q (w 0x7c460e8bf50bae 0x3076416844696a3 0x2fec12786810562 0x26a42d685b70ee6) (w 0x6940d18c2b8eb2 0x30ac1a689e29863 0x11f44d4824f17f6 0x1dcc34085ad0bae)) (q (w 0x18b435a4c2b8eb2 0x1040218c150bfa 0x55c0798127184e 0x16ec615806d02b2) (w 0x1fb44d4824f17f6 0x16b442c889b1066 0x11f43ac87730d02 0x40804c158bae))) (q (q (w 0x20cc3ee87ed024e 0x5640ab80d3105e 0x11f41718c2b00da 0x1a042d685bb0bae) (w 0x7c460a87590ee6 0x1a041df8a4e982b 0x311e1a68c1a9857 0x2cae34084531655)) (q (w 0x12ca624c84b1055 0x2fdc0804845908a 0x7c46188c1497ef 0x7246124b5196a2) (w 0x30c6021862c982b 0x312e13a82711661 0x313603380f902b1 0x2efa627c5f10c09)))) (q (q (q (w 0x314627d84ff077e 0x1204629c4850c51 0x31160338c4498ab 0x209a618c0411861) (w 0x114c1e14c57951a 0x316e2f8860298b3 0xbf261bc1d3186d 0xc344a487351476)) (q (w 0x31760ac80ef05b6 0x1f7c41885870201 0x9bc06982b1104a 0x74c62e815702b2) (w 0xb8c0e4824d0442 0x116422e86088fbf 0x21d4079859498bb 0x165642e8833151a))) (q (q (w 0x8f462fc3850f41 0x226c5fd82b10d6a 0x216437e883f105a 0x313c3028833088e) (w 0x17443ef8c5d183e 0x1f5a3efc5b70ace 0x2f8401f80c108be 0x1fc222fc0d303a6)) (q (w 0x564069845f18ba 0x1f7c036829f02ae 0x173c2b385bb0b6e 0x354271445f8ba2) (w 0x2d423ebc4f50ad2 0x180a22fc1f108be 0x1e4a38dc71b09ee 0x1fc617e87df8e42))))))) (q (q (q (q (q (q (w 0x40241fc45d183d 0x278c12085870fc6 0x30941a483a106f2 0x55c0ac80ef01a6) (w 0xb8c0e4822103a6 0x1cd414e8295034a 0x294a120c5b70ace 0x278c4188379112a)) (q (w 0x31743028c4f0dfa 0x16dc41f82411137 0xa545a881f10ace 0x1c6a120c45f053a) (w 0x1e8421086b50be2 0x211c1bc87610086 0x21744f18595112a 0x14d44ac471b9062))) (q (q (w 0x108c39d84e50a1e 0x1c6c2c3845912ce 0x74c0ab815901de 0x16dc41f889b0442) (w 0x6942bf85cf0ace 0x7c4120829d052a 0x180a120c45f16a2 0x1cd43f8445f88ba)) (q (w 0x1fc639d89668e37 0x30c241fc3ff0c79 0x13942894a538be2 0x318e339878e98c3) (w 0x26415885cf0181 0xfc3f187d91052 0x5640698bf70202 0x8840e985d102ae)))) (q (q (q (w 0x2fec2c58589049a 0x16dc418403f8eb2 0x17c404cc203101e 0x34c5fb8c450c0e) (w 0x2fec113815702b2 0x1dd2060cc270eb2 0x3023ecc683049e 0x20bc41182b100da)) (q (w 0xb8c01f8bf50b6e 0x2fec2c1858b0b12 0x1f7201fc7590fb2 0x5640698101105e) (w 0x30611081d302ae 0x1dc43eec3790741 0x16dc060889b13c6 0x1624171803f034a))) (q (q (w 0x1f645fd85830b16 0x17f4384403f8eb2 0x1dd23f1c76d0183 0x125c21048299576) (w 0x31160698bf69137 0x1f663418a450fb1 0x7c45a8803f0481 0x844185403f91da)) (q (w 0x291600d82268483 0x2d4607980d909f5 0xcb4632c5b713c5 0xe8c1be83a50746) (w 0x162c2c183a506aa 0xe941968bd898cf 0x20544264c698746 0x313c60ccc190406))))) (q (q (q (q (w 0x89462e8c2717be 0xe9463481cd04ae 0x74c033822a97bf 0x313c0398c1898d3) (w 0x95c112822b18ba 0x2f7c6058bd9039a 0x2f7e1d283a3065a 0x306627285351391)) (q (w 0x319c5ef837d0745 0x309c04c4bdf85c6 0x73412b8225189e 0x161c2c4832d17b2) (w 0xe8c1be82e30b02 0x26601f8bdf074a 0x55c0ac80411889 0x1cec4734bdf8452))) (q (q (w 0x1fc639a87f0984f 0xc2a04cc099180d 0x3bc60a4c67842a 0x26260ac1590456) (w 0x1394607409997ea 0x303e47288e70a6a 0x303c0398c6917bd 0xc2a607c03f05c6)) (q (w 0x15c2984c6b8282 0xdf440c4c6d8616 0x303e6138c0e98df 0x12cc0798a8d10d1) (w 0x21a602f806d18a2 0x309e60a83491351 0x293e2298457149d 0x31344348bfd1829)))) (q (q (q (w 0x7c42eb847d149e 0x31c61f1852897fb 0x158c0ab841f022e 0x2ff420980730772) (w 0x26401f85cd028e 0x1dca5fecc0f09e6 0x217427c856f0c02 0x2d440208a8d177e)) (q (w 0x21a40ab822b0452 0x2f6a639c47d189a 0x8ac114832d04ee 0x252443483a50746) (w 0x175c527847d18e6 0x2b940ab4bdb989a 0x2f6c20980730ac6 0x2ff438587110e6a))) (q (q (w 0x7c417185cd028e 0x303c2798099007e 0x1045df4ae5861a 0x125c0ab822909f2) (w 0x56407c8423149e 0x2b925edc0730772 0xd546374ae597ea 0x238c1d283a3188e)) (q (w 0x2cac2598867007e 0x7c404c85d708fa 0x1fac09344b380da 0xe8c62382771036) (w 0x56406982290082 0x1cec6134bfd82ae 0x7342dd8bfd1276 0x1cc2594bfd8456)))))) (q (q (q (q (q (w 0x12ce04c803f17fa 0x211662c84531089 0x894304827706bd 0xdf45ec435f865a) (w 0x2114196835f039a 0xe8c1a48c1500da 0x11f463482e3074a 0x14a21afc7f10bae)) (q (w 0x113c4d583f917ce 0x13942d1859b0a6a 0x24ec49c88fb1292 0xfc0f885bb06be) (w 0xd7e259809915ca 0xb8c1af807317bd 0x1e821afc03f18d2 0xc341af44b38ec2))) (q (q (w 0x16ec4348be286bf 0x31342eb8a4f08fa 0x26401f81f117b6 0x264a01fcbf506be) (w 0x28da04cc45308ae 0x31342d78c0b17e2 0x2164448868483e3 0xfe01f88ec86bf)) (q (w 0x31346058bf11515 0x1f761a687dc8fe3 0x211614a829d103d 0x21a635c82110c7d) (w 0x14aa01fc03f11d1 0x14b24c9c7491776 0x2b963a484010286 0x9225edc4db09f1)))) (q (q (q (w 0xef420f4bdf871a 0x2f9e2f8860697c7 0xec25fac763089d 0x13e2165c2cb036a) (w 0x139461d4bfd89ae 0xffc21e4c0f8a6a 0x113a613c653182b 0x169a61dc4b90986)) (q (w 0x1d943c84c59889a 0x28ec349879098df 0x31345464c738492 0x107a605cc0b17e2) (w 0xc4c01f4c758766 0x143c5048510807f 0x16dc2d688589413 0x16dc2d6885c98ef))) (q (q (w 0x31ee12789e298f3 0x284635b8a110c89 0x175a5f5c4db17d5 0x143a63ec5870942) (w 0x56263fc4e50a6e 0x5fc0ab4c8181de 0xb0c15c82489907 0x45c1f18530990b)) (q (w 0x14c43918642990f 0x322e27289aa9913 0x10d2646c3cd087d 0x10d2647c43d004e) (w 0x4142884c9187c2 0x32563ac899c9927 0x1b3a64bc5750ed1 0x32663028b310436))))) (q (q (q (q (w 0x326e20081430a51 0x326264ec4ed001d 0x1b0264cc5f10d4e 0x120420e4c9f8912) (w 0xf9c6294497892e 0x328e1f185269943 0xfca652c46d07bd 0x212c4484ca7808a)) (q (w 0x32ae3428ca9878a 0x8e2656c47d0bad 0x11ec3144caf80b6 0xf8c20e4cb188fe) (w 0x33401080ca9967 0xf0407c84fe996b 0x32e61a98774996f 0x1a1265dc597089d))) (q (q (w 0x49265ec7c9111a 0x28265fc0070fda 0x8606580cd0042 0x2d2660c4b70bd5) (w 0xa2e0c6818b0516 0x97401484730141 0x1442661c0c7019a 0x19d43674cc58e5e)) (q (w 0x332603e800e998f 0x1e3a665c3ff1649 0x167c2864ccd8f52 0x3346345878e999f) (w 0x334e29f812f0a55 0x1bea5adc04b16b5 0x19cc3014cd58d1a 0x336609a852a99af)))) (q (q (q (w 0x15c144863b042d 0x1aa41f3862899b7 0x2e061e88b8099bb 0x337e3d388430789) (w 0x63a670c6990f2d 0x79c30a4ce3816a 0x88c31f4ce58d1e 0x17d430a4ce78c7a)) (q (w 0x192c2fa8a8e99d3 0x4dc09e800e99d7 0x33be272852c99db 0x15345c0cb810a19) (w 0x33ce10a8b1c99e3 0x1cfc32585f519cd 0x46c09087ce99eb 0x33e6272850a99ef))) (q (q (w 0x142a062c02b0189 0x2e0267dc547079e 0x1bc5a64b818a8e 0x33fe13f821699fb) (w 0x1bea680c59f0f29 0x1bc58c4d038992 0x34160a18cee9633 0x17aa683c58b14c9)) (q (w 0x342e29d8d098992 0x34362b3856d09f5 0x1cb4687c5f50e51 0x344e1a98bb29a23) (w 0x143a68ac7590e11 0x1cbc68bc50b0062 0x346e0d985e69a33 0x26ca68ec28f031d))))))))) (q (q (q (q (q (q (q (q (w 0x14ec2f149b38a96 0x1c2c2874d1f8992 0x133c2f44d218a56 0xfec31e4d238f52) (w 0x349e3a2883e9a4b 0x34a62f5848b031d 0x2722695c26503d9 0xf3c28849c98e8a)) (q (w 0x34be1ff843a9a5b 0x1a44648cc8f1921 0x34c668184c90a76 0xd2699c7331711) (w 0x14dc2954d35813e 0x6bc0454d378e82 0x34e629e852a8117 0x195c69dc73f0ea9))) (q (q (w 0x1cac2a48b889a7b 0x143c23585109a7f 0x350e15283a29a83 0x351639f86510ea9) (w 0x14aa69dc64b1a75 0x14a26a3c52700aa 0x351a6a4c13f080e 0x352e3a084e50a6e)) (q (w 0x1d0429e87af0ea9 0x353e34586149a9b 0x178a6a8c2f50c29 0x11b43c74d53892a) (w 0x1c6430587549aab 0xf7a6abc515199e 0x34b26acc68b0d22 0x1ccc59c4d2d8e6e)))) (q (q (q (w 0x356e27285351673 0x10ea203c4070a61 0x1cc46684d5d8806 0x357e38f879299a3) (w 0x1eb46b0c1bd0bcd 0x35960cb83a09ac7 0x4246b3c3cf0a19 0x31be3458c6e9ad3)) (q (w 0x34b26b5c26b0d41 0x17d430c4d6d89d2 0x2d663988b589adf 0x119c285871f0f1d) (w 0x19126b8c73308c6 0x29fa6b9c74507fe 0x12b43694a7f86aa 0x9a43504d758556))) (q (q (w 0x35e615386d29aef 0x12e432e83cf0869 0x72430b4d7b87f2 0x35fe35d86f29afb) (w 0x149a6c0c07d02c1 0x153c6b44d83881e 0x33e61e78cf89ad3 0x184a6c2c4eb0a55)) (q (w 0xa0c3614d878e46 0x186469586129b13 0x10fa695c7110e46 0x40c6b64d8b8992) (w 0x1e5c33986d49b1b 0x364624a85e89b1f 0xc2a6c9c7a913b9 0x1ccc2854d958e92))))) (q (q (q (q (w 0x1d245804d978b3e 0x366e2bf87969b33 0x7b26cec8110405 0x21421b4d9f84c6) (w 0x323c23683e09b43 0x102c64e43e1886a 0x368e3a285290a56 0x147a6d2c2830d81)) (q (w 0x1342084da789b2 0x36a621a843f091a 0x18fc32087450819 0x36b62b384469b57) (w 0x1d1460c4daf88ba 0x29463a38a509833 0x2ac24dcc5491371 0x1c7430a8a8f04c2))) (q (q (w 0x1e8c34589dd0f1e 0x18b413c81fe9563 0x17d44504db18c52 0x2dfe25d8b7e9b67) (w 0x36d607a80fd0f9d 0x1f4255fc589157d 0x1a226dbc4e9020a 0x28026dcc1d106a6)) (q (w 0x922500c59909d6 0xe3c1c68a3b19c2 0x36ee19f817499c3 0x36f625b84c1089d) (w 0x1e3c13483390491 0x1f3c6d74dbf8f26 0x1ddc17787750036 0x22241774dc185da)))) (q (q (q (w 0x33e639b8cf89113 0x1dda6e1cdbb0315 0xaf411c4dc586ae 0x14a2041c08303be) (w 0x186a0efc1350a7e 0x193c6d94dc78d36 0x272e2ce89ca9b67 0x1dea6e4c2551979)) (q (w 0x372e1ab82ed04aa 0x26a26e6c47b07e9 0x14d46454dcf8afe 0x2d565aa85129917) (w 0x181259bc211166d 0x1b40ac4dd18ce6 0x37560f387c69ba7 0x375e27285351a59))) (q (q (w 0x376633983490f2d 0x20fa6edc4910d81 0x116c20e483f8bea 0x377e419885a9bbb) (w 0x26926f0c6850ee9 0x121c6d54de38b12 0x12342064dab8c82 0x1d526f2c8a10c7e)) (q (w 0xd244fe4de78aa6 0x2c1e0778b0693fb 0x152c2cf8d5f1711 0x151c2f64d5f8e66) (w 0x1d1c59b4de98992 0x117422a86d4966f 0x37b61a98a1c9bd7 0x1bea6f7c34917d1)))))) (q (q (q (q (q (w 0x17aa6f8c691098a 0x2e226f9c1bb099e 0x2e2627287330a66 0x31fa6b5c4751ad5) (w 0x139469b4c7f8e5e 0x304e29d8c129a6f 0x363267cc53519f1 0x151c44c4d8d8a9e)) (q (w 0x339e39f8ce69133 0x35c267dc73719f5 0x1d0469c4d7188ca 0x31be3988c6e9a73) (w 0x3412688c73f1a21 0x14d46bd4d058e92 0x21062cd88409af7 0x30aa442c5471109))) (q (q (w 0x1cb45584c2b8b1a 0x36e61298db89563 0x31ca5dbc715176d 0x9343ec4c738e6a) (w 0x31662248c588fb3 0x25a698c7a91a61 0x45204ac0950012 0x191204bc1110016)) (q (w 0x293a088c6410e2e 0x196c558411588aa 0x191622a8b2a8c83 0x2c8a04cc58d0131) (w 0x161c2234a4f81ba 0x17c45254ab18b02 0x2cb451a88ca9497 0x2a046f78a5e946b)))) (q (q (q (w 0x7641784b239102 0x7ec02f82269657 0x37d616286fa9bdf 0x37de3c7857f09f5) (w 0x2a926fcc46d0f29 0x1cc0aa4aa58d4a 0x37f626585ec9bf7 0x147a6ffc46b1581)) (q (w 0xfa4700c4e10236 0xcc30783de9c07 0x19d43bd4d419a82 0x38161f486288ef7) (w 0x135c5d84e078be2 0x382e1418c9e9c13 0x383634983690f29 0x383e26485470bc5))) (q (q (w 0x5640ab80d31881 0x3400481129c23 0x385633b86029c27 0x143a70bc703076e) (w 0x38664f28513084e 0x386e2c68ab309f1 0x229a70ec24d03b9 0x2efa0cec8dd033a)) (q (w 0x19ec27d84ff0776 0x9e43694e1f8ee2 0x14cc6cb4e2184e2 0x389607d887e9c47) (w 0x1b34369825117c9 0x216e2b6885a9c4f 0x38a6024804d0a51 0x4e600581391b45))))) (q (q (q (q (w 0x181422d867913c5 0xffc5904e2b8c0e 0xf446d04b218e8a 0x38b60db818a9b43) (w 0x38be3e7885707e9 0x38c62de85c313c5 0x113a3ccc2d30f31 0x1e3a263c4c7097e)) (q (w 0x144a719c99f0d32 0x55a71ac70f0e46 0x38e608f8e37832e 0x26de3a087a3136d) (w 0x25c26b2c37f1ac9 0x233a71dc8d90a72 0x38ee71d85370aa2 0x38f64ad85451199))) (q (q (w 0x38fe35686b1130d 0xe8241fc64d107d 0x7fa0cfc37f033e 0x34c61887cb1026) (w 0x1d2c71d8e3c9c83 0x82c327863e9c77 0x74448b4e3d8bea 0x96437a4e4392d6)) (q (w 0x1e9c3e94e4584ca 0x2022723c0770fa7 0x7fa724c1db0f96 0x1b4a725c81b1022) (w 0x4ec2954e4d8952 0x37e2727c4ed0e92 0x1d8c2d24df988d6 0xbc2728c7910f2a)))) (q (q (q (w 0x2240074e5383a2 0x282e3908a0a9cab 0x2e1e46b8b871195 0x239a72bc19511b9) (w 0x15e40ba4e5981f6 0x38a40b04e5b81d6 0x4d46cc4e298266 0x20bc438858e9cbb)) (q (w 0xbbc00d8e489cbf 0x97c1d84e4985da 0x11f43664e6184d2 0x47c0a94e638d5a) (w 0x91c1b54e65832e 0x75c1764e678486 0x16c42d5885c9cd3 0x39b613a86b49cd7))) (q (q (w 0x1432737c3b5146d 0xf440838e718a9e 0x143401184369ce7 0x7d45a44e7587a2) (w 0x39de0e88a949693 0x38f273cc1f50c8d 0x1342064e7b8e8e 0x39fe0e8822a9cfb)) (q (w 0x3a0642e885307e9 0x55a741c1a30bad 0x3ec0aa4e85832a 0x3a2661484b09d0f) (w 0x3102745c67d13c5 0x2a7430a4e8d81e2 0x3a3e2708708953b 0x1032748c1971465))))))) (q (q (q (q (q (q (w 0x388a749c53d0aa6 0x139468b4e2389ca 0x181274ac59f0e66 0x208274bc25304ae) (w 0x2f2a74cc34b06a2 0x298a74dc2d305aa 0x2a3463c4e9d8b12 0x3a860d283a29d3f)) (q (w 0x215a6c1cd471b05 0xee45254ea38f9e 0x1d63e980749d4b 0x1dca3e9c8071035) (w 0x8aa753c75b0b0a 0x15c2074ea980e6 0x3ab617583a49d57 0x19d4757c1d1189d))) (q (q (w 0x3ace3e588129d63 0x18aa75ac1c905e5 0xfa45f64eb78436 0x3aee07d8bc89d73) (w 0x3af633c867713c5 0x103a746c0fb1d19 0xee427e4ebf80a6 0x3b0e0788a369d83)) (q (w 0xf0a762c2d305d9 0x2b341788ec781ee 0x1f3c42683c69d93 0x3ec1dc8bc89d97) (w 0x3b3e29985e49d9b 0x3b461dc858517b5 0x8aa769c2d517c1 0x12d276ac1cd053a)))) (q (q (q (w 0x3cc0aa4c299852 0xf043034ed78236 0xfc45ba4ed983a6 0x170c2234edb83f6) (w 0x108c22c85d69dbb 0x18462b4edf8942 0x12ca62bc2af00d2 0x45436a4ee186f2)) (q (w 0x14ec2f24ee38cee 0x278c19689ce9dcb 0x3ba603684b09dcf 0x108a610c47d1841) (w 0x9dc1144eeb80e6 0x3bbe153839e9ddb 0x3bc63ad85670ee5 0x3bce3ae834f0ee9))) (q (q (w 0x115c3444ef593c6 0x3be6357881a9def 0xd5477dc2a3073d 0x1b4c12886cc9dfb) (w 0x20cc43a85929dff 0x1072781c5c31e03 0x11647804f05876e 0x1dcc22a86cc9e0f)) (q (w 0xde440f4f098cf6 0x2cfc4ce4f0b86fa 0x386e26c8e1a967f 0x3c2a786c4ad1c41) (w 0x1c41cf822b0396 0x7d43174f0f854a 0x3c4e37e862a9e23 0x3c563e4883506b5))))) (q (q (q (q (w 0x3c5e13b827b0c55 0x26fa78cc2570da9 0x69c6a149bf8772 0x3c762c489a89e37) (w 0x2a3278fc0530315 0x4840aa4f2181fa 0x1141144f2380be 0x3c9e1fa803d1e4b)) (q (w 0x3c9c6d38cf71181 0x170c418844710a2 0x136427d84fd08b2 0xf0430f82a71a1a) (w 0x237c26c80ef09fa 0x33dc793851e9e53 0x3cae418844710a2 0x38c2794cf2911d9))) (q (q (w 0x164c4e7834d0d5e 0x3434610882f10e2 0x136427d84fd08b2 0x2e9a796c2a7073e) (w 0x104c7944ba78342 0x215c7934f2991e2 0x17c0a587cf0a3e 0xf8c38786469e5f)) (q (w 0x5241a4851f05fa 0xc2c1ba83a3073e 0x8a411581f50392 0x308479782db0e8e) (w 0x187c26c8c6901e6 0x19e47184f2f854e 0x1e7c36986cf022a 0x369a798c37906fa)))) (q (q (q (w 0x214c07f8f2701a6 0x16f4223885d0fca 0x74c11540ff9842 0x3b8c07fc0ff002a) (w 0x187c17182a71e5e 0x3cc477e8f2c83a7 0x308441788710b26 0x343427e8459054e)) (q (w 0x8aa771c4d909f6 0x74c7714efd803e 0x74e20988df11da 0x23c2796c4810a3d) (w 0x1e5a0e9cf2903a6 0x1dc47718985176e 0xa9c1cf86cf0ce6 0x3ca626c84fb0afe))) (q (q (w 0x147c0228ea31b99 0x3e407981490452 0x234a6e6c4d9029e 0xe8c1718dcd01fe) (w 0x261207fc457054e 0x3ca43b887351dc6 0x1b3c1a480ff09f6 0x1364153839f0da6)) (q (w 0xc2c1ba88df0c3e 0x23c4352841305b6 0x74c31a86310c66 0x207a07fc6530c9a) (w 0x1f2c13b832d04a6 0xe8c1d282290456 0x18c60a4814b0242 0x53c0ee82530749)))))) (q (q (q (q (q (w 0x147a319c229044a 0x373667b87cf07e2 0x369a771c56717b5 0x7ec1f882290072) (w 0xcd4197839e9b4f 0x36bc3014f29903a 0x15bc42e83bf09f2 0x1364318851f0902)) (q (w 0x3ca438480f301f2 0x13646e687cb151a 0x17c46d380f301f2 0xefc22f84f88c07) (w 0x369e2de844688bf 0x313c10d8b310d62 0x30f66e68893187a 0x21741d081491e59))) (q (q (w 0xd343848585066a 0x2a3440f875d188e 0x3cc07c84d90f96 0x15ae2b587089e5f) (w 0x1f2c43c8f290b26 0x12047804f319b9a 0x3cc408d851f1a1a 0xf0427d845905c6)) (q (w 0x3b6c2f884d909fa 0x111c1f78c529e63 0x313a629c4d91b9a 0x7e410e89e30d06) (w 0x8940e68b349e67 0x1c2416b8f331662 0x147c24085f10eb2 0x1614629811b1dae)))) (q (q (q (w 0x3cc4799c5f109b2 0x13f41e084fb08b2 0x307c6274f3189b2 0x147c1108d0d0902) (w 0x116461e811b1dae 0x136427e83c109f6 0x1db416b87089e6b 0x8842408c4f1742)) (q (w 0x314c08d8ed70a3e 0x11642f88f350b0a 0x136427e83c109f6 0x3cc447742d7852a) (w 0xa9c16b88ee8edb 0x21e42c9476d8eda 0x116428f8cf71a1a 0x3cc626c84fb09fa))) (q (q (w 0x10ec21c84c90ab9 0x3cd622285928abb 0x3caa79bc2770449 0x11647988d0d0902) (w 0x3ce626c84fb09fa 0x3ce42c285c31e55 0xf041dc84fb08b2 0x3ce630f84d909fa)) (q (w 0x3cee2c9844507e9 0x48467b885710f2 0xf8c2ae805b02aa 0x1d2c79881470a2e) (w 0x13ec22c83b309e6 0x136427e83c10772 0x1dd279ec6530c3e 0x80c3ae82270c02))))) (q (q (q (q (w 0x1f0c3e5880f103e 0x5540ac81210736 0xa5414e83c11dae 0x17ec19a87089e7f) (w 0x1d741a687750742 0x46c0a687cb103e 0x17c2ae83e30a3e 0x194c79e8f3f00b6)) (q (w 0x51c28b84f30e96 0x136427e83c10766 0x157614a829d0c3e 0x215c43c8f3b1e61) (w 0x11640aa812119ee 0x3cee26c84fb09fa 0x10e4066828f1665 0x3cea07fc0ff03a6))) (q (q (w 0x6dc07f805b1e7e 0x2dc44bc89090996 0x3ce414982a70aba 0x17e40a3876d0c3e) (w 0xf041dc83b31cca 0x13f207fc4d909fa 0x3fe07f84d91866 0x3caa0e9c481105d)) (q (w 0x74c43885931e66 0xf041dc84fb08b2 0x34342d984d909fa 0xb5c740455d8902) (w 0x1164362855d05af 0x136427e83b909f6 0x1db602f84811a1a 0x17c2ae82a705ad)))) (q (q (q (w 0x147c0aa8d0d0902 0x11642d980ff022e 0x136427e83b909f6 0x33dc76e40ff91be) (w 0xa547978c3c85af 0x117c30182a7053a 0xb8c26c85f11db6 0x180e07f80f301f2)) (q (w 0x1f3c28f805f1e49 0xd741ce4c3399ee 0x8a4101823f04ee 0xd760a4814b1daa) (w 0x136428f84811e4d 0x136461988570c62 0x36b21cec0f301f2 0x2a0408a8aa307ca))) (q (q (w 0x30cc1ce8c030772 0x30f607980f909b2 0x170c6d6ce6d0965 0x227440d8e819e16) (w 0x3e43e78a8d0f96 0xa5414e86c501e6 0x225c6d6881a9e4b 0x117c37e87a09b5b)) (q (w 0x3cae44e84471cda 0x2254382845f1061 0x12cc3b086b5066e 0x3cac3fb882102c6) (w 0xe641cd85bd0fef 0x147c71c81570902 0x1364792812100be 0xa5414e86c501e6)))))))) (q (q (q (q (q (q (q (w 0xd343ba4c3d987a 0x206c11386fd0bfa 0x1f0c40782031e5e 0x3e40a58121151a) (w 0x17f614a829d01e6 0x217440d8585188d 0x3c963ad8776988f 0xa9c7404f2b8b0a)) (q (w 0x20dc407835d108a 0x2a343e187cb113a 0x52c0908cf71daa 0x4542b3859486bb) (w 0x13646018a8107d6 0xe722cac48101f2 0xd7428f859514ce 0x30f407980f909b2))) (q (q (w 0xd7617180ff0c06 0x3cc07c85fd0c61 0x3b4422345fd9856 0x3e426c839d1866) (w 0x1fda1cecc2b01e6 0x55c1cc839b1e56 0x311c546805f1c72 0xe74153829d052a)) (q (w 0x30ac2fe851f0902 0x3cc07c84d906ba 0xfd207fc0ff0c06 0x1f3c42b84471da2) (w 0xe76341877486bb 0x13e207fc0ff11bd 0x4541ae45fd877e 0x12047178c030b2a)))) (q (q (q (w 0x20721aec0f301f2 0x9c41014595866a 0x3092301c2270456 0x17a23fbc7351786) (w 0x171c0d6481d8996 0x12042e884471002 0x3b5c28f815300da 0x13ec6868c530236)) (q (w 0x17c422f8ed901fe 0x16f4629489d89b2 0x3b6422f889d01e6 0x21c222fc4d90be2) (w 0x34342c98f3103a6 0x136427d84fd08b2 0x1f3c02f815483a7 0x141fa489d99ee))) (q (q (w 0x33dc44e88510a3e 0x34342e184471062 0x136427d84fd08b2 0x136427e83c10772) (w 0x311e1ba89ce987b 0x147c629c045044d 0x180a740c12100be 0x1f0c28f880f0296)) (q (w 0x3e426c8e8106ba 0xb641ac435d81e6 0x17fc3bc8709065e 0x159c2b784f90c02) (w 0x13dc3008a5a85b3 0xcb43f1877486b3 0x207c35a84b30b2a 0x1d640d68bfb0552))))) (q (q (q (q (w 0xd6427c81cd0b8e 0x30cc44a822102ae 0x20c442c880119ee 0xb6461580f9088e) (w 0x30f4079835d039a 0x16cc2e184d905c6 0x72407787f71292 0x117c07f8c3d06ba)) (q (w 0x164a07fc8df061a 0x1d746f041cd90e2 0x161441789e3111a 0xd663ae877485b3) (w 0x774114823b0405 0x111a1aec6031c3a 0x33dc66f8a7d08fa 0x3c0a22fc51d0236))) (q (q (w 0x1c222cac5d10ed6 0x1fde19784b30c46 0xa7c16c8e31065a 0x111c40081ad0552) (w 0x13644a485c30eb2 0x16562ca82710ba2 0x170c41782d90399 0x16541cd82a7053a)) (q (w 0x89c08f82710ba2 0x313400c801f0456 0x3434791845908be 0x136427d80ff09fa) (w 0x203c2e18830839b 0x6400f81cd0c06 0x3c8c27d845908be 0x136427e80ff1a1a)))) (q (q (q (w 0x19c52141cd861a 0x147c0aa848100e6 0x13f46868459039a 0x73607f84d909f6) (w 0xde43b087f70741 0x18c470e8845044e 0xd7426c814911c6 0x1f0c40787cb1012)) (q (w 0x73407c814b01e6 0xc3417180ff0242 0x1f3c70e8e8085b3 0x3a1aec80b1866) (w 0x189c3d0459583d6 0x21141cc82270ec2 0xe7a318c8091c3a 0x77438482530f3a))) (q (q (w 0x8a41158f290c4a 0x1f2c71788090c62 0x201c6d646318902 0xa5470e8399054e) (w 0xfc47408f27049a 0x147c24081570c62 0x1c22318c35d10ae 0x12cc1d08621065e)) (q (w 0xa744228f0b0ec2 0x1e7431287088fef 0x1fdc1d186331e52 0x53c3e58e2f1012) (w 0x238c318c63100be 0xd7422384551dd6 0xb8c07f80f901e6 0x136416c851f0902)))))) (q (q (q (q (q (w 0x18ce0e684f70ace 0x16f422383b50c61 0x3cc1ae851f0902 0xb6447184d901f2) (w 0x13e417180ff039a 0x8a207fc4d90c66 0x3fa0e6c2271c3a 0x290a07fc8df061a)) (q (w 0x5542408019082e 0x116468682d98a3e 0xd7626c84fb09fa 0x744318c77105e5) (w 0xa9c49946339c4a 0xb5444e8edc8fef 0xb6244ac1d1159a 0x1fda16ccf2308be))) (q (q (w 0x147c0aa855d0eda 0x3434319892505ae 0x136427d84fd08b2 0xb6222fc0ff03a6) (w 0x13ec27e84591a1a 0x207445642d989b2 0x5540a9806d0326 0x24dc55687ad05ae)) (q (w 0x11642bf8d0d125a 0x17e426c84fb09fa 0x1164686889505b2 0xb6426c84fb09fa) (w 0xb5c31988e085af 0x136427d82d908be 0x386c22342d781fe 0xb662de85c30eb2)))) (q (q (q (w 0xb5e07f8ad305ad 0x180a07fc0ff11c1 0x2064242880f0c52 0x89c115827113c6) (w 0xb4c1278e3088bf 0x9c407f8acd05e6 0x116400f82270456 0x3e403384fb09fa)) (q (w 0x3fe2d984d905ae 0xb5e1a881d705e5 0xc2a2aec0ff11bd 0xec438a89f1050a) (w 0xa1639887ad0f26 0xb542f88d1503a5 0x55401e87cf07ea 0x217467b88530a3e))) (q (q (w 0x13ec22c85c3088e 0x13f41dc83c11a1a 0xe720e9c4d901f6 0x132421a439d86aa) (w 0x188438446338ca6 0x1fde40588608edb 0x2076345865d0df5 0x28da1acc34d06b1)) (q (w 0x230244ac3bb07ca 0x7e44f1489d8aba 0xccc384493787de 0x30f600c8efc9867) (w 0x92268ac2150c85 0x29126d6c3870712 0x6c1154a45802a 0x6ec4544de1802a))))) (q (q (q (q (w 0x203c3014e1d8366 0x11ec24186cc9d03 0x3b7614b881a9daf 0x3bf60e5835105e5) (w 0x2f7a781c2510455 0x95c3434bdf871e 0x3c9e0e8887f05e6 0xa1614287310fbd)) (q (w 0x105e20b83e90c05 0x236a3efc3b91645 0x29402c4b23862e 0x24dc40886029e53) (w 0x113a797c2271036 0x3cc62f484bd098a 0x20bc42483e50789 0x11642c9887110ea))) (q (q (w 0x21c642c88629093 0x17ca799c3e507d2 0xf14521884307de 0x21243b787091e66) (w 0xa6440d484988b2 0x161442e4f338542 0xa7c76e4f398b1a 0x1a2c32e86169dbb)) (q (w 0x9c403a82269e77 0x1d6546881b1dba 0x206a762c34f1d89 0x3cd276ec37706f6) (w 0x1d41124f358882 0x116466f40759796 0x234a79ec4fb09fa 0x85a79fc941062e)))) (q (q (q (w 0x3ad45cb4f4180a2 0x3d0e34589dd0692 0x3d161da83eb1129 0x111c28f81231b69) (w 0x3d426c83b51e8a 0x34262aa8d089e8f 0x3d1e2e285bf1e8d 0x22442d8886d1e69)) (q (w 0x3bf462e8687185e 0x136427d887f1a1a 0x6cc46e4f4983a2 0x314e01e8c529e97) (w 0x111c6da81230a3e 0x48e26c85c50b7e 0x147c0208039044d 0x3c1c27e4c5398a6))) (q (q (w 0x3c3c25a4f4d89f6 0x18c629842105d6 0x290c6da88671e8a 0x136422388591062) (w 0x6aa787c0f501fa 0x3c2c1cf83a1054a 0x23927a7c1cb05d6 0x23ac7a587a91a12)) (q (w 0x3d4e1da8f519182 0x2fd46684f0f9e1e 0x348c2f488b9097a 0x3d427aac7a91c3a) (w 0x15fc2ae8f5516ce 0x230447584d909f2 0x13e4780845108aa 0x170c7a685c71e1e))))))) (q (q (q (q (q (q (w 0x13642ae85b30b7a 0x17f2787c8f511e2 0x1f3c2fec44718ba 0x3d2462980fd01ea) (w 0x16f42e18f0f03a2 0x3d0c79f4f0f89b2 0x1ea43d5893e9e93 0x25127a4cf491ea3)) (q (w 0x3d267a488d7062e 0xecc7a48b231291 0x2c8e27d84fd0afe 0x3d2626284bd17e9) (w 0x6cc79f85e919a2 0x3cfe46e88eb1182 0x17bc2fa8c3111dd 0x147c62981c90c36))) (q (q (w 0x111c5218f451b6a 0x136447687310d16 0x3d4c1d980f501fa 0x3d4479f857f09f2) (w 0x2c8c47a88f109b2 0x16cc2e385bd0b86 0x2a344474b2389b2 0x31741e082d51e4e)) (q (w 0x74427d84fd05e2 0x16f42e185fc9e4f 0x7446298f271b6a 0x157426c8f0f1646) (w 0x1b542e78f008bfb 0x343477e845917ca 0xa9c61084fb09fa 0x3c3e22d86d49647)))) (q (q (q (w 0x30847a38a4308a6 0x3c02793c5bf01fa 0x3c9c27c8deb9bd6 0x3c0661084d90b7e) (w 0x186c015c02b1b3d 0x30842b38dea9b3f 0x2f4478784469bd7 0x3c9e22d8be49e1f)) (q (w 0xbac1d285d30daa 0x3c3c6da8c530396 0x136459182a71842 0xbac6294f3f8b56) (w 0x2ac42e88db5074a 0xa9c6108f3f09f2 0xe7a79fc4d91646 0x116c5f28f4586a2))) (q (q (w 0x30846bc86d50f3e 0x3d3c6294f47854e 0x111c42c88011b6a 0x13e42de8f4708a6) (w 0x2c8c79f8f011bd6 0x157426c82a71842 0xc5c4604b238bfa 0x2c8c2ae88e31e03)) (q (w 0x36bc16a87ce9647 0x13f443f82f10782 0x147a79fc1d109f6 0x12047a3c5c5197e) (w 0xbc479f83c105aa 0x3cfe0e884d909fa 0x19e403ac2d300e9 0x17c4627856f0e12))))) (q (q (q (q (w 0x147c2408e2f088e 0xee41df8123197e 0x3cfc6da80f501fa 0x3d3e26c81d118a6) (w 0x31742b38e6b0b25 0x2a3443c8f4f09f2 0x3cfc07e80f51b6a 0x17f459181d118a6)) (q (w 0x111a2fec55d09b2 0x337c3e788951e8e 0x18ba44ac4d905aa 0x278c42f81f9166a) (w 0x212438485c310ba 0xbbc0e5834f0ede 0x16342c4889505e2 0x136427e8d0d09f6))) (q (q (w 0xa6414b84b4912b 0x219c0fb84210452 0x20c44f183eb00c6 0xb4c2e18b239486) (w 0x218a735cc530396 0x108431783c51096 0x11f424280390082 0x212459187090a3e)) (q (w 0x39ac177834f0ede 0x162444a8c530396 0x13f468684fb0b1a 0x3cbc22f476f89b2) (w 0x1c14169835704e2 0xbc417982270456 0x1dbc00081cf0032 0x13ec27e8d0d0b1a)))) (q (q (q (w 0x105c28f445f89b2 0x116c0918cdf197e 0xb9c38084f70ef2 0xba462987c3101e) (w 0x105e07a80fd09b2 0x48c79c8cbf1e59 0x3f426c8c53151a 0x13e43b7c58d01ea)) (q (w 0x117c26c82e9082e 0x117c6da82d8882f 0x314c17589a88ef3 0x117c26c84f70ef2) (w 0x147a3bcc55d0bfa 0x1fb424085c5024a 0x13646da8007088e 0x2cba092c0f501fa))) (q (q (w 0x217c34281fb07e2 0x22443ac87090eea 0x159c26c8f3910b2 0xbac09285c30b1a) (w 0x159c2c6876f0396 0x117c20b877909f2 0x105e26c85fd0aba 0x313c384868300e9)) (q (w 0x15bc28f8e2f0be2 0x49465f8a81088a 0x3f407a81230ede 0x7446158c531e7e) (w 0x17f42ae84d9082e 0x48e425880880eb 0x2492092c71d0c25 0x19243094417862e)))))) (q (q (q (q (q (w 0x117e34c81ec888b 0x772222c5f50889 0x6e4461455d84aa 0x23820d8c1b111a2) (w 0xa9c36a45c5861a 0x9e413b89ce8bfb 0x1de636484228edf 0xc4410c80ff1181)) (q (w 0x1d610c807511c2 0x3fe47581b911b9 0x197c0f0868f0c2d 0x2b46e1818e8fdb) (w 0x18040ed40ad8256 0x225638082ec9093 0x2276188830f1139 0x2a1e46d8a87118d))) (q (q (w 0x207a591c64f1add 0x3a597c34b06a2 0x3ec4964c53826e 0x22543bb4cbf91a2) (w 0x36d60d088a69adf 0x39ae46b80fb1265 0x23aa797cad31181 0xafc1244f399e96)) (q (w 0x200c0ed4f3f856a 0x1dd43d3860104aa 0xbbc1798701003e 0x3ec090811b1d76) (w 0x17c46d84f4780ea 0x81405580589e97 0x3d3e1308794840b 0x3d4e39a8a3b0f25)))) (q (q (q (w 0x3d5626486690df1 0x39a27abc01f1e79 0x6ec4534e6986a2 0x3d6e35586d29eb3) (w 0x3d527aeccf705b1 0xb1e16386691b52 0x36027aac0110f9d 0x5420f45558aaa)) (q (w 0x39ba6c0c3bb09fa 0x294c7a54e6f8776 0x235c60888d49ebf 0x3d8e35787a09ec3) (w 0x38f244ec89d11c1 0x38f63a38db31666 0xb8c26c8f2f09f9 0xb8c7974f65913a))) (q (q (w 0x3da636d81109ecf 0xbb27b2c31b1ec9 0x1b1c1cf4f6b84aa 0x1dd45818f0b0f42) (w 0xe7a7b6c75906a6 0x17a2736c7a11cda 0x237a7b7c7a9097a 0x25227b2c0751eca)) (q (w 0xe7a7b8c7b50f52 0x16f47834f7397f6 0x21227bac5b30b86 0x1dd41798255003e) (w 0x1abc367484986a6 0xc2c3f68bde9eef 0x250c3a3820b1c7a 0xb44382826f1b62))))) (q (q (q (q (w 0xd5c1a78ec91c62 0x3d1c0908d81003e 0x250408b851d1eba 0x271447d81d306ba) (w 0x227403a84d91092 0x202c1d985c70b66 0x20bc42182d9102a 0x16f42e187591c36)) (q (w 0x23220e9c3151eca 0x74c07d84f7150e 0xb8c3b58759062a 0x74e18d8f65113a) (w 0x74e0e98f751ec9 0x18fc599838f1a39 0x3cbc4d242d99142 0xc6c44e82e303a6))) (q (q (w 0x49203ac07511be 0x334432f868b0e62 0x74e12981da824b 0x115420e435d85de) (w 0x1fb664283b088ab 0x23ca40acb330c7d 0x4dc46e484980ea 0x2a1e2c488ea913b)) (q (w 0x1f1a68ec1210f95 0x1ae431f4d8183c2 0x3b2635d86f69c37 0x9227a3c7a919a1) (w 0x11ac1ee4f5d8d32 0x2a8655d8aa09ecb 0x2aee30c874f0c29 0x3dd63d086a50c7d)))) (q (q (q (w 0x1b3a7bccbfb1eed 0xc43a74f7b849a 0x3a3a7c6190c2a 0x19ec7454f7d81a2) (w 0x7ce00481f29d17 0x1b3a78fc0551e3d 0x28e223fc6d508fe 0x12546594f7f87ba)) (q (w 0x16642d0844e9f03 0x3e1617486069f07 0x3dda7b9c37d1ee5 0x2f3431f4f878536) (w 0x10fc24384109f13 0xfac51b4f8b8876 0x3e36546887c946f 0x18627c7c01f1791))) (q (q (w 0x278a7c8c70b0e2e 0x13f27c9c58d0b0a 0x1ffc40f4f958bfe 0x13645b44f978352) (w 0x3e6e26283dc9f33 0xc2a7ceca8d1db9 0x82c71e8f9f871e 0x3e8e26285ec9f43)) (q (w 0x276a7d2c4c30df5 0xc7442449db8aa6 0x3ea626c8ec09f4f 0x200a7d5c4bd0d85) (w 0x76a0b2c1650fe6 0x1fce17782f106a2 0x3e827d6c7d303b5 0x10343234fa18e8e)))))))))) (q (q (q (q (w 0x3ec64da830a9f5f 0x1c9416f8e1b0491 0x3ece3a38bdf0616 0x228e7a38f491145) (w 0x3d265e48f5705e5 0x23aa7abc2531e29 0xe6c36a4fb58f4a 0x3ee61518e4a9f6f)) (q (w 0x113a193c3271181 0x121c2f44fbb8d7a 0xc9e19388e29f7b 0x374a7dfcb3319e5) (w 0x195c6f34fc18346 0x170c2de8e6e9f87 0x3f1e1a482f29f8b 0x3f26090811b1cdd))) (q (q (w 0x27f617989fd10fd 0x23da6f3c6611bcd 0x1adc37c4fcb8372 0x3f3e56288489f9b) (w 0x1cc4309845f0c31 0xf4c0f5861888bf 0x3f4e5c683b09fa3 0xf2c22784b90df5)) (q (w 0x3f563098763190a 0x3f526a7c7311a9d 0x1cc45ac8c6f0e3a 0x7945914fd58d16) (w 0x1a2c4ba4b2387a6 0x13ec5f4887e9faf 0xa0e1418b3697d3 0x20727eac65d1fa9)))) (q (q (w 0xb5479e481d8992 0x3f6e348844e9fb3 0x3f32523c3cb148d 0x16cc4754fcd8972) (w 0x3f7e34982489fbb 0x1c743b288690f2a 0x3ec1794fe18f26 0x349635b8d249fc7)) (w 0x25d27f2c27f0de5 0x3ec3d184d917d2 0x1fcf 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,62871669684270893737582734),(21,98967322140813),(31,8412530502476195242009),(58,8120885333),(65,8560068465856640852101),(69,65289410566464070132859025),(74,900812294652559497),(75,116560313385109),(76,68725181653069),(86,65894094841707167598395527),(96,4501496501875354517541),(98,53198824209243672341971077),(127,106113677393950),(136,1071984270166769830),(138,55531042119757),(145,2662693),(146,77380587593330983257538729),(156,1040450275608092819),(178,1319604172735365147),(206,86871083065377),(207,53330676514847),(216,869283245211238424),(230,88255274414892394825711620),(233,10773348932546904498180),(239,123709488152729),(248,240186060173064955812898922521),(249,1026919682631049351),(258,59848285192545700758487175),(259,1040433780048076967),(273,1121523314164293729),(288,9076838520244573429910),(321,1044962122512343215),(322,42540427881791579993033265004930138262),(325,62265583384414002768642182),(355,348489191385925354324619846342153684394153),(357,77380144655278989489987729),(363,454899300049461268),(364,40878629223165041525882527755908931734),(366,108313439215748),(402,1753185),(403,16710631448),(418,9076897086833086128283),(428,68726725025851),(430,722987208043732520057752944644),(431,33853944789827131569438764),(438,138551351550132),(440,138551150149807),(441,67625669918740),(462,563017030409134125),(496,586853704731496090487578239174),(515,9076766473647597731975),(523,98966314680372),(546,9003096605238333579460),(547,224306412503116),(554,418877101442646084),(559,626467786025566774630070681732),(575,62129655373872),(587,53331616145476),(601,7382483003),(611,123709689569425),(625,14351972260597132320786),(646,990910679573102740),(650,77380587570808037050065044),(660,118761685827734),(663,1013428127551529110),(682,68009493665100585403318407),(683,977347096280104984),(686,10773389486384832880644),(693,441403896880578610),(714,1031423831544316038),(738,1581108),(746,8855513621256522236069),(761,213861857525859),(766,508966136890007593),(769,10847144905045612494854),(779,1062977070777794724),(782,131401304367238),(792,4612176961917619044372),(793,72846304040972138493558980),(796,436895898602676292),(800,76473745654667421699965096),(802,68726255394893),(909,77380587498732848476881044),(935,604184865318429938479321612437),(950,4501505510174121058354),(951,8388993063),(956,4169464100353735008264),(957,563012082607030332),(970,1153060608667254972),(972,382838957635182617),(973,499953440211329074),(979,213856219611140),(984,141303956250688),(991,1126004373065261210),(992,1067458677488173236),(993,216055242866692),(994,1787951593732325385),(995,9335097462319832473764),(996,213858904293420),(997,222652312633348),(998,3318039),(999,224851335888900),(1000,7748447747163028619411),(1001,161082346160172),(1002,3318025),(1003,1751951388109856789),(1004,68726255132717),(1006,68723839295520),(1007,633901768398830479986183807017),(1008,3252501),(1009,37782953708079925550268453),(1010,3350805),(1011,3186967),(1013,3252503),(1014,77380144655278989490208928),(1015,139104663568468),(1016,210467337800197694562903515161),(1017,722987208486467894123423760388),(1018,3219739),(1019,161085299392611),(1023,3318049),(1024,3350817),(1026,3219749),(1027,3252517),(1029,3350821),(1030,3186983),(1032,3252519),(1034,609139043437913678974176051366),(1035,1787960941393371154),(1036,216057927548972),(1037,217707194990636),(1038,77380587593330983593124016),(1039,222105241501740),(1040,224854020571180),(1044,563009333827764284),(1046,3350833),(1047,213861052039244),(1048,216060075294796),(1049,220458121805900),(1053,3350845),(1055,9076870067985376272585),(1056,77380587593325485431103688),(1058,1819489987478298665),(1059,3252549),(1060,16643711061),(1061,3318085),(1063,3187015),(1065,3252551),(1066,3318087),(1068,222657145061452),(1069,1801487135586017298),(1070,217709342736460),(1071,218259904036963),(1072,224307217989731),(1073,222108194734179),(1076,9076883579334148505775),(1077,3318097),(1078,3318109),(1079,3318111),(1080,3763586205431351590988),(1083,54429382639636),(1085,192970331111500),(1087,486444288650321940),(1088,454900949786730537),(1090,9335065928324669931654),(1091,138542827675701),(1092,18135842856281024290144260),(1093,18135842856281025699545094),(1098,67623992074276),(1100,8892362091552025682056),(1101,436892599463755784),(1102,10134642718),(1103,1044962122311188646),(1104,1044962122311188649),(1105,5192923329040936284947637360558249),(1179,2089311044680134223620899460161575),(1224,84122438606985),(1225,118761685926020),(1226,110511187443849),(1227,382835107532316694),(1228,238708374114467845),(1229,1071984270166614182),(1230,67077793439806),(1231,633901773896676373164203933900),(1232,102265185853589),(1233,328780366661992465),(1234,50583374045204),(1235,454892702174330888),(1236,8389361724),(1237,7969952822025367494789),(1238,1157562001754161216),(1239,9445872512251077689564),(1240,60480052568134),(1241,8302025742199402438809),(1242,113260906021007),(1243,9335174030110970544343),(1244,9445854497302006997205),(1245,977365238222061640),(1246,3763397025106856566790),(1247,454910297179234340),(1248,73753182891143743537709225),(1249,10268180520),(1250,4295295000),(1251,74357498236005668642955430),(1252,8523368657784919367830),(1253,73752777004220180550230217),(1254,47834460618772),(1255,8389509182),(1256,972895730502123655),(1257,9334908288592877338778),(1258,2875675),(1259,84122639433780),(1260,8117540287063462060180),(1261,77380440019376194557911200),(1262,9445872508951536042172),(1263,139104663273524),(1264,62129319837744),(1265,3320765255823988736044),(1266,117110136283270),(1267,65289669037080275546341511),(1268,117657945514008),(1269,9445872513898734166197),(1270,9076901584935490994326),(1271,55529901023268),(1272,77380587606836832189685934),(1273,10268082216),(1274,1253416),(1275,9445872508950931939516),(1276,6641553030194527731764),(1277,9076770979995400429718),(1278,633901772789227611178028793876),(1279,77380587593335931865440464),(1280,1139534415481462938),(1281,9445872500154570506445),(1282,46733808001044),(1283,131407076188334),(1284,73752518749803148616515732),(1285,1153060608667254963),(1286,67623522172948),(1287,77380587593332631719485609),(1288,609139345669368572183893950536),(1289,454896551270359060),(1290,74357940935342691024781490),(1291,117108257235078),(1292,562985691106394148),(1293,97317584117820),(1294,8389492796),(1295,68725651284021),(1296,16710533144),(1297,8560320698775009566884),(1298,74357940935341590908985522),(1299,45633759518740),(1300,83023128215684),(1301,138555311210671),(1302,201766424133708),(1303,33854018585810625662386222),(1304,108307264643142),(1305,35737349390367),(1306,900803498021822473),(1307,222855504085979456873701720068),(1308,623995533130310267332200071364),(1309,139100905971886),(1310,810742502202318997),(1311,138555311210687),(1312,623994323909329235074650570885),(1313,30226466255621554296102916),(1314,22542538678277),(1315,76473561146694288360972489),(1316,139103053717710),(1317,463926291520200745),(1318,59380406575172),(1319,9076770979995400183955),(1320,9224471042172615540923),(1321,56631627014151),(1322,623996137740766995190654582939),(1323,70125667467947571225436293),(1324,454892702644117542),(1325,8389492828),(1326,76473634987712128990462130),(1327,486444289657053225),(1328,15089576277628300705796),(1329,4612100396326712680473),(1330,508960090381426720),(1331,131945757810729),(1332,68727060865116),(1333,1153058409375523029),(1334,633901471333153050184327495884),(1335,562985691106377760),(1336,4612122903328927907865),(1337,62870046267194771252543621),(1338,508942494772543496),(1339,4169292959168036388889),(1340,508960089106333704),(1341,4169401049959085973529),(1342,360328107062009881),(1343,563017031214440493),(1344,454914145604223049),(1345,563009333223923732),(1346,67626139820052),(1347,123153691680853),(1348,563003285440045109),(1349,2140029502323630850052),(1350,218254266122244),(1351,9187541525778134745284),(1352,136903559659584),(1353,50583239548948),(1354,414377898519330836),(1355,109953914445833),(1356,75868175800576053846638739),(1357,328785314934104084),(1358,604186074354943536044875022504),(1359,454910296508121096),(1360,4612194984565687418948),(1361,328801260268757017),(1362,9445818460804647608401),(1363,2039860),(1364,14362591329),(1365,954878033391034500),(1366,8412616116498780954676),(1367,74357940935341591244529842),(1368,1837521980522930254),(1369,563017029805252677),(1370,33854018585804027250196524),(1371,88520819679252),(1372,81919790981188),(1373,604184865318429938479321612420),(1374,88512363921416),(1375,563003285440069692),(1376,954875284611965093),(1377,851279296895164548),(1378,2039872),(1379,3726625148994528288793),(1380,9224480056518695862439),(1381,8560320698775009263749),(1382,382835108740366361),(1383,382835107532316680),(1384,105559626096665),(1385,98961750958101),(1386,7379206571978593189913),(1387,900799097895395409),(1388,756683907134595081),(1389,6198754567247072796692),(1390,594271667546310231512334934025),(1391,108312969494662),(1392,328785314934104086),(1393,138004615659709),(1394,972895731106521223),(1395,68725651243059),(1396,563000534983155732),(1397,810742502202318989),(1398,756644871720345620),(1399,1026853703946412052),(1400,3726571094801937383449),(1401,117659019255848),(1402,9224480056518695886995),(1403,1040437078246555688),(1404,127007083520086),(1405,1108004269683032150),(1406,116556621946973),(1407,136903761535062),(1408,1108004270019092630),(1409,563017031214342189),(1410,292766963879641105),(1411,990910679572062229),(1412,8302025743848468701344),(1413,130299712094256),(1414,9002984003701568995476),(1415,88515048620092),(1416,59380406312996),(1417,633901773527669425848832401556),(1418,328789163828887577),(1419,495452589698629654),(1420,508946894765105169),(1421,105565935476894),(1422,1121523316177813670),(1423,1135012672032972972),(1424,1040451924943102153),(1425,9003051565391755419781),(1426,118761685827731),(1427,118207634522244),(1428,563009333827960868),(1429,454892702778163205),(1430,900799093062967305),(1431,1819489987679658030),(1432,60480052568102),(1433,131957435981998),(1434,4095641104608263618604),(1435,1071984270167023791),(1436,9335025395928628043977),(1437,62129319985222),(1438,62129655570480),(1439,508967237945180222),(1440,77379554481080115515695264),(1441,77380587521266241387438240),(1442,9445818456959042052256),(1443,563017031214735420),(1444,9076870067985173766183),(1445,563012082606833700),(1446,508946894630821896),(1447,508946894631018513),(1448,414377896640176147),(1449,1108009217821417622),(1450,604181237950603191448037507108),(1451,38551993393280761245843148327401603204),(1452,9445872513900143747260),(1453,9076843046387410083975),(1454,7969952822025031950489),(1455,41211057936378048911392574108870181030),(1456,77380144857962415681773744),(1457,130303671771268),(1458,8892371100950437871782),(1459,360328106927792145),(1460,463918595878494230),(1461,495452589698654246),(1462,70126220906302428157116551),(1463,292766964349403167),(1464,1080943079768596521),(1465,74357940935336641697374386),(1466,56631627399206),(1467,463926292795432998),(1468,508960089911697440),(1469,8855301943827497287845),(1470,8855121781692070961176),(1471,8781582534722819711121),(1472,557139516457718221803860828308),(1473,72846304040972138493051015),(1474,8855464055267173736489),(1475,8855337958878606925848),(1476,1139534415213011092),(1477,73753367372096930460573897),(1478,139101174472878),(1479,9003074084491283169444),(1480,8855301925678172479529),(1481,633901773896676369315980345541),(1482,9261364533069014925476),(1483,77380587570812985120686244),(1484,77380587606836832189661356),(1485,558497486722416716),(1486,35738154696735),(1487,32946549349750620708782124),(1488,250093509938992619872183500836),(1489,8486403092793753395252),(1490,14647106647829904506884),(1491,508942496181723153),(1492,98964435640381),(1493,9445818456959310561487),(1494,508966136420106257),(1495,454896551270432809),(1496,9003002017000365129797),(1497,4612194980714644938793),(1498,77380513806358535904559166),(1499,1130530513351917630),(1500,4169401060404647960601),(1501,14429642884),(1502,508942496047636512),(1503,3136320334185749331972),(1504,508960089106317320),(1505,139100905971776),(1506,508960090381459488),(1507,1080994217999302821),(1508,382843355748802580),(1509,31131979875570177766735876),(1510,131399223705648),(1511,106115355779217),(1512,1837530776884428881),(1513,15053052130835049431118),(1514,508967237811044429),(1515,9261373529272213880982),(1516,4575067281746565644332),(1517,50583642480708),(1518,8412584580857035210768),(1519,12819202207),(1520,3172975101312455720964),(1521,454903699236519941),(1522,37480722248671019093557292),(1523,56631627382820),(1524,5192923313017946177991107687030804),(1525,53332421550148),(1526,62129320009798),(1527,4501460462632102674469),(1528,382823562593116179),(1529,25692551701197325070286852),(1530,139105066926284),(1531,3099287203109908037636),(1532,4169419068205819101221),(1533,8187682863),(1534,116004651442244),(1535,118210855485512),(1536,454910296977907720),(1537,3726625152843020312601),(1538,130299712094288),(1539,1482816),(1540,683368291046315804709298962436),(1541,14647097623035846582297),(1542,968379483134885918),(1543,127008023158985),(1544,62129655570512),(1545,1013428127148531847),(1546,70126220906306276918108296),(1547,68727060865084),(1548,1040449725718405270),(1549,68725651243067),(1550,167681563672652),(1551,37480832969667857997201457),(1552,7583948848),(1553,77380144848943668265959486),(1554,1098981675319459988),(1555,72846304000439192561197192),(1556,33853465129440271045066768),(1557,68726255427661),(1558,167679415926828),(1559,37480832969667857997201452),(1560,56631425687559),(1561,441397847553171506),(1562,33852284393686771224117264),(1563,486444287844851717),(1564,5192923329948073421049376833667134),(1565,132505782591689),(1566,37936372719621),(1567,981902929958609095),(1568,25390246441303524251942918),(1569,1108003720128962710),(1570,3099287204209620992004),(1571,12818817134),(1572,2662705),(1573,56631627227183),(1574,382828510462550021),(1575,59380540940324),(1576,30528771529027799841030148),(1577,87421308944516),(1578,6913015887),(1579,18610672678221916912980718385530798089),(1580,138553499295951),(1581,59380540940356),(1582,55531578957860),(1583,96114104160348151795269662),(1584,9003002018100078477460),(1585,9445872513900345000045),(1586,3579073716051450904620),(1587,9076838520244573225095),(1588,454889953395154949),(1589,9076766462650535428255),(1590,74356870952111776650674311),(1591,9445872508951535780027),(1592,118761685434439),(1593,77380587633869974691815598),(1594,108306794856456),(1595,27179884620),(1596,26575904844),(1597,27203708975711765798461486),(1598,436895898267099168),(1599,1121517267924459668),(1600,81915763957768),(1601,283744370790965256),(1602,132504104681649),(1603,1108003719926571031),(1604,74357498235999620187865238),(1605,968391031363379333),(1606,70125667467949770584162437),(1607,8560262142083443769477),(1608,574473094970082798742581878982),(1609,73752444949314404689027219),(1610,68727060881470),(1611,138555311235258),(1612,508966138433806377),(1613,118761685852295),(1614,118211661054084),(1615,131957436063918),(1616,56631426146377),(1617,1108004270019067975),(1618,1067478469435760772),(1619,12027664488512367419431),(1620,13466573575556983988228),(1621,277331515718200808123054522372),(1622,53332488609824),(1623,8560081976655523119113),(1624,56631426162767),(1625,109406776270916),(1626,7674638256168252850309),(1627,454914145603756037),(1628,563017030878896181),(1629,1013431426489106636),(1630,33853944789819433645621292),(1631,8264952076524132671509),(1632,9445746394416597770400),(1633,66800826099900788803485832),(1634,9187451443338951557268),(1635,563012083211083824),(1636,905307647540011140),(1637,1040450275608436883),(1638,76473782561672966145056988),(1639,9335065929974743072916),(1640,9445872513900143747292),(1641,9076811512392851906713),(1642,77380144830940816776732848),(1643,130298906689604),(1644,1108004270019068057),(1645,131404995559591),(1646,508963389319012425),(1647,30225949719762040749342724),(1648,626473226745170886666403356831),(1649,510088726582195969156782882950),(1650,73753367372096930460377261),(1651,9187550532977523703905),(1652,9003074085041173471396),(1653,1121526065091354820),(1654,10671546500),(1655,9076770979996407218326),(1656,616560638343416474999018791060),(1657,1121523316177813639),(1658,1121527164602982497),(1659,1842020078028251140),(1660,1031445275377049801),(1661,8449622216635707965641),(1662,508946894630887441),(1663,1035925232349929606),(1664,9445872506202488479932),(1665,77380144848956865694474416),(1666,972895731307823239),(1667,4612194978516762697760),(1668,9445818456958035034265),(1669,9445818456958974894240),(1670,6107602964),(1671,75566940623003906559590578),(1672,9224493560170953719986),(1673,4612194980714980483113),(1674,9076843046387410583687),(1675,9003002018649834406021),(1676,9187469459386929922181),(1677,9445746396616224661657),(1678,14942254526617757040644),(1679,9445818456959310553289),(1680,66498890040635479102242964),(1681,9335137992517052792977),(1682,74357830281905344559571145),(1683,8781695141208057897161),(1684,633893310161393813069164175510),(1685,70126147096801536703266948),(1686,8449581680390569533588),(1687,70126220906306276448305288),(1688,42041724001885539835292774635983650992),(1689,9335065929974743187604),(1690,505138779740014902056903049349),(1691,136903627808918),(1692,1121520016703504534),(1693,9445854496202428293336),(1694,9445854496202428186825),(1695,9335174021313602404500),(1696,4949484888639168088682494141178004),(1697,292768063391268881),(1698,9445854496203099398360),(1699,1108004270019068039),(1700,972895730904850567),(1701,136903627808903),(1702,9187577559523157352663),(1703,9335137996365948010660),(1704,73753182904656193364926645),(1705,1153045214430691409),(1706,77380587633871626241155269),(1707,348491185613331859818718580726797480648852),(1708,9335137999112780685444),(1709,1139528917520589001),(1710,70126220906298579530875015),(1711,77380587521264590978752660),(1712,9445746396616224940185),(1713,9335065932173967630489),(1714,35738154688537),(1715,8449599696438547783828),(1716,8449599694788474871961),(1717,138554573168781),(1718,8449581680389965119635),(1719,563000534983155748),(1720,9445872495206566863053),(1721,8781695141207319584934),(1722,508967235931873297),(1723,1135039063399170237),(1724,508967236401635369),(1725,8892362086054467592393),(1726,1062977070777794597),(1727,77380144848956864486310063),(1728,9335097462319832473769),(1729,74357424381469331744735432),(1730,1108005919353659542),(1731,9003074085041039106244),(1732,131407076245681),(1733,72846340934460285912645768),(1734,1031441426146336915),(1735,626473226745130336672335659056),(1736,1153045214430232657),(1737,9335137994716412084412),(1738,968378385436033174),(1739,9335065929974743187652),(1740,118761685950614),(1741,9335178535360133562461),(1742,1787985130246430726),(1743,604186074244249544311061151885),(1744,65289853509024612403519621),(1745,1040450275608019076),(1746,131957436039345),(1747,224306211176524),(1748,591805464962424588981524570308),(1749,589329584920792349826102902918),(1750,12953575596),(1751,224307687694414),(1752,10847149439983603220486),(1753,127008962560169),(1754,79169199546393),(1755,959366236768223379),(1756,901253294632539205489865859109),(1757,119859586490514),(1758,123709689569481),(1759,77380587633871626241040558),(1760,309521884936805635531355602950),(1761,65893504545896808691417230),(1762,563017029805056045),(1763,73752924623204367514050724),(1764,33853944789819433645621285),(1765,563000534513369133),(1766,123616465476733266517180420),(1767,14832083004),(1768,130298906689572),(1769,184665178586120209),(1770,9335097462319832539309),(1771,1031442526463664276),(1772,9335178535359059173437),(1773,131957435777167),(1774,490936345016475718),(1775,27204004159657838140555282),(1776,26391030702085),(1777,563003285574426644),(1778,4990047236500344315685011329433734),(1779,77380440041904638659403977),(1780,77380144799410671918325920),(1781,558508482644123696),(1782,68726725025845),(1783,463893304023654407),(1784,77380587593332632860598448),(1785,9445818456959041609873),(1786,77380144848956864553394321),(1787,633901773896676370955582980116),(1788,1153060606586691772),(1789,328785314464317460),(1790,77379554481080115246923921),(1791,995412079304810661),(1792,47833453633555),(1793,463918595274121235),(1794,495452590436966473),(1795,495452590638293065),(1796,9003002016996203847749),(1797,131957436063921),(1798,9445872508950931742893),(1799,9445818456959310536905),(1800,207996898847158476719700115462),(1801,116560313360519),(1802,508962289807368260),(1803,508962288800735305),(1804,604181237950603220591672991878),(1805,74357830281905344559308966),(1806,1013398437112299536),(1807,2535581007851702181247616450461702),(1808,62127776063527),(1809,1139534415213011140),(1810,3984951630216428855321),(1811,307043285955912527111399260236),(1812,7969961801733610045575),(1813,279804977871408416812245041188),(1814,8301750990182512992398),(1815,30830486416546749686530052),(1816,391854952915779628),(1817,633901773896676373163666931885),(1818,1022438075987951764),(1819,292751019887214600),(1820,391848903789715464),(1821,1121515609998917656),(1822,1080990919531282601),(1823,131956831281231),(1824,255045268472649515252393877508),(1825,8412679160296561352741),(1826,8892402627796626940069),(1827,21762140573662811898560516),(1828,247606143699950350403966746630),(1829,2140029502325107515398),(1830,508967237542551600),(1831,14497276051),(1832,633901773675279406685503455420),(1833,454892702778335252),(1834,905316443633033350),(1835,86863633391633),(1836,116551789518869),(1837,14161494171),(1838,118761685950617),(1839,3542193746401240399948),(1840,9445800424966601416864),(1841,7584186447),(1842,391848903789715476),(1843,105565801316527),(1844,454899300049502253),(1845,8855247886883912065045),(1846,906208985126926689974234890300),(1847,27203967239142594794635270),(1848,8117526769666905809044),(1849,990909029500002437),(1850,66498890031625530464845957),(1851,3726656680787848798228),(1852,9076870067985174806567),(1853,130857387729065),(1854,963883583378350217),(1855,454892702644117512),(1856,14462706743492684611590),(1857,436899746758729745),(1858,139625333820366856),(1859,382835107062530056),(1860,29017540449518823783596048),(1861,37783101318059662709833774),(1862,22972247214602081519443974),(1863,549493036447842323),(1864,35737349382169),(1865,9187491977934352736390),(1866,9335065929974877429893),(1867,55531914371117),(1868,1842007985816510510),(1869,31131795439656287464644612),(1870,4612122914324849532953),(1871,436890946504802308),(1872,436884902143983641),(1873,179771359150084),(1874,3800484189480675614761),(1875,68726725238869),(1876,328789163828871193),(1877,1035941177416278183),(1878,2398315446753254703125),(1879,486445391383273513),(1880,4612194981816908029993),(1881,162179173105668),(1882,90713736257556),(1883,4058747620857078947877),(1884,508963389520404553),(1885,382843355748802585),(1886,34156176249234388490338350),(1887,1035941177416278159),(1888,454910297112125460),(1889,222852783928994738480156295172),(1890,68723436593188),(1891,802210535703367721661031981077),(1892,77380144848943670346776751),(1893,30226244885681618611650564),(1894,3726625148993857298457),(1895,8302025743299115614368),(1896,563005484866117705),(1897,25993860706286415682519044),(1898,454899299512557576),(1899,62129655373895),(1900,454917444138770437),(1901,463926292795170823),(1902,1783461190794838047),(1903,436891499951816712),(1904,7382507579),(1905,6107603012),(1906,8302025743298780012704),(1907,309518258602149726851275538476),(1908,6815127335798129937043953392230409),(1909,360328106927792153),(1910,283753167957860360),(1911,508942496182009897),(1912,8389492827),(1913,68726724976693),(1914,309517654139239919536151314476),(1915,13429788191944442781740),(1916,1783487582295244844),(1917,508942496182009901),(1918,292763115857453076),(1919,62129789599789),(1920,1581080),(1921,490917101146767368),(1922,454907547997511750),(1923,4575224926977527496773),(1924,563017031214809165),(1925,222105711403052),(1926,508946893221715985),(1927,123314603001751481291939888),(1928,91816603738182),(1929,67627347927078),(1930,4575080794195117850668),(1931,56631426015279),(1932,508950742452011053),(1933,436884902143926289),(1934,68725986992188),(1935,896304297448521863),(1936,14647097629632178044934),(1937,391835709247488007),(1938,68725651497020),(1939,37480722248671019093499948),(1940,59847953106111429574983815),(1941,68725584339004),(1942,47834259382294),(1943,98966247743509),(1944,9445818456959310577824),(1945,1783487578738401321),(1946,1567320846489067599),(1947,283753167957860388),(1948,88520954478622),(1949,9335137994714801275044),(1950,247613700556333164107648778244),(1951,132503634845865),(1952,1035923583082487951),(1953,633901773564567414845756317716),(1954,292768064196706349),(1955,9335178533710396661980),(1956,2028451434957481460533086279319558),(1957,10847149441632870662150),(1958,37480242588286357860892692),(1959,9445872506202152607909),(1960,1157564208629153856),(1961,9445872513898734067886),(1962,224859053506566),(1963,4575080794195117850661),(1964,123705863905296),(1965,508963388110798895),(1966,1139541013222080686),(1967,10847149441632870662167),(1968,8855473066865012113432),(1969,67077793103919),(1970,995412079304810628),(1971,83568588398613),(1972,72846525433434467273851046),(1973,490925348289396781),(1974,1819522976518250549),(1975,9335137992517053178016),(1976,1157557610485874752),(1977,67074571862063),(1978,74357498236005665353973822),(1979,62129655119919),(1980,67077793480751),(1981,508967238280519717),(1982,8993669139),(1983,41875631369449486008200261808541991044),(1984,114912320364612),(1985,139103322218702),(1986,3726683693039764267029),(1987,62129655259183),(1988,609136625549358410579149946928),(1989,574473699433001609407595872390),(1990,192965498683396),(1991,3136216737647807332357),(1992,1112516666678870180),(1993,37782363340203724858834988),(1994,3726688205987186515988),(1995,158473856150211718618959511568),(1996,463918596079820822),(1997,72846082621492610465308804),(1998,19647369056666438735020036),(1999,9076599821217180147862),(2000,72544072604061986840633494),(2001,77380144799410672119685280),(2002,77380144848956864352297136),(2003,11342110805),(2004,454911396825079828),(2005,8892407130297883828398),(2006,30225285519868054475153412),(2007,4990062091780815740251610734182534),(2008,74356538820639858382471311),(2009,72846340961457692071944342),(2010,141304224751712),(2011,4169450593402942365729),(2012,279794096063107694074792304646),(2013,1076487319165960367),(2014,9445746396615621009568),(2015,75264487784653366614147207),(2016,436871705521192977),(2017,77380440041904638793621705),(2018,3210116314930593546246),(2019,103907405889556),(2020,222855504344242881104756023319),(2021,8301904120267162320926),(2022,77380144830941916221218992),(2023,5839167552),(2024,73753035317191153861173381),(2025,77380587377136757714043040),(2026,77380587593330981982445756),(2027,9335137999114390503520),(2028,2028451434957481429006789376000004),(2029,1139543212782469326),(2030,1835095),(2031,1139543212782207150),(2032,5192923330552647033852328840757436),(2033,382838957232390169),(2034,77380144857966264442020007),(2035,2821383228899195399178061790221840214518997017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155c7f3855311c9 0x1e8c39587550b66 0x199c4724fe78e86 0x3abc4774fe79fce) (w 0x3f9e7f388e09fd3 0x23027f2c2891fc9 0xd245094feb863e 0x154c4ba4fed81f6)) (q (w 0x155e2ab8fed12a2 0xc7c4a88fed1195 0x16cc2ab87550cce 0x3f9c3d1872b0e86) (w 0x13645f4455791c2 0x155e2ab88f297d3 0x10cc7f3c2590df5 0x1852219ca9d0c2a))) (q (q (w 0x1c5c5ac8a9d04c2 0x1e8c34587310e2a 0x10cc5474fed8cb6 0x379c47544338cb6) (w 0x239439887a31fda 0x26922abc5570b66 0x3f9c30a49a58afe 0x96430a4fe7953a)) (q (w 0x155c4794259953a 0xc7c2ad455791be 0x3fbe1dc88809fdb 0x2a063ca857f1501) (w 0x2a027f8c3b914bd 0x1e8c26c8ff10ce6 0x3fbc4764a8191da 0x155c4708a810692)))) (q (q (q (w 0x3fbe18f8f2e9503 0x1c743b288690491 0x18546fc8ac09fe3 0x1cac5ac871d151e) (w 0x3fce32d868b0f46 0x136418f8f2f1bed 0x1e1c3d1872b0d16 0x104c32084f31fe6)) (q (w 0x155e46f85571502 0x23ca3c3c64919d1 0x3f1c5f445578aae 0x2a067f788ed03a2) (w 0x237a5f4c73f1f85 0xa041674a819502 0x562674c0cf018e 0x3f726fbc06d0342))) (q (q (w 0x2a065408fc38f4a 0x3f1e3c7871d1539 0x1cac47587431bcd 0x2a0654088e50b66) (w 0x2a027fac45717c9 0x17c0ab4a819f86 0x33047c185e69fef 0x2a0654088e09ff3)) (q (w 0x267a7fdc1a51535 0x35e27fec78f08ce 0x8447cf4fff9fea 0x40061ee845e9f3f) (w 0x18fc31e82150819 0x2c80050038d82 0x2944801844d09e2 0x1a6434b8e6706d6))))) (q (q (q (q (w 0x400e2fa878f0f26 0x3d3e34c8f4f0f8d 0x92434b8fbb166d 0x1d8c3b28f4f1f8e) (w 0x192c2fa89a52006 0x145c279873f11da 0x3b04209872b0726 0x107a4d2c4d91f9e)) (q (w 0xfa40398f991f92 0x23bc2e185bd1182 0x237c7f789a5063e 0x3eee0318a78934b) (w 0x2cba4d2cfc31349 0x26945404fc38536 0x367476e45578aae 0x72c17649a586f6))) (q (q (w 0x16f477089369503 0x3b763a38f9e9b3b 0x15e6075857909e1 0x3e7e16f8a51068e) (w 0x207a7e4c0630451 0xa3c7d74fcf8396 0xb72055c0af0156 0x14ec59042dd805a)) (q (w 0x20fe3a2883e9643 0x3a5272ec5391cb9 0x1cb469d4e958a66 0x37c63d48df09a77) (w 0x3f426f3c72d1bcd 0x1ea440e4fd18e72 0x21a63a38868903b 0x3222692c6531a49)))) (q (q (q (w 0x1cec70c4c898e8a 0x2b600680ac9c33 0x34c2055c2870155 0x1cc46704d31903a) (w 0x10ce396843299c3 0x2fa2056c44d0159 0x400e3958fef8f4a 0x23aa2abc3130aad)) (q (w 0x3fd43695005a006 0x1e543b28fde9feb 0x1aec37c4fdf8f26 0x3e9c2ab50078972) (w 0x3e9e03781588aaf 0x1d1c16c50098342 0x1c8418542d98416 0x155c424500b8e2a))) (q (q (w 0x44424586c08aaf 0x83402c8205087a 0x95c36742058806 0x122e0e782f0841b) (w 0x2672424c1a51181 0x1e8c6a2500d9e26 0x2aae2128aaaa01f 0x386a808c0750aad)) (q (w 0x98454e50138e2a 0x3a130c5f50f0e 0x28ec5cc50158806 0x1c3c3c94b998e6a) (w 0x170c71750178e3a 0x8f41a58e48a033 0x40762a68754a037 0x1fbc47988e70f46)))))) (q (q (q (q (q (w 0x407e80886530e8e 0x2bb647281a515d9 0x255c4a589b9129d 0x23ac4dc88f2a043) (w 0x408e808874711ce 0x408c3d187a912f5 0x7444fe4aed95da 0x2bb432888f293fb)) (q (w 0x239a576c8c1203e 0xb54178501fa022 0x21147858ea0a047 0x1f2c179834b06a2) (w 0x408c0ac8f2300ce 0x23b4812c1a503a2 0xbcc0ec8888a04f 0x409c46f502985ae))) (q (q (w 0x3fec4a8502791c2 0x145c579502ba04a 0x26347f7897895e7 0x1f2c78583a29fdf) (w 0x19c5098351054e 0x744811815900be 0x260c80189749427 0x151c26585e4a05b)) (q (w 0x25944bd88bd0b3e 0x40445098193200a 0x1fbc7f7902d1bee 0x1e944dc48bda022) (w 0x26344b189791427 0x253c3d290209fdf 0x404415381d11d52 0x40147548956a00b)))) (q (q (q (w 0x25d2802c2a703a2 0x40864c1895f1426 0x40847f788bd2009 0x246245ed0110e8e) (w 0x3fbe49089151426 0x24d44948a131259 0x40448138fef117a 0x40aa45ec74715da)) (q (w 0x40944c14fef8cae 0x249a579caf31fde 0x24d448786571ff6 0x167c4fe4af395e6) (w 0x26044bc87a51fdf 0x562802d01112c6 0x3aa44a75021952e 0x179a812c1d1054e))) (q (q (w 0x15243d290278b3e 0x40148108193204a 0x195c476901111ce 0x401646f8af311e6) (w 0x40862cf81930bcd 0x15243d289271536 0x24a4487892d0cae 0x22f45799005126a)) (q (w 0x80a45ecaed2022 0x1d8c4cf49298076 0x22f645e88c095db 0x403c3d1868b0865) (w 0xbc6784af38bea 0x2a3c22f82650f12 0x33c61e78a23203a 0x16cc4738a1311d5))))) (q (q (q (q (w 0x22f4325873f2022 0x117c0178cce917b 0x19341e78a230a8e 0x9846c950058bea) (w 0x1792812c6490d16 0x22f4479502b897e 0x40b618c893a917b 0x4f4794c07b1e51)) (q (w 0x2b42817c2150806 0xc6449250318632 0x40d618c893ea067 0x26b439f902d1372) (w 0x3fbc4a050378ed6 0x26b4808893b127e 0x16cc81983190ed6 0xc6448849ad917a))) (q (q (w 0x40dc56881589fdf 0x24e403990110c96 0x17d48168cf11fde 0xc64808864b0e7e) (w 0x40443f78fef135a 0x1be245ec8c1117a 0x22f447949ad8d72 0x2b2c017850c917b)) (q (w 0xeb44d64fef87b2 0x37a43298fe1171a 0x1eb42cf87470992 0xec415b89f0875b) (w 0x1d2c1c98328856f 0x40b63a58328935b 0x22f2819c87f11d9 0x100c79448bda05a)))) (q (q (q (w 0xb441854f29842a 0x2e341778dad0422 0x40b63a3834906ce 0xe8a81bc2110491) (w 0x3c2c7e1c3a11f86 0x40ee0e78602a073 0x1fec3fc87c3101a 0x37f62a38dfca07b)) (q (w 0x1c1c16a90190a3d 0x40fe054818ea033 0x41062fa864d1445 0x1ccc34b83d50c35) (w 0x27c4108900aa087 0x40b44f8c3b10f26 0x1a6443f8904a05b 0x2e341248d010ce6))) (q (q (w 0x40b41c58389070e 0x167c3998117023e 0x1ccc15b502d8f5a 0x22e215bc7ad0b3e) (w 0x36b2822ca35200a 0x37f415b89510d32 0x7441a48d01208a 0x19c80c82f105de)) (q (w 0x40b40aa807300da 0x3c8c3d6859f0c3e 0x2ac2a38ff8856f 0x2e3476e8725031e) (w 0x47c47c838b13e2 0x1ccc3a38517022e 0x22b24f8c7ad0b3e 0x1cc03689271bfa))))))) (q (q (q (q (q (q (w 0x167c15b89f102aa 0x93436a42b78f5a 0xadc46f49f184aa 0x23dc03688a8856f) (w 0x6fc0ac8153023e 0x3f7415b81930372 0x6aa15bc8bd203e 0xadc46048bd8ffe)) (q (w 0x3fe66d28238856f 0x379280cc29b2051 0x1b326f2c20b0e8e 0x327c31f502d8946) (w 0x5641498caea08b 0xa8c7854caf874a 0x32be75a8caea08f 0x3ad62fa81e51595))) (q (q (w 0x1d1c473859f1fc1 0x412e2cf88e6a093 0x228414690491665 0x1e4c80b900b0c7e) (w 0x4126825820b0e8e 0x22840e4848d1ff1 0xb44392899b05e2 0x21dc3034ff98416)) (q (w 0x40e43e580170032 0x3fe47d088ed11e2 0x1644230487780b6 0x6400986c90d8e) (w 0x1f2c3d08e310b7a 0x40e414d870110da 0x21dc0e4890905e2 0xdd41d182930472)))) (q (q (q (w 0x41243d48ff90616 0x32bc1a483510696 0x45c08d812100b6 0x40443b5815302b2) (w 0x1d1c1058e650b9a 0x179c21485e88027 0x405c45080551bca 0x404482585172092)) (q (w 0x3dd438e8dbe8853 0x1d1c1858edd06ea 0x1b8470544618416 0xf8c11c85e90222) (w 0x1c1c0aa851f00b6 0x40a473d89048b23 0xe441cf8bfb051a 0xc2c23083750672))) (q (q (w 0x7242c881170242 0xbbc17982d10e02 0x412c73284290692 0xe4680887470416) (w 0x181c302845b1c61 0x1c0438282e51ec6 0x170c2de8bd28853 0x33dc546881b1f0e)) (q (w 0xb5c1a584291656 0xe7a230c1210236 0x118609084612032 0x1e5c067871d2089) (w 0x1d1c11c826504c6 0x23b215ec2bd0416 0xdd42c8c8f108c2 0x82c3a3830b1f42))))) (q (q (q (q (w 0x2f7c15e88a68d93 0x3b74364815500b6 0x1d1c105904b0616 0x39546f242bda022) (w 0x1c941708ff916b6 0x16440aa46c98e8e 0x724149823900b6 0xdd41a482f3073e)) (q (w 0x82c1858fa1057a 0xaf628b86c90e8e 0x1a7c2638475018d 0xd1c3cb816b0312) (w 0x31411c41898eca 0x62412482b3014e 0x3c75a88a70106 0x239c09b813d0416))) (q (q (w 0x23c2041c3072096 0xa4c08886a50da6 0x120401e8e2f0832 0x72428f823907c6) (w 0xbbc179870705aa 0x3c00880830692 0x4f409b815500b6 0x187c80882bd022e)) (q (w 0x237428b86c90416 0x64c0d083910f52 0x4e4708e650026 0xbcc17882d30851) (w 0xadc00988e28107 0x1ccc47340139fba 0x4e8088013018b 0x6268048ba712a9)))) (q (q (q (w 0x40a2159c409089d 0x1abc13e42bd965e 0x80405182bd0536 0x1f2c54688130fb6) (w 0x2edc6ec86d48147 0xbbc1f184190736 0x28c27082d50a3e 0x55400b80610147)) (q (w 0x20e230808302a6 0x23c447688e50b86 0xdd45ef824b0312 0x195410c861f0616) (w 0x412c732864f0cb2 0x62680887470416 0x29c05286c11f5d 0x6dc17f903f031e))) (q (q (w 0x145c4729009114e 0x624392820b0e8e 0x40a20c4c6590caa 0x28c100c37d072e) (w 0x23942e1806900c2 0x55430f88f111da 0x62408b81530342 0x399432c86550432)) (q (w 0xadc105864f2096 0x187c04140a3a022 0x170c16b90091cca 0x54c08d8d1c8107) (w 0x6261778b2b072e 0x54c0aa80610401 0x624168830b022e 0xb5c04183751e16)))))) (q (q (q (q (q (w 0x28c48488fd120a 0x1d1c10c90112096 0x399432c86550416 0xe92041c2b70c9e) (w 0x2382051c3a1208e 0x40447ee80c50106 0x19dc81640138026 0x2222041c5bd088e)) (q (w 0x27ba062c2f303ae 0x6260ec8b2b077a 0xadc18a801311c5 0x28c11d8b2e8027) (w 0x8063e580a3a072 0x81213ec13d1db9 0x81632c813d00fe 0xc2a009c0131181))) (q (q (w 0xe6c6c742b785be 0xb4c17742bd8692 0xe4640a8b1c85ff 0xd44179824d0749) (w 0x1cfc32b901c8853 0x17340d885e688c3 0x3d3c7e345918b3e 0xe7c0a787788d93)) (q (w 0x19cc30482eb0742 0x107a370c3b31a02 0xe845db814f07c6 0xecc37083490416) (w 0x1c7c3ab85130f42 0x1b862cf873301de 0xd242338b0f0bd1 0x1b843c9878f133e)))) (q (q (q (w 0x1b862fc859f0e66 0x1e7c1bc88210105 0x170c370837d0ef3 0x1b864718e6911e2) (w 0x1c5438e87571ee9 0x8e473e81108fb7 0x17a47b786ed0db6 0x3cfc6f848158caa)) (q (w 0x1d8c31f86b7089e 0x195438a871d0eca 0x229c08b89a290ef 0x64c46e81b71f66) (w 0xbb40e488151143 0x1e4c3c7834904d2 0x1b8432a820b10ee 0x167c2e387330a2e))) (q (q (w 0x1c7c5aa46e18826 0x267e2cf873301de 0xe841be8e2b11e1 0x3ff42f4819311c6) (w 0x170c2de8733133e 0x10324cfc5f90b3e 0x3da47b7881503e6 0x9a445086550bd2)) (q (w 0x82c43b87930f1e 0xb9c174899f0caa 0x145c370870505a6 0x17e42cf85c70e66) (w 0x151c47241f38826 0x383c47246e19626 0x3bc2fc81f30dc2 0x121c22741f38b3e))))) (q (q (q (q (w 0x20567338e3c8dc3 0x36cc6f2805505b1 0x1e4a16cc64f0bea 0x12342274815902a) (w 0x81c1ea86430c7e 0x1c7c3b287630a26 0x193c2fa87330e2a 0x17d43278f4f102a)) (q (w 0x81e2cf873311da 0x3bc10388a311d9 0x359a103c59f0026 0x7cc10348158a8e) (w 0xe920f9c8eb0026 0x6dc69142078556 0x2286152822a90ef 0x228e50586e51335))) (q (q (w 0xca24cdc3d5089d 0x16cc80888e703e6 0x267e0d283a083e7 0x8162a382051109) (w 0x3dc09081490401 0xedc51b414981e2 0x107a100c4230842 0x1f3c1f5851f1c12)) (q (w 0x23b410084a3088e 0x145c0c9814f05b2 0x23c407880f701de 0x1843e542d991ca) (w 0x16f416c80a302ae 0x81447285c30292 0x238c47885c711ba 0x412c07880f701de)))) (q (q (q (w 0x7cc3de87332022 0x52680f83290026 0x7cc0a487a911d5 0xaa45d641498b66) (w 0x40f442e81ad08b6 0x14741f58157151a 0x17a424a8eeb14fa 0xe4c2de85c701fe)) (q (w 0x239482585c300e6 0x404446f88eb11e2 0x2c4a0f9c3150c3e 0x7cc4758547200a) (w 0x3c407b80ef062a 0x8020f9c1490026 0x171c2e180ff1b22 0x1f0c74042058b7a))) (q (q (w 0x23b4039820485b3 0x412c1d6902511ca 0x1ccc80888df11d6 0x7cc18a80f101ee) (w 0x55a0f9c0130292 0x16cc0f942058326 0x23aa0f9d01111ce 0x5260a481f30f5a)) (q (w 0xf1a0f9c14f0845 0x16cc0a443ad9086 0x4847fb414991c2 0x152469d8b1287d7) (w 0x3ab411549ef8f4a 0x3bc4f788ea946f 0x23aa009c1490026 0x4c80789ef8a92)))))))) (q (q (q (q (q (q (q (w 0x239c2d981490e56 0xde44224013a022 0x28da0a4c3a50742 0x2c3e03981a5054e) (w 0x2d560168027018d 0x3be25e9c0131181 0x128c36a86d30cfe 0x113a657c85d1e66)) (q (w 0xaf442c876308a2 0x1abc1cf83a3165e 0x2b424a8d790f3e 0x171c79c88dd0bca) (w 0xc6c46f82a70b7a 0x152c00788f10b86 0x41c08187330b3e 0x1792056cbd311d6))) (q (q (w 0x152c28784e7098e 0x237c5a788a71eb2 0x14341d988f10636 0x12542f241038a96) (w 0x4c40b0805b0846 0xaf62a5850d0766 0x40e399859f0205 0x347615382ab1155)) (q (w 0x1e4c3c782df0f81 0x23aa3e0d00b0616 0x40e0568bd30206 0x191c02c8491089d) (w 0x1f420183c9042a 0x333c3a388e5001e 0x34cc27384e90e46 0x359c73988e49acf)))) (q (q (q (w 0x171c47e4d678b3e 0x4c4096800f1ce6 0x34cc274859f1ace 0x2f4c80881031376) (w 0x124402c40ad815a 0x2b605688ea80b3 0x266a081c31711c5 0x1f6c5db86710812)) (q (w 0x16432341318ec6 0x40c5e940598812 0x171c47d40ad815a 0x275a5dbcd631377) (w 0x38724ebcbd32022 0x27cc0b08b4f0b8e 0x3c4428027124e 0xecc69984e91266))) (q (q (w 0x358e5e9854b199e 0x64c2aa82bd124d 0x27cc1ba82a70746 0x1c9c6b182150616) (w 0x24cc3a389d71a66 0x105c5e9854b0b3e 0xaf6056892d17a6 0xaf409685c711f1)) (q (w 0x409a056cbd3015a 0x3ce2096c7a90a96 0x2b45e9812d0b8e 0xaf676e8248815b) (w 0x27f444080ef1761 0x2c1c17944178e66 0x2b447545559102 0x275e1ef8d96815b))))) (q (q (q (q (w 0x63c3cb80ab1eb9 0x1d1c185900b05be 0x239a055c5f50e62 0x1e1a056d011015a) (w 0x1d9415e49f38e62 0x1e543c986990e42 0x1c861b38fc6857b 0xf3c32e8d871a59)) (q (w 0x3102583c7330d16 0x142a5d8c2f305aa 0x358e399859b09ce 0x986345864904c1) (w 0x1bda6b3c4a11e09 0x142a6c3c69304b6 0x1ccc3c78d19194a 0x36ce333901c9b1f))) (q (q (w 0x2a3a6dfc2711869 0x1d346c74dd98a0a 0x266a3a6c7150e32 0x49666881250ec6) (w 0x14144cd876319a1 0x1a2c67a8ceb0d6e 0x25da282c733201e 0x363e48c89751d5e)) (q (w 0x297a6f2c1bd0259 0x19cc2898a5f8766 0x37446664e098e3e 0x105c5d7871f0e0a) (w 0x105e0e8859f0e66 0xd246808e090f25 0x1ccc4fe80ef082e 0x374647684178b3e)))) (q (q (q (w 0x38262cf83ab0bcd 0x2e8c7038aa514f9 0x24bc487866d1262 0x1c7c285466d924e) (w 0x144c0778f42925f 0x28f428949318e66 0x1aec5c64a3d8c36 0xd8464284bd0dee)) (q (w 0x2e346428ec8954b 0x1cc71c4e0b86c2 0x38f605781909c5f 0x1c742f78cd71999) (w 0x84435c87470c8e 0x2a8c1f483e31286 0x144c2a383b31272 0x39562cf87331a66))) (q (q (w 0xf8c24980af11f5 0x38f2057c51f0b8e 0x45c08f88fb17be 0x113c25e86bb015e) (w 0x139c72d8ccd0d22 0x167c399871f09ae 0x2e347ef40af848e 0x3cfc6bf82489c7b)) (q (w 0x1a2c38e87651b02 0x3f6c28a4d7f8cbe 0x345c4eb4d819082 0xdaa4ebc59f0e66) (w 0x33343c9833b0d26 0x1ccc3b184e70afa 0x35fc0924e7b8b3e 0x2ce62a78b38824b)))))) (q (q (q (q (q (w 0x191a6b0c54b1ac1 0x84e35e82130812 0x4326bfc4b70bc5 0x167c6b04e7d81ba) (w 0x151c26085e29d03 0x190438e8d509d5b 0x196c3458cd113ba 0x354620b89248c83)) (q (w 0x1e4c348871f13ad 0x167c3998e091a02 0x3b261d585ec9c13 0x37e277cc7931ffa) (w 0x275c2858d711d92 0x1ccc7048ef90e3e 0x1c7c6cb4e098b3e 0x167c37285e29b2f))) (q (q (w 0x3be636186f69d93 0xdac2248d7104b6 0x1c7c3b28e6713ae 0x1ccc7648d01199a) (w 0x313a4ebc3930b3e 0x1d526b8c1d10ce6 0x403c2cf874d13ae 0x36024ebc7330a92)) (q (w 0x36062a4859f1756 0x167c3998d571a7d 0x2e4c6b14d3f8a92 0x365a5c9c7330ec6) (w 0x1ccc68087930c16 0x38345cc460b8b3e 0x355e22d83c29733 0x365e1a482d1175d)))) (q (q (q (w 0x3b26493830d1271 0x2302782c2950745 0x1c44504f398622 0x3d3e3298fcc9143) (w 0x2a72782c37d1e09 0x277438e836706ca 0x144a1b2c68b19a2 0xbee3998b9705f6)) (q (w 0x89215dc2bb0491 0x398434f4f5d9252 0x2f0e5e188e09ed3 0x142a7bac3fd089d) (w 0x1e4a7d0c3cf0a9e 0x113a497c733125e 0x19344724faf8426 0x3dd67ba84369f9b))) (q (q (w 0x1b4a7edcbbd11bd 0x3bde3538b3d1dee 0x17c40fc85bd1c55 0x2ebc5d888809c57) (w 0xc5c3de4bb183a2 0x3fde0338cf69fbf 0x26c27fcc0671331 0x2382354c6a907de)) (q (w 0x17d433750058622 0x19cc0e4861b0c2e 0x2d9c36a822b0766 0x2d9e20982a900e2) (w 0x39c280cca8d0ff9 0x199421f4e71879e 0x40761e7854f011e 0x24ca80fc4bb089d))))) (q (q (q (q (w 0x641e35027861e 0x1c22816c421083a 0x1c8c52350398a32 0x3dc07887cea07b) (w 0x19941e78438a08b 0x1c0c28c86288873 0x41263328a22a08f 0x36341e790150875)) (q (w 0x3ad675a854f011e 0x134423384630c25 0x113c81e8b38a02b 0x40746b1843b090e) (w 0xf3c399854f011e 0x2ce606f810c811f 0x410475a81e317a5 0x244420b89409d6b))) (q (q (w 0x3d440968de513f2 0x234c20b88c693f3 0x27e67a889f9118a 0x25026f2c30d1191) (w 0x167c7074d519aa2 0x2a944cd8a3ca07b 0x2a8a552c367147b 0x57428a504d87d2)) (q (w 0x4b44fc85158d16 0x1ea42cf81470a96 0x1c7c3b18a3ca09f 0x364c7a383670e3a) (w 0x1ccc4fc88c90d16 0x27e63d4859f0b66 0x19b66e88c850cd9 0x354251ec7a906c2)))) (q (q (q (w 0x1d943364d518f52 0x1ccc6a88a3d0f26 0x237c3d4859f0e96 0x3f742d9904f13f2) (w 0x1ea43998aa48cdb 0x1c7c38e8d930d16 0x28f62cf8f470ec6 0xfa40398c751261)) (q (w 0x1c7c51e8939124a 0x27e446f866d1e8e 0x1ea42cf85b3209e 0x19b2498cc071fba) (w 0x3f744988943147a 0x19b64988943061a 0x1ea445684171171 0x1a4408383de882f))) (q (q (w 0xd246808d5f125e 0x237c20b82a5074a 0x64c2a587a90b3e 0x4b428a812d0376) (w 0x26b43d4859f0a96 0x28d2096cfdd0cda 0xa9445843df836e 0x3dbc0c981b7074a)) (q (w 0xecc4cd904d11fa 0x3d1c3b18d930692 0x4b220bc8ef0b3e 0x1f3c6d345159e72) (w 0x17c476d83bd1962 0x29f4476893188a6 0x23941f48e03209a 0x145646f851511de))))))) (q (q (q (q (q (q (w 0x402c35d827f0ded 0x23dc6768b9917be 0xf7c20f49ad9c1a 0x235446183e91ede) (w 0x12f44d684171196 0x171c1d983d91336 0x3d1c38f876305f6 0xc4428a868b1b26)) (q (w 0x1ea42cf866d025a 0x3f2c488412d9fba 0x1ea481e812c85f7 0x3ae448d412d9fba) (w 0x1eb474043df923e 0x125460286c8882f 0xbec28ac5e90bde 0xf7c35385c71c0a))) (q (q (w 0x244c488891f0f5a 0x4b43378733123a 0xf7e7ee859f0e96 0x3a0446b8eb911a5) (w 0x251475c89408cdb 0x171c5ee85e88d93 0x125447884ad1d72 0xfa4364866d14fa)) (q (w 0x4b447788e50b3e 0x1452336c3df1fba 0x1a9c2e38e050362 0x16cc3998e8111ae) (w 0x358446541b18b3e 0x117a0d8c59f0362 0x17bc0fd84471eaa 0x114c2e18e050c5e)))) (q (q (q (w 0x41347018a7d0766 0x145635385bd07d2 0x1b3433987211a01 0x23f40dc85e9092a) (w 0x23c435385150b8e 0x6c62cf87330362 0x167c2a58d1b176d 0x1b2428a88c88d93)) (q (w 0x23bc0d889451272 0x1d2c096866f0cda 0x117a0d8c3df1fba 0x17947f784951462) (w 0x1454464854b0366 0x3ae470289410bde 0x1a9c1f485c711f6 0x1eb44a189451272))) (q (q (w 0x4b433783df0362 0x6c67ee859f0e96 0x6dc2f443df861a 0x12b445785c711f6) (w 0x1b244648a7d092a 0x250c4a2893907d2 0x167c09683df1222 0xbe428943df9fba)) (q (w 0x232482683b30c32 0xdd418583110e32 0x1bf42f781f50f42 0x381431781171282) (w 0xfa416d8b171d72 0x250c4a289390d4e 0x6c41ef87ad1222 0x1d2c096866f0e66))))) (q (q (q (q (w 0xf1a0d8cfdd0b3e 0x7c3e7884d1d72 0x2c4a1efc22b03f6 0x213222fc1090a96) (w 0x2fb448d451599ee 0x3d14617466d923e 0x38fc2de879f183e 0x292c7038c4f076e)) (q (w 0x1b26499898103a2 0x6cc24a854b0bc9 0x3ae44828d7911a6 0x1dac36485c70d4e) (w 0xf7c58a47218b3e 0x29f43648453054e 0x1c847018073209a 0x40443b583e90cda))) (q (q (w 0xf7e7ee812d0362 0x1aa471586a71dc1 0x25441538a5903a2 0xf7c4898955124e) (w 0x29f21efc1b1025a 0x235c701904d1262 0xfa433689810622 0x95475488d28d93)) (q (w 0x16f422b8be50622 0x3ae42e18b3d1af2 0x19b436482a70d4e 0x6c4096876b07d2) (w 0x367431543df87be 0x326433c867717da 0x2544336c5f10d4e 0x4b41ef891312aa)))) (q (q (q (w 0x115c41843df8362 0xa8c4078b3d0da6 0xde41be8e4b03fe 0x16f437e8041133a) (w 0x1a9c7028b170c5e 0x1b261f4891f0b86 0x128c0fd801f1d95 0x413453e8b150456)) (q (w 0x1c861f48e0300e6 0xe92498c1071a55 0x2f9440082570356 0x16f46bc8457088e) (w 0x1a9c59e87211aea 0x171c47882a70b86 0x16cc808876b0d92 0x2ec11541ab8bf2))) (q (q (w 0x95c12a84b1074a 0x11f44188be510ce 0x16f459e8d7908ae 0x255405dc6a7054e) (w 0xf7c2fc81ab1226 0x6c409685b30ed6 0xecc5cb41ab91de 0x17f477586730363)) (q (w 0x219c5d384b087bf 0x19dc42c88311e16 0x1b2636786d30cf2 0x1d8425983352071) (w 0x16f433c8677126e 0x1a9c64c8bed1662 0x3ba411543358be2 0x2f94418825510ce)))))) (q (q (q (q (q (w 0x2cf4369845708fa 0x235a390c6a70b7a 0x234a20bc945082e 0x1642433c9411d02) (w 0x117c49245918b8e 0x219c4fe85911192 0x151c2cf8b1301de 0xcb45d8892488bf)) (q (w 0x16f449b83110966 0x19dc76d8bed1662 0x25043538c990cf2 0x105c22f87ad1192) (w 0x237a20bc4132022 0x105c47888ed0cda 0x4b40d58fdd11be 0x1a9c6a986d2882f))) (q (q (w 0x87c28e815488bf 0x1a9c5f68b3108be 0x2c4c077859f11be 0x105c47881ab0a8e) (w 0x37f22c8c12d1fba 0x1c844828b850372 0x23c42c889410b8e 0x6ac20985b30ed6)) (q (w 0x3f7420b859f11be 0xcd44a04591825a 0x4b42c887ad128a 0x10d219acfdd11be) (w 0x23c2026c43f009a 0x16f43644591825a 0x104c2d986a90d4e 0x164415381ab082e)))) (q (q (q (w 0x164405d88df066a 0x104c2d9876b066a 0x117a19ac8df0356 0xbcc17787051d6e) (w 0x24bc1a48bc30d4e 0x20540778547079e 0x238a20bc8f10b3e 0x23c220bc4170f5a)) (q (w 0x104c2d9876b0176 0xc2a05dc4170bf2 0x2ec19a4417827a 0x6ac09688df1fba) (w 0x238c18a80bb91de 0x203c16a87c2825b 0x3c5c3ce81ff0e12 0xcd618d80ba8357))) (q (q (w 0x230222fc7a91cf5 0xa8c59e4591866a 0x16f41f88e4b1d7a 0x1a9c5f686a91662) (w 0xb5a336c37d06f2 0xfc40d58e4b01ee 0x1e7c59889b1208e 0x6ae1be83790be2)) (q (w 0x1bc8048e4102ad 0x146c0a947218342 0x1d5c17282eb0e12 0xd241a587931742) (w 0x17c41d183a11896 0x131422f844e85cb 0xb940c98f6f0bd2 0xe4c39985c30b7a))))) (q (q (q (q (w 0x6ac17187a90b3e 0x117e0348be285cb 0x107a28dc30f124d 0x1bc8048721003a) (w 0x2ddc3598877115a 0x23e44938ba31c0e 0xb942cf830f0be2 0x4b47ee85c70432)) (q (w 0x167c70780bb0b22 0xb964768fdd0f52 0x39a43648c4b1c95 0x2cc425983f10e02) (w 0x1a9c5f68eb9133a 0x6ac2e185bd11e2 0x409a0d5c2190b66 0x3ee2336c2190cda))) (q (q (w 0x12cc1f886c91896 0x2fb475c85bd1662 0x19b447886a70d52 0x6ae10c85b30356) (w 0x48609083f1162d 0x4b405d81ab11d9 0x3d1a096c59105ca 0x23a092c59f024a)) (q (w 0x1bf4702408f8cca 0x27120d5c6a70f42 0x492172c0bb0432 0x19fc59e41258f52) (w 0x392c40782a31062 0x18bc02083f183fe 0x16f41f485c3162e 0x16461be83790d4e)))) (q (q (q (w 0x1c8c2748fef0219 0x151c3328cfb102a 0x16444ce466d8b3e 0x19b44658e050dfa) (w 0x49419a88d70d4e 0x2ec10c82e51fba 0x24b2172c2e3025a 0x2ec17288d10642)) (q (w 0x8644e143358b66 0xc84493466d8176 0x16462c881aa8643 0x23c3368321204e) (w 0xcd409282e50432 0x4122047c0bb025a 0x231a190ccfb0e46 0x2ec172808f061e))) (q (q (w 0xb9618a8944811f 0x1f0c25180690841 0x9dc0ff880f1062 0x381431786fd0f42) (w 0x1a9c2e181210b7a 0x8641f48e0305ca 0x105a172cfdd024a 0x7940078bdf0412)) (q (w 0x1c6439384e903c2 0x24e447d8cfb0642 0x167c17285c7062a 0x2ec096808f1fba) (w 0xb96169901a8413 0x392444683951ded 0x2cf219ac2e50f92 0x19b615183511ed6))))))))) (q (q (q (q (q (q (q (q (w 0x1c1437e899d066a 0x1a9c17283f10c56 0x1fcc1988164866b 0xb5407880db05de) (w 0x3fd47c341658006 0xcd433fc23b0536 0xfbc28c8165066b 0x171c10c85f9162e)) (q (w 0x59635385bd0242 0x1a9c2de83ef0669 0xfbe1be83f0866b 0x18a437e899d0b86) (w 0x46c17283350c5e 0x1a9c09085bd02ca 0x17e410c876b11e2 0x2ec0968fdd024a))) (q (q (w 0x146a0b2c08f0412 0x132c21c42e5902a 0x239219ac927115a 0x68419a81e30642) (w 0x5540a983e300b6 0xfba0f1c0ef162e 0x1bf44ce85c306f2 0x78c28e862f0c52)) (q (w 0x164409085bd05ca 0x8640b288f10d4e 0x4b47ee81250b3e 0x23e04782090176) (w 0xe1c3df40bb91de 0x16cc05680ba824b 0x4b61be839e815b 0xbf20b2c3110159)))) (q (q (q (w 0x28ea0f1c797178e 0x78e0f188851f5e 0x24444a080af1ca9 0x1ea47068b99061a) (w 0x3f740b28de50b3e 0x59446040af815a 0x1be450d85e88413 0x3294004840d097a)) (q (w 0x4446668e350692 0x145c7f888691fc2 0x1d1c3d4859f0e66 0x23f2172c2110d72) (w 0x45c0c3815700e6 0xe841ba830b0522 0xd2446f85e90326 0x33343c986e50dce))) (q (q (w 0x84435c87470f52 0x2a8c47243218b8e 0x144c1f183b311be 0xc8438e871f0c8e) (w 0x1ae4108820905ca 0x1d1c70687331732 0x1ea405782db0176 0x2be0568fdd0b3e)) (q (w 0xb9647b8ced1db9 0x1a4432382b3001d 0x1e4c3ca90170ec6 0x2e6435c821105ee) (w 0x2bc082810b0e8e 0x167c05d87330f52 0x2b2057cfdd015a 0xa9c75442b3980e))))) (q (q (q (q (w 0x38e40cb8adc8643 0xe7c1378778866b 0x3b5415385c31476 0xd2403988ed11e2) (w 0x299c11543ef91ca 0x72447283f180e6 0x82446f83ef184a 0xacc05780ad0e66)) (q (w 0x20c13c820287df 0x2c543e587cf1026 0x23c415385c318d2 0x1cc0aa811b11da) (w 0x230446f88e51e46 0x2bc15983ef01de 0x20e0b280bb0c3e 0x1c8c27383c903c5))) (q (q (w 0x333c38c871f0e4e 0x151c2cf87331a66 0x1c6c4348a3a815f 0x151c6998b810e46) (w 0x1ea42cf8e0d0ca6 0x16c5c189e483c7 0x8240f180ef02b2 0x2ec3d48de90326)) (q (w 0x20c2a380ad0b3e 0x85420b41e39fba 0x237479488a687df 0x54c036811713ca) (w 0x105e0778e6502b2 0x279446e902f114d 0x399446f84170342 0x78c46080af01de)))) (q (q (q (w 0x20c0b280ad0176 0x2b2041c2b31fba 0x20e04180af861e 0x5963cb861105f9) (w 0x186a0f1c3d90c35 0xdd467081310efa 0x84c51d413185f2 0xf644cd8165001e)) (q (w 0x1c7c39384e909ce 0x4244d98ccf0e32 0x167c2fa87330a96 0x1a2c7f2901282cb) (w 0x84e2fa8f470c92 0xe941ef81931b21 0x82447882a705ea 0x20c2cf821311be))) (q (q (w 0x2b451d83490176 0x78a109cfdd0566 0xb6c17241e383d6 0x9f446142e58b8e) (w 0x3c13e88dc87bf 0xcd43a382db15ea 0x1e040f182e51182 0x28ec10987a90f16)) (q (w 0x5942fa87330692 0x20c7ee82b3015a 0x319c00742138176 0x1d941c68ced15ea) (w 0x1d1c16d824911ee 0x17d439982e50b8e 0xf7a13ec0bb0106 0x1f0c068800f0b8e)))))) (q (q (q (q (q (w 0x187c1378929101e 0x19cc3068f8885cb 0xb9412487650f2e 0x894035806303ea) (w 0xa9c3a382db0456 0x2ec2fa873311ae 0x9f40e4859f1b26 0x2b404181e703d6)) (q (w 0x79c0f5827d07e2 0x84c6c98c250392 0x2b40b2859f0e66 0x2ec0418fdd0566) (w 0x84e17b80ac82cb 0xaf410a81310155 0x64c08b89e511ba 0x237c0398a9b02aa))) (q (q (w 0x84c6c982091cca 0x1ccc28b816501de 0x2b42cf85f50e96 0x2ec0418fdd0566) (w 0x10d2055c0af11ca 0x4140078dbd0806 0x167c2a38b811ac6 0x1a6405681eb1fba)) (q (w 0xf3c32686131d6a 0x20c2fa80ab2082 0x23cc041c7330176 0x260c75c898c8157) (w 0x1d52057c7a5015b 0x244205dc5490e9a 0x24842a489d71c12 0x3742098c7a90106)))) (q (q (q (w 0x4c67ee81310f52 0x1ccc05d80830159 0x4c433580af0b3e 0x19aa056cfdd0106) (w 0x284c4a180af93ae 0x1e942a4874d1c12 0x167c04180ad1312 0x2bc49c40ad9fba)) (q (w 0x15243a68e091426 0x20c05689570f4a 0x3602056cfdd0b3e 0x288403990211902) (w 0x15243a68a130cd6 0x24d4493890f0f4a 0x20c7ee859f015a 0x2b418980aa815b))) (q (q (w 0x17f4300822a815b 0x2be25482a71782 0x2f4a05dc1a7114d 0xc4c05680ab063e) (w 0xee430340ad8156 0x14cc293413183a2 0x3ec40c7416589ca 0x37cc0d987271a52)) (q (w 0x1d2429f8cd30f52 0x45c0aa41a7826a 0x5f40bf81528413 0x9f6647800e8427) (w 0x13ea159c4e50ac5 0x1e8c28242bd944e 0xbde32b863c85cb 0x112426186c31c89))))) (q (q (q (q (w 0x19cc65c43358486 0xfc62cb85e487bf 0x105e28689310a15 0x259c4c2889912b1) (w 0xcec0b7443992fa 0xd2282c18101ca 0x91413582651342 0x1a7c212842d001e)) (q (w 0x1c2c39885271a8e 0x60428287930f2a 0x3f44007451981ca 0x304c2158ffd0a37) (w 0x2104269451d8992 0x3ff22c8c44b089a 0x1d8c2c884c919f6 0x14741b546118b32))) (q (q (w 0x1c2c38b87931c66 0x5a40b58d850a52 0x112c2758a010a32 0x13242f381b90ec6) (w 0x184228ec5990bc6 0x25943f7861189ce 0xee42f88cd68d53 0x1d144c1878f1312)) (q (w 0x134c6c28f470e16 0x280428e818112ae 0x1134354901112e2 0x6dc2f187630896) (w 0x23a228ec5990bce 0x113426986e5136e 0x1664395878f0896 0x1d0c6f346a98ec6)))) (q (q (q (w 0x1cac364c4c91ffa 0x1aa63b185990d52 0x1bc4b083e90841 0x252c80788cd1166) (w 0x112c22684d30b22 0x155c364872b092a 0x1d8c28e872b0d52 0x179c0db81b30bc6)) (q (w 0x20c473451d8b32 0x18422c8d0110aaf 0x81c4b746118e66 0x36142ca8f90840f) (w 0x304c29484250856 0x24f410388b48857 0x16442648ffd0856 0x178c0db81930a3a))) (q (q (w 0xdac0c081690692 0x9a42f381b902d6 0x1d8c2cc87930f1e 0x3aac148824882d3) (w 0x11346c285290e8a 0x134c37686db11d2 0x6040c2818302d2 0x1644225844d02d6)) (q (w 0x178c2f381b70a3a 0x16643c7879304d2 0x280447441698ec6 0x5a628e859102d2) (w 0x1c442be818115f5 0x14742c881690e16 0x5a62cc85e70ec6 0x14aa0c0d01111d1))))))) (q (q (q (q (q (q (w 0x13242f385190e92 0x6042758a010bc6 0x60e2cc87630896 0x5bc294800d081d) (w 0x360a0c2c33b0a0a 0x6160c287930e16 0x6143a281351b09 0x179c0b484eb1402)) (q (w 0x60c2cc8763089a 0x149a103d01111d2 0xee40c287451966 0x233c46984eb1402) (w 0x178c24a844d1196 0x3d1c0c1901102d2 0x81c2cc85e70ec6 0xdae184863e840f))) (q (q (w 0x405c3ca86e50db6 0x6143a28d850a0a 0x1d8c22684eb1402 0x16642f381690bc6) (w 0x25340378c008857 0x81c21588b512d6 0x12543b18f47099e 0x60c80885990bc6)) (q (w 0x914398869e840f 0x14140b787930f2a 0x6143a28d8501ca 0x81c0c084eb1402) (w 0x1d8c225844d0306 0x60e0b485990bce 0x914398842b0d3d 0x14140b787930f2a)))) (q (q (q (w 0x6143a28d8501ca 0x179c3b1844b089a 0x280427581690b32 0x81e30888e6830b) (w 0x16642f185e70376 0x20c49e41bb8306 0xd8c4d0442b9276 0x139c699892b0afa)) (q (w 0x14162cc87630106 0x146647f85c712b5 0x1d8c4ef87930a0a 0x60c0c2859902d2) (w 0x345c59c857c830b 0x239c39984e71a66 0x1d8c0dd818505c6 0x26820c2c1830b32))) (q (q (w 0x139c699857d0676 0x2dba0ddc5990ec6 0x24ec3318915054e 0x1b941d58ffd12c6) (w 0x179c0c985e30eaa 0x1d0c3c983490f1e 0x1e4c0dd88ff12ca 0x16643b181850fde)) (q (w 0x81a0b4c18302d2 0x178c0b481830996 0x321c21041698b32 0x464530418382ae) (w 0x1a47694185888e 0x54c0ac82ef0072 0x81e2ab88e88377 0x5a4103853311cd))))) (q (q (q (q (w 0x1e543988f688757 0xb547a445058f26 0x65c454451d8e0e 0x65445745578342) (w 0xc2a308c55711f6 0x50c636466380ae 0xf6c0f78035001e 0xd0c04f87930e62)) (q (w 0x5bc122833f0676 0x13ac3a487630896 0x36b41208248867f 0x22c46e989128483) (w 0x2b1c490434395b6 0x1fbc4ab88d91306 0xee45a7469f8e62 0x229446b88d3118a))) (q (q (w 0xeac79783431196 0x1cc41f186930d3e 0x9041b387950f26 0x5b40748531081e) (w 0x25419f800d01ca 0x6e40df8097062a 0x16644f5844d0326 0x13ac3b187491402)) (q (w 0x14ec299853f0a7a 0x1e521a1c7ad02d2 0x103c120869306ce 0x3940b680e90a62) (w 0x134c04a833f001a 0x13ac3a4844b089a 0xcfe3b189eb012e 0xc143388dab081d)))) (q (q (q (w 0x405c1d88731001a 0xb0471986c102de 0xb06121824506ce 0x5b40748241081d) (w 0x3da2074c44d001a 0x5bc19d8795050a 0x148c1608dad01d2 0x1d8c3a4844b089a)) (q (w 0xc5419f8d230a7a 0x14fc299853b0bd2 0x16643d68a0102d2 0x5bc19d850481d3) (w 0x3a4298813b060e 0x1d8c225833f1a46 0x14fc27587491402 0x17a40b4853b0a66))) (q (q (w 0x3a63d683150b32 0x5b60538bcf1fa5 0x26d430e88a31b29 0x14c207816d09a6) (w 0xe2c0a0818f0a62 0x1d24225844d02d6 0x14ec50080e909d6 0x16643d685e902d2)) (q (w 0x23ca074c8e90686 0x3a42c8816d8632 0x239c18c80aa81d3 0x9061fc85268157) (w 0x1cc4d382710455 0xd9c575428583a2 0x1a5c23b8795172e 0xb063d684c10796)))))) (q (q (q (q (q (w 0x13942998e951325 0x2ac47388e9067f 0x121c233844e8157 0xeae1dc8c5a8687) (w 0x1bda269cf130f41 0x6040554505891a 0x18541318a9c8a47 0x187629d824084c7)) (q (w 0x2d7a34fc57f1525 0x9f2354c3e30d4a 0x12dc1fc8c9b1c9e 0x2b4c27f44b78a76) (w 0x1b2473b8aac8d93 0x1b2646f88ed15a6 0x3cbc4628e7711a5 0x2ac18686c9118e))) (q (q (w 0x231a364c57f062a 0x1b9646288d313fa 0xc3479789fd11c1 0x23b43d680ab0d92) (w 0x13f43398a4c8dcf 0x1bb675d83490f2a 0x243c489891b0772 0x1eb479786e50dce)) (q (w 0xc54364830d0156 0x1b9672b88a68d93 0x1c6e7b086e782a6 0x50438d83090c8d) (w 0x19cc38f8531022e 0x1d243ca90170f26 0x17d481b86468e43 0x45c0a0871a8e9b)))) (q (q (q (w 0x72401a8d2b0a62 0x19cc5e482f30766 0x27c3a6866f1f8e 0x1c841a4836106ce) (w 0x12fc2448487012a 0x1eb47b785e9092a 0x13cc04b83190e92 0x1b24398830d1e5e)) (q (w 0x148c22480ab062a 0x1c7c631871a812b 0x121c2948527022e 0x27e24a85e1097a) (w 0x235c5be8b8713c1 0x1a2c7058d9286c3 0x1eb446288d506c2 0x2b6451a891286c3))) (q (q (w 0xd84390c1590e37 0x64c39887ad013e 0x2d9a04fc1bf0372 0x232c45288d7170e) (w 0x40943908361918a 0x2540c981bf013e 0x3cbc29183190e92 0xc543648731061a)) (q (w 0x7240d840958156 0x1e541a482f31792 0x254797844f0d2e 0x1b2418680e90f5a) (w 0x25618688e10156 0xb7c0ca8bcf114d 0x7d4020830b17c2 0xa4c0ac81550452))))) (q (q (q (q (w 0x6c61c18f62813f 0xd241d88a97013d 0x13ec38384dd05de 0x55204fca95039e) (w 0x1e0608b8779952e 0x30c434c8b8f120d 0xe2c3988be11b5a 0x113c23c8e6e8f17)) (q (w 0x136c3c5811d11ca 0x13ec5a883b30e06 0x2a540e481cf09fe 0x237c3c0809f0ef2) (w 0x148c3a480e90f5a 0x25479785a10afe 0x404418a86c9061a 0x1c8204ac5c50156))) (q (q (w 0x230404a8193037e 0x2ac18a830d1e5e 0x27e2d082c0812b 0x18742bf84d709f5) (w 0xb06227853b1afe 0x1eb41868f2f013e 0x148c3a4831501d2 0x2b4a04fc0ab012a)) (q (w 0x27f445646c9861a 0x24723bccdd31172 0x1e061f183ff1ebe 0x10dc38f87111aa9) (w 0x1f2c40987810a62 0x17403281170232 0x22ac0ac815300b6 0xc343bc891b05f6)))) (q (q (q (w 0x1b2416085a10982 0xe4c0c981bf013e 0x1d2418a80e90f5a 0x2ac29180950a76) (w 0x27e29d8cc080bb 0x113a055c06d1d09 0x1eb402e8b43013e 0x148c04a853b01d2)) (q (w 0x1b4a02ec3171182 0x26ba04ac6a70552 0x3cbc0a940e98e16 0xbee38a8bd68583) (w 0xbec07489ed0f1d 0x27c55b852e81d3 0xd541a68e30813f 0x5041178d948a47))) (q (q (w 0xe4628422f97be 0x1b2665b815302b2 0x1cfc2fa864b0c79 0x1e061ab8a808ef3) (w 0x1e2e38a871f0a55 0x18b23c7c9e50a1d 0x294c0ab803b007a 0xb8409d80ec8f3b)) (q (w 0x1d449e47ad89da 0x2d9a3f7c42b0f7f 0x224c3444841895a 0x129c5ea48679042) (w 0x228e3258618910b 0xe7a0cfc353033d 0x68458248ad86a6 0x1c041ef8616918f)))))))) (q (q (q (q (q (q (w 0xd4c17982ef0392 0x4044041895c87bf 0x4c43818ec091f3 0x24763d78d44921f) (w 0x27ca1c8c64b0721 0x116422a49218d16 0x19d4365902c924b 0x24a622e8e5e8d97)) (q (w 0x186a43dc87b0b95 0x12044f1492b8d2e 0x24be07a8f20925b 0x3d4498c4dd09f5) (w 0x2ac441d835a9267 0xa2c247818a926b 0x123c0c7428b8a52 0x103e243840e926f))) (q (q (w 0xab24abc59d1681 0x11343b44981985a 0x262607d890e9307 0x264e3158ca70c51) (w 0x7660ec8b111655 0xe424d0c1b90bd5 0x112436043918e7e 0x26be3db85e6935b)) (q (w 0x3ec4d9c5bd0b1d 0x3ef420649c390da 0x277e01d815493af 0x1d240a0838b0615) (w 0x27ae2658ee493c3 0x14fc4f6c12f0a51 0x3cc07c87ca93e7 0x18f414486c093f3)))) (q (q (q (w 0x14dc6624a018c86 0x217442989929427 0x84e07d82129437 0x142a510c0731d0d) (w 0x6644cb4a278e76 0x19843968a389463 0x298633a887e947b 0x20a2533c54d0a15)) (q (w 0xee4760860905d6 0x2a063538e049053 0x1014394857b089d 0x19246bb4a938bea) (w 0x7ac0f18c250c32 0x186a54bc5f507b2 0xd12552c2f515c6 0x1442556cdb709d2))) (q (q (w 0x3c43e14ab7820e 0x195c1fd8c90958f 0x2b765738bae95b7 0x2b8e152819b0749) (w 0x2b9e2a48d3f1625 0x175a575c9bf09f1 0x2c162508afb8b16 0x3302588cd410a21)) (q (w 0xf3c6954b138372 0x2d0634686129673 0x22b259ccb391a59 0x13945094b43854e) (w 0xcc0178a1296a3 0x90c3604a1389ca 0x2d9e246852896bf 0x2dbe030804102ad))))) (q (q (q (q (w 0x149a5bbc0730305 0x2e063a28b7d880a 0x2e0e27285971a41 0x3e8a5c2c73b1925) (w 0x9441d24b878b3a 0x17d444f4b8f84ae 0x2e162748b84972f 0x178a5ccc453078d)) (q (w 0x228a5d0c4bd0f5e 0x2ada451c72d0bea 0x199c4db4ab787a2 0x93417946678a82) (w 0x3840074ba3849e 0x66c6a140e1805e 0x162404c85d68337 0x2ede34a8fa4974f))) (q (q (w 0x2804224848915b5 0xa3c05b42f785ee 0x2f0e4298c7895b7 0x7d41f189fb0615) (w 0x286a4fdc62b0c52 0x3a4250dcb7918aa 0x5046214bc7854e 0x2f56004810c979f)) (q (w 0x3a546cc8e7d15cd 0x17a25ebc53d0f4a 0x163c3b94bdd9b9e 0x21d41c183811d16) (w 0x20ce3ac883310f6 0x21d63a4814116a5 0x179c5a28b871975 0x21ea5a9c533168b)))) (q (q (q (w 0x1a42114b8782f6 0x30062058d0497c7 0x36ca2bcc5790689 0x1cbc2304c058e5e) (w 0x307e25486cc88c3 0x275a612c2a10da9 0x17d43bc863f00ae 0x1de639f8de70c96)) (q (w 0x273a4ebc34514a9 0x130c66a417f82fe 0x1d241c382b694ab 0x30b606e852a856f) (w 0x14c2621c68d0889 0x2b6a628c1410e92 0x1845464adb8922 0x1d2466c4c6380d2))) (q (q (w 0x296052818a98cf 0x40b2634c6750bf9 0x1a9c59f4c6d908e 0x1eac5c68fd4967f) (w 0x1e5c36c879298eb 0x1c8c693871f0f27 0xa243214c818e22 0x1d141ff85f50c9a)) (q (w 0x286a35fc6bf0d82 0xed431c4a1b8b5a 0x108c01e83f68c73 0x3546ef4c87883a) (w 0x28a469b40d58ada 0x94c3044a299a96 0x2f560068bd48c13 0x268a649c24f0745)))))) (q (q (q (q (q (w 0xf6463049a38346 0x1cbc5334c998e6e 0x326e14686c094cf 0x32961e88bbb1831) (w 0x17c4625879d1515 0xb423783dc9517 0x19d45268ec09897 0x3dc5634a4d8772)) (q (w 0x29fc3808780958f 0x8a43528e788f03 0x11da653c2a71af2 0x1c6c0aa4cb39b3e) (w 0x231442088d6996f 0x296c7788e5e9977 0x126c1d984450ce6 0x126e210841f094a))) (q (q (w 0x234c660c1f5172d 0x16f47734ccf87c6 0x125425286f90d4a 0x19cc1d98a1d0846) (w 0x89c0e487870c32 0xa7c46487b5199e 0x17d414982a5052e 0xa5e1f288d30c92)) (q (w 0xf8c14b8cc10451 0x13cc2e686490936 0x234c39b8cbb146a 0x20c46d88c5114a) (w 0x232c29988cf11b2 0xa5e2a585490a8e 0x1c9c1f18f1118d5 0xa7e0a0852b0a52)))) (q (q (q (w 0x263a24dc0190785 0x4747ce44398872 0x47454644a58232 0x100c68a4cbb8232) (w 0x349422744038e8e 0x11c435085751983 0x2bd430981e70a26 0xf3c82084e9020a)) (q (w 0x3f4400787390e8e 0x2852667c5f50806 0x2f346934a1589de 0x248c15389cd12e6) (w 0xc3c4c7894901de 0x9a4347830d05fa 0x186430a83b30ce6 0x1ce416d85f503ce))) (q (q (w 0x2f363268ccf12ce 0x18fa512c4ef1449 0x1d1c7cf83051936 0x334e18487d0999f) (w 0x17d40f38bcd1575 0xa341854abb8e72 0x1d1c1088b37051b 0x10345c58cce979b)) (q (w 0xc2c2468339089e 0xb6c2fa8747113e 0x13a438f800d0e72 0xce627780e709da) (w 0xf74667ccc10d41 0xbd430c861508da 0x17d43a38f9f06c6 0x1c7c122800b0e72))))) (q (q (q (q (w 0x335627784ed09d2 0x335418283390c7d 0x103219cc5f50e8e 0x2ccc09d844f1716) (w 0x227c31f830b091a 0x1ca41a08767001a 0x1d1c2fa82db0672 0x333a5c5c2470e72)) (q (w 0x1d3c30c861508da 0x2e2c669810505f2 0x1ca41a287650ece 0x17d43a382450672) (w 0x239a19cc73905b6 0x10942f18773150e 0x15d43db8a01084e 0x1ca43ab8983089e))) (q (q (w 0x414071874f1576 0x1a3c17e830d0626 0x1854236867304d2 0x9240f38dd50c32) (w 0xb6c2fa87470422 0x38e19c800b0e72 0xbe430a868f1935 0x3745e6830b0492)) (q (w 0x123419c873905b6 0x17d4071863f113e 0x9a417e43458e8e 0x109639c81e70c2a) (w 0x240a4c1ca4717e9 0x178c55489690b8e 0x386451c8aab084e 0x1edc3b48c970896)))) (q (q (w 0x39c20687291306 0xc34189813b026e 0x10941248e1b179a 0x227c31f848d068a) (w 0x2c006833901c6 0x1ce416d85f50e8e 0x9242788b7281c7 0x1d3c347844d05fa)) (w 0x7ac7e88615081a 0x19cc7390012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(9,9335092931777203462169),(16,62871669684270893737582734),(21,98967322140813),(31,8412530502476195242009),(38,8560262142083443753095),(44,609136323133350497794323972231),(46,16980385985),(58,8120885333),(65,139102516093015),(69,65289410566464070132859025),(71,9335088446317437706327),(74,508963388110741521),(75,116560313385109),(76,68725181653069),(79,77379554458557169306640404),(81,1819516376227160096),(82,5903674260600271282311),(85,184664628830322705),(86,9335079439123485098071),(87,34155881083305463906639880),(93,79171347292193),(96,4501496501875354517541),(98,30527590793274302167826436),(106,3173218328681709666325),(112,98417364869254),(113,1044962122512375955),(116,633901773380059439514267467926),(127,106113677393950),(129,1253440),(136,1071984270166769830),(138,55531042119757),(144,495452589698260999),(145,2662693),(146,1126006022332702874),(150,35738154827823),(152,3726683702386955296809),(156,1040450275608092819),(164,1819489987612450848),(178,1108009217821417670),(180,1153060607929049304),(182,1581176),(191,68726858965015),(192,16980295765),(193,609131486839204220631032995848),(194,27203708975695270909239300),(196,454903698095767557),(205,292768063391260689),(206,86871083065377),(207,563003284097769503),(211,76473450434696949714378905),(213,508963388580765758),(216,67077792981023),(221,212947751867141371484684099604),(230,88255274414892394825711620),(233,10773348932546904498180),(236,486444288650149893),(239,123709488152729),(241,73753182891143744342892677),(248,240186060173064955812898922521),(249,2951807851951936446485),(256,2048746225472978488259036617703428),(258,88512363937800),(259,139102583201876),(260,83014805782536),(262,508967235126427693),(265,382840606499790873),(273,1121523314164293729),(279,7932901689747102310559),(288,9076770979996205965513),(300,604186074354943536044875063464),(304,626471413245770012427306827944),(305,604186074354943536044874989709),(318,70125667467947571359662214),(321,1044962122512343215),(322,3726571094802340061209),(325,534855082637762825674833395846),(326,9076874542444321226902),(331,571996308234045296973689159704),(335,74356907868117920931233895),(345,74961665934851361511899288),(347,968380035307454614),(349,1085469776657350801),(350,414377898989232148),(352,6641512460410190766102),(355,348489191385925354324619846342153684394153),(357,77380144655278989489987729),(363,454899300049461268),(364,30829121195326570865147908),(366,13221855373),(370,76473745654668521815842913),(379,338962116082477874651121035238761926566086),(381,1130522268155822230),(383,32989308690452),(400,4169292959168036372505),(402,1753185),(403,16710631448),(410,72846340956972236735357093),(412,22473275229579145545834919510440930264371902431365),(415,139103322169557),(417,130306759336135),(428,68726725025851),(430,722987208043732520057752944644),(431,33853944789827131569438764),(432,5030641768988784217188873201123352),(434,5192923329948073403046525343899816),(437,9076870068535266394263),(438,138551351550132),(440,138551150149807),(441,67625669918740),(456,75264487748623469882228902),(462,563017030409134125),(469,486445391383535689),(470,14315123807345938309124),(495,70126147029208501911461908),(496,586853704731496090487578239174),(501,391835709717291015),(503,9076838520244573298823),(504,8302021240249244057760),(513,1044962122311213191),(515,9076766473647597731975),(519,1035942826683719814),(523,40546159957511018193840255936633307289),(530,70126147164347284642439316),(532,292763115857379348),(533,9335016377178527531072),(537,42540346781867051207394663002489127080),(540,623962887852995544361357443144),(546,9003096605238333579460),(547,224306412503116),(554,418877101442646084),(559,454903699236659205),(560,1153058409308397769),(575,62129655373872),(581,238718270792957957),(587,53331616145476),(589,11953868503918762827785),(594,19647369056666439204921348),(601,7382483003),(603,1044958823038181577),(611,123709689569425),(617,60480052248614),(625,14351972260597132320786),(642,77380144848943670346965168),(646,990910679573102740),(650,1463717709329129476),(652,117661972545620),(653,70126147164358279959822470),(654,247613700187344257582085865478),(657,4612077873380773568558),(660,118761685827734),(663,1013428127551529110),(682,544758907138594382882588139556),(683,711647910324084761),(686,10773389486384832880644),(693,441403896880578610),(700,74357940935338842264133787),(712,16979533911),(714,1031423831544316038),(738,1581108),(746,8855513621256522236069),(761,213861857525859),(766,508966136890007593),(769,10847144905045612494854),(772,486444289657118765),(773,633901773269419512416526049468),(776,864777999537676313),(779,1062977070777794724),(782,9076811512392852299977),(792,4612176961917619044372),(793,72846304040972138493558980),(796,436895898602676297),(800,633901773859782885566607753384),(802,68726255394893),(817,9076694405056497369223),(819,1139547611097391305),(822,4169428067157662908461),(831,307043285955912527111264935983),(847,121501739540500),(852,41211057936376537495746527605822447687),(863,8855513641600037798089),(868,30528771529027800646492180),(869,6571810230749138735093132105924657),(880,119860794851527),(882,86871082541081),(883,711647907639640084),(886,5192923322689352734900444503154708),(909,7379454317793766481929),(912,60452489771366535489855508),(934,74357719596936201284042924),(935,604184865318429938479321612437),(950,4501505510174121058354),(951,8388993063),(956,5192913424614001442187910292619424),(957,563012082607030332),(960,4612194960922965811241),(963,9003096605238333579428),(965,138003206561942),(967,73752592536779443454517382),(969,76473782561672966346342588),(970,1153060608667254972),(972,382838957635182617),(973,499953440211329074),(974,3800484196624749502471),(979,213856219611140),(982,118207835963539),(984,141303956250688),(991,963875881494421568),(992,42540427923887283726374860239916023958),(993,216055242866692),(994,1787951593732325385),(995,9335097462319832473764),(996,213858904293420),(997,222652312633348),(998,3318039),(999,224851335888900),(1000,7748447747163028619411),(1001,161082346160172),(1002,3318025),(1003,1751951388109856789),(1004,68726255132717),(1005,1130531065322324030),(1006,68723839295520),(1007,633901768398830479986183807017),(1008,3252501),(1009,37782953708079925550268453),(1010,3350805),(1011,3186967),(1013,3252503),(1014,77380144655278989490208928),(1015,1139528366354800704),(1016,210467337800197694562903515161),(1017,722987208486467894123423760388),(1018,3219739),(1019,161085299392611),(1023,3318049),(1024,3350817),(1026,3219749),(1027,3252517),(1029,3350821),(1030,3186983),(1032,3252519),(1034,8449622216635707891860),(1035,1787960941393371154),(1036,216057927548972),(1037,217707194990636),(1038,9335137994716411928752),(1039,222105241501740),(1040,224854020571180),(1044,37782916814587380084842549),(1046,3350833),(1047,213861052039244),(1048,216060075294796),(1049,2535581003922877770975654202409023),(1053,3350845),(1055,1071983720276877513),(1056,5030641768988784073043443253059601),(1058,1819489987478298665),(1059,3252549),(1060,83569393803297),(1061,3318085),(1063,3187015),(1065,3252551),(1066,3318087),(1068,222657145061452),(1069,1801487135586017298),(1070,217709342736460),(1071,218259904036963),(1072,224307217989731),(1073,222108194734179),(1075,37480722248663321169739820),(1076,1085495069049110703),(1077,3318097),(1078,3318109),(1079,3318111),(1080,3763586205431351590988),(1082,123709488275615),(1083,9335137992517052784785),(1085,3542180233402932363294),(1087,486444288650321940),(1088,454900949786730537),(1090,508967237811183693),(1091,138542827675701),(1092,18135842856281024290144260),(1093,18135842856281025699545094),(1098,67623992074276),(1100,8892362091552025682056),(1101,436892599463755784),(1102,10134642718),(1103,1044962122311188646),(1104,328798509677707281),(1105,1121523316177797284),(1110,562985691710398512),(1118,14942295063412919697424),(1123,292766963879583761),(1148,1139533859148005463),(1159,3726625148993387438100),(1166,9187577559523090243800),(1168,1139543212379906212),(1170,51132458672198),(1172,4021822604766240997454),(1173,76473561133181838802059428),(1174,3320756245875954925612),(1175,1787975784867209222),(1176,50583239294995),(1177,50583239565331),(1178,2515258979331090100191407926362156),(1179,7637848367305944457366),(1195,77379554463064067738771616),(1216,19344953156848290564997136),(1220,3726625148993387438105),(1224,84122438606985),(1225,98531513046213137300832328),(1226,110511187443849),(1227,382835107532316694),(1228,238708374114467845),(1229,1031444175731146949),(1230,67077793439806),(1231,436884902144081945),(1232,9445746394416664813727),(1233,436889297707253777),(1234,30830006760653594594369542),(1235,454892702174330888),(1236,8389361724),(1237,7969952822025367494789),(1238,131957436031150),(1239,623996742056098351815509672096),(1240,60480052568134),(1241,12839366271999205343308),(1242,113260906021007),(1243,9335174030110970544343),(1244,9445854497302006997205),(1245,105563720179776),(1246,3763397025106856566790),(1247,454910297179234340),(1248,73753182891143743537709225),(1249,1002760449472315026431040233493),(1250,4295295000),(1251,74357498236005668642955430),(1252,8523368657784919367830),(1253,73752777004220180550230217),(1254,47834460618772),(1255,8389509182),(1256,972895730502123655),(1257,9334908288592877338778),(1258,2875675),(1259,76171403532808471092543643),(1260,8117540287063462060180),(1261,77380440019376194557911200),(1262,9445872508951536042172),(1263,175654130839355399),(1264,968380034703474847),(1265,3320765255823988736044),(1266,117110136283270),(1267,65289669037080275546341511),(1268,117657945514008),(1269,8302025743298309914769),(1270,972895730300870809),(1271,136903762026592),(1272,62127776047141),(1273,1013428126947205273),(1274,1253416),(1275,9445872508950931939516),(1276,1824004580007124998),(1277,609131789255622003320865742946),(1278,77380587498685011130130452),(1279,77380587593335931865440464),(1280,74357793388417197140459718),(1281,9445872500154570506445),(1282,46733808001044),(1283,131407076188334),(1284,73752518749803148616515732),(1285,1153060608667254963),(1286,67623522172948),(1287,77380587593332631719485609),(1288,609139345669368572183893950536),(1289,1121514519010779269),(1290,74357940935342691024519315),(1291,117108257235078),(1292,562985691106394148),(1293,2292184663154737395378114083225632),(1294,8389492796),(1295,68725651284021),(1296,3136275284443231625238),(1297,8560320698775009566884),(1298,74357940935341589365407891),(1299,8117540287063797563573),(1300,1121514519010648196),(1301,138555311210671),(1302,201766424133708),(1303,33854018585810625662386222),(1304,3579051185407118221334),(1305,35737349390367),(1306,900803498021822473),(1307,19647000139804861551255560),(1308,623995533130310267332200071364),(1309,139100905971886),(1310,623997044287571273169042481348),(1311,138555311210687),(1312,623994323909329235074650570885),(1313,30226466255621554296102916),(1314,22542538678277),(1315,76473561146694288360972489),(1316,139103053717710),(1317,463926291520200745),(1318,4612194980716322824212),(1319,9076770979995400183955),(1320,9224471042172615540923),(1321,56631627014151),(1322,77380144830940816575373488),(1323,70125667467947571225436293),(1324,454892702644117542),(1325,8389492828),(1326,76473634987712128990462130),(1327,887268506998317097),(1328,4612194980714175078420),(1329,4612100396326712680473),(1330,508960090381426720),(1331,9187469457737461080260),(1332,68727060865116),(1333,1153058409375523029),(1334,633901471333153050184327495884),(1335,562985691106377760),(1336,4612122903328927907865),(1337,62870046267194771252543621),(1338,508942494772543496),(1339,4169292959168036388889),(1340,508960089106333704),(1341,4169401049959085973529),(1342,360328107062009881),(1343,563017031214440493),(1344,508963389319077961),(1345,563009333223923732),(1346,67626139820052),(1348,563003285440045109),(1349,2089338270595290063989420543066116),(1350,218254266122244),(1351,9187541525778134745284),(1352,136903559659584),(1353,40878710350326971185439954536978858139),(1354,414377898519330836),(1355,5111771404683307863318334874484869),(1356,75868175800576053846638739),(1357,328785314934104084),(1358,604186074354943536044875022504),(1359,454910296508121096),(1360,4612194984565687418948),(1361,328801260268757017),(1362,621519652645884097418803781813),(1363,2039860),(1364,14362591329),(1366,609140252142291278483858571411),(1367,74357940935341591244529842),(1368,1837521980522930254),(1369,563017029805252677),(1370,33854018585804027250196524),(1371,73752444949314405024342149),(1372,81919790981188),(1374,88512363921416),(1375,563003285440069692),(1376,954875284611965093),(1377,851279296895164548),(1378,2039872),(1379,1769943792292634630),(1380,9224480056518695862439),(1381,8560320698775009263749),(1382,382835108740366361),(1383,382835107532316680),(1384,105559626096665),(1385,98961750958101),(1386,7379206571978593189913),(1387,900799097895395409),(1388,756683907134595081),(1389,131402243891334),(1390,4612140932571314167849),(1391,108312969494662),(1392,328785314934104086),(1393,292766963879632913),(1394,972895731106521223),(1395,77380587629365827926139028),(1396,563000534983155732),(1397,3726656680789191196708),(1398,633901773675297423283573186764),(1399,1026853703946412052),(1400,3726571094801937383449),(1401,5132066197616804104228883494502568),(1402,9224480056518695886995),(1403,1040437078246555688),(1404,127007083520086),(1405,563003285104599072),(1406,116556621946973),(1407,136903761535062),(1408,1108004270019092630),(1409,563017031214342189),(1410,563003284903239712),(1411,76473450452711899523522708),(1412,8302025743848468701344),(1413,130299712094256),(1414,9002984003701568995476),(1415,279803768023138994761872121877),(1416,604185167070210948325499510932),(1417,77379554463060768935387295),(1418,328789163828887577),(1419,495452589698629654),(1420,508946894765105169),(1421,105565935476894),(1422,1121523316177813670),(1423,1135012672032972972),(1424,1040455223679312073),(1425,9003051565391755419781),(1426,118761685827731),(1427,118207634522244),(1428,563009333827960868),(1429,454892702778163205),(1430,900799093062967305),(1431,1819489987679658030),(1432,60480052568102),(1433,131957435981998),(1434,4095641104608263618604),(1435,1071984270167023791),(1436,4706086069875033720009534223843460),(1437,62129319985222),(1438,62129655570480),(1439,62129319755838),(1440,73753367372096930460573892),(1441,4612194960923569856553),(1442,9445818456959042101408),(1443,563017031214735420),(1444,9076870067985173766183),(1445,563012082606833700),(1446,508946894630821896),(1447,508946894631018513),(1448,1121514519011033236),(1449,9445818456958974992544),(1450,7674732831760427630725),(1451,38551993393280761245843148327401603204),(1452,9445872513900143747260),(1453,9076843046387410083975),(1454,7969952822025031950489),(1455,131957436039341),(1456,77380144857962415681773744),(1457,130303671771268),(1458,8892371100950437871782),(1459,1076479072627450006),(1460,463918595878494230),(1461,495452589698654246),(1462,70126220906302428157116551),(1463,328784215422476295),(1464,1080943079768596521),(1466,56631627399206),(1467,609131486839204220631637032985),(1468,508960089911697440),(1469,8855301943827497287845),(1470,9076838534540707905743),(1471,8781582534722819711121),(1472,1040450275608510671),(1473,68010158000122907168260244),(1474,972894630655205523),(1475,29017540472036821920129047),(1476,1139534415213011092),(1478,139101174472878),(1479,59927746158624),(1480,8855301925678172479529),(1481,633901773269419509667948331221),(1482,9261364533069014925476),(1483,1044962122512515238),(1484,11953940565911451246596),(1485,558497486722416716),(1486,35738154696735),(1487,32946549349750620708782124),(1488,9187564039927376838863),(1489,29140346839060),(1490,14647106647829904506884),(1491,563003285440143392),(1492,98964435640381),(1493,9445818456959310561487),(1494,508966136420106257),(1495,454896551270432809),(1496,250089278182088114108220383238),(1497,4612194980714644938793),(1498,77380513806358535904559166),(1499,77380144830927622167199917),(1500,4169401060404647960601),(1501,14429642884),(1502,508942496047636512),(1503,3136320334185749331972),(1504,508960089106317320),(1505,21945393228),(1506,508960090381459488),(1507,508942494772486169),(1508,382843355748802580),(1509,31131979875570177766735876),(1510,8560329707621182726294),(1511,1108003720128962719),(1512,1837530776884428881),(1513,1139537711398584407),(1514,98966248267911),(1515,626472924366124013273621102744),(1516,4575067281746565644332),(1517,50583642480708),(1518,9445746390015396519996),(1519,12819202207),(1520,3172975101312455720964),(1521,360328106927661061),(1522,37480722248671019093557292),(1523,56631627382820),(1524,9445854496202428260553),(1525,53332421550148),(1526,62129320009798),(1527,4501460462632102674469),(1528,382823562593116179),(1529,25692551701197325070286852),(1531,3099287203109908037636),(1532,4169419068205819101221),(1533,8187682863),(1534,116004651442244),(1535,118210855485512),(1536,1040450275608535175),(1537,3726625152843020312601),(1538,9445854497302610878665),(1539,1482816),(1540,683368291046315804709298962436),(1541,14647097623035846582297),(1542,968379483134885918),(1543,127008023158985),(1544,62129655570512),(1545,1013428127148531847),(1546,70126220906306276918108296),(1547,68727060865084),(1548,1040449725718405270),(1549,68725651243067),(1550,167681563672652),(1551,508967238280945737),(1552,7583948848),(1553,77380144848943668265959486),(1554,508966136889843753),(1555,72846304000439192561197192),(1556,33853465129440271045066768),(1557,68726255427661),(1558,9076770979996205490323),(1559,37480832969667857997201452),(1560,56631425687559),(1561,441397847553171506),(1562,33852284393686771224117264),(1563,486444287844851717),(1564,5192923329948073421049376833667134),(1565,132505782591689),(1566,37936372719621),(1567,981902929958609095),(1568,25390246441303524251942918),(1569,9003096602489420095684),(1570,3099287204209620992004),(1571,12818817134),(1572,2662705),(1573,116561655931021),(1574,382828510462550021),(1575,59380540940324),(1576,118211594469535),(1577,87421308944516),(1578,6913015887),(1579,18610672678221916912980718385530798089),(1580,138553499295951),(1581,59380540940356),(1582,55531578957860),(1583,96114104160348151795269662),(1584,9003002018100078477460),(1585,1787969185918369801),(1586,3579073716051450904620),(1587,118761685926041),(1588,4612194980715987214377),(1589,9076766462650535428255),(1590,119989577323913041765015622),(1591,9445872508951535780027),(1592,118761685434439),(1593,77380587633869974691815598),(1594,9335137994714801250478),(1595,27179884620),(1596,26575904844),(1597,27203708975711765798461486),(1598,436895898267099168),(1599,1121517267924459668),(1600,5132046386949029094871831582154940),(1601,283744370790965256),(1602,132504104681649),(1603,98531217821736868141146180),(1604,8560329699925943435414),(1605,968391031363379333),(1606,70125667467949770584162437),(1607,8560262142083443769477),(1608,574473094970082798742581878982),(1609,292768064733552672),(1610,68727060881470),(1611,138555311235258),(1612,8449599695888791535749),(1613,131957436039359),(1614,118211661054084),(1615,131957436063918),(1616,56631426146377),(1617,1108004270019067975),(1618,1040449725718405317),(1619,4990044759108074997808507285479432),(1620,13466573575556983988228),(1621,277331515718200808123054522372),(1622,53332488609824),(1623,119687825511375798970826793),(1624,56631426162767),(1625,40546241087151246336802813209816236200),(1626,7674638256168252850309),(1627,60452489771366535020068884),(1628,563017030878896181),(1629,1787946096174227460),(1630,33853944789819433645621292),(1631,8264952076524132671509),(1632,74357830277398995616235721),(1633,66800826099900788803485832),(1634,9187451443338951557268),(1635,563012083211083824),(1636,905307647540011140),(1637,1040450275608436883),(1638,76473782561672966145056988),(1640,9445872513900143747292),(1645,131404995559591),(1646,508963389319012425),(1647,30225949719762040749342724),(1648,76473782494107423842148511),(1649,510088726582195969156782882950),(1650,73753367372096930460377261),(1651,9187550532977523703905),(1652,4868293345967529398097962876371080),(1653,1121526065091354820),(1654,10671546500),(1655,9076770979996407218326),(1656,344407132535435477895108587945753616744616),(1657,1121523316177813639),(1658,1121527164602982497),(1659,1842020078028251140),(1660,1031445275377049801),(1661,8449622216635707965641),(1662,508946894630887441),(1663,1035925232349929606),(1664,9445872506202488479932),(1665,77380144848956865694474416),(1667,4612194978516762697760),(1668,9445818456958035034265),(1669,9445818456958974894240),(1670,6107602964),(1671,75566940623003906559590578),(1672,9224493560170953719986),(1673,4612194980714980483113),(1674,9076843046387410583687),(1675,9003002018649834406021),(1676,9187469459386929922181),(1678,756683909819277361),(1679,9445818456959310553289),(1682,9076883578784056991945),(1683,8781695141208057897161),(1685,70126147096801536703266948),(1686,8449581680390569533588),(1687,70126220906306276448305288),(1688,5132046386948807711423298992128176),(1689,9335065929974743187604),(1690,505138779740014902056903049349),(1691,136903627808918),(1692,1121520016703504534),(1693,1153058409308528856),(1694,9445854496202428186825),(1698,9445854496203099398360),(1699,1108004270019068039),(1700,972895730904850567),(1702,9187577559523157352663),(1703,9335137996365948010660),(1707,11953981098307493601284),(1708,9335137999112780685444),(1709,1139528917520589001),(1710,70126220906298579530875015),(1714,35738154688537),(1715,454916893846347846),(1716,8449599694788474871961),(1717,138554573168781),(1718,8449581680389965119635),(1719,563000534983155748),(1720,1067409743314067497),(1721,8781695141207319584934),(1723,1135039063399170237),(1724,508967236401635369),(1725,8892362086054467592393),(1726,1062977070777794597),(1727,9445746396616225054921),(1730,1108005919353659542),(1731,77380587593335930254500013),(1732,131407076245681),(1733,72846340934460285912645768),(1734,1031441426146336915),(1735,69521647352037471857410101),(1737,9335137994716412084412),(1738,968378385436033174),(1739,851278742642139177),(1741,9335178535360133562461),(1744,65289853509024612403519621),(1745,1040450275608019076),(1746,131957436039345),(1748,591805464962424588981524570308),(1750,12953575596),(1751,224307687694414),(1752,10847149439983603220486),(1754,79169199546393),(1755,959366236768223379),(1756,901253294632539205489865859109),(1757,119859586490514),(1758,123709689569481),(1759,33852284393686771089858576),(1760,309521884936805635531355602950),(1761,65893504545896808691417230),(1762,563017029805056045),(1763,73752924623204367514050724),(1764,33853944789819433645621285),(1765,563000534513369133),(1766,123616465476733266517180420),(1770,9335097462319832539309),(1771,1031442526463664276),(1772,616565474747797338796618096853),(1773,131957435777167),(1774,490936345016475718),(1775,27204004159657838140555282),(1776,26391030702085),(1777,563003285574426644),(1779,9445854497301805670601),(1781,558508482644123696),(1782,68726725025845),(1783,463893304023654407),(1784,9335137996365679403184),(1786,77380144848956864553394321),(1787,292756517445337105),(1788,1153060606586691772),(1789,328785314464317460),(1791,995412079304810661),(1792,47833453633555),(1793,463918595274121235),(1799,9445818456959310536905),(1800,207996898847158476719700115462),(1801,116560313360519),(1802,508962289807368260),(1803,508962288800735305),(1805,74357830281905344559308966),(1806,1013398437112299536),(1807,2535581007851702181247616450461702),(1808,62127776063527),(1809,1139534415213011140),(1810,3984951630216428855321),(1811,307043285955912527111399260236),(1812,7969961801733610045575),(1814,8301750990182512992398),(1815,3210062267335139647513),(1816,391854952915779628),(1818,1022438075987951764),(1819,292751019887214600),(1821,1121515609998917656),(1822,77380587606848379209392302),(1825,8412679160296561352741),(1826,8892402627796626940069),(1827,21762140573662811898560516),(1828,247606143699950350403966746630),(1829,2140029502325107515398),(1830,508967237542551600),(1831,14497276051),(1832,633901773675279406685503455420),(1833,454892702778335252),(1835,86863633391633),(1836,116551789518869),(1837,14161494171),(1838,14430150809),(1839,3542193746401240399948),(1840,9445800424966601416864),(1841,7584186447),(1843,105565801316527),(1844,454899300049502253),(1845,8855247886883912065045),(1846,906208985126926689974234890300),(1847,27203967239142594794635270),(1848,8449599694788474642580),(1849,990909029500002437),(1850,66498890031625530464845957),(1851,3726656680787848798228),(1854,810731505945059460),(1855,454892702644117512),(1857,436899746758729745),(1859,382835107062530056),(1860,29017540449518823783596048),(1861,37783101318059662709833774),(1862,22972247214602081519443974),(1863,549493036447842323),(1864,35737349382169),(1865,9187491977934352736390),(1866,1139534415213011077),(1867,55531914371117),(1868,1842007985816510510),(1869,31131795439656287464644612),(1870,4612122914324849532953),(1871,436890946504802308),(1872,436884902143983641),(1873,179771359150084),(1874,3800484189480675614761),(1875,68726725238869),(1876,328789163828871193),(1878,9445746396616023711945),(1879,486445391383273513),(1880,4612194981816908029993),(1881,162179173105668),(1884,508963389520404553),(1885,382843355748802585),(1887,1035941177416278159),(1888,454910297112125460),(1889,222852783928994738480156295172),(1890,68723436593188),(1891,802210535703367721661031981077),(1892,109955995140148),(1894,3726625148993857298457),(1895,8302025743299115614368),(1896,563005484866117705),(1898,454899299512557576),(1899,62129655373895),(1900,454917444138770437),(1902,1040429382202810518),(1903,436891499951816712),(1904,7382507579),(1905,6107603012),(1909,360328106927792153),(1910,283753167957860360),(1911,508942496182009897),(1912,8389492827),(1913,68726724976693),(1914,309517654139239919536151314476),(1916,633898146602645627224366383278),(1917,508942496182009901),(1918,292763115857453076),(1919,62129789599789),(1920,1581080),(1921,490917101146767368),(1922,35737282355232),(1923,4575224926977527496773),(1924,563017031214809165),(1925,222105711403052),(1926,508946893221715985),(1927,123314603001751481291939888),(1929,67627347927078),(1930,4575080794195117850668),(1931,56631426015279),(1932,508950742452011053),(1933,436884902143926289),(1934,68725986992188),(1935,896304297448521863),(1937,391835709247488007),(1938,68725651497020),(1939,37480722248671019093499948),(1941,68725584339004),(1942,47834259382294),(1943,98966247743509),(1944,9445818456959310577824),(1945,1783487578738401321),(1946,1567320846489067599),(1947,283753167957860388),(1949,9335137994714801275044),(1950,247613700556333164107648778244),(1951,132503634845865),(1952,1035923583082487951),(1953,633901773564567414845756317716),(1957,10847149441632870662150),(1958,37480242588286357860892692),(1959,9445818460256972906672),(1960,1157564208629153856),(1961,9445872513898734067886),(1963,4575080794195117850661),(1964,123705863905296),(1965,508963388110798895),(1966,88859811093664354722414601),(1969,67077793103919),(1970,995412079304810628),(1971,83568588398613),(1974,1819522976518250549),(1976,1157557610485874752),(1977,67074571862063),(1978,539807146797449369332682391687),(1979,62129655119919),(1980,67077793480751),(1981,508967238280519717),(1982,8993669139),(1983,41875631369449486008200261808541991044),(1984,114912320364612),(1985,139103322218702),(1986,3726683693039764267029),(1987,62129655259183),(1989,574473699433001609407595872390),(1990,192965498683396),(1991,3136216737647807332357),(1992,1112516666678870180),(1993,37782363340203724858834988),(1994,3726688205987186515988),(1995,158473856150211718618959511568),(1996,463918596079820822),(1997,72846082621492610465308804),(2000,73752924596187168736092313),(2003,328780366661976081),(2004,454911396825079828),(2005,8892407130297883828398),(2006,30225285519868054475153412),(2009,72846340961457692071944342),(2010,141304224751712),(2011,4169450593402942365729),(2013,4169401049959085973511),(2015,75264487784653366614147207),(2016,436871705521192977),(2017,14905478154053499658272),(2018,3210116314930593546246),(2020,328789163828887559),(2022,128108608659528),(2023,14905230449475850674213),(2024,8560320698774204096645),(2026,77380587593330981982445756),(2027,9335137999114390503520),(2028,2028451434957481429006789376000004),(2029,756666864167780384),(2030,1835095),(2031,1157561459784024217),(2033,382838957232390169),(2034,9445818463007429484711),(2035,42540245369819033059736523455644205224),(2036,1035887294701543465),(2037,2039832),(2038,9187487474335262343368),(2039,70126147164368727669645445),(2040,76473819464168312550514860),(2041,76473745654667421163258044),(2043,15089828488003660734473),(2044,238713322386694149),(2045,3578997148809330630676),(2047,20605326119331164229889256190248321065),(2048,42041541452770861791971978035911262340),(2049,1139547610426384585),(2050,1253428),(2051,77380144830928721678827695),(2052,328798508603834385),(2054,508967237945114662),(2055,9335174031760842088664),(2056,16979255381),(2058,4949502224636011730346007116497096),(2059,1153060608063275196),(2060,158880638222340),(2062,8449568166842304110745),(2063,981899631423725713),(2065,29139474219027),(2068,30527775292244086690578438),(2069,8302025743848468381841),(2070,97926681115946059326627910),(2071,1040442025512673415),(2072,136895707488281),(2073,1026880092225478676),(2074,136904230830144),(2077,88859811116179601865359365),(2079,7637807818416556523665),(2080,1040457422299799716),(2081,9335083949870810767524),(2082,1842001386330562566),(2085,139103322218580),(2086,3800421132488487018521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc43c98f650c25 0x2f343608a3b0d16 0x227c31f80550812 0xb6c3a38403042a) (w 0x3c2fa8dd50e72 0x1d44ae434581c6 0x16cc4bd44098b66 0x2e9c4f144098812)) (q (w 0x1ddc2d685b706aa 0x273c2c4837906fa 0x256c49e8969034a 0xc343ac8409119e) (w 0x103444f44098622 0x28ec1088b370d7a 0x7ac7e8874f05fa 0xb6c2fa83450012))) (q (q (w 0x16cc4be43458e72 0x1026204834512e6 0xbf435083630491 0x18543a783d7084a) (w 0x7ac7e883390c32 0x18f459b8215001e 0xb6c2fa87470c7e 0x3a19cc0e30e72)) (q (w 0x1864018874f0806 0xb6c2fa81e7084a 0x178a212c0e30e72 0xf7430986d90db6) (w 0x1ca427885730896 0xc2c2af84090682 0x15459983130622 0x1d1c2018215113e)))) (q (q (q (w 0x38c39c82db0bea 0x38c00783390d4a 0x178a3c9c4250492 0x1b6c394844f0ae6) (w 0x1a8419e86b70db2 0xf5c17e84090abe 0x186430a874f0626 0x1e4c18881eb1fa2)) (q (w 0xb6c2fa87470492 0xd1419c86a50e72 0x3f442064345884a 0x2f3444f8055001e) (w 0x17d41a282110d7a 0xce619c80e305b6 0x113a1a2c73919c9 0x1ca4273899b1682))) (q (q (w 0x103402a830b0682 0x92439c82db0c76 0xce42fa8869068a 0x16521a2c6b70e8e) (w 0x2b2c0074409842a 0x102610a84090abf 0x17d407183450c86 0x157a1a2c7470672)) (q (w 0x18fa2afc00f03d6 0xce407185f50812 0x2f3459944098e8e 0x157c10a889f00aa) (w 0xce407182db0bea 0x100c28d43398812 0x17d42048339068a 0x38c2af433981c6))))) (q (q (q (q (w 0x102c68a43458bea 0x1adc35044098e8e 0xbf430a844f06c6 0x3c0188adf07ae) (w 0x186228dc7390bea 0x924557851b0b2a 0x190c31e8211084a 0x38c39c82db0e8e)) (q (w 0x17d419c8409068a 0x386c3c286a08a37 0x13ac12487290422 0xf5c17e844f155e) (w 0x7ac30c86150e9e 0xb6c3a38425001e 0x10241a280e30e72 0x146c20283ff0bea))) (q (q (w 0x192447840e38672 0x1a5c3b4433981c6 0x1f421a2c44b0682 0x79c17c8bdf02e6) (w 0xbe43d644258c36 0x157e2758a5c8a37 0x7ac22783d71255 0x2a8c460463b8e72)) (q (w 0x318c771885c8f0b 0x107424c8785118a 0x37ac5ed4785883e 0x3a447508c2110f6) (w 0x232c4898939054e 0x1e4e06883b30f0a 0x1f4646288411149 0xdd41a087930849)))) (q (q (q (w 0x365439484510d2e 0x13b4227830d0622 0x157c31d800f0276 0xb6c2fa87470ed6) (w 0xf8c327864d0e72 0x101420580e30c6e 0x2302212c3390a2e 0x1e4e077819302a6)) (q (w 0x33a465b87d11195 0xbf407780230f26 0x2a946b5869b08ce 0x1ca40f583d70c36) (w 0x45c09d8525001e 0x17d43a3830b061a 0x192c326873905b6 0x38c31b86490c9e))) (q (q (w 0x149619c84250816 0x33a41b086110e41 0xbf2390c0ef0046 0x178c0e28721163e) (w 0x1edc2768521001e 0x119c1a28bdf0e52 0x18346b5869b08e2 0x1ce416d85f50e8e)) (q (w 0x1924327864b0c9a 0x1494212840b01c6 0x7ac1eb861a838b 0x28fc39445218e72) (w 0x714290800f09da 0x1ce416d85f50e8e 0x1494212844b0816 0x33f445741c5861a)))))) (q (q (q (q (q (w 0x6dc1d088c91272 0x107447245218326 0x14842f484950a4b 0xdd43db83491636) (w 0xc1c295856306de 0x2ef449c4521861a 0x1c860ab8ad91226 0x125406483610c22)) (q (w 0x90c12d80b70a4a 0xc2c635811706de 0xbf42ba83490a42 0x312c01380310e52) (w 0x186c55784eb0766 0x17d43a381eb089e 0x1924326873905b6 0x18dc1f1864f0c96))) (q (q (w 0xce4202840b01c6 0x148621281c5061a 0x13b4549851b0c35 0x1d1c290800f07ba) (w 0x193439c82db0bea 0x146e0e2840b01c6 0x11563c2845509fd 0x125420d8abd0bd1)) (q (w 0x230422a8a7d0a43 0x158c3db88df11ca 0x13b42278c2d142a 0x34607782db01a2) (w 0x125429080cf116d 0x29f453d8aa30326 0x239442088c11536 0x1ca42ba87b711be)))) (q (q (q (w 0x3c227802309d6 0x97c17e80ef01a2 0x18346b586a11aee 0x1d1c0e2830d0a36) (w 0x193439c82db0bea 0xf8c324864f0c96 0xce4202840b01c6 0x48c5cc40d1884a)) (q (w 0x29f400f825303ba 0xa9c551839f1d52 0xc346ca893b06ea 0x48e16d82e30276) (w 0x18ec1298a1d12cd 0x20bc405856503ba 0x128c24c8843109a 0x19cc7548a7d1732))) (q (q (w 0xa9c55183b30c36 0x1ce417185f50bf2 0x24ea008c1eb0022 0x3c00881c5861a) (w 0x24544a588cd0246 0x101419c831101a2 0x193c32685f90816 0x46071863707c6)) (q (w 0x20bc67b84df0a3d 0x128c24c8843109a 0x3aa453e801f1732 0x714068c2a71546) (w 0xc444ad83e3119a 0x19342fc89151296 0x48e00880e30c9e 0x23cc0e2c07511d1))))) (q (q (q (q (w 0x44071864b084b 0x2a8c4a641238246 0x263222ac917119e 0x48c4b1896f00ea) (w 0x38c32586490022 0xc2c02a8c528023 0xb6c0f581e717be 0x137e0508ce88247)) (q (w 0x17e447280d11181 0x4446f84f307c6 0x193c32683110672 0x10460440d181c6) (w 0x1b3c13c8203000a 0x2134339880d0fca 0x7c5cc861b1086 0x2c547548a7d0392))) (q (q (w 0x115415380730766 0x34448b88cf129a 0xb8c2fa861f0bf2 0x13cc1f1864f0c9a) (w 0x1ce407183110022 0x7c30140d18672 0x203c42183c70002 0x186a22ac831105e)) (q (w 0x16fc33988fb0246 0x128c24c84551de2 0x1cc55183b314fa 0x10ac49c893d1292) (w 0x34446489471222 0x187c2fc830d0672 0x192c32687390bea 0x18dc18883e30c9e)))) (q (q (q (w 0x44279874701c6 0x15d4238844e81a3 0x115639c8c9903c6 0xd1430d812302e5) (w 0x3654549857b07aa 0x3c09d8db7155a 0x13944f2872908aa 0x44068840b080a)) (q (w 0xb6c2fa87470c6e 0x14c2008c0e30e72 0x1d1c27280110276 0x1e0c2388d7681a3) (w 0x32640f581e305fa 0x50c29841238e72 0x42c09141738e8e 0x48c068800e8247))) (q (q (w 0x1d1c272872902e6 0x192439c82db0bea 0xbf2068c01101c6 0x48e39c81e706d2) (w 0x9243a682110519 0x5ce00882db0e8e 0x247c4a288c71175 0x5cc0918768851b)) (q (w 0xb6c6db8aad0af6 0x1d1c39c8af5020a 0x2b640ab43458bea 0x1844390828c88ab) (w 0x230c57188a4851b 0xa3614688c51192 0x1d8c28dd043089d 0x191c12486bd06de))))))) (q (q (q (q (q (q (w 0xd1418680110612 0x1d1c39c8af5067a 0x32228fc2f50bea 0x90c12d8267193e) (w 0x2b6c00580930a3e 0x17d43a383090c8e 0xc34146800d0022 0xd1408b8129026e)) (q (w 0x38c32686490c9e 0x16742ec84de84b7 0x2c4428985610bba 0x96c17e860f03ce) (w 0x192439c82db051a 0x45c27480d10c96 0xd140948093026e 0x38c326800d0c9e))) (q (q (w 0x96e082830d0016 0xd84308871b02ad 0x16742ec80a119d2 0x2c4428985610bba) (w 0xd2417e860f03ce 0x192439c82db04b6 0x45c27480d10c96 0xd140948093026e)) (q (w 0x38c326800d0c9e 0x286082830d0016 0x4a63b4844d0d81 0x78c00782150c8e) (w 0x9140f382fd04d2 0xb6c2fa87470486 0x4407186490e72 0xdbc17e425b8142)))) (q (q (q (w 0x1ca464b85130c1e 0x1ce43a385f505b6 0x1154472426781c6 0x4f401082970c22) (w 0x144c00785610bba 0x183c0f58b11022e 0xbf418584490922 0xd0416786c1193e)) (q (w 0x191c1338247067a 0x193c325864d0bf2 0x34400880e30c92 0x17d416d87290142) (w 0xbf2010c7390e8e 0x8543a6833d0b2a 0x38c12d80210c6a 0xb6c39480a10022))) (q (q (w 0xc4439c87470bea 0x113c2d185128043 0x1d3412486bd1336 0x843b187650246) (w 0x17d416d87290022 0xdba010c7390e8e 0x96e27382f50a36 0x25ca133c5a30f2d)) (q (w 0x9a61bf89cf0b8e 0xa3613485c71279 0x2424461832111f9 0x99c14688f711f6) (w 0x1834007813d089e 0x96c17e81c903d6 0x92435286bd0622 0x17d43a3874d02e6))))) (q (q (q (q (w 0x193c326873905b6 0x34400880e30c92 0x84273871f0142 0xa5e0cb8fda84b7) (w 0x25bc48f8e2f12a9 0xd24460829705eb 0xa5e39c81c905fa 0x25621a0c5c7119d)) (q (w 0x17c04189a506aa 0xe8c1158225129a 0x65c1538bbd1d52 0xd142e38916868b) (w 0x187c14b834105ea 0x1924327864d05b6 0x237447180d101c6 0xa5e071864b11e6))) (q (q (w 0xbd6071864b11e5 0xd243398a1d11e9 0x1ce42fa82fd0c36 0xfba1a0c08307aa) (w 0x29d44b743458e8e 0xd061a0836f922e 0x7d41a08a1d1291 0x112431d87470616)) (q (w 0xbf41a4867309ce 0x7ac23a803500b6 0x3c0f180d10c9e 0x8405082db068a) (w 0xf5439c85f50c92 0x91c360402181c6 0x191c22486490683 0x38c00885f50e8e)))) (q (q (q (w 0xfbc5af825a87df 0xc3422480e30c92 0x442fa87470c8e 0x1ce40f38dc687df) (w 0x137e15386ce88ab 0x2f7c010830907dd 0xc34188829705ea 0x862fa83d508aa)) (q (w 0x232214bc61102a5 0x32414b88c304d2 0x186c821846708ea 0x124027830d05f2) (w 0x5cc6d28117027a 0x85432386a50682 0x3bc0858109001e 0x192439c87470042))) (q (q (w 0x284068801101c6 0x17d41ea84550892 0x1fbc4e789488043 0x4f61ba86a5128e) (w 0xdba134c9cf11e9 0x1cc33f88110406 0x245c4a6896f195e 0x1e843af82690106)) (q (w 0x23cc101c9cf1dc2 0xc3409e8c9b08f2 0x193c30f85f906ea 0x191c35280370c92) (w 0x442fa8747042a 0x38c326864b01a2 0x25c42e3890a827b 0xa5e1bf88dc84d3)))))) (q (q (q (q (q (w 0x9a436084790406 0x65c46e42038d4a 0x96c077815304d3 0x17e41018243048e) (w 0xdc32786490c3e 0x34400885f50c8e 0xd14071864d0c96 0x4f41858117061a)) (q (w 0x80e16d8747042a 0x251c3f7828d11f5 0x17d432386a50406 0x38c32580d10022) (w 0xb6c09e830d068a 0x230a09ec747042a 0x273c1ba83450b8e 0x2364467808311b6))) (q (q (w 0x344071864b027a 0x4410a86470d4a 0xc443a385f505b6 0x1a641b1825a81a3) (w 0x78c54b830d05fa 0x344007810b03d6 0x1ce416d85f50042 0x1a9462340218142)) (q (w 0x13b44eb87ac8143 0x1d416d874711d2 0x24040398e3681a3 0x17d4068413d919e) (w 0x50c09e40d18e72 0xd8209ec117068a 0x50456d8b550c22 0xd245de8193084a)))) (q (q (q (w 0x3c0f582fd0c36 0x1b3c24a8673027a 0xc1c32386a51af2 0xb6c2fa87470612) (w 0x1d418680110c9a 0x19243258739054e 0xc44071864f0672 0x2c54460413d81a2)) (q (w 0xe7c1ba8d9503ea 0x1ce416d82fd0692 0x326c1854203854e 0x7d402c825b8c8e) (w 0x8ac112800f00b6 0x17d43a381c903d6 0x44071864905b6 0x164101842480b3))) (q (q (w 0x192c0688311027a 0x16619c82a701c6 0x16602c8fcd01c5 0x38c068c64f11bd) (w 0x16601088e700b2 0x7d432380a10615 0x252c4b388cd162a 0x2f92050c2a70e8e)) (q (w 0xe7c12a8e1f1a1a 0xc2c35283750d9e 0x7d424c84a30c8e 0x2c547548ca70082) (w 0xb6c3a3807302aa 0x239407788c1054e 0x17e446f82db0142 0x84008864d0bea))))) (q (q (q (q (w 0xc44071864f0672 0x50447b40a180b2 0x1d40a98917032e 0x4f608b8915118a) (w 0x1cc47e81411299 0x45c0a98155032e 0x80e07780751182 0x80c4a58dfb1199)) (q (w 0xc440508117027a 0x193c326805901de 0x23cc603802101c6 0x92202cc0e30c96) (w 0x5c430d869913a6 0x28ec17e8031060e 0x18ec18486470d7a 0x50c0a0800f03d6))) (q (q (w 0xb6c2fa87470abe 0xc602c80110e72 0x2864669011119d 0x245a09ec18111cd) (w 0x4f20c0c9152022 0xc602c80210062 0x84018813b0279 0x714473403180b2)) (q (w 0x7142768530838b 0x4401082f50062 0x85412d42038e8e 0x7142af863b001e) (w 0x4401082f50062 0x1ce402c80e30c92 0x80c3a385f505b6 0x258c26f893a84b7)))) (q (q (q (w 0xa363d0875f1e9a 0xce63c885db0f2d 0x1b340cb841b02b1 0x244446288f709fa) (w 0xa3448a891f1226 0x1a6417e8bdf01de 0xdd419c86730c1a 0x18d435e830b1476)) (q (w 0x11e43b582db0d4a 0x14c426b871f0b9a 0x71412d85290e8e 0xc3402c80310622) (w 0x1ce432686490042 0xbd4071864f0022 0xd065b88b90851b 0x3221b0ca350452))) (q (q (w 0x22aa1b7c0a9097e 0x244c48888c52012 0xd1c0b8836f06c2 0xb3c07780290046) (w 0x1a6417e830502e6 0x28ec007833903d6 0x191c0fa8211042a 0x14c4294871f051a)) (q (w 0xc418881c50abe 0x44010830d05ea 0x38c32686490c9e 0x17d416d873900b2) (w 0x5ce12d82030e8e 0x191c10885a51ea5 0x1ef42b182fb16ce 0x157c12d844902e6)))))))) (q (q (q (q (q (q (q (w 0xbd40188311038a 0x192c0088021061a 0x164071864d0c92 0x1d1c2fa82db0e72) (w 0x8644388e28023 0x11d423784691965 0x2f54288403188e6 0x11bc675405989ce)) (q (w 0x28d453c40e388ea 0x3220b9c8cb11ae 0x5ce46281730baa 0x28ba101ca2b1665) (w 0x9d436384850ace 0x32e422e839f0f42 0x96e1a989a90eb2 0x2d1c35786450a45))) (q (q (w 0x3312146c75918d2 0x2440118ce70e46 0x10d421d84cd0dbe 0xfc217ac54d0ca6) (w 0x37fc49043118366 0x28b219cc68b088a 0x26a43ba8e6d08ba 0x1d643bb85670eb2)) (q (w 0x343a1b0c9cf090a 0x3614263436f8e6e 0x109643386cc87df 0xd541cf82510ee9) (w 0x296c22b8ddc88ab 0x1cac8074469924a 0x23e30f808e88df 0x40fa26fc731148d)))) (q (q (q (w 0x16747564511836e 0x147e39b8fa08a37 0x272a0f1c73903c5 0x14ec6bf45218a8e) (w 0x15862758d468a4b 0x29522cac1b713d5 0x1e9457345bf8cba 0x176e2998b828bab)) (q (w 0x99a306c74918d5 0x1eac7ea42678e66 0x98639882608c1f 0x2e4a31ac7ab1c79) (w 0x1cb432046378b36 0x190638a8ff08c77 0xd92323c72b15e5 0x17d41c843658f56))) (q (q (w 0x193e1dc8aea8723 0x105a33fc0f12045 0x1cb467844178e6e 0xbde39f82f68d33) (w 0x1bb235ec74913f5 0x86442046c781f6 0x31c14080b68dbf 0x6f468440cf819e)) (q (w 0xf2c62141bd8f6a 0x1bb643887088503 0x1dda38dc011124d 0x159c3bb47218b12) (w 0x34049474d8eb6 0x1efc49d400d8016 0x19341e986188eb7 0x17d432689c68c33))))) (q (q (q (q (w 0x2e545ac47858e8a 0x1e4e39887ab0d16 0x35323d6c7a91a01 0x20c4b047bd8cb6) (w 0x23c47a47bfa022 0x20c48a408f91ce 0x9ec31747d19246 0x2e6420f47e584ee)) (q (w 0x11942f547ef8842 0x3ec760480d8bce 0x10d42358c909083 0x22ae2068a0090e3) (w 0x22ee26481b70bd5 0x28f4005844b09e1 0x232e33087231a56 0x2366273859719f5))) (q (q (w 0x323a485cefd17c9 0x39ba493cb211b7a 0x13fc27d84db09ba 0x3b0422e8bbe9257) (w 0x5624a3c3b909fe 0xe924b8c1531fee 0x2bea4bdc29d06aa 0x16c42d5844717a2)) (q (w 0x9ac23a86a29307 0x25c4426849a88eb 0x25c61f58c411c22 0x1aae35581f90c55) (w 0x19161db86450845 0xaea1f2c3e51135 0x1cb43de42bb858a 0x1ef67c98772858b)))) (q (q (q (w 0x280244dc0891919 0x94511498d9702 0x34ea4d2c7231a56 0x1a946bc49c78f76) (w 0x37d24e5c4a919ea 0x1cdc3c349d38d1e 0x275e605885c8f0f 0x8a42e980bf0969)) (q (w 0xfdc021804502ae 0x2174417885310ca 0x300c7688aa308f6 0x11ee61583b900e6) (w 0x1fb2432c40503bd 0x17244eb47ed8f56 0x30924ebc5c102fa 0x16b474549eb8cfa))) (q (q (w 0x28561358b6293f7 0x128c33d8fb70ee9 0x1b4c12889809457 0x24dc7c149818d9a) (w 0x123c75f4937825e 0x27fe3d489fe945b 0x19944e083430875 0xb1e26482c68687)) (q (w 0x25c2332c4591565 0x25c6303860508b6 0x257a4e0ca4517ed 0x280a517c08300ea) (w 0x6941d24a038f52 0x28f633289e2946b 0x10ea042c085001d 0x19843aa4a3f994a)))))) (q (q (q (q (q (w 0x1b7412c4a478e5a 0x1bce7d586f28dbb 0x32aa52ac34f1835 0x297c2864a5d88b6) (w 0x27623b8c57f0ee2 0xff421a49d98b3a 0x1b2665686c894bf 0x10da53ac2d51d1d)) (q (w 0x1a8a02bc0570096 0xffc6474a7988e2 0x1b0c37c4a878ca6 0x16a2549c4c9096e) (w 0x1134292c52502ca 0x281e3618a070892 0x1bda249c3f90925 0x11c437b4a07940e))) (q (q (w 0x36142f686c3089e 0xe241d383a90a5e 0x2a1c3a487b5060e 0x1ca21d3c4c90a76) (w 0x36142cb83030e7a 0x2c4249844f09d6 0x9147308c97037e 0x2402e8a7908e2)) (q (w 0xc3429d89a10e92 0x124e0ab88c08163 0x1ed436b80b11a3d 0x2a1c32e85f7074e) (w 0x2a4c50384c90a76 0x2a1c3a487b500ba 0x124a058c4c90a76 0x16c2188529022e)))) (q (q (q (w 0x7bc04b8d03006a 0xf3428d847108e6 0x239a0f7c53b0b7e 0x165c08b88c10582) (w 0x1ed40f7844f1b0a 0x64c29d83150e92 0xb0681988de83df 0x90c18b81ef1a3d)) (q (w 0x17405883710762 0x2c61d387b5061a 0x112422683f90a49 0x2c41d785ea83df) (w 0x1d24264853b03de 0x239a058c05d0f6a 0x1b445941ef95a6 0xb0e1618bb686e3))) (q (q (w 0x7121d3c07511cd 0xec63da851b0162 0x104401186531b15 0x113c2cb8e750a1a) (w 0xf442a380090992 0x124e1fd8632879b 0x1b9c08f8a5b1219 0x18ce52d89728a4b)) (q (w 0x18cc2928a5b11b5 0x1a8c132803501de 0x2d84218867308ea 0x15fc1d786f90dee) (w 0x17ac70781b9037e 0x13243da848d037a 0x151c1e883cd00ba 0x47c37281568373))))) (q (q (q (q (w 0x23a4460805b11ba 0x368421b80871626 0x151c1e883cd0372 0x2a52043c4c90f6a) (w 0x21c0e241b981f6 0x23c418c80b10762 0x2c61d98d7c810f 0x151c26487b50bd5)) (q (w 0x47c05588de837b 0x17340df80ff114e 0x3c040e281bd062a 0x85466d8b568157) (w 0x23c405588e881ff 0x6f66c2844e8157 0x4ec5928d85187d 0x113a1d8c7490a76))) (q (q (w 0x14ec0a185610a5e 0xec400743cd8e92 0x2ae04380ab079a 0x336c37b86730581) (w 0x2c941d783a91b2a 0x1c4c07780dd11c2 0x14345138cfb001e 0x255c1e48ae50a42)) (q (w 0x13243da84e50b3a 0xebc37b43a98a76 0x1b0c235846d0bda 0x1ed46ca820f00ae) (w 0x1c9c0a184490992 0x3be21d7c53b15ca 0x36b41c48c850d2a 0x1ed41d783cd870e)))) (q (q (q (w 0xf321d7c4490992 0xea439e43cd8892 0x16fc3b485f70e52 0x17410b8cff048e) (w 0xf341868d950896 0x4ec3da84c909da 0x187c1d7800f05c2 0x14aa09dc3150e92)) (q (w 0xebc007830d89da 0xea63a4853b0ca6 0xebc0078bff1649 0x12c6ca43af8a76) (w 0x309c5928727001e 0x36b41d783ff1392 0x13243da83a90586 0x12e09d8bbb0a76))) (q (q (w 0x71209dc54713b1 0x21c055804b0a36 0x239447887b50632 0x199426d835e8097) (w 0x95c0e884fb09fe 0x1d645418777152a 0x2ae63988e0810f 0xd5c50e825505e5)) (q (w 0xe041c189e28753 0x14d4572878e875f 0xf32218c73b09ca 0xf362618bb70ca6) (w 0x14b2235caa912d1 0xc1c2358c3f0a6a 0x32141e6838b0106 0x1d8c38f8715070e))))))) (q (q (q (q (q (q (w 0x1eac6d686930f22 0x11d661f853088d7 0x32141e6846b1ca1 0x1eac6d68693070e) (w 0xb8c65f8a94870f 0x25740e88317079b 0x23fa235c91912ea 0x744482451b8b76)) (q (w 0x3ec54a85bb11ee 0x14842dd88c28a43 0x12c23583170a36 0x23941c48c750716) (w 0x1ccc2e2857f11e2 0x1e54472804b070e 0x23c43d58dad0d26 0xe1e1c48b8d062a))) (q (q (w 0x234a1c4c5bb11ed 0x2372235c8c51d5e 0x904524451b8b76 0x1ccc27285350c6a) (w 0x15fc4fe42418e92 0x9044ae8cbf079a 0xb8c48c897503a2 0x183c28d82418f56)) (q (w 0x12c47285c5062a 0x1efc4b6452591e2 0x18ce47c89688ac3 0x149602585251552) (w 0x313c7e0845b1d19 0x233c45a8a4b1bde 0x1a8e48b896b1c86 0x7440d1867f12e1)))) (q (q (q (w 0x1f4446688b30be2 0x1a8c0419011145e 0x1a8e3b585610c66 0x3dc36bc12702a9) (w 0x212c1e1849b0006 0x1a1c44688910fce 0x313c22d8bb11d2e 0x17c40e88a4b1bde)) (q (w 0x126e3a48bce8787 0x1b9648a83c312bd 0x7444fe857f0371 0x1c5607d8fc11172) (w 0x1eac3b586e511be 0xd6a372c17711e2 0x2a3466f8e97106e 0x1c1c38184dd05de))) (q (q (w 0x2a5427f84fb003e 0x1a446fc84770afe 0x1cee3b584510986 0x169431a871108e9) (w 0x2401b809b0e76 0x49415b816b042e 0x1eac1c982450656 0x26e24d81410e92)) (q (w 0x9b400484730139 0x2a546ca81c9042e 0x1e543c8857f0e26 0x26c64282490d26) (w 0x1eac18a81410596 0x11242618ef88137 0x18d464285a50f06 0x1eac38687650ec6))))) (q (q (q (q (w 0xb8c797809a813b 0xc5430782cb0d46 0x1b944b0409b8f56 0x126c04e809b119a) (w 0xb2c35185170482 0xc542e2804b0a4a 0x239430787ab070e 0x256a04dc31711e2)) (q (w 0x28448b896b1c4a 0x190c1848530813b 0x19cc04e83ff0483 0x1e5480b87110e66) (w 0x183c3d583150c6a 0xb8c5e987470ca6 0x15dc2d2409d862e 0x3940b8426d8d22))) (q (q (w 0x3962bb8c190936 0x1e4438787110481 0x1eac1ff80e504da 0x27447487470ca6) (w 0xb8c18b8bd3024a 0x6440a088e8813b 0x2d42d281c30aee 0x1c3c39984cd0806)) (q (w 0xb0c3ca87910df6 0x1fb41248f4f0d26 0xc5c5e9809d190a 0x27632987ab05c6) (w 0x190469282c3089d 0x1d1c04e871d0ec6 0x1714025809b0ca6 0x23c447287ab070e)))) (q (q (q (w 0x13c26680b28137 0xa4437c830b030e 0x1ae41088f4f0e4a 0x13e329874710d2) (w 0x23dc48283c3120d 0x363c04ec5210b76 0x2ce2c8857f0ed6 0x12c059846b11a9)) (q (w 0x2572059c5c5062e 0x25d452481d1079a 0x1aec460809d1232 0x164405986730dee) (w 0x1dac02584cd036a 0xae402783170b8a 0x1eac1c3831511ca 0x6e204ec57f11e2))) (q (q (w 0x25d44ae80b383a2 0x3cbc54a40b59232 0x231446988cd03a2 0x1c541b840e585c6) (w 0x2454364891a824b 0x7bc05a8159024a 0x1a8c0e1849b01ca 0xb8c025857f013a)) (q (w 0x13c18b81930b8a 0x26c15c82470fda 0x183c3d58387062a 0x23b204ec8f111ca) (w 0x13c2e288df1fd2 0x26c15c82470fda 0x23943078387062a 0x1eac04e87950ce6)))))) (q (q (q (q (q (w 0x37bc620404f91e2 0x3ec30288ef08b6 0x2204179870505aa 0x23b446f81d1175e) (w 0x2be4088409b8692 0x194c35c821117a6 0x2e3417181470136 0x2765e988e88137)) (q (w 0x3c0205aca2f12d5 0x23c402788e50136 0x1644474409b8b8a 0xb8c0f786e681cb) (w 0x1834227859b1182 0xc2c18b811701ca 0x1bec38b8725099a 0x401c1b28a9d1fca))) (q (q (w 0x1974398868b0b7e 0x171417188e50136 0xae41b383870f56 0xc54478804f171a) (w 0x206441e8384809f 0x18541ea86a08137 0x192c2fa872d1146 0xce431d412583da)) (q (w 0x70e0198f9a830f 0x61a120c0f71d85 0x61e17286470e5a 0x2b3a136c34b0f31) (w 0x522148c073034a 0x332a0a4cf05165e 0x2a6457a42b78a82 0xf7422785090a02)))) (q (q (q (w 0x2b7c231819f113a 0x185421986fb0066 0x1b7447086b70e7e 0x17d46738011063a) (w 0x113a15cc72d0c96 0x2abc2ad42c3944a 0x3c1ec83d3089e 0x1a3c34682490586)) (q (w 0x1734396873f0572 0x17d467386b710d2 0xe8215cc1470c96 0x154161c30b06ea) (w 0x1cfc15c821519e6 0x4447081a506a6 0x19cc6f642b98ea6 0x4447082b919d6))) (q (q (w 0x2b7c20483248573 0x9243478a8f0c2a 0x21a415c82e105be 0xae6396864b0bea) (w 0x2302172c5511181 0x16cc57f88f50572 0x2eec1868ade8573 0xcc2d988e90812)) (q (w 0x34ec36c8a8f0c2a 0x339c396873f0572 0x245a15cc64b0bea 0x11c4675430d9396) (w 0x17d47f78a4107b2 0x3c472443398c96 0xce4007436585de 0x17d4396873f15ea))))) (q (q (q (q (w 0xe4c2e689c68673 0x3fb417283678572 0x2bd2172c3670b9a 0x17d4396873f0252) (w 0x4409282450486 0xdc47df800e86e3 0x51c2ad81250486 0x1734008831d05ca)) (q (w 0xae432585f519ce 0x1a8454e412586ce 0xc140c88aa885cb 0x109c36086430922) (w 0x39c07588cb179a 0x192c2fa8ce70e7e 0xc741b3854d05c2 0xb92073c0110572))) (q (q (w 0x80c1228a010892 0x1cfc07387290ed2 0x192c2fa8ce70022 0x1cb415c831d05c2) (w 0x28042138a3881cf 0x3c073844d0896 0x1cb439f81250806 0xd9c15c864b0bea)) (q (w 0x2f344d68f7e81cf 0x10245dd800f05c2 0x1cb407385410a6e 0xae432585f519ce) (w 0x3a744b140e786ce 0x272c4ac40eb931e 0x3ac68e8a711246 0xa3c1f180c902e6)))) (q (q (q (w 0x14dc3608a011b4a 0xe4c673873f0a8a 0x112480a80e306ce 0x17d432585cd0e5a) (w 0x228c0f280250572 0x4447080e707ae 0x17d439f84491156 0x39c00482b90c96)) (q (w 0x17d46ed8ce681c7 0x122426841258c96 0x5cc09280c882e7 0x173432585f519ce) (w 0x3ae07588d6824b 0x23d44738353157d 0x38c51c8a410766 0x17d400888e10e5a))) (q (q (w 0x38e07382b90c96 0x5ce4708e9d1181 0x2454101c2a714e1 0x3ac47a8173119a) (w 0x38c2ac854d1646 0x1cb415c836701ce 0x34ba071c01111c2 0x192c47480e78a82)) (q (w 0x1cb41e98619004a 0x442fa80e317a6 0xadc008809c81d7 0x100c07180eb001e) (w 0x1b42075c5f50c96 0x4960928d1d15ae 0x19cc015802516f6 0x339c3528ceb1146))))))))) (q (q (q (q (q (q (q (q (w 0xc7400890010726 0x5ce2fa864b01c6 0x1f1c33982cf0249 0x2b7c013802d0c2a) (w 0x14c480084ed02e6 0x280410883090892 0x1a94396873f0c86 0xc74071839319ce)) (q (w 0x192c2fa84090022 0x6442bb87c0805b 0x1b441538388824b 0x12a42dd88fc82e7) (w 0xe4c3a9812502e6 0x113c2af83031b0a 0xa3c54e86730d2e 0x336c5998c9b0486))) (q (q (w 0x1cb439f802d080a 0x192c2fa8ce70d4a 0xb6008831d01c6 0xb40c089cb1299) (w 0x38c5e980eb063a 0xa4448f402d8022 0x44470831d12aa 0x4961848b6681d7)) (q (w 0x3ac2a087850d7e 0xb44b788d712c6 0x17d4673801117a6 0xb618f80e30c96) (w 0x3ae18e830d1299 0x3a0b9c31d0d31 0x1df43c48af51fde 0x2e043608243153a)))) (q (q (q (w 0x14dc535840909ca 0x192c008831d0e5a 0x25ba15bc73f0bea 0x440718bd301d6) (w 0xb418f8173056e 0x17d467380110e7e 0x61a016c0e30c96 0x38c01687a3063a)) (q (w 0x9847f9402d8022 0x3442071c011063a 0x102456f82e109da 0x238a075c64b0bea) (w 0x14b2016c319005a 0x1eec23041738612 0x112400488aa830f 0x228c51c826503da))) (q (q (w 0x17d4396873f19d6 0xc8447142618c96 0x39ac1a982f2856f 0xae6470894512c6) (w 0x252c167c3531fc5 0x238447a82b71272 0x39c47a82b91182 0x9940f68a13004a)) (q (w 0xc7c67588a30392 0x245215bc0110c96 0xadc4628911059e 0x238418c831f11ea) (w 0x9940f68a130392 0xade451801119d6 0xae63d2853d02d1 0x3ec0649009116d))))) (q (q (q (q (w 0x23444ae894f202a 0x2cdc14782b9127e 0x13ac52882490506 0x17d434b844f0ec6) (w 0x238418c872d063e 0x940738a130056 0x44675826503da 0xadc202864b1146)) (q (w 0x22dc07d8df681cf 0x246449f88d112ba 0x124406481250a7a 0x8445bd8a01193e) (w 0x9407386430c7a 0xac13281ed1426 0x17d439f8ceb1146 0xc7c18c801111c2))) (q (q (w 0x90c172402b8c96 0x1014227855f1666 0x1cfc1818309163a 0x4432585f50e5a) (w 0x1cfc5dd83d706d6 0x39e015864b0bea 0x368c092c3d7089d 0x1014073802b1b0a)) (q (w 0x17d4325873f0c7a 0x234453b894e8507 0x14f448c8979127e 0x349c31f81f50506) (w 0x192c18f85f50e7e 0x7d458a42838632 0x1cc20f83e30c86 0x24fc468894f054e)))) (q (q (q (w 0x14f42a0891912f2 0xa3e32585f50e7e 0x3ac1218b3305f5 0x17d43968615153a) (w 0x6f2075c0110c96 0xa3c5b380eb08da 0xac1d980e70506 0xb418c873f063e)) (q (w 0x39e1a98bbc8057 0x238446f88f111c6 0x3dfc07f80cb0326 0xce439484f10016) (w 0x33cc180844d0922 0xe443608c9f0252 0x90c122825f1666 0x1e9447a8d6b05ca))) (q (q (w 0xc7c2fa872d0e7e 0x3ae69d80110c96 0xa0e4b48bd30f75 0x238a075c46d01d5) (w 0x7bc0ac428f86a6 0x16c06581931182 0xce47bf843d01fe 0x4a467984490922)) (q (w 0x2ccc1c886c1193e 0x98c0198243048a 0x3ac12c8615153a 0x17d439682830f4a) (w 0xc64325831f1a76 0x1c0465c40eb8022 0x96607d89cc81ff 0x28e4233843f04c1)))))) (q (q (q (q (q (w 0x9432585f50e5a 0x44675826503da 0x1e944b442639146 0x25c076428397a6) (w 0x3c2778d110af6 0xf2c1e983fb089e 0x2c7bf40ed879e 0x1da4394833909e2)) (q (w 0x112422682e5048a 0xc2418080ed081a 0x3ac31f863d042a 0xc7c69d828304c6) (w 0x192c2fa872d0e7e 0x1da456440eb8022 0xb94005824509e2 0x984224844d07ba))) (q (q (w 0x1cb42a485531d26 0x18fc10a863d0022 0x23ac2fa873f0c96 0x123474940ed81d6) (w 0x237c5a788f0842b 0x97c06488e5114e 0x3dfc01980270c2a 0x1124244849105ca)) (q (w 0x17d4396873f1402 0x98462583b30c96 0x9e2a985490022 0x90c54e846d05c9) (w 0x154c13080271666 0x4432585f50e5a 0x10bc67488b6804f 0x29bc13081930342)))) (q (q (q (w 0xb946b5846d08ce 0x1cb45998243153a 0xa9c470864b0bea 0x23d449f89791232) (w 0x257428087288487 0xecc12282590252 0xc042248a3905ca 0x90c3218a010422)) (q (w 0x1cfc076802711a2 0x3ac32585f50e5a 0xac00888e10632 0xecc1304027805a) (w 0x15242a9895b1d76 0x24f4467896906a6 0xc6400888e1004e 0xb447a802b01d6))) (q (q (w 0xc7c04e4027863e 0x9e008802b004e 0x18ec3238dd901c5 0x17d43d1868b08de) (w 0x2382015c0110c96 0x33ac33988e31bda 0xac47a83190022 0x18540e18fe681c7)) (q (w 0x178436d877881d7 0x3b63d7853d0bb2 0x1be41498a6f11c5 0x192c3b381250d6e) (w 0x2c72092c01111c2 0x13c4182844d1d26 0xdb40928d11068e 0xb7c01585e90326))))) (q (q (q (q (w 0x1a341ee80090016 0x1a3c124857901da 0x21a400887af01d6 0x17d429e864b0aa6) (w 0x3442076c73f0e5a 0x3b42d487670ae6 0x1a3c346824905be 0x1cb42a987af01d6)) (q (w 0x17d432588690022 0x27bc07188eb0056 0xae01588f50632 0x1cb4015891d11d5) (w 0x9e18e802d004e 0xae4b585c71209 0x762016c3530ef5 0x31dc05140e381ee))) (q (q (w 0xee427f858701d7 0x2e0422740ed834a 0x2be03980ae824b 0x2ca443f80ef0ee1) (w 0xc7446f412983a2 0x3fe07f82ee8387 0x7660a083ef0bc9 0x8464768d1311c5)) (q (w 0xc7401388df0632 0x27f2121c31311c2 0x1e9447289892096 0x23b480188e103de) (w 0xc7401388c111be 0xc4c12188f5063e 0x256c4c4894c848b 0x6060c0896b0142)))) (q (q (q (w 0x250449d89891271 0xc4c18f8bd684b3 0x245c4fe896a84bf 0xc4c07788e104be) (w 0x9142ea859f015a 0x90c47a90030f4a 0x1552056c31d004e 0x15fc56e424383a2)) (q (w 0x2b447842438486 0x9163918402815b 0x80c4c280af12b1 0x2a42057c8e1013a) (w 0xc7c47880af0b66 0x236a057c0270626 0xc9c4678d1317a6 0x9c057820391a6))) (q (q (w 0xc4c470831f11e2 0x8061f28200815f 0x80408d80f102a1 0x19d407184a9034a) (w 0x21720a8c02d0b06 0x8060788c630b62 0x6940a98cf71305 0x544100867501c6)) (q (w 0x248c0168d070b06 0x244c48b81a50026 0x2bc48d88c51222 0xc7c478831d004e) (w 0xb618988e10632 0x248c74e81871229 0x231448889170026 0xc6418f80ad063a))))))) (q (q (q (q (q (q (w 0xb6016831311c2 0x2384689801311e9 0x2be189831f11d2 0x25ac00980e71309) (w 0x23840d2831f015e 0xb447880270626 0x9c0168203158a 0xc4c470831f11e2)) (q (w 0x15041ff82f68027 0x45c4cb402d8cae 0x3b448985411392 0x244a057c723034a) (w 0x2454057802d01da 0x28c460640af9236 0xb439189c9022e 0x24ec4c489390a82))) (q (q (w 0xc7401389111282 0x4c18988e10632 0xa5c1d140e39fd6 0xb439189c90282) (w 0x23b2073c1a50a82 0x39c076c8e51312 0x7bc05788e7054e 0x23c418e802701c6)) (q (w 0x3fac009831311c2 0x142c5be8a48815f 0x394c38286070766 0x9c39f88ed03a2) (w 0x14dc395831311c2 0x38e00980af09ca 0x2d446528b0f11c9 0x238447880e301de)))) (q (q (q (w 0x2bc7f580130626 0xc64471831d11be 0x25446898958815f 0x1cc651842081c7) (w 0x257c689896681cf 0x3a744c4898482a3 0x54612c80e302a2 0x1504016870f1a79)) (q (w 0x12a4073402d82a2 0x139423088e301c6 0x9c39f802d0a6e 0x4c18988e111e2) (w 0x2bc05687bb1fd6 0x4e18e88df0632 0x2eba016c03f11c1 0x23aa057c2d30696))) (q (q (w 0x29b2009c013015a 0x2b67498449097a 0x2322071c0ed1181 0x2624467415184b2) (w 0x2b20c3c96b129a 0x239a056c7af042a 0x1cfc4dc802701c6 0x19443d7831311c2)) (q (w 0x231c45342018026 0x238447183531182 0x51445d8319063e 0x8042648553150e) (w 0x4c3d78313063e 0x2382005c0090016 0xc4c4738bd3030e 0x1cac8018d4d063e))))) (q (q (q (q (w 0x26e4013800b11ea 0x1cfc00986510f5e 0x154056400b8386 0x14647978ae8815b) (w 0x238409b88e31752 0xc4c2f1800f0afe 0x132418c831f0f5e 0x1adc5938055081a)) (q (w 0x227c31f88f500aa 0x26e4387872b0ea2 0x19443d7800b0e7e 0x23f20a2c3090026) (w 0x61c01585c70262 0x245c2e388f68057 0x3c1a2802b8056 0x1dac056889f0bde))) (q (q (w 0xc7c18988e10016 0xc241838303063a 0x35345f488e71a8a 0x19443d789b9028a) (w 0x2e013873f0026 0x4c64708bd30301 0x227c09b85ef0055 0x4c447a80ad0016)) (q (w 0x35146a68be911ce 0xc7c18e8309028a 0x238439f89b9004e 0x4c32887af0626) (w 0xae0a889108017 0x244a005c00b11d5 0x3ec48b891b1f52 0xc7447388e101c6)))) (q (q (q (w 0x1ebc4dc8313063e 0x9c39f80130ca2 0x74446f40ad91d6 0x23841a981ef05e6) (w 0x1cfc32889b911c6 0x4c3d7900311ea 0xc4c056802711da 0x2b618e831911d6)) (q (w 0x2b46a687111a71 0x4c32888eb0016 0x1cac6a680a08017 0xd4c79782f28143) (w 0xc9c0e880a111ea 0x2c46288d311ce 0x1cfc4dc831f004e 0x23ac3d7831311c2))) (q (q (w 0x2e18e80130ca2 0x3a7407d8de31279 0x28418f89e88143 0x238447a88e70632) (w 0x2c395872f0626 0x2b64c488de8143 0x2c39f822302e5 0xd4c78e88e681c7)) (q (w 0x190c1ff802b0263 0xc7c18c875101c6 0xc4c47080270e7e 0x1c3c3978711063a) (w 0x28400986510016 0xffc071889e826f 0x1c3c00986510a82 0x236a050c0a10e22)))))) (q (q (q (q (q (w 0x2844ac8989063e 0x4dc4c2892312ce 0x2384013872f0e56 0x246a050c31d0626) (w 0x243a056c0ad0522 0x2b446288d31e5e 0x351429b802b0016 0x28418f8319063a)) (q (w 0x9c009831311c2 0x2846a2853711ce 0x272056c8e50026 0x2b447a831f0626) (w 0x150409e88f4813b 0x351439f809d180a 0xb6204ec0130142 0x3dc03989a716de))) (q (q (w 0x1cc056c15901e2 0x256c602894d026f 0x390c5488e9d034a 0x1cfc30f891712d6) (w 0x27418e800b004e 0x516009831311c2 0x252c09bc1d1026d 0x3a740d2895f122a)) (q (w 0x51429b85410056 0xc7400580270c3e 0x28418c831f1a8a 0x4c18988e1013a) (w 0x38ec54483268057 0x2846a2800b0056 0x4c18988e1013a 0x522015c00b0b66)))) (q (q (q (w 0x1ec4015409d90b2 0x101408840a18026 0x3a7401641458d6e 0x237c00580271182) (w 0x54618f831d0142 0x361450480ef05e5 0xd4c0e888fd0282 0x23844898a11033e)) (q (w 0x14dc189831d01c6 0x25344a584e50e5e 0x1944013873f12a2 0x544050800b0026) (w 0x6940e880ac81c7 0x50429540ad80e6 0x257c482853709ca 0xfc470819f015a))) (q (q (w 0x544013873f0c3e 0x230446f800b0142 0x2b4016403f81c6 0xfc4b588cf122e) (w 0x28400580270c3e 0x9e18e831f01c6 0x4c01587a311e9 0x16cc0054027804e)) (q (w 0x23d2013c027007f 0xac3d1800b0262 0xc4c47080a10026 0x300465282f48143) (w 0xc7c015800b07fe 0x23a4009831d0a9a 0x2e01f80270142 0x331a009cbbb1391))))) (q (q (q (q (w 0x2644f14027854e 0xfe33a8aa08057 0x20a204ccb031de9 0x19d401f8a4d09ea) (w 0x19d40948bb2807f 0x2b65ad8b6c8143 0x8aa071ca691281 0x1d7c43d41318552)) (q (w 0x5ce17c874e82a3 0x60649d90111279 0x3a2a0c3c53d11d5 0x2624473419f8d5a) (w 0x8061ab881a83df 0x23ba101c82f0759 0x1e943aa42158016 0x3e4c53442238e56))) (q (q (w 0x19e40eb8c4e84b3 0x3e2c0048b3884bf 0x156400589950646 0x9866c683cf0cc2) (w 0x2bb2131cf1f0821 0x20e41ad42838896 0xa0e2cd8282852f 0x552159c2b30a51)) (q (w 0x27b215bc06901ee 0x397c53442cf87f2 0x151c6de85e485c3 0x3e5456642e591b2) (w 0xbd607d87050e06 0xbde33c8f7b0c09 0xbee0668cb50125 0x105a180c0750fa1)))) (q (q (q (w 0x280a181c54f079e 0x266c2224307898a 0xc361a98ae88613 0x1b4a189c70d1729) (w 0xd92190c6af17f6 0x2c0c1a782d3182e 0x95459e43238eb2 0x32e41268894864f)) (q (w 0xce61a88b8f074a 0xd1633284a30845 0x2382084c10911c1 0xb8c08642fd85fa) (w 0x44e1718112821b 0x2382082c10511c1 0xbe4470410b8216 0xd1e39a88e085f3))) (q (q (w 0x23821b3c73911c1 0xb6c470430f861e 0xd8e1b188e085b7 0x23820f3c1e711c1) (w 0xb8c19441eb83d6 0x7b617181ec8653 0x23821b4c36911c1 0x28ec470436b96ba)) (q (w 0xdc64d588e086db 0x23821c3c9e511c1 0x338447043899ad2 0xeb664588e08723) (w 0x25a1e1c2e31c25 0xb8c733409785c6 0xf561718cbe879b 0x23821ebc2e31cd5)))))))) (q (q (q (q (q (w 0x78c47043e59fa2 0xfbe1718bd283c7 0x23821fcc2e31cf9 0xb8c5614403944e) (w 0x10265c288e0880b 0x32ca018c2e30061 0x48c470440d85c6 0x16617180588247)) (q (w 0x238220bc2e317a9 0xb8c4d240118022 0x10be21888e0884f 0x2382218c2e31671) (w 0xb8c181417382e6 0xf045028b2a85c7 0x13f43838acc8607 0x10ce00c80170783))) (q (q (w 0x10f64b2800b12c1 0x398c7538f790131 0xeba225c7590cea 0x112a1d7c5c90b82) (w 0x121443d444b9856 0xbca230c7590f42 0x21ea231c0fd1f1e 0x34345c3446b9a1a)) (q (w 0x7d4354861688db 0x19cc36984210e1e 0x1b7c11483b30392 0x2d340988bad095a) (w 0x1b143a582a900e2 0x1082098c2190826 0xbca237c2291692 0x3dc24544718396)))) (q (q (q (w 0x11d63a68e8a88e7 0x3bc41968bfb18f5 0x273c50e8e630d9e 0x20ca245c7591e12) (w 0x25b2248c5c10b92 0x305221ec43d2022 0x1f4c2ae44bd8a76 0x186a268c6750cfa)) (q (w 0x14343918107080a 0x19d424541078a16 0x23b4477804b0d4e 0x293c1ff88f311ea) (w 0x356c3a48cf90826 0x14ec1e48a670276 0xc54160440589ca 0x23b4286867501de))) (q (q (w 0x104c025800f07a2 0x33e421788f311ea 0xc6429d84e515ca 0x10141d842c180ba) (w 0x14ec72742c18582 0x178c37187b6880b 0x8c014843f08ee 0xb041e48a671ab6)) (q (w 0x14ec27284c10276 0x13945728405001e 0x1bbc3db43c98a76 0x179421f81c10192) (w 0x7044d7442f8bc6 0x2dc21784c90996 0x8c014816f048e 0x113c386850d0afa))))) (q (q (q (q (w 0x39cc68b83d11d2a 0x14ec57288751a32 0xb0427287490c3a 0x2b9400783c9080a) (w 0x2de202853b09ca 0x18720b7c9a911e9 0x165c272844f0e92 0x30fa05bc0b70b3a)) (q (w 0x24a20e0c5990b42 0xb064d48a1d0e9a 0x1eb474a8d591c45 0x17421543c9816e) (w 0x25ca1e8c51711f2 0x259c4be890d10ea 0x23ec43a842a880b 0x1014475805d1276))) (q (q (w 0xf461e888f48857 0x404447a442b8856 0x1cc18b88d0885f 0x13743d344778452) (w 0x23441ea805f09fa 0x224442583c5062e 0x73c22b8689111a 0x8a411286cf0da6)) (q (w 0x171423b804f14b2 0x23d418a805d1232 0x14447c144778856 0x125425685e9115e) (w 0x8ba260c9450da6 0x8be15f8f3f05be 0x3c1ed903f1a69 0x8b411885a11f06)))) (q (q (q (w 0x2d646ca8f3100a2 0xcec0b58167012e 0xc3c124876505be 0x69c0a0818d031e) (w 0x1bcc50740978302 0x8646ca8af70466 0x123c7c141678d26 0x59c3938a0b0a62)) (q (w 0x130411780970d26 0x5040c789390e92 0x3ec23540978302 0x3e0c2f2853f1192) (w 0x115c25688af0a22 0x1b3c36984950932 0x10bc04b8f71128a 0x5041878939127e))) (w 0x23ec27988f50302 0x12f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,2040039),(6,900812294652584073),(8,15504023604),(9,8523368657784919367812),(16,138551350501429),(19,4612194985665198825513),(21,309512213788597724866498904108),(22,8412152194057900466201),(24,73752924623204365634740277),(31,37783101282028116576337973),(37,1013416027151532104),(38,8560262142083443753095),(39,1139516816717905992),(43,7969930299079092658311),(44,604180935829842289423585173557),(46,16980385985),(58,8120885333),(65,139102516093015),(66,905303799182205062),(67,309518863138878036757067407380),(69,65289410566464070132859025),(71,558512881160347732),(74,508963388110741521),(75,18270911596818858414312603300770818917180140552222),(76,2535603291982183741980529763196974),(77,2361467000100271521822),(78,27203708975713964486107168),(79,77379554458557169306640404),(80,65289853135177458309832745),(81,1819516376227160096),(82,5903674260600271282311),(85,77380587633869974691758132),(86,609136625549358438073316745351),(87,454899300452180009),(88,1062977070776754213),(89,3726656680787848798233),(90,1139536064412590180),(91,123709488275657),(93,79171347292193),(96,4501496501875354517541),(98,30527590793274302167826436),(103,515045321926098099812703469702),(104,128108608659496),(106,3173218328681709666325),(112,98417364869254),(113,8412580057467071463488),(114,16980295801),(115,609131789255712036828022644761),(116,633901773380059439514267467926),(117,4169401051608017969184),(118,8412616064269830922265),(127,4612172442925298786324),(129,1253440),(130,117107988783156),(131,332154806985928153501875828541377995808821),(132,117108257234996),(133,117107988668468),(134,684629066775560245),(136,1071984270166769830),(137,954845044417790005),(138,55531042119757),(144,495452589698260999),(145,9335083923479846879284),(146,8523377665534265540812),(148,534854476883351220476549963817),(150,35738154827823),(152,74357387060083135437152273),(155,30831334971267845892341785),(156,1040450275608092819),(157,1013427027905683604),(158,16980295892),(162,8892375605649576943782),(164,1819489987142688800),(168,4538331434981012373534),(178,1108009217821417670),(180,1153060607929049304),(182,1581176),(183,16912187452),(185,604184865318429938479321489460),(191,68726858965015),(192,1139528367697559616),(193,609131486839204220631032995848),(194,27203708975695270909239300),(195,136903762042976),(196,454903698095767557),(205,292768063391260689),(206,86871083065377),(207,37783101327077308130345006),(213,508963388580765758),(216,67077792981023),(220,414377898519330841),(221,212947751867141371484684099604),(222,9076770979995937505430),(224,9335065932723656401095),(225,2039848),(226,14363033721),(230,88255274414892394825711620),(233,10773348932546904498180),(236,609134509523300706301399785617),(239,123709488152729),(241,8707894651364685422644),(243,125905692565556),(245,125905155432500),(246,774711505958502453),(247,7821874390950945824793),(248,240186060173064955812898922521),(249,2951807851951936446485),(256,14610384289870383587374),(257,30226466282644251840389124),(258,88512363937800),(259,139102583201876),(260,83014805782536),(262,508967235126427693),(264,8412580057467071143977),(265,382840606499790873),(266,2039910),(273,9335174032859749687512),(288,27203708975707365537128454),(289,65289853135170858488602665),(290,1044962121304580231),(300,309519165702374333741468598316),(301,563006032876912693),(303,508963389520125997),(304,616563358463458155200527933588),(305,69521130762155660617703578),(307,9335178530960543686844),(308,86865780940825),(310,382841706414252057),(318,70125667467947571359662214),(320,9003096602489420095689),(321,77380587606847829990662357),(322,3726571094802340061209),(325,534855082637762825674833395846),(326,37783101327072909882564649),(327,105561505374261),(328,29319587400945798593454105),(331,14905527693099577851948),(335,74356907868117920931233895),(345,614085967264497356764683108502),(347,328791911534084101),(348,1139547610023682263),(349,132503634845841),(350,414377898989232148),(352,563002735617228860),(353,74355505694869940722958368),(354,1121528813736173783),(355,42540184495352216104079567238062416041),(357,77380144655278989489987729),(359,7969961827575354613913),(363,454899300049461268),(364,30829121195326570865147908),(365,1466420),(366,13221855373),(368,309519165702423879936184533068),(369,574473397349116154738472329269),(370,8449622216635707891872),(378,454917993894682649),(379,508967237811191853),(380,11074183220),(381,4219236426774196490002951008534662),(382,9002857882567748780084),(383,32989308690452),(384,756672915240050728),(385,454910295165534213),(387,1139543211977146573),(388,604187585659801015772092473550),(390,563000535318700052),(391,1384500),(392,68010158000121807321161881),(393,1130533264211607716),(400,67077793251375),(401,37783101092859337825787910),(402,1753185),(403,508963385963290661),(404,1116998271979683893),(410,72846340956972236735357093),(412,562985691106353184),(415,139103322169557),(416,1080969473349263401),(417,40546099102853962540188883482240688264),(418,4612235519709502054408),(419,16980549684),(428,68726725025851),(430,722987208043732520057752944644),(431,33853944789827131569438764),(432,4612190477665109000252),(433,139100906020916),(434,247606143699950350403966803974),(435,16443547700),(436,139100905906228),(437,7969952822025031721012),(438,139100905914420),(439,75566940564456010818404530),(440,7969952822025367101492),(441,67625669918740),(451,117107988676660),(452,8449599694788474642484),(456,76473782494107423841968180),(462,563017030409134125),(467,14228070487),(468,68723033874452),(469,486445391383535689),(470,968391031362986036),(471,41785670074399),(472,1013428127350202515),(480,3136252766444759228436),(481,116558232870965),(484,9335137992516717682876),(486,105565801275445),(488,4575337518617277923392),(490,8264825944947502260245),(491,8855121764102300934165),(495,70126147029208501911461908),(496,586853704731496090487578239174),(498,8560320698774203703348),(501,391835709717291015),(503,1139537709519003701),(504,8302021240249244057760),(508,684630166488514613),(513,8117540287063797563444),(514,9297717512285738139678),(515,9076766473647597731975),(516,972894630654926900),(518,40546241087151246336802813209816137781),(519,1035942826683719814),(523,83572884037685),(530,2515298598550835377058386100469804),(531,4706086068968265568331063597539381),(532,292763115857379348),(533,4575337518617076432926),(535,8322211925),(536,4706086069875033720002935811768373),(537,3136185197056112009221),(540,623962887852995544361357443144),(542,9335088446873300566118),(546,9003096605238333579460),(547,224306412503116),(549,563012082606972981),(554,563017027993190445),(559,454903699236659205),(560,37782474043190564507598878),(561,46733271146501),(564,68724644716614),(565,29017392893580632616321044),(566,237710482584212542393103343636),(567,4990062091780815136696132941717512),(568,270245117720600596),(569,238718270792998917),(570,37783101318053064432107566),(571,32070140716716686750101462535933050910),(573,2535578529856593758007219196338201),(575,62129655373872),(581,68727060938860),(584,309519165517911399903743434783),(585,72846304040972138896236740),(587,53331616145476),(589,118211795820703),(594,19647369056666439204921348),(601,7382483003),(603,1044958823038181577),(606,70126220946838673564442760),(611,123709689569425),(616,309519165997400627436425879556),(617,60480052248614),(623,9335097462319832735945),(625,14351972260597132320786),(642,77380144848943670346965168),(646,990910679573102740),(648,8301967182756440096913),(650,1463717709329129476),(653,1294433),(654,247613700187344257582085865478),(655,8449599694789079015577),(657,4612077873380773568558),(660,118761685827734),(663,1013428127551529110),(683,711647910324084761),(687,76473634987712128990503090),(688,1139537163924217958),(693,441403896880578610),(712,16979533911),(714,8302025743298309906577),(738,1581108),(746,9335174029560744943764),(749,8302021239699487768724),(761,213861857525859),(766,508966136890007593),(769,10847144905045612494854),(772,486444289657118765),(773,633901773269419512416526049468),(774,968378385436033183),(776,864777999537676313),(779,1062977070777794724),(792,4612176961917619044372),(793,1139533865389334624),(795,77380587557302186171629781),(796,436895898602676297),(802,563005483926495240),(807,454914145604149284),(817,9076694405056497369223),(818,68727664648261),(819,1139547611097391305),(822,4169428067157662908461),(831,29139474259987),(847,121501739540500),(853,508963389318750249),(862,65289927214908070496624738),(863,8855513641600037798089),(867,633901772789227628772026916889),(869,6571810230749138735093132105924657),(875,688320654854710392780750913542),(879,614092012816013650552181563409),(880,119860794851527),(886,302088200883787143912926838834),(909,1040457421426327604),(912,563017030140862524),(934,8389353532),(941,963886881375723584),(950,4501505510174121058354),(951,8388993063),(960,4612194960922965811241),(963,8892393620049025999012),(965,138003206561942),(969,76473450452700903064961188),(972,382838957635182617),(973,499953440211329074),(974,3800484196624749502471),(979,213856219611140),(990,309521886043722883689045409836),(993,216055242866692),(994,1787951593732325385),(996,213858904293420),(997,222652312633348),(998,3318039),(999,224851335888900),(1001,161082346160172),(1002,3318025),(1003,1751951388109856789),(1004,68726255132717),(1005,1130531065322324030),(1006,68723839295520),(1007,633901768398830479986183807017),(1008,3252501),(1009,37782953708079925550268453),(1010,56629546967087),(1011,3186967),(1013,3252503),(1015,97926681115942210632744964),(1016,210467337800197694562903515161),(1017,722987208486467894123423760388),(1018,3219739),(1019,161085299392611),(1023,3318049),(1024,3350817),(1026,3219749),(1027,3252517),(1029,3350821),(1030,1153045214162165920),(1032,3252519),(1034,8449622216635707891860),(1035,1787960941393371154),(1036,216057927548972),(1037,217707194990636),(1038,9335137994716411928752),(1039,222105241501740),(1040,224854020571180),(1046,3350833),(1047,213861052039244),(1048,216060075294796),(1053,3350845),(1055,1071983720276877513),(1056,3726625153942532038681),(1058,1819489987478298665),(1059,3252549),(1060,83569393803297),(1061,3318085),(1063,3187015),(1065,3252551),(1066,3318087),(1068,222657145061452),(1069,1801487135586017298),(1070,217709342736460),(1071,218259904036963),(1072,224307217989731),(1073,222108194734179),(1074,1040455223410811033),(1075,37480722248663321169739820),(1077,3318097),(1078,3318109),(1079,3318111),(1080,574473095154568256077478568134),(1082,123709488275615),(1083,9335137992517052784785),(1085,3542180233402932363294),(1087,486444288650321940),(1088,454900949786730537),(1090,508967237811183693),(1091,138542827675701),(1092,18135842856281024290144260),(1093,18135842856281025699545094),(1100,8892362091552025682056),(1101,70125667467949770584432773),(1104,328798509677707281),(1110,562985691710398512),(1118,14942295063412919697424),(1132,1031448024424554697),(1157,20605244964928205628136988629046468628),(1168,1139543212379906212),(1170,51132458672198),(1171,574474001996506921287833665669),(1172,4021822604766240997454),(1173,3394583758416736583686),(1174,3320756245875954925612),(1175,1787975784867209222),(1176,50583239294995),(1177,50583239565331),(1178,2515258979331090100191407926362156),(1179,5132006769542635568363106381062297),(1187,269901457077455982749745725444),(1213,562985690569449504),(1216,279807697290302658488111005712),(1222,4990067043843388858165798813450438),(1224,84122438606985),(1225,98531513046213137300832328),(1226,110511187443849),(1228,238708374114467845),(1230,67077793439806),(1231,436884902144081945),(1233,436889297707253777),(1236,8389361724),(1240,60480052568134),(1241,12839366271999205343308),(1242,113260906021007),(1243,9335174030110970544343),(1244,9445854497302006997205),(1245,105563720179776),(1246,3763397025106856566790),(1247,454910297179234340),(1248,25389360857959355314749446),(1249,1002760449472315026431040233493),(1250,4295295000),(1255,8389509182),(1256,972895730502123655),(1257,77380144830940816776470673),(1258,2875675),(1259,3136288800739671924761),(1261,77380440019376194557911200),(1262,9445872508951536042172),(1263,175654130839355399),(1264,968380034703474847),(1265,3320765255823988736044),(1267,65289669037080275546341511),(1269,563012081197359145),(1272,62127776047141),(1273,1013428126947205273),(1274,1253416),(1275,9445872508950931939516),(1276,1824004580007124998),(1277,37783101318063511000530990),(1279,76473450493253093336817872),(1282,46733808001044),(1286,67623522172948),(1290,15905955972),(1291,117108257235078),(1292,562985691106394148),(1293,2292184663154737395378114083225632),(1294,8389492796),(1295,68725651284021),(1296,3136275284443231625238),(1297,8560320698775009566884),(1300,1121514519010648196),(1301,37783433377460240830177313),(1302,126457260597391),(1305,35737349390367),(1306,436884902009765913),(1307,19647000139804861551255560),(1310,309521885379608566890307633196),(1311,574474001664461023261922738312),(1313,30226466255621554296102916),(1314,22542538678277),(1315,9445854497301805596873),(1316,139103053717710),(1317,463926291520200745),(1321,56631627014151),(1322,68725651234869),(1323,70125667467947571225436293),(1324,454892702644117542),(1325,8389492828),(1326,33853944789817235360546820),(1327,70125667467950870096281735),(1328,4612194980714175078420),(1329,4612100396326712680473),(1330,508960090381426720),(1332,68727060865116),(1333,1153058409375523029),(1335,562985691106377760),(1337,62870046267194771252543621),(1338,549493036447866899),(1341,4169401049959085973529),(1342,360328107062009881),(1343,563017031214440493),(1344,508963389319077961),(1346,67626139820052),(1348,563003285440045109),(1349,2089338270595290063989420543066116),(1350,218254266122244),(1351,9187541525778134745284),(1354,414377898519330836),(1357,328785314934104084),(1359,454910296508121096),(1361,328801260268757017),(1363,2039860),(1368,1837521980522930254),(1370,33854018585804027250196524),(1371,73752444949314405024342149),(1372,81919790981188),(1374,88512363921416),(1376,954875284611965093),(1378,2039872),(1379,1769943792292634630),(1381,8560320698775009263749),(1382,382835108740366361),(1383,382835107532316680),(1384,105559626096665),(1386,7379206571978593189913),(1392,328785314934104086),(1394,972895731106521223),(1396,563000534983155732),(1399,1026853703946412052),(1400,3726571094801937383449),(1402,9224480056518695886995),(1406,116556621946973),(1408,1108004270019092630),(1409,563017031214342189),(1410,563003284903239712),(1411,76473450452711899523522708),(1412,8302025743848468701344),(1413,130299712094256),(1414,9002984003701568995476),(1418,328789163828887577),(1419,495452589698629654),(1420,508946894765105169),(1424,1040455223679312073),(1426,118761685827731),(1430,900799093062967305),(1431,1819489987679658030),(1432,60480052568102),(1434,4095641104608263618604),(1437,62129319985222),(1438,62129655570480),(1439,62129319755838),(1441,4612194960923569856553),(1442,9445818456959042101408),(1445,563012082606833700),(1449,9445818456958974992544),(1452,9445872513900143747260),(1458,8892371100950437871782),(1460,463918595878494230),(1461,495452589698654246),(1466,56631627399206),(1467,609131486839204220631637032985),(1468,508960089911697440),(1471,8781582534722819711121),(1476,1139534415213011092),(1479,59927746158624),(1483,1044962122512515238),(1484,11953940565911451246596),(1485,558497486722416716),(1486,35738154696735),(1487,32946549349750620708782124),(1488,9187564039927376838863),(1489,29140346839060),(1490,14647106647829904506884),(1493,9445818456959310561487),(1495,454896551270432809),(1497,4612194980714644938793),(1498,77380513806358535904559166),(1500,4169401060404647960601),(1501,14429642884),(1502,508942496047636512),(1503,3136320334185749331972),(1504,508960089106317320),(1505,21945393228),(1506,508960090381459488),(1507,508942494772486169),(1508,382843355748802580),(1509,31131979875570177766735876),(1516,4575067281746565644332),(1518,9445746390015396519996),(1519,12819202207),(1520,3172975101312455720964),(1521,360328106927661061),(1522,37480722248671019093557292),(1523,56631627382820),(1525,53332421550148),(1526,62129320009798),(1527,4501460462632102674469),(1528,382823562593116179),(1529,25692551701197325070286852),(1531,3099287203109908037636),(1532,4169419068205819101221),(1533,8187682863),(1534,116004651442244),(1535,118210855485512),(1537,3726625152843020312601),(1538,9445854497302610878665),(1541,14647097623035846582297),(1543,127008023158985),(1544,62129655570512),(1545,1013428127148531847),(1548,1040449725718405270),(1550,167681563672652),(1551,508967238280945737),(1552,7583948848),(1553,77380144848943668265959486),(1555,72846304000439192561197192),(1556,33853465129440271045066768),(1557,68726255427661),(1559,37480832969667857997201452),(1560,56631425687559),(1561,441397847553171506),(1562,33852284393686771224117264),(1563,486444287844851717),(1564,5192923329948073421049376833667134),(1565,132505782591689),(1566,37936372719621),(1567,981902929958609095),(1570,3099287204209620992004),(1572,2662705),(1574,382828510462550021),(1575,59380540940324),(1576,118211594469535),(1578,6913015887),(1579,18610672678221916912980718385530798089),(1580,138553499295951),(1581,59380540940356),(1582,55531578957860),(1583,96114104160348151795269662),(1584,9003002018100078477460),(1585,1787969185918369801),(1586,3579073716051450904620),(1587,118761685926041),(1590,119989577323913041765015622),(1591,9445872508951535780027),(1592,118761685434439),(1595,27179884620),(1596,26575904844),(1598,436895898267099168),(1599,1121517267924459668),(1600,5132046386949029094871831582154940),(1601,283744370790965256),(1603,98531217821736868141146180),(1604,8560329699925943435414),(1609,292768064733552672),(1610,68727060881470),(1614,118211661054084),(1616,56631426146377),(1618,1040449725718405317),(1620,13466573575556983988228),(1624,56631426162767),(1628,563017030878896181),(1629,1787946096174227460),(1630,33853944789819433645621292),(1632,74357830277398995616235721),(1633,66800826099900788803485832),(1634,9187451443338951557268),(1635,563012083211083824),(1636,905307647540011140),(1638,76473782561672966145056988),(1640,9445872513900143747292),(1646,508963389319012425),(1649,510088726582195969156782882950),(1652,4868293345967529398097962876371080),(1654,10671546500),(1655,9076770979996407218326),(1659,1842020078028251140),(1664,9445872506202488479932),(1669,9445818456958974894240),(1670,6107602964),(1676,9187469459386929922181),(1679,9445818456959310553289),(1686,8449581680390569533588),(1688,5132046386948807711423298992128176),(1689,9335065929974743187604),(1691,136903627808918),(1692,1121520016703504534),(1699,1108004270019068039),(1700,972895730904850567),(1703,9335137996365948010660),(1707,11953981098307493601284),(1710,70126220906298579530875015),(1714,35738154688537),(1715,454916893846347846),(1718,8449581680389965119635),(1719,563000534983155748),(1720,1067409743314067497),(1721,8781695141207319584934),(1724,508967236401635369),(1725,8892362086054467592393),(1730,1108005919353659542),(1731,77380587593335930254500013),(1732,131407076245681),(1734,1031441426146336915),(1737,9335137994716412084412),(1738,968378385436033174),(1739,851278742642139177),(1741,9335178535360133562461),(1748,591805464962424588981524570308),(1751,224307687694414),(1752,10847149439983603220486),(1754,79169199546393),(1756,901253294632539205489865859109),(1757,119859586490514),(1758,123709689569481),(1759,33852284393686771089858576),(1760,309521884936805635531355602950),(1761,65893504545896808691417230),(1762,563017029805056045),(1764,33853944789819433645621285),(1765,563000534513369133),(1766,123616465476733266517180420),(1771,1031442526463664276),(1775,27204004159657838140555282),(1776,26391030702085),(1779,9445854497301805670601),(1781,558508482644123696),(1783,463893304023654407),(1784,9335137996365679403184),(1787,292756517445337105),(1792,47833453633555),(1793,463918595274121235),(1802,508962289807368260),(1803,508962288800735305),(1806,1013398437112299536),(1808,62127776063527),(1809,1139534415213011140),(1811,307043285955912527111399260236),(1812,7969961801733610045575),(1814,8301750990182512992398),(1816,391854952915779628),(1818,1022438075987951764),(1826,8892402627796626940069),(1827,21762140573662811898560516),(1829,2140029502325107515398),(1830,508967237542551600),(1831,14497276051),(1833,454892702778335252),(1835,86863633391633),(1836,116551789518869),(1837,14161494171),(1838,14430150809),(1839,3542193746401240399948),(1841,7584186447),(1844,454899300049502253),(1847,27203967239142594794635270),(1848,8449599694788474642580),(1849,990909029500002437),(1851,3726656680787848798228),(1855,454892702644117512),(1857,436899746758729745),(1859,382835107062530056),(1860,29017540449518823783596048),(1861,37783101318059662709833774),(1864,35737349382169),(1866,1139534415213011077),(1867,55531914371117),(1868,1842007985816510510),(1869,31131795439656287464644612),(1871,436890946504802308),(1872,436884902143983641),(1873,179771359150084),(1874,3800484189480675614761),(1875,68726725238869),(1876,328789163828871193),(1880,4612194981816908029993),(1881,162179173105668),(1884,508963389520404553),(1885,382843355748802585),(1888,454910297112125460),(1890,68723436593188),(1891,802210535703367721661031981077),(1892,109955995140148),(1894,3726625148993857298457),(1895,8302025743299115614368),(1896,563005484866117705),(1898,454899299512557576),(1899,62129655373895),(1900,454917444138770437),(1902,1040429382202810518),(1903,436891499951816712),(1904,7382507579),(1909,360328106927792153),(1910,283753167957860360),(1911,508942496182009897),(1912,8389492827),(1913,68726724976693),(1917,508942496182009901),(1918,292763115857453076),(1919,62129789599789),(1921,490917101146767368),(1922,35737282355232),(1923,4575224926977527496773),(1924,563017031214809165),(1925,222105711403052),(1926,508946893221715985),(1927,123314603001751481291939888),(1929,67627347927078),(1930,4575080794195117850668),(1931,56631426015279),(1932,508950742452011053),(1933,436884902143926289),(1937,391835709247488007),(1938,68725651497020),(1939,37480722248671019093499948),(1941,68725584339004),(1942,47834259382294),(1945,1783487578738401321),(1946,1567320846489067599),(1947,283753167957860388),(1949,9335137994714801275044),(1950,247613700556333164107648778244),(1952,1035923583082487951),(1953,633901773564567414845756317716),(1957,10847149441632870662150),(1958,37480242588286357860892692),(1960,1157564208629153856),(1963,4575080794195117850661),(1964,123705863905296),(1965,508963388110798895),(1966,88859811093664354722414601),(1969,67077793103919),(1971,83568588398613),(1974,1819522976518250549),(1977,67074571862063),(1978,539807146797449369332682391687),(1979,62129655119919),(1980,67077793480751),(1982,8993669139),(1984,114912320364612),(1985,139103322218702),(1986,3726683693039764267029),(1987,62129655259183),(1989,574473699433001609407595872390),(1990,192965498683396),(1992,1112516666678870180),(1993,37782363340203724858834988),(1995,158473856150211718618959511568),(1996,463918596079820822),(2003,328780366661976081),(2006,30225285519868054475153412),(2009,72846340961457692071944342),(2010,141304224751712),(2013,4169401049959085973511),(2016,436871705521192977),(2017,14905478154053499658272),(2018,3210116314930593546246),(2020,328789163828887559),(2023,14905230449475850674213),(2027,9335137999114390503520),(2028,2028451434957481429006789376000004),(2030,1835095),(2031,1157561459784024217),(2039,70126147164368727669645445),(2044,238713322386694149),(2045,3578997148809330630676),(2047,20605326119331164229889256190248321065),(2050,1253428),(2052,328798508603834385),(2054,508967237945114662),(2060,158880638222340),(2062,8449568166842304110745),(2063,981899631423725713),(2068,30527775292244086690578438),(2069,8302025743848468381841),(2070,97926681115946059326627910),(2071,1040442025512673415),(2072,136895707488281),(2074,136904230830144),(2077,88859811116179601865359365),(2079,7637807818416556523665),(2080,1040457422299799716),(2082,1842001386330562566),(2085,139103322218580),(2086,3800421132488487018521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d9c4648fa7115d 0x25c0c981b3036e 0x24e447d893f061e 0x14fc49b81d8812f) (w 0x23244578e1d13e6 0x2444114807300e2 0x1d2449f8939012e 0x23ec27988f50302)) (q (w 0x85c119889a812f 0x113c1ff87271b2a 0x14a4295800f1b7a 0x304c2978e4f1b0a) (w 0x1d240a080970a76 0x11dc47d8181127e 0x9ec21584f311ea 0xdf41c1827304ee))) (q (q (w 0x25e1ba826f0476 0x3a0b3c6bf107d 0x4e5928013048a 0x193a0b5c1c511e5) (w 0x72c781418183a2 0x1a3432e8612831b 0x20ec44941a78796 0x7b2116c68706b6)) (q (w 0x2a3c662802f04ca 0x8be38b87191f22 0x32e4118c45d0d09 0x8aa119c3530eee) (w 0xc844fd424580be 0x9ce3c686a084df 0x3b1477981d10461 0x2efc4204231847a)))) (q (q (q (w 0x186c135803484f7 0x20c474403583d2 0x244450f830083d3 0x1c1459d426b922e) (w 0x35bc17684391316 0x16cc350861b0392 0x1cdc27985f90106 0x115c336886685bf)) (q (w 0x3b843828b3d06fa 0xa9c77789a91af2 0x25bc49e86a70c52 0xb7e2fc82df12da) (w 0xb7c47480830041 0x23cc2bf826b0afe 0x11241f1865d0826 0x1cdc39180351ce2))) (q (q (w 0x19341fe8a17001e 0xf3c21b843f0cc2 0x13946c68995203a 0xbf2010c3170a9e) (w 0x840f581e304e6 0x285c0078e71006a 0x1c9c39b844907fa 0x10fc32e84370e46)) (q (w 0xf3c6c689950a9e 0x40c44382c28043 0x140c2d181610326 0x15402b87270e32) (w 0x10fc32684e50822 0x26542a783cf086e 0x139c010844f200a 0x3fc4be40359b1a))))) (q (q (q (q (w 0x203444383a1033a 0xdd45ef8ce90f6e 0x104402a830b02ba 0x24f20aec39301de) (w 0xc2c18b8bdf1376 0x57427287270e32 0x1034339869b0d2e 0x401401880351ce2)) (q (w 0x113c208805700aa 0x198432e864d0042 0x1cdc80e843f086e 0x1c9c38c854f079e) (w 0x265427284e70e46 0x11942d340219b1a 0x139c0108dbd0063 0x1c143558888806b))) (q (q (w 0xbcc17781cb039e 0x57614c8f5a80af 0x407a0f1c5ab1d15 0xaa44f188a708a2) (w 0x5740f186d50b56 0xd3c1ab88e90b62 0x237c478849500ae 0xdc47a88eb11de)) (q (w 0x3c077865d0c9a 0xd47398e7105c6 0x139c0108dbd09ca 0x1cdc1a140359b1a) (w 0x139c391854f079e 0xde0108d8d132a 0x1c8c21d84df0dc1 0x119c083826680af)))) (q (q (q (w 0x1c7c39b844f1492 0x25445a410789ce 0x20c2b0891712de 0x12ec27288f3012b) (w 0x198432e864d020e 0x153c1e7803500ae 0x139c0108495132a 0xc201ac0371b1a)) (q (w 0x98447988e90106 0xdc01a83890212 0x139c27280211b7a 0x135404a8c588043) (w 0x1b5201ac49508ca 0x12bc154815d03c6 0x237c47888a70b62 0x23d4574834f11de))) (q (q (w 0xff452488e911d6 0xd62bf8035086e 0x23642ce8dbd1ee9 0x3c03e851f079e) (w 0x153c0108ab71b1a 0x12ec4f340378e6e 0x6bc2da88dc80af 0x10dc0298cc2812b)) (q (w 0x23c40ae8f9680a7 0xd3c1ab88ef11be 0x292083cae906a6 0x16d4083890d0256) (w 0x125401885d70aee 0x23a4475809500a6 0xd405c80571492 0x15fc07781470a9e)))))) (q (q (q (q (q (w 0x19346ae403180fa 0x153c09989d0806b 0x34b41b5831b0062 0x3c01b807d006a) (w 0x1cdc2a78ab71b1a 0xc61e780210a3e 0xc6018831f11e5 0x67201bccc9087d)) (q (w 0x23ac2eb819304c6 0x10ec2bb840100a7 0x15fc03e844f006a 0x132428f8465092a) (w 0x197401b84b9099a 0xc46c68737156e 0x3c1e7854f0042 0x36342a78021156e))) (q (q (w 0x3a0c45340218e6e 0x132426688eb1182 0x841e78435092a 0xdba018c57f0cba) (w 0x15d469680e10e8e 0x410414085a709ce 0x145c0418c590822 0xd62e680310e6e)) (q (w 0xbc4748e4f0219 0xf3c38c8f911a5a 0x7b201bc65d0042 0x36142d38315066a) (w 0x19cc30b802f07f2 0x238c2e6857f14b6 0x19746eb80ef07be 0x35ec52488f50042)))) (q (q (q (w 0xdc47483ff079e 0x18ca01ac031006a 0xd447540378b3e 0x62c308815880af) (w 0x1be43da807d8bbe 0x23411a848f091a 0xfe40f680df089e 0x9413280ef021a)) (q (w 0x1c647c886131a5a 0x841e787370e2e 0x167446c84c90cba 0xb1a04ac89900b6) (w 0x8c04840a58f6a 0x17ac21381bf1a5a 0x197401083cf014a 0x2963da88990992))) (q (q (w 0x7b205cc5f51981 0x17aa070ce45046e 0x23403e8107957a 0x1be203ec05b0992) (w 0x32a061c5eb0186 0x24406186eb0bbe 0x38430b8a1500fa 0x35b406f80dd01de)) (q (w 0x13246d48021001e 0x123c05283cf0cba 0x167404a80b90822 0xc402b889911b2) (w 0x8c2138d2c80fb 0x2322048c3cf0112 0x3bc24980a507be 0x1f46b6844f11b6))))) (q (q (q (q (w 0x23642ce8091001e 0xf3c01b80571132 0x15e01a865d0042 0x15c03ec0b711d5) (w 0x29ac4794035806a 0xbc21f86170dd2 0x375c32e83cf0046 0xbc51488f2805f)) (q (w 0x23ca017c0351bae 0x8bc6024035806a 0x19741e7831d0f5e 0x1a2c3d186f080af) (w 0x10b4246805718b2 0xd40058f8b0822 0x19741e78031005e 0x69c44c85a6805f))) (q (q (w 0x2c1c218872300fe 0x2420b80591a5a 0x841e78737005e 0x3fbc08640098cba) (w 0x142c286872309d2 0x841e787370012 0x12e452f40098cba 0x1024007402f889e)) (q (w 0x132018c3cf0012 0xdc2017c02f0986 0xc201ac3e50e46 0x2401a83cf005e) (w 0x1254029402f8cba 0x15dc2bf88d9089a 0x351c2fa804d099a 0x197401a800f0e2e)))) (q (q (q (w 0xf3c00484030812 0x22da018c02f09ce 0x64c0c58e57033a 0x236401088c102b2) (w 0x100c266857701de 0x16c2738d2d009a 0xc421d80470092 0x197401a802f001e)) (q (w 0xc61e780090812 0x34b401882f91445 0x1974004802f09ce 0x2429a83248013) (w 0xbe004854711d6 0x26004854711d5 0x3a018c0550cc5 0xd66eb83ad020a))) (q (q (w 0x11e10e8e9b05e1 0x13605480231985 0x3192029c03d0f9d 0x162c2c182510fba) (w 0x32e40d28f73074a 0x1563ac83531352 0x392a02bc7051f09 0xd2c17f4059808a)) (q (w 0x278c7c98f248123 0x29650e867d012b 0x6e205cc53f18cd 0xf02061c0fb0c62) (w 0x184c30a83b30392 0x214464340cb81f6 0xc847108f1281bb 0x128420e40e18d4e))))))) (q (q (q (q (q (q (w 0x324c1d04109876a 0x4ae3a4829e821b 0x4ce2e085c9088d 0x206437e88511325) (w 0x3c4a0cec4b30f42 0x347a0d3cbfb04e2 0x1acc4e741af8f52 0x78e785881f037f)) (q (w 0x137401e80fd1d45 0x42427f8bc1190e 0x42625483b50c72 0x290a0f5c92f1255) (w 0x13e427d845301f2 0x8be55c82fc83db 0x14ec33087410445 0x8de3538a1a846b))) (q (q (w 0xd647c38e6304b1 0x94633a875914fe 0x372130c3e3153d 0x3f418140dd9062) (w 0x98e12b860881fb 0xeac42885cf190d 0x16dc2c38c2f1062 0x120423e841c84cb)) (q (w 0x9ae2d089f684cf 0x2332139c56f0b95 0x5c2140ce591ece 0x113406f810f009a) (w 0x1240ba8e2c809b 0x12606682fb001a 0x336293815b0a61 0x37e7fc87cb0291)))) (q (q (q (w 0x3c24770837d1c61 0x1d6453f86a7192a 0x21746148c6c821f 0x5c61ce8f0a82b7) (w 0x50c107838f1b29 0x83e353900c8287 0x237a14fc3590f79 0x5402942a9861e)) (q (w 0x23d200ac423083a 0x10c5f0405395fa 0x37e6f780de8587 0xb1e35385cf1af1) (w 0xb7e36984a701d5 0x1de093800300ed 0x12ca171cc3b086d 0x1c1474b42fb865a))) (q (q (w 0xc067ab8f1505e2 0xe941bc829d1041 0xc0e7828e990742 0x3d8a185c4851569) (w 0x115c0a8431b812e 0x1e847508e91063b 0x9dc14d8f871c42 0xcd624080451c96)) (q (w 0x8aa19dc45710cd 0x19ec60843439eba 0x29e0538f4086b3 0x23aa134c2691181) (w 0x35e419a436b9092 0x6ac59f820f1dc2 0x132c47888e50d4e 0x11d20d5c495099e))))) (q (q (q (q (w 0x2cf4770837d072e 0x4447786a7192a 0xa9c610825111da 0x946473830f11be) (w 0xe641bc8dc91d51 0x16342ca846111ca 0x26a47958f730afe 0x1d646da8177143a)) (q (w 0x110c2e543358a2e 0x1acc358829f197a 0xe5c0f187a110de 0x5dc19a834d06aa) (w 0x205a0f1c5170eb2 0x343440d870901e6 0x1e8423086b309b6 0xa7e3ac834d072e))) (q (q (w 0x21ec2ca8ca111c9 0xa7c4d48f2b0afe 0x78c2f88c2b073a 0x145c3ac8db502ee) (w 0x14ec329887082ef 0x11ec4728bff0b2a 0x5dc477801111da 0x239c12888f1099e)) (q (w 0xc3c46f851710ea 0x40146da836b1092 0xfec35b8b7e82ef 0xe1c1f8813b089e) (w 0x78e267902f0a8e 0x148c3d082791629 0x170c16083970736 0x78c47280730c8a)))) (q (q (q (w 0x36d4424819311e2 0x237c1b58075038a 0x23bc00888ed061e 0x2a9c479817711d2) (w 0x9a0f1c759200a 0x4447681e3051a 0x23a418788df11de 0x199462d402782ee)) (q (w 0x148c16041e38d02 0x1d643d086b30d62 0xdf41bc8e3084a3 0x1d641ce81e304a2) (w 0x56c1cb874c851b 0xfa423485c304a2 0xa34476800911ca 0x1d4013810f11e2))) (q (q (w 0x21240bb88e9038a 0x401455388f30342 0x3654053818e8013 0x19bc0b940278282) (w 0x21dc1c885950e3a 0x21d41a38aa7061e 0x29e16d8bdf0246 0x113c054804d0315)) (q (w 0x48c05385a10b32 0x9c5ef88750282 0x31a026c2db061e 0x62c12e8dbb001a) (w 0x36054852f0092 0x1e5c47887571339 0x113c2d0869d10ee 0x1342fb855f001a)))))) (q (q (q (q (q (w 0xe341b6824b0356 0x9c1ba838f17be 0xc3c0c982db0c3e 0x5043a483471b6a) (w 0xdac00488f501ca 0x9e8028aa711e6 0x16543cb86710fb5 0x1262d0869d10ee)) (q (w 0x19c403982611911 0x237c43b859511ca 0x32026c8ed01ca 0x1342cc844f097e) (w 0x2f7c1c683050092 0x21d4473814106ea 0x2b54478400d81ca 0x7d47c188770b2a))) (q (q (w 0xdb40068d950a22 0x9c47780111dba 0x23d41a380e50282 0x64c16d8db50012) (w 0x23cc1b5830f11be 0x40144609005154e 0x3668685ca8013 0x26802800904d1)) (q (w 0x9e264865d13fd 0x1e5a024c7a904d5 0x11742eb404d8626 0x31e4a383aa814f) (w 0x1ccc0778a490a25 0x5de33488de82e7 0xb3a0c5c3b90d8d 0x158421e41ab8a86)))) (q (q (q (w 0x23e217808e84a3 0x40aa12ec7330505 0x2dc6984261836e 0x69e13a81a684d7) (w 0x3fa0cfc6af033d 0x95c11640ff86a6 0x9d63ac8f72845b 0x1b2a0ecc74903b1)) (q (w 0x3e421942838cf6 0xa7e2f8879c851b 0x237a094c1290485 0x197c46f42bf857e) (w 0xb3e32a88de8583 0x237a182c65911bd 0xb2446f430f862a 0xad615a88de8593))) (q (q (w 0x237a046c08d11bd 0x82c46f407f80fe 0x7860f088de8417 0x237a0f2c1e511bd) (w 0x8e446f40898112 0x85e10c82168473 0x19c2166c2190599 0x86433743138432)) (q (w 0xcd610c866a862b 0xca2049c2190125 0x1b1436f42198432 0xd5c0c68a1c8653) (w 0x1d1c105864286df 0x89c3ec8dbe86e3 0x1cdc30d43878456 0xe361d4809a8713))))) (q (q (q (q (w 0x3dc0aa801705e1 0x82c1678238871f 0x3f62164c2c90473 0x11641e243918e0e) (w 0x12f21d6c4fd0757 0xec74343c18992 0xf9c06343cb94a6 0x1d7c2e48f4c818f)) (q (w 0x24c43e543db8dfe 0x16dc55843df93f2 0x278a1f8c5d707cb 0x162c2db85cf0642) (w 0x1ac44d843fb8eb2 0xafc15a824887fb 0x100629e8ba0856b 0x40b2201c84d0fdd))) (q (q (w 0x1f3c42e884d0932 0x1026034806118c6 0xc8a1c4ce350711 0xd3c00080f71116) (w 0xfbc0418250881b 0x104647a82518a2e 0x1a9c64a8f090921 0xd4477d44178eb2)) (q (w 0x1224056827c884f 0x20fc32685f50d7e 0xb62056c3ff0e8a 0x55416a8e9b0082) (w 0x1cc0e88e530312 0x10c0aa418995e2 0xd4c121403d807a 0x3ec6eb895c84fb)))) (q (q (q (w 0x79456542d981de 0x28fa0f2c0d10bea 0x2c32215c30507fe 0x114c614442d87b2) (w 0x10ce0c98bbc8863 0xa64663827914b1 0xbfe1a782fe84f3 0x10d610580d1172d)) (q (w 0x22220dfc37d037d 0x318a21bc00501e2 0x73c11544399c06 0x3c5c496443b80ce) (w 0x17c459a87a11362 0x75c302443d8eb2 0x121c28241d78d06 0x7444df87de8893))) (q (q (w 0x11262248530889b 0x184c6a78df11581 0x334419e871d056a 0xb04398868b13ba) (w 0x361c16686f68583 0x17449d42cd8d86 0xd241d98eba867b 0x119607d89dd1e86)) (q (w 0x119e26286950ded 0x7860f0868f0f0d 0x11d625287cb1f85 0x5223bc7050fe5) (w 0x3c6207ac0f509ee 0x201c447447b849e 0x15a42b5448783b6 0xa8c03484a48913)))))))) (q (q (q (q (q (q (q (w 0xe841d2815902a6 0x318c0ab42a3832e 0x3c407b881b094a 0xa8c1bb837b0672) (w 0x121c11942a3832e 0xbfc65e80fe8467 0xa7c1f98db08673 0xefc70a43778be2)) (q (w 0x11fc01586d486f7 0x1c94117402b9d4e 0xd9c30b86150766 0xfe1dc803e845f) (w 0xd4c0cb82a30741 0x121e0fd8fc88547 0x2c617880b109fd 0x2f82246c3ed1f75))) (q (q (w 0xa1c10b44919862 0xd3c3ae87208927 0x2a3452a881a894b 0x11fc25844af9266) (w 0x1a246548bea88ff 0x1b3c24e825717ca 0x7c2258c6d31c9a 0x7c60cc8b790b72)) (q (w 0x126421084831af1 0x162c5e2448380e6 0x19d476b80988973 0x14424944bb84f2) (w 0xd540048bbc80a3 0x241d144938f02 0xf1427e44bf9686 0x1dd42c68cbc8983)))) (q (q (q (w 0x18c73744c38eee 0x16e4582818489ab 0x26640cc85af15c2 0x101a0c2c19900e6) (w 0x1bc62b413f827e 0x1f2c5978888880f 0x56408e811900d2 0x11d226fc42902a6)) (q (w 0x1a421481530232 0x4660a98159023a 0x175a23acc63083d 0xd7c77944e79736) (w 0x1cdc21644e9847a 0x1cc51b8a9a885b 0x9dc5e589bc89d7 0xe8c6f0832d04a6))) (q (q (w 0xa9c5de8b151d52 0x76c33f44ed9536 0x18423d8c6304f6 0x6ec63c880b051a) (w 0x3ec5bc83f102b2 0xfc62db85bb0952 0x201c63181d30cfd 0xa342db8c7904f6)) (q (w 0x106c5f941d380c2 0x2a3406987f284f7 0x16ec0e981ba8837 0x3ec0ac8c7d0a2e) (w 0x74c4fa88c083a7 0x230a0e9c8e511ce 0x27d41b544ef8282 0x13c60e989c50b9a))))) (q (q (q (q (w 0x74c278830f15a1 0x13e407a84fc83a7 0xf9c0358bbf088e 0x2fac20e842308a2) (w 0x184c01983b307ba 0x16b45f2406b8c2a 0x18ac10f8423076a 0x19cc03585ef19ba)) (q (w 0x1a9c7268c1f1dfe 0x1ae25485f9091a 0x87e3ac84a904dd 0x2514043831707ad) (w 0x296c54485b7043e 0x3c5210fc589094a 0x1cc4035426f85f6 0x87c47a406b8ed6))) (q (q (w 0x1d2c18a88ef00d6 0x1ae0e988e511e2 0x23bc4728ea511d9 0x11ba035c1d300d6) (w 0x1fe403181a9054e 0x389c41781eb0d4a 0x175c08485ad18f2 0x17d42fc861f0b6e)) (q (w 0x288446141098952 0x242a0d4c1170282 0x2ac42c0858701ea 0x17f46bc86ad0212) (w 0x4c42fc84a90b76 0x3d456884ea81eb 0x1d14471821f054e 0x6a463840f58a2e)))) (q (q (q (w 0x158c46085bb14f6 0x17343a580f5062e 0x1132035c1d300d6 0x3b447688c11fbe) (w 0x1d2c10f88f500d6 0x239447881d30b9a 0x17441818ab080d7 0x174c04e40ed8b6e)) (q (w 0x108204ec5ad0942 0x2ff207ac41d09aa 0xf8c1f680cd1cde 0x24cc2d6809d01ea) (w 0x89a066c0ed0b6e 0x2202031c06303f6 0x16241dc826504c6 0x119446040f58b02))) (q (q (w 0x3b447187ab062e 0x15fc02980f511da 0x1ac362851703a6 0x111c04e801481eb) (w 0x2fac27f83dd08a2 0x111449083b30066 0x1cc43a480cd11de 0x23d447688c10d16)) (q (w 0x6044998a890522 0x74c07a806b0b6e 0x23b43c988e28067 0xecc0e4834911ea) (w 0x13fc54a82bd010e 0x16dc01981031ece 0x1ac36280f50302 0x3932019c8e503a6)))))) (q (q (q (q (q (w 0xd7a035c6af0532 0x3bcc1a78baf0b6e 0x160c2c5823d05a6 0x27609a84ee810f) (w 0x2c02066c1c311e5 0x1a2c06540f587f2 0x3202081c5f50c92 0x85447941098ca6)) (q (w 0x97c5e58a588263 0x3d20c0c2a7015e 0x14dc63f8d19063e 0x239c2bf874109ca) (w 0xb1c47841a991e6 0x3d20f5c131019a 0x139429b8c7f1a32 0x230207ac8e70e82))) (q (q (w 0x239418f8f671ff6 0x6a427980530cce 0x14e06688f303d6 0x35e20d4c4890b25) (w 0x8ca0f5c5e3092a 0xdfc64a42338776 0x119a131c8d71186 0x1d9412486c30576)) (q (w 0x12466683cd059a 0x10042278691098a 0xae43d2872b0016 0x9962bf839311e2) (w 0x1e942bf86a703d5 0x99400588ef0a7a 0x2bba0f5c8eb11ea 0x4aa132c353058a)))) (q (q (q (w 0x325435388dd06ea 0x14f413288f11aca 0x230400588ef06a6 0x70c4758f6703d6) (w 0xc7c029857f01ea 0x5a45d5844e80a7 0x23ca0f5c7a9060e 0x11c2029cac500a6)) (q (w 0xfb4120426586ae 0x14c479424187ce 0xa4600f83c680a7 0xf1c14880f705e1) (w 0xae61dd8be28523 0x10fc0128b0b0c2d 0x1254369402587a6 0x9629e8661004a))) (q (q (w 0xb2a100c34f0401 0x30d411442bb8716 0x1c1c2398a5c858f 0x3ec27d84ff0ee6) (w 0x3652165c0fb150a 0x28b4628872700a2 0x14ec29781bc80a3 0x37c461f826a859b)) (q (w 0x9ae29d87a902d2 0x249a0e0c1c110e1 0x1440c7430387fe 0x36140d98dc3062b) (w 0x14fc7278749026a 0x29921afc1df145a 0xb7a1dac8c12062 0x23921ddc1a5054e))))) (q (q (q (q (w 0x50418a43b5876a 0x7e40d38228862b 0x61c1da88f0879b 0x24ac3818c30830f) (w 0x7ec31743b589f6 0x13fc495841507af 0x14c0c343dd8932 0x1d04073418791e6)) (q (w 0xed2073c4e50952 0x24ec4a181550b6e 0x2c0ac81a50632 0x39c47380fb00e6) (w 0x14c06688c111e2 0x39e472818711e6 0x38a1dac8751209 0x287c4a240e3943e))) (q (q (w 0x34cc74a8a2887f3 0x2ba2200c4e511d6 0x2eec21680ef051e 0x100447a8d370632) (w 0x23cc073818700a6 0x23d407183f88803 0x1d5447582230f66 0x1d040298401066a)) (q (w 0x2c06680e7030e 0x35e2071c8f30e5e 0x40d44bc86a707ba 0x2c4bb895d07aa) (w 0x35e424a810687ab 0x85435387a500e6 0x23cc02e88e31cb2 0x33407183d511e2)))) (q (q (q (w 0x23cc029818701ce 0xd4c72c8ae881cf 0x298c47141079276 0x39c47a8319020e) (w 0x230407188f300a6 0x38e479831f11ca 0x295a073ca1f11e9 0xf4c01283410996)) (q (w 0x23ca012c6610a82 0x1a9c0954107958a 0x4ae35387a106ea 0x1af20c3c6a70775) (w 0xe8c1ba86a70dfa 0x2741b5812b054e 0x8542dd81871186 0x33447885cd0a82))) (q (q (w 0x4ae08388f301c6 0x1d042a08fb5148d 0x19c36b418781ce 0x292c0c08bc7003a) (w 0x7ec40c87e90cfe 0x2bc12f8a5903f2 0x2c47788ed03a2 0x4ac0c382a70a2e)) (q (w 0x23cc07180cd020e 0x304c64e418180a6 0x236c5dd82631a72 0x1a9c1c98235004a) (w 0x39da012c00b11aa 0x7e40fd881b125e 0x234c057825f14b2 0x234405b88cd004a))))))) (q (q (q (q (q (q (w 0x14c153818111aa 0x38c06681070016 0xc7c478812b11e6 0x7bc476402591e6) (w 0x14dc4db80e6815f 0x39647fd40e38cb6 0x2394071812b8386 0x38c16288ea81c7)) (q (w 0x50428d40e39182 0x23cc29b87411602 0x61e6f787ca8303 0x23cc08381810255) (w 0x2544059894a8257 0x940e180e30256 0x41c0c0805311e6 0x23ac2cf80f48167))) (q (q (w 0x241a07ac8f309e6 0x25d2095c97710ea 0x3d40734181876a 0x2ce059810700a6) (w 0x23940e180e3015d 0x14c47980250166 0x39a059c8c1020e 0x2cc02981070cce)) (q (w 0x23cc18f88f3004a 0x82c068863e804b 0x24a43ba40538bea 0x8ca059c7591352) (w 0x2f2476682f304aa 0x3eca071c35301fe 0x6427e40e78416 0x3ec567815319ee)))) (q (q (q (w 0x298c2c6844709b2 0x33c2478a728033 0x3d60128324819f 0x3ffc59e41ef91d6) (w 0x85615386a70b7a 0x36f4119c4330bd9 0x1e946f3859f04ba 0x23cc2a987430386)) (q (w 0x131c119423583de 0xcd430586370692 0x40243a188a70446 0x3bc2a4904b0f4a) (w 0x239447888e30baa 0x35c468042238016 0x8d4523834911da 0xc7c46082230e86))) (q (q (w 0x4f43d285490386 0x9447488f5085e 0x238c479800b11de 0x70e0f788f102da) (w 0x88e2e185bd0165 0x238c1a984f30b9a 0x7bc0b6802511d2 0x99444441ef8386)) (q (w 0x2304140843b1e46 0x7bc64a837d063e 0x70c1a980cd054e 0x23c4477816d11c6) (w 0x23cc005802511d2 0x5b63af88588017 0x1fe044807f001d 0x16b458182411115))))) (q (q (q (q (w 0xfb4254815d0eb2 0x9601288e88113 0x23aa0e1c5491689 0x1e8c3a1865b1372) (w 0x16cc476800b11e6 0x19fc06f41ef804a 0x3340f781d101bf 0x23aa0f7c1070262)) (q (w 0x1e8c0f781930386 0x942d988f30016 0x7be13a888a8387 0x23d4111c3530445) (w 0x41c2d984f30386 0x3f120e1c8e7004a 0x3e648268f230236 0x940e180fb0262))) (q (q (w 0x1ebc4ed40cd819a 0x64472819311d6 0x33407a800b11e6 0xd4c57485850afe) (w 0x10bc08385c301f6 0xc7c46080250386 0x1143f7400b91e6 0x160c73188588033)) (q (w 0x29a433a881f0b16 0x11a463b4025869e 0x3d6127820c819b 0x554210803d024d) (w 0xbbc16a8c630b66 0x41e3f585bb0952 0x68c098c2ad1e1d 0x3c46318edf1782)))) (q (q (q (w 0x16b42db8859020e 0x207c41087c91046 0xab436a41079036 0x321c5f086011346) (w 0x1f0c42888250952 0x83618789488387 0xd92119c00b04a2 0x3c4176801b0386)) (q (w 0x15b4271423585de 0x76c40185f30e12 0xab42b68c1c84ab 0x18042ff86d50e12) (w 0x108402189a3076e 0x16ec11a80611782 0xbbc00d80f104aa 0x1d84169879905da))) (q (q (w 0x16dc2d984a9020e 0xd9444284468087 0x3c4176801b0f9e 0x1804793423585de) (w 0xbb411a80611782 0x16b42db87010eb2 0x10c3578321183e 0x1d1c02940438952)) (q (w 0x24f2029c8ef11da 0x19e4302425d861e 0x27c4176870500a6 0x12a40218eff0d4a) (w 0xfdc42788028087 0x139c034892503b6 0x97e254815914ca 0x7e034801f1781)))))) (q (q (q (q (q (w 0x209c0d18131190d 0x202c403825f109e 0x9540ed80051006 0x104c12e81d309e6) (w 0x7c35686af0952 0x20b442b413185e2 0x359c36a83f7055a 0xfc47d384e70cee)) (q (w 0x95635686af0952 0x5545e080d917dd 0xab45fc8c8684bb 0x216442e882b10a6) (w 0x9740a680db1c2e 0x12a40e182550346 0x7c35686af0b76 0xf421040db85e2))) (q (q (w 0x36c098414d80c2 0x1d8419783310b5a 0x10c23d82331e2a 0x36e35784a9029a) (w 0x16b42d98a3d190d 0x1d641a7820110a6 0x11ec35786ad01b6 0x321a06dc4a90086)) (q (w 0x76c22d8803109e 0x180406e413197ca 0xbc400f8131110a 0xc842d685b70e02) (w 0x12a423d82331e2a 0x26a00fc2fb183e 0x3763ac89cf0642 0x16ec06d82fb003e)))) (q (q (q (w 0x7e254804308f6 0x318c36a88270559 0x139c76f845d00de 0x1b5206dc4a914ca) (w 0x20ac38482ad0bf6 0x2f041db885901aa 0x36c0a781a300a6 0x8cc78a87610b5a)) (q (w 0x3c407d84a908f6 0x1a94021801f05ce 0x278a06ac6ad0d5e 0x80463185ad068a) (w 0x1ab406a8759069e 0x12a4021847b0d5e 0x321a00fc01f01e2 0x16dc63b884f08b6))) (q (q (w 0x8cc1ad88351072 0xbec06e84a908f6 0x10c23d801f183e 0x7e47884a90b76) (w 0x16dc42a8459190d 0x2ee42d980a301d6 0x7c47881a50952 0xfb40308420803f)) (q (w 0x16dc2d682348087 0x3bfc070810705a6 0x28e25480430d4e 0xbec78a809b1929) (w 0x16ec0708eff0146 0x28e47884a90d4e 0x2ee460f845d01d5 0x28c47881a50d4e))))) (q (q (q (q (w 0x32ec0ab401f803e 0x3dc078881b18c6 0x464213834b0536 0x28e1bf8b9d1466) (w 0x105a00fc01f11d5 0x7c46040d58426 0x36e2548b76803f 0x3760a082b318a1)) (q (w 0x41e005803311cd 0xf8c3a580dd11b9 0x2c20985bb14f6 0x23d4005825111d2) (w 0x103410140dd803e 0x12042d684bb13c6 0x1d644f5821f068a 0x2f042548a7b01ba))) (q (q (w 0x23c400f806b00e6 0xb4c17d8bae80d7 0x116c2d689e317ca 0x2f043538c1f1dfe) (w 0xf9c03984a902ba 0xcb404440dd94f6 0x15464a83590136 0x12a44f5815d14f6)) (q (w 0x7c03580dd030a 0x222a00fc8eb11e2 0x89a035cb150082 0xbac42587cb0032) (w 0x6652a8777103e 0x22614c8eed1ec5 0x6b424183530149 0xbfc0bd88190ff6)))) (q (q (q (w 0xd1458180fb1442 0x29603987590112 0x90472f847d14f9 0x3ec07880190ace) (w 0x1d640398ff91536 0x7e00f88c081bb 0x56643801510ad 0x23d2098c5611315)) (q (w 0x49c15b415d83d2 0x40640d641858006 0x84e5c488f48387 0x28c202421f81de) (w 0x2f842058f7c8467 0x46403080690256 0x3a54077815902a6 0x59411985cd1712))) (q (q (w 0x238c27985cd0e92 0x17447a4165861e 0x2eec677423391c6 0x3a541d9841d07c6) (w 0x17343a484051c46 0x65c00f853309e6 0x10142cf8ece846b 0x8cc0cb8235092a)) (q (w 0x64c00f84f30b9a 0x9ea0b2c01f02ca 0x238a11ac4990946 0x21b40d44251861e) (w 0x76c40188090be6 0x24cc27e8ec108b2 0x2f8416a867f09ba 0x6a607d82b9029a))))))))) (q (q (q (q (q (q (q (q (w 0x6a403080690469 0x54c0ac81190852 0x173412888e701f6 0x7a08cc165003e) (w 0xe6c6f541a98466 0x8ce07d8ebb09fe 0x34436686730195 0x23b435287310bea)) (q (w 0x8cc47783b900a6 0x128c23540d18b9a 0x239c07d80d10932 0x6a447a81970b9a) (w 0x23a400f81650232 0x46602e88e281a3 0x17449e4165803e 0x8ce1f18cee8353))) (q (q (w 0xecc0aa8aa3022e 0x14cc5c48e2301de 0x37ac495423580e6 0x239c07d8a210082) (w 0xa9c58a84830b9a 0x8d63a282348083 0x594477804111d2 0x10647a801f01a2)) (q (w 0xa8c068c87511b9 0x36ba0b2c30f11c6 0x212c14188210902 0x29bc3ee82751352) (w 0x2c0c1a98f6d1972 0x59447442558eb2 0x76c3fb870882cb 0x2f8416a867f09ba)))) (q (q (q (w 0x54c0ac806100d2 0x1d6458180fb007e 0x10412882a304aa 0x12047c984ae807f) (w 0x2c6415c8321029a 0xbfc3ac8b03095a 0x131c5ee414d81f6 0x25405988b30aca)) (q (w 0x9d41cc83791842 0x68412d8a2b0f6e 0x2c0c128839306a6 0x1dac2e6874b0eb2) (w 0x2c00f804102ca 0x2a8a01fc03f0326 0x143c1d9870b0466 0x23ba0b2c4e50a1a))) (q (q (w 0x176c0b2859d024a 0x3964092c53309ca 0x2a6c0ab80ef022e 0xf8c4c6416580e6) (w 0x1cdc551831312fe 0x143428783b30e1e 0x3bc07880190afe 0x104c3a582b702aa)) (q (w 0x139427980730016 0x8cc0bd80d08467 0x1d640448b030e92 0x14cc050816500e6) (w 0x8ce020803f003e 0x239c052c14d0149 0x12220a6c01f0b9a 0x1142c7822705d2))))) (q (q (q (q (w 0x217c546886d0fde 0x1cc40d881f108e 0x5e419b404581e2 0x1d641a782d30702) (w 0x2c0c022801882f3 0x1160788073068a 0x7c0b282330299 0x1aa01fc03f0082)) (q (w 0x1ffc0d682a706a6 0x1cc17f8155103e 0xfe01f88e88083 0x7fc16a8b310835) (w 0x3c54403881118c6 0x18403482fb1036 0x1a9c0ac81530376 0x3bc5c4840480d7))) (q (q (w 0x13cc2e6806b029b 0x3d40a681ba82cb 0x13cc35385cd02ca 0x12642518150829b) (w 0x1aa0a8c0e10636 0x239c07d81bb01ea 0x2c2e68151029a 0x1a4444406b8d4e)) (q (w 0x87c0a6c15900c2 0x59605186a704de 0x8ce5d1832705e5 0x97635380f5043e) (w 0x18a420c824102b1 0x6c425186fd0ebe 0x53212fc6a701c2 0x594473826f01f6)))) (q (q (q (w 0x28e12f80a30d4e 0x3d412e8e590465 0x1a9c03580a302cb 0x1ae01f801f11d2) (w 0xbca051c33d12cd 0x1e8212ec7991f5a 0xbbc38082d30136 0x18aa12fc6a704de)) (q (w 0x267202cc62900b2 0x1c1437e82ef072e 0x97c131cee100b2 0x2c2e681510d4e) (w 0x9ee5c488e684bf 0x97c07780fb080a 0x59635381650b9a 0x1fba12fc6a704c5))) (q (q (w 0x53c3e583ed17da 0x97c07d80f701e2 0x1a9c770881f1096 0x7c0b288e884bf) (w 0x1620b2c06b007e 0x9bc177870505a6 0xbbc42c829684c7 0x126425187010ebe)) (q (w 0x98c11f80e10362 0x6a44b942838d4e 0x8ce07a82328353 0x28a141c6a70506) (w 0xa0c07780fb0426 0x1ac0b281970352 0x1f92035c03f003e 0xd4c04d80e10832)))))) (q (q (q (q (q (w 0x325417f81590376 0x10820b2c7591606 0x21ec120847d0812 0x122c33a87591e12) (w 0x6ee07880fb0d4e 0xfb420c8be102ad 0xd3c04d80e10fca 0x3c412a81bb0e9a)) (q (w 0x32540b280fb01ee 0x32520b2c7591606 0x6140ed40d581aa 0x1fec3fc88050fce) (w 0x1c141f681ad05e2 0x38478b87e5095a 0x1d645818c950136 0x594353848b0cea))) (q (q (w 0x97a0c2c2ff01aa 0x5943ac8b03037e 0xfb40e141bf81aa 0x26c07087e5095a) (w 0x3c40dd874d069e 0x5940df818501ee 0x32543ac8b0301aa 0xfc00f85cd00d6)) (q (w 0x5961f683d680d7 0x239c27682130351 0x2a6c07780fb01e2 0x6fe137888a830b) (w 0x6fa0e1c6a70465 0x17340a886a702ca 0x36e20edc00b0386 0xa9c6bc8b3d0946)))) (q (q (q (w 0x224c093867f03b6 0xbec40f88210f9a 0x1cc0aa81c31116 0x17340a886a702ca) (w 0x2e2405141db8016 0x3f3c75442138352 0x1f2c10982a71dc2 0x3ec07b80f1080a)) (q (w 0x17340a881db01de 0x54600586a702ca 0x28840aa821f0145 0x5440cb817b0352) (w 0x1cc3538165030a 0x546035803f003e 0xbfc02081a10135 0x6ec2b380188083))) (q (q (w 0x29402080f701e2 0x2c0c0448f0901ba 0x32543ac86a701aa 0x1ac0a88eb100e6) (w 0xfe01f801f0b9a 0x2a32020c00b0822 0x392a035c8112076 0x1e8417d809b042a)) (q (w 0x1c1437e82ef0636 0x2a040e18b6b0242 0x1a9c2e38eb90b86 0xfc00f85cd0082) (w 0x21b44d940a58016 0x19ec00580751eda 0x173412880ff061a 0x6b47868b1481ab))))) (q (q (q (q (w 0x3763fe881b1e66 0x37458a82771159 0x47c035881b1e66 0x99479181550236) (w 0x173406a80731536 0x1f9404d40d585fe 0x37617f8c950752 0x2a0208fc0d507d2)) (q (w 0x47c1a982ef0e0a 0x7c05280d50b8e 0x52c20140a5807e 0x3ae40908b17208a) (w 0x1d402083e90d4e 0x29407b800b007e 0x21745d2841e8083 0x1d41a280d58406))) (q (q (w 0x19ec7bc411f8016 0x318c191885d1036 0x4863ac8b0300c2 0x4841a282e1023d) (w 0x170c3ac80750b7a 0x218c24441218016 0x47c02289c305a6 0x3c407b80750032)) (q (w 0xd140448b030b86 0x116005875900e6 0x11433a8ef10131 0x4840398089068a) (w 0x170c3ac80f101ee 0x294020801f0b9a 0x102408f401f807e 0x170c75c85bd08d2)))) (q (q (q (w 0x2c1f480750eb2 0x26628a87ee808b 0x3c40208045003d 0x7e01f80a501ee) (w 0x23c201fc14b0131 0x2e244b1401f803e 0x273a020c0ef01f6 0x3702022c09b0616)) (q (w 0x8a417582e903ee 0x1cc5fd85c31d52 0x224204cc75901e2 0x3bcc118845d1386) (w 0x2942e38044814b 0x3c407b80730032 0x38c200cc0990eb2 0x640e886451d8a))) (q (q (w 0x66039809906de 0x2660ac817b02a9 0x38a052c1a709bd 0x1f944e740e381f6) (w 0x11a41d48b3513c6 0xbfc1f485c30b7a 0x29546e5843c823f 0x373472f80d50e0e)) (q (w 0x217422380f70872 0x170c2de8469023e 0x230206ace0307d2 0xf6c3d0401f803e) (w 0xbfc41081328243 0x54645e8f6c8297 0x1be03781a302b1 0xb2415f80e71151))))))) (q (q (q (q (q (q (w 0x2f8433f81c90472 0x16c0308069022e 0xb3c037815902a6 0x55c161841e830b) (w 0x6ec6318c788377 0xecc24b80150942 0x61407b80f102e6 0x139412888eb034a)) (q (w 0x56167820b028a 0x540b9c5bb11d5 0x5600f88f511de 0x104c00a81d311d5) (w 0xcfc47a401591d2 0x239c0c588ec830b 0x104c3d482c10f52 0xb3c10581451f06))) (q (q (w 0x23bc0c288f5003e 0x40a00ac8e9002a 0x104400a41038e62 0xf8c5b240158016) (w 0xecc1138aa303ea 0x1a2c49084450392 0xaea0a2c0730e62 0x237445389e11b2e)) (q (w 0x6640d18ad10f56 0x23b457881f5026e 0x54475801f028a 0x2ba0c2c8e911de) (w 0x6144748235028a 0x23d400a801f11de 0x1f8a00ac00b0822 0x1a0c50e40af9bbe)))) (q (q (q (w 0x154128418586ae 0x1bec3008f808317 0xafc50c8371197a 0x39c16887250496) (w 0x19cc22e81410c1a 0x32e44d483751206 0x96c1bf837d06f2 0xc3c3dc893f06a6)) (q (w 0x25dc4b482cf0416 0x7c362874b0316 0x2c00a87590ed6 0xa14762804483a7) (w 0x76e039836f03a2 0x1d645fd876f0451 0x1140438a5483ef 0x7dc1b785bb00aa))) (q (q (w 0x1e1c4ae408780e6 0x3bcc3cc81c90ce6 0x1144ba834f1d8a 0x1cc0fb836f03b6) (w 0x856362808712ee 0x1b140e9808711d5 0x8220e9c015003e 0xb4416a8d9518c6)) (q (w 0x8261d482ef1036 0xf8c1ce84751035 0x1cdc1d98371120a 0x3c4287850d0e1e) (w 0xdd41bc820901de 0x14cc167820b04b6 0x1d6409584e510ea 0x15fc6b282750b9a))))) (q (q (q (q (w 0x38a095c3531352 0x4ac47340e38eb2 0x107a095c6c501c6 0x18046319029007a) (w 0xbcc40d8cbd05aa 0x117413a83a905de 0xd4c4d487591972 0x79467680e68413)) (q (w 0x163a073c2cf03c2 0xe7441088790e9a 0x96c1bc80e712d6 0x4ac4ad896d1202) (w 0x9d46b2845d01c6 0x9441a98cb91352 0x543ac801f0d8a 0x1c22073c1d30b9a))) (q (q (w 0x8c444685f30fae 0x11416982ff14aa 0x7dc1b7875903b6 0x8145a9412b80e6) (w 0x238c09287b5022e 0x264077828100e6 0x7c36288e90256 0x39c03981d3002a)) (q (w 0x39fc1cc8136824b 0x26a422e8379197a 0x4941a98cb904b6 0x39c039836f03ee) (w 0x543ac801f0d8a 0xea417f804481cf 0x3bcc4948a54824b 0x4de2e382148257)))) (q (q (q (w 0x1d42e380190249 0x1734005807303ee 0x39c00a8251026e 0x82200cc01f0d8a) (w 0x794676412585fe 0x92c1ce8fb312ea 0x257478582cf0416 0x1544e189771206)) (q (w 0xd4c4d4845d04b6 0x171c09287591972 0x88a09bc6c501c6 0x1b1407181370b9a) (w 0x4de03a822281c7 0x39c00c80e3010e 0x54005801f0d8a 0x14cc2cf81ea802b))) (q (q (w 0x1f2c1f680cc8033 0x19940f94087903e 0x902066c4a1160a 0x1acc4e787e50b5a) (w 0x13a2071c759019a 0x3bcc52a8583015e 0x11d2057c2d31d8a 0x160c120885d0406)) (q (w 0x3ec2db81851b8a 0x1d6406680f101ee 0x16dc07180af010e 0x33407880f701f6) (w 0xe0c4e740878eb2 0x172409540af8d66 0x32066c34f0e9a 0x207c4e7886f0d62)))))) (q (q (q (q (q (w 0x1e6c750400d8136 0x1fcc15785f11662 0x20647258807104a 0xdf475040e39036) (w 0x36407140e7834e 0x5345f0834b05aa 0x10a40a990090b76 0x6940ac806900c2)) (q (w 0x11dc618406981ce 0x554093800114a6 0x239a071c80718c6 0x4ae20288eb0792) (w 0x1fcc1a48f4b018e 0xc00282d5086e 0x1f34403881101c6 0x5400f881f1036))) (q (q (w 0x3d34095400584a2 0x1bfc3af83491942 0x25c3d0839f0dfa 0x1b1403486b3034e) (w 0x2c1288015003e 0x7c3628069000a 0x23a400a82510122 0x65c0528e90800b)) (q (w 0x9a443b88f4814b 0x239c27d857f1b6a 0x94400f88eb01a2 0x10a447482ef0e0e) (w 0x1a4052800506a2 0x7c362801504a2 0x2a2c42583c6800b 0xde47858edf0376)))) (q (q (q (w 0x3ec51a899f080e 0x39c0d280f101ee 0xa7c3f740698b76 0x212c3e58c6307da) (w 0xd2c59780a59036 0x3c407b80fb00d2 0x18aa034c0e7034a 0x2b1c40781ff0f3e)) (q (w 0x12440ab406180c2 0x934176870500c2 0x1a41a8810d146a 0x69407880f70b76) (w 0xfb43f7406181ce 0x31e42587cb00d3 0xde478584071516 0x38e1d083a5012e))) (q (q (w 0x1d8419b857102c5 0x20943fa881905a6 0x12d2095c39f055e 0x107c3f783b707fa) (w 0x21ac3e583ed0086 0x69c09540439096 0x53c0218f0b073e 0x3ec00580e30342)) (q (w 0x207a095c0f101ee 0x25c1d140a5814a 0x53600580a5034e 0x32840fe8f8d0b95) (w 0x1e8437e875f1e26 0xe5c0218b2f0d66 0xd2c0a681a1029e 0x3c407b80fb0256))))) (q (q (q (q (w 0xd2c0a6404380c2 0x10c0cb8d650257 0x18407880f701f6 0x53606888e68087) (w 0xd446b288e911d6 0x1403080fb0086 0x7c362801504a2 0x10e0688280800b)) (q (w 0x359402a88e911d6 0x944002812506a6 0x2a002c01f0d8a 0x1d42d980d507a2) (w 0x47c04740618016 0x4ac07140d18016 0xfc5b440e38016 0x9341768c4f0e0e))) (q (q (w 0x38c1a88b8f074a 0x16cc06a80f71c06 0x38e00583e900ea 0x107c21085c30861) (w 0x16cc07181a1029e 0x1b142de806101a2 0x5400f800507d2 0x1865d18f14800b)) (q (w 0x3aa417982d3034e 0x2a6c0d281cf08e6 0x3c543108c3281a3 0xbbc0e580e384de) (w 0x2f8416a867f01b2 0x1cc1e6815501a2 0xfb454d81a50332 0x8a431389ce81a3)))) (q (q (q (w 0xbfc1328c350136 0x1bc03983cd01a2 0x1be54d81a50332 0x3460e58ba31d51) (w 0x1bc08fc5d314f9 0x3645f0406f9536 0xb4c23980e302f6 0x222c0aa8a9b1e2a)) (q (w 0x1cc1e680d107da 0x189c13987a081c7 0xe5c1cd886f162a 0x222c0718197165e) (w 0x34454d83ed07ce 0x38e0378073079a 0x222c17787051861 0x6b405f8228824b))) (q (q (w 0x213438488010c46 0x11b443d8b990ada 0xb4c199847302f6 0x2a6c1378f150d62) (w 0xf34092806f0312 0x114c039815501a2 0x4ae0718aa314fa 0x1fbc25a8f351265)) (q (w 0x21b42438c3d151a 0xe6c40d884b10d6 0x4ac8048091165e 0x38c53e8aa308a6) (w 0x49403781891536 0x1cc0aa80d1079a 0x110c65e8ef081c7 0x1e8443786b10b96)))))))) (q (q (q (q (q (q (w 0x2643ac881f0136 0x4940718353069e 0x5541e6818900de 0x7c36280d100e6) (w 0xac2037c005002a 0x121c14f82911892 0x139c5f081bb0956 0x29476f82d30b76)) (q (w 0x16dc03983cd15c2 0x38e5e582c681a3 0x8a4312885b0e11 0x2b1c00388250562) (w 0x1d8416980fb07da 0x3dc07883cd01c6 0x68c08f80e380e6 0x3dc07d808701a2))) (q (q (w 0x216c3b6408781e2 0x2f8400383810966 0x1e3b082d307da 0xa4c3528fd70ded) (w 0x59414f8f510426 0x55c5f08405090e 0x411409940d180e6 0x125422980d1023a)) (q (w 0x2940038a7d1546 0x3dc07d80ef02ae 0x21c03983cd01e2 0x2bc406340078d8a) (w 0x3ec0398bcb103e 0x23aa052c0f101ee 0x2a8a063c4050426 0x17042e48a7d0862)))) (q (q (q (w 0x1c063819501c6 0x1b1404380fb01de 0x1e9c4258068800f 0x2ebc118888d1122) (w 0xb4c003834f14aa 0x3dc07d86c5014a 0x1e03983cd01e2 0x1e841c2817d1905)) (q (w 0x20f438087ef0c4e 0x411456382ed109a 0x37bc1138c4f049e 0x8f40e5818d1d52) (w 0xf3407b80fb000e 0x27540b1400780e6 0xcdc35885710b96 0x1d847708d65133e))) (q (q (w 0x1a61a582d306f2 0x2940e5829d1d51 0x1cc1e6800700d2 0x5400f806f01e2) (w 0x3540474005800a 0x1400580750b66 0x75a002c8c1002a 0x1dbc52c40078be2)) (q (w 0x38c200ac75917f6 0x26a413a837908ba 0x278a00fc361143a 0x56c2748071079a) (w 0x3b1421e406988d2 0x11a42d9806903a2 0x2c03a85bd0b86 0x1c40ad406987d2))))) (q (q (q (q (w 0x1a4003836f0b66 0x1d42de85c308d2 0x14a003c3e90016 0x11fc36a40538d4a) (w 0x1d7c62f406990ce 0x26640ab89e31976 0xab405f80bd093e 0x206c43386cd0d9e)) (q (w 0x1be40c883d104a 0xbc201cc03902b1 0xe40a940718182 0x21e1828d728073) (w 0x2572047c1a912d1 0xd6c17740a58146 0x16b442c87011072 0x2f611f85b71ec6))) (q (q (w 0x54c0ac803900ed 0x129c05386cc80ef 0x2392029c05301d6 0x23bc10588e9010e) (w 0x221407540878d4a 0x14e0d28053010e 0x19dc038849f02d9 0x36436786d30fe6)) (q (w 0x49c155806505aa 0x54c3e687d500ee 0x2832038c03902b2 0xdfc65d87a1002e) (w 0x201c0a9815900e2 0x1c660788e4802f 0x25ac4b4803705c9 0x10144738071129a)))) (q (q (q (w 0x110423e8424806f 0x2c01b8d0d0b96 0x239c03888e8806f 0x30841cd82bc80e3) (w 0xdec68688590b26 0x65c01b807105ea 0x220c04380170326 0x208440f881b10f2)) (q (w 0x5e02988ef0122 0x23bc00b80fb00e1 0x3d8c750831c802f 0xdf474886d31842) (w 0x5c14d8f870d5e 0x238a00bc00504a2 0x83401bc00b009e 0x3222029c017000a))) (q (q (w 0xffc038c20b0282 0x261c4b78909060a 0x424298408792aa 0x24cc177857f0692) (w 0xa3408b8be105aa 0x3ec0ac81530072 0x29e1ff8c0f11ce 0xffc05380711219)) (q (w 0x23a4167874911ca 0x6942dd808711de 0x56409c8556810f 0x12f402d808d00fe) (w 0x14ec0208b211b7a 0x263c4b78979060a 0xb3c038404192aa 0x2c9403f407187fe)))))) (q (q (q (w 0x1c4481853b0782 0x23aa038c3ff059e 0x1c4748829304d6 0x10447288f5059e) (w 0x21c47788e90083 0x5e0298017000a 0x257a029c04f1275 0x2c940564071886a)) (q (w 0x2c208801680ff 0x21e00288e4802f 0x14d40aa805b0855 0x2c32046cc19022e) (w 0x1ccc04680ef194a 0x2f7c306408d8a6a 0x2b608c88ea814f 0x34342c9884710e5))) (w 0xaf45e48459078a 0xbcc0d2807103aa 0xd44477842905ae 0x17f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,10201145397),(3,37783064397548267923480617),(4,4362502177),(5,983093),(6,170158299218239235852903497624378881064980),(8,15504023604),(9,70126220906306276448321668),(10,563005482315669545),(11,45943756397282490610679833),(12,1139543211977138389),(15,37783064393044667759296556),(16,125908377215129),(18,309519165702428367590812663852),(19,9335137999664482885833),(21,309519165960628739777614954540),(22,8412152194057900466201),(23,132506520821961),(24,1107994922492248199),(25,64987585124560023428177973),(26,8449577176790337634356),(27,1139472283208253493),(28,17593863929863),(30,39034340671495),(31,2028456387322138450370251194540036),(32,314456632552629978293242319859424516440089),(33,8302003190655623610389),(34,309518863507718331643497644062),(35,255031667983396377978766172164),(36,1139543211977056444),(37,1013416027151532104),(38,626471413061293559543624073380),(39,1139516816717905992),(40,569517405213632613606000549929),(41,76472380055109681350770752),(42,563003284097769497),(43,454900949316952085),(44,33249260510066138878935080),(46,16980385985),(48,307028474806652157153077739540),(49,463910896545333255),(52,3746693992184511392385640165376952860506685456),(53,119989650971256303785148422),(55,1382800028217660270149889322249163850327064601),(56,8523350634033178116136),(58,8120885333),(59,46196027622608639522121345606067847184),(62,118211795820640),(63,72544072604082880648913094),(65,139102516093015),(66,905303799182205062),(67,13423018037),(68,549501280100622344),(69,65289410566464070132859025),(70,76473081454778380475236377),(71,963838496421363776),(72,35738087759892),(73,7379382251952721133609),(74,309510702373046261654355296300),(75,558512880690389039),(76,17044108115976),(77,2361467000100271521822),(78,118207633670168),(79,77379554458557169306640404),(80,65289853135177458309832745),(81,1013426472713093184),(82,954831297166606400),(83,968371787963613343),(85,77380587633869974691758132),(86,16979329088),(87,68726389334047),(88,584377824689260301902013677588),(89,4612118413475276505148),(90,1139536064412590180),(91,123709488275657),(92,123709488251033),(93,79171347292193),(94,20605326087134748242165860510422368276),(95,288592348057122846068680454980849295892500),(97,4612176957519572533273),(98,30527590793274302167826436),(101,604186074354943536038498705433),(102,4612118410175063695391),(103,34563964486107510164466600366448885893),(109,4990005140187978568627219251593241),(110,309519165776093748344979177492),(111,31132238170519606145581081),(112,62129319837743),(114,16980295801),(115,463924092295569433),(116,633901773380059439514267467926),(118,3579087231798605160489),(122,62129789444141),(126,55531041890309),(127,563009331411722260),(129,76473450461726237012697113),(130,117107988783156),(131,968390481539768373),(133,117107988668468),(134,35738289020960),(135,563012082741207105),(136,1071984270166769830),(137,954845044417790005),(138,55531042119757),(144,37480759124142018149998612),(145,9335083923479846879284),(148,65289853135174709530763305),(150,35738154827823),(152,1035945570361876582),(153,27381039135),(155,4612231006764696870965),(157,1013427027905683604),(158,16980295892),(159,9076766473647597805703),(161,968371788164882567),(162,626470506182461405077612863513),(164,1819489987142688800),(165,37781736006772437532532756),(166,123709487218718),(168,2535581003921955285125140253442064),(174,117662039375993),(179,8855477612803018834121),(180,1153060607929049304),(181,16644751572),(183,16912187452),(184,14905532228587726839871),(185,1835039),(187,132506789158952),(188,562982392571371551),(191,68726858965015),(192,8412683688636140224542),(193,609131486839204220631032995848),(194,68726255165485),(195,122407539449927765715992580),(197,563003283292356633),(205,292768063391260689),(206,272377941655830038214613516332),(207,4612194986215491715130),(211,6912614447),(213,968387732828315801),(215,9335137992517053243593),(216,67077792981023),(220,414377898519330841),(221,1744467985712698982170746188529668),(222,9076770979995937505430),(223,2515291157006218592125591841046534),(224,42041541450294679814041758599604732105),(225,508963386298834964),(226,14363033721),(230,88255274414892394825711620),(236,68010194893611051030667409),(239,123709488152729),(241,563017030543646797),(243,125905692565556),(244,139102583955577),(246,2028468768536362809526698522509337),(247,309504657079761810266274299910),(248,4169401056554209501209),(251,68722631188488),(256,1783494176009527342),(259,139102583201876),(261,15503515688),(263,62129319690278),(264,8412580057467071143977),(267,1035923583015108649),(268,1116998270905131049),(278,37480832969660160476160058),(279,584377824689692690899568074804),(283,279805582334349753724082651168),(289,65289853135170858488602665),(290,216195324518277127),(296,524328),(300,309519165702374333741468598316),(301,563006032876912693),(302,16617074100696583481937785751116873732),(304,8302025743848468373649),(305,2515291168793651193264145009278996),(307,5302198340),(309,76473450466227646342176944),(310,382841706414252057),(311,4575287961427445661740),(314,68723839303727),(316,4612194980714175127593),(317,1139534415212478548),(318,65289853135170858824146985),(320,116558433525781),(325,534855082637762825674833395846),(326,382835107062423557),(327,105561505374261),(335,463926289104052231),(340,426024),(346,132503634845736),(350,414377898989232148),(357,20771459311630735788407439703673217049),(358,9076811512392449597590),(363,454899300049461268),(364,567044245771607813137906212885),(365,1466420),(366,13221855373),(367,34156213124694391826808864),(369,72845824385085578860331144),(379,508967237811191853),(380,11074183220),(382,9002857882567748780084),(383,68723436593172),(384,307039657481177570463130697748),(385,70126220946839223790018693),(386,128108608430120),(387,1139543211977146573),(388,604187585659801015772092473550),(389,4132570628148563394604),(390,563000535318700052),(391,1581096),(392,68010158000121807321161881),(394,69521167628617262470258729),(397,4575342035962545569839),(400,67077793251375),(404,74962403858601421067067409),(412,2535578529251208416403032958664724),(413,37480722248666069948809260),(415,139103322169557),(417,10847144908894574551076),(419,16980549684),(430,722987208043732520057752944644),(431,69521536631058228562829353),(432,4612190477665109000252),(433,139100906020916),(435,16443547700),(436,139100905906228),(438,139100905914420),(440,1044962122311188520),(441,67625669918740),(443,54172004111704972054859685248264044569),(451,2535578529552997117917126090424328),(452,71335072956957909446852756),(454,309504354959009893997512736788),(455,238718269719232517),(456,247613700187312731283102154756),(462,563017030409134125),(467,14228070487),(468,68723033874452),(469,11953940570858649591812),(470,802215372033894032627111985156),(471,41785670074399),(472,1013428127350202515),(481,116558232870965),(484,9335137992516717682876),(485,31133566480214698580189191),(486,56628003282952),(495,14942277077601376845828),(496,586853704731496090487578239174),(498,224306882388053),(501,391835709717291015),(503,1139537709519003701),(509,37783101264018117254135852),(510,56631627472966),(519,1035942826683719814),(532,292763115857379348),(538,127008962560040),(542,37782732347149391365619756),(547,224306412503116),(548,5192905997880644498999327881298070),(549,563012082606972981),(554,563017027993190445),(559,454903699236659205),(560,37782474043190564507598878),(561,46733271146501),(562,633901773564567414838307233817),(565,29017392893580632616321044),(569,238718270792998917),(580,53882311630898),(585,563012080190726185),(589,118211795820703),(599,309512818251381413798393987076),(600,20605326119328444036092139734431039492),(601,7382483003),(603,1044958823038181577),(604,563012082338471968),(607,4612194960923569815593),(608,802215371738732613350342164484),(609,2535603291679657116643798167175212),(611,123709689569425),(616,309519165997400627436425879556),(617,60480052248614),(646,990910679573102740),(653,1294433),(654,247613700187344257582085865478),(660,118761685827734),(712,16979533911),(738,1581108),(769,10847144905045612494854),(774,968378385436033183),(793,1139533865389334624),(831,29139474259987),(847,121501739540500),(886,302088200883787143912926838834),(909,1040457421426327604),(941,963886881375723584),(965,138003206561942),(972,382838957635182617),(979,213856219611140),(993,216055242866692),(994,1787951593732325385),(996,213858904293420),(997,222652312633348),(998,3318039),(999,224851335888900),(1001,161082346160172),(1002,3318025),(1006,68723839295520),(1008,3252501),(1010,56629546967087),(1013,3252503),(1016,210467337800197694562903515161),(1017,722987208486467894123423760388),(1027,3252517),(1029,3350821),(1032,3252519),(1034,8449622216635707891860),(1036,216057927548972),(1037,217707194990636),(1038,9335137994716411928752),(1039,222105241501740),(1040,224854020571180),(1055,1071983720276877513),(1058,1819489987478298665),(1059,3252549),(1060,83569393803297),(1061,3318085),(1065,3252551),(1066,3318087),(1070,217709342736460),(1072,224307217989731),(1074,1040455223410811033),(1075,37480722248663321169739820),(1077,3318097),(1079,3318111),(1080,574473095154568256077478568134),(1082,123709488275615),(1083,9335137992517052784785),(1087,486444288650321940),(1091,138542827675701),(1104,328798509677707281),(1132,1031448024424554697),(1177,50583239565331),(1178,2515258979331090100191407926362156),(1213,562985690569449504),(1216,279807697290302658488111005712),(1224,84122438606985),(1225,98531513046213137300832328),(1226,110511187443849),(1236,8389361724),(1242,113260906021007),(1246,3763397025106856566790),(1248,25389360857959355314749446),(1249,1002760449472315026431040233493),(1255,8389509182),(1257,77380144830940816776470673),(1259,3136288800739671924761),(1263,175654130839355399),(1265,3320765255823988736044),(1273,1013428126947205273),(1274,1253416),(1276,1824004580007124998),(1282,46733808001044),(1291,117108257235078),(1294,8389492796),(1302,126457260597391),(1305,35737349390367),(1313,30226466255621554296102916),(1314,22542538678277),(1316,139103053717710),(1317,463926291520200745),(1321,56631627014151),(1322,68725651234869),(1325,8389492828),(1328,4612194980714175078420),(1332,68727060865116),(1338,549493036447866899),(1343,563017031214440493),(1350,218254266122244),(1357,328785314934104084),(1361,328801260268757017),(1363,2039860),(1382,382835108740366361),(1384,105559626096665),(1394,972895731106521223),(1396,563000534983155732),(1402,9224480056518695886995),(1409,563017031214342189),(1412,8302025743848468701344),(1430,900799093062967305),(1431,1819489987679658030),(1434,4095641104608263618604),(1438,62129655570480),(1441,4612194960923569856553),(1445,563012082606833700),(1452,9445872513900143747260),(1466,56631627399206),(1468,508960089911697440),(1486,35738154696735),(1487,32946549349750620708782124),(1489,29140346839060),(1497,4612194980714644938793),(1498,77380513806358535904559166),(1501,14429642884),(1502,508942496047636512),(1505,21945393228),(1507,508942494772486169),(1508,382843355748802580),(1516,4575067281746565644332),(1519,12819202207),(1520,3172975101312455720964),(1522,37480722248671019093557292),(1523,56631627382820),(1527,4501460462632102674469),(1528,382823562593116179),(1531,3099287203109908037636),(1533,8187682863),(1535,118210855485512),(1537,3726625152843020312601),(1541,14647097623035846582297),(1543,127008023158985),(1552,7583948848),(1553,77380144848943668265959486),(1555,72846304000439192561197192),(1557,68726255427661),(1559,37480832969667857997201452),(1560,56631425687559),(1563,486444287844851717),(1564,5192923329948073421049376833667134),(1567,981902929958609095),(1570,3099287204209620992004),(1574,382828510462550021),(1575,59380540940324),(1576,118211594469535),(1578,6913015887),(1581,59380540940356),(1582,55531578957860),(1584,9003002018100078477460),(1587,118761685926041),(1591,9445872508951535780027),(1595,27179884620),(1596,26575904844),(1598,436895898267099168),(1610,68727060881470),(1624,56631426162767),(1628,563017030878896181),(1633,66800826099900788803485832),(1649,510088726582195969156782882950),(1669,9445818456958974894240),(1670,6107602964),(1679,9445818456959310553289),(1699,1108004270019068039),(1700,972895730904850567),(1703,9335137996365948010660),(1707,11953981098307493601284),(1714,35738154688537),(1724,508967236401635369),(1730,1108005919353659542),(1732,131407076245681),(1737,9335137994716412084412),(1741,9335178535360133562461),(1752,10847149439983603220486),(1757,119859586490514),(1771,1031442526463664276),(1776,26391030702085),(1783,463893304023654407),(1787,292756517445337105),(1792,47833453633555),(1812,7969961801733610045575),(1816,391854952915779628),(1827,21762140573662811898560516),(1829,2140029502325107515398),(1831,14497276051),(1833,454892702778335252),(1836,116551789518869),(1837,14161494171),(1838,14430150809),(1841,7584186447),(1844,454899300049502253),(1847,27203967239142594794635270),(1851,3726656680787848798228),(1860,29017540449518823783596048),(1861,37783101318059662709833774),(1864,35737349382169),(1867,55531914371117),(1871,436890946504802308),(1872,436884902143983641),(1876,328789163828871193),(1881,162179173105668),(1885,382843355748802585),(1890,68723436593188),(1891,802210535703367721661031981077),(1892,109955995140148),(1896,563005484866117705),(1898,454899299512557576),(1900,454917444138770437),(1902,1040429382202810518),(1904,7382507579),(1909,360328106927792153),(1913,68726724976693),(1918,292763115857453076),(1922,35737282355232),(1923,4575224926977527496773),(1924,563017031214809165),(1925,222105711403052),(1929,67627347927078),(1930,4575080794195117850668),(1933,436884902143926289),(1937,391835709247488007),(1941,68725584339004),(1942,47834259382294),(1946,1567320846489067599),(1947,283753167957860388),(1949,9335137994714801275044),(1950,247613700556333164107648778244),(1960,1157564208629153856),(1964,123705863905296),(1969,67077793103919),(1979,62129655119919),(1985,139103322218702),(1987,62129655259183),(1993,37782363340203724858834988),(2016,436871705521192977),(2030,1835095),(2044,238713322386694149),(2050,1253428),(2079,7637807818416556523665),(2086,3800421132488487018521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695527 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23fc73482d1014d 0x2fc07d80710416 0x23412883511aca 0x23bc04383ff0496) (w 0x102038c005002e 0xbdc4a4890d0b76 0x17bc352830f014e 0xdc408889850e4a)) (q (w 0xc141ff820b086a 0x145c477807112b2 0x5e00b824b000a 0x10609883ef11d1) (w 0x5e47a800b002e 0x24d2019c0331295 0x1c617982d30b6e 0x23b40e88e531cee))) (q (q (w 0xe2c0da903f02ce 0x229c0f888dd0282 0xa047e086c511ce 0x238c0058005009e) (w 0x1fc2046cc0f015a 0x862056c1971e0a 0x23bc043808d0726 0x23600580170e96)) (q (w 0xd0c12280671d65 0x72c11d82a10456 0x3060278940817f 0x40c179825710fe) (w 0x2fc478805301f6 0x72c005867f181e 0x3bf46078e58817f 0x144778087017e)))) (q (q (q (w 0x10447a808d002e 0x1c40dc40178016 0x23d2020c0fb05e2 0x126c28d4017802e) (w 0x98a038c00511ca 0xfca043c6a70386 0x2f45e187e5007a 0x21c07084a7093a)) (q (w 0x5c00282810386 0x2c41a48d9a811b 0x32c38e80fb05de 0xd2423140b18e62) (w 0x15fc2c08a430f2e 0x16dc27e84fb08b2 0x32c38e80b10e0e 0x2c06087310d16))) (q (q (w 0xda05ec0fb11e2 0x23a40388005011a 0x23a201bc00b0b22 0x236005808300e2) (w 0x239a019c0330015 0x12c417740bf811a 0x2de40ac87050442 0x74407d86a7046e)) (q (w 0x129c25840c7839e 0x1a9c137829901c2 0x32c2e882bc8197 0x1040e881cf018e) (w 0x2fc020c0fb0386 0x1400b80370a2e 0x2f432e80c0817f 0x8b205ec8f10016))))) (q (q (q (q (w 0x21fc17983bf05a6 0x2f40e88a4b1ca6 0xcc05f805301f6 0x5c01b808d0016) (w 0x1044ad4053800a 0x14c3ad804f0b66 0x140058037011a 0x31541bb4037802e)) (q (w 0x19416a87f30be2 0x201c4088077024e 0x206c3ea87cd10aa 0x54c0ac8039103e) (w 0xa040d280910852 0x1c42dd851701ce 0x1060028017006e 0x10409e81e90015))) (q (q (w 0xa9c35382de8083 0xe41c880b080a7 0x23c4476865d0d16 0xcc00288e70502) (w 0x14c06f81d100e2 0x5c0d28ff9000a 0x2812019c041006e 0x256c1d980b101f6)) (q (w 0xbc79d865d0d16 0x25bc0e481d1016a 0x16cc02980df129a 0x14019800b034a) (w 0xce0208037002e 0xde49c805d129d 0xd74566404180fa 0x2602029c0fb0722)))) (q (q (q (w 0x1a9c0e1806f08a6 0x342c49f405d81f6 0xdc478804f1ea2 0x32c42298be480df) (w 0x3847bb86fd0ebe 0x70c02e81a70636 0xeb202ec00b01f6 0x1e9c42583df01b2)) (q (w 0x3ec02988031012 0x3c1c24083fc80a7 0x36449984fd0912 0x1c62f880fb05aa) (w 0x204c42885c906ed 0x1c45f087cb0f86 0x56401c828d00a6 0x11aa029c0fb02a6))) (q (q (w 0x3ddc37e8cb108ae 0x21c0d3831b01c2 0x1c628b800b00de 0x1a2c232869f0161) (w 0x23c40608f5102ee 0x1de00580fb006e 0x8fc18d805d06e5 0x2c07d8077010e)) (q (w 0xf41e58b7480bb 0x133445b407781f6 0xcac15a826b0df2 0x3a5c13783010d4a) (w 0x23c47a88177018a 0x21e2f88037010e 0x21c35980970241 0x65402e80fd00ee)))))) (q (q (q (q (q (w 0x145c029819300e2 0x2c02080a501f6 0x1d404180a280a7 0x14c02ec633011e) (w 0x11041e240538016 0x207c04d884b033a 0x7e4789831a80e3 0x21cc79a846a810f)) (q (w 0x13f422c83c5108e 0x3ec5f080d91266 0x18b42e483f2811b 0x3cf43e1870310a2) (w 0x2b3410e808d17e2 0x56401c8ff90722 0x6fa01cc0fb02a6 0x1a9c0008067079a))) (q (q (w 0x1c475d408d8386 0x1a9c043407184de 0x9bc3cc8070810f 0x1a9c0e1808d010e) (w 0xe40c980fb00de 0x145c0298041014a 0x18201cc00b00ba 0x118c1e6822b05a6)) (q (w 0x3ec03381cf08e6 0x3aec42583aa80c3 0x3ec78a881f057a 0x37bc1c88acc80df) (w 0x25c269407181f6 0x2c2043c6b303f2 0x23c4060865d0d16 0x1d841c087a10d4e)))) (q (q (q (w 0x1c40e5806f05a6 0x18404380370072 0x2c02e8041014a 0xb4c180403780a6) (w 0xdc0e88e5305e6 0x17402080a501f6 0xde0058053010e 0xdfc748820f055d)) (q (w 0x54c0ac812700ca 0xfca01cc0010006 0x10602c8db10d62 0x65c093838f0e0a) (w 0xc0008e4b0072 0x203c40f88550f9a 0xe0488819104a 0xf461889df0c59))) (q (q (w 0x1c1416a87cb0073 0x1f2440180030fe6 0x552001c091103e 0x75401c8be11c8e) (w 0xbbc179870505aa 0x10a41a88e910342 0x102001c0031746 0x2064407881f10aa)) (q (w 0xdc28b80028073 0x253c16c89748083 0x10602080ef04f6 0xf40aa803b16e9) (w 0x24416b803914a6 0xee2f880370a2e 0x212c5f38d570c09 0xf62f88b2f05d6))))) (q (q (q (q (w 0x10c4a7807d12b9 0xec07b803d1aca 0x5c01980370082 0x214c43e403b800a) (w 0x18a424089930b96 0x1e8474886fd0ebe 0xf635981a706fa 0x17c403b82d70071)) (q (w 0x3ec001c26d0006 0xdc28b803d0076 0xe600b80050066 0xa01dc2070015) (w 0xec03a80fb007a 0xcc01b800b0072 0x252a001c005002e 0x2dc4734039867e))) (q (q (w 0xf647580390077 0x2cf4369845700d1 0x6ba020c2a70d4e 0x23c43d4809f1f06) (w 0x207c43588e50082 0x37dc1368efd11d6 0xdc043803d01f6 0x19fc3e540418016)) (q (w 0x7442f88ed900ee 0x9b477e881f0082 0xdc043803d01f6 0xc00580e50016) (w 0x23d400280170066 0x67c1fd8a5a8007 0xe3200bc9cf0b5a 0x62c001403385fe)))) (q (q (q (w 0x253c0258938806f 0x10605b88e8807b 0x32547848b03075d 0x24ea021c7590d4e) (w 0x14e025893d016e 0x23b412d89c302e1 0x11742bf8759102a 0x3bc1a989a9143a)) (q (w 0x17c402b848880b3 0x14341d988ed0166 0x15fc1a98547102a 0x4dc005405781de) (w 0x1760018251006e 0x3ec030c04111cd 0x23ac00288e500ba 0x9d412e4065806e))) (q (q (w 0x3fc5e482f30c02 0x1a61a984630752 0x174034806111c9 0xc1288065000a) (w 0x239201bc03711d6 0x3082020c0050082 0x74419c8f93054e 0xea404882f304ea)) (q (w 0xd4c07d830d0b1a 0x1fa032c8e700bb 0x7dc04d406987fe 0x74428e846100be) (w 0xbcc1778f2b0b1a 0x3ec17f83a915d2 0x2c025828e80df 0x23ba038c003000a))))))) (q (q (q (q (q (q (w 0x14a41f183ff01ba 0x308203bc53b0282 0x34784846b0532 0xbfc1d487590d4e) (w 0x24140348906801b 0x34362853b00ee 0x173403780710896 0x239c07d8065038a)) (q (w 0x1400180370082 0x3b1c43f400d8016 0x29a44218b4b18ba 0x257c3e481d10cea) (w 0x1a458180cd0362 0x14c362804312c2 0x71429d85cd0eb2 0x18ba021c00b00ca))) (q (q (w 0x12bc7c984810d62 0x309c4a180af008e 0x26402d806700be 0x3ec17f83a90a76) (w 0x2c478804b0992 0x17c2c683de808f 0x26440f814b00ce 0xbfc02380538362)) (q (w 0x3402180fb0752 0xdc0028065038a 0x10400187590016 0x343435685ca801b) (w 0x26c40f89cf10de 0x3084784846a8087 0xf402182990d5e 0x2c17f83a90eb2)))) (q (q (q (w 0xea417f803d00a6 0x344a580fb00ba 0x2c00285cd0082 0x360018759006e) (w 0x80201ec05511d5 0x90c33f83870f8a 0x3f0447681d1002a 0xbc474853511d6)) (q (w 0x10617f803d11e2 0xb5406c80dd0dd9 0x214c546815307e6 0x3c242d68c790ba6) (w 0x1abc190806700be 0xea400b809b03ee 0x1d642db8a6105fe 0xf402088eb0087))) (q (q (w 0x207c0c380448083 0x74400a81851d8a 0x1a0463b404792d6 0x540948ec5103e) (w 0x14d424d890503a2 0x14c0c288ec80a7 0x23c4017804711d6 0x10407880f7007a)) (q (w 0x2ecc13c8024808f 0x5a012c7591606 0x19cc1c440178136 0x3b14779857f0392) (w 0x3c2474f405b94aa 0x5c0fb86af00be 0x944b583cf00b6 0x5e3ac8b0312d2))))) (q (q (q (q (w 0x5c6eb805311d5 0x3dc07880471606 0xf43ac804101de 0x30c43f401782e6) (w 0x2e7a012c0fb03a2 0x16dc5258c4f0b5a 0x540c28ec5008a 0xea4165403d83a2)) (q (w 0xf447380fb0b12 0xa04021403d80aa 0x5c4758055007a 0x340018005006e) (w 0x2cd441f8976807b 0x275c4e740418d4a 0x1062c2858d0082 0x73c26d85c91485))) (q (q (w 0x13ec27f82cb0cf6 0x25d40208a5b0372 0x3ec01283a905fe 0x16ec00b896912ba) (w 0x3401b8005007a 0x3600288e50006 0x1142de86810879 0x540c281291d8a)) (q (w 0x7ba00ac1d104fa 0x12c4a0401786a6 0xce2012c8f1005e 0x170c02b403d8752) (w 0x9d422e803d00b2 0x941a989a91972 0x1d42e68759002a 0x1aa00ac5470016)))) (q (q (q (w 0x218453a87cb00ce 0x207c410881b192a 0x3c8c00b82ff0066 0x3a2200bc7591606) (w 0xc842e1806d1e12 0x16f400b80890d5e 0x3cdc7b140178eb2 0x296c74582eb0532)) (q (w 0x15fc2de84791352 0x236440a805b089e 0x3bc09d88ed079e 0x1d6400a80a1002e) (w 0x562e385470b9a 0x239400a83a70015 0x140018037001a 0xe460800d1fba))) (q (q (w 0x160a087490599 0xa006c4b71b11 0x152c188401593ea 0x4bc0d581bc802f) (w 0x164447a40258a86 0x5e422a88208067 0x1d641bf8b9d0266 0xd4c3bb845d06a6)) (q (w 0xa01bc7591972 0x31dc0a4403d9cba 0x5409a808b0176 0xc3a4802508a2) (w 0x1066338002804b 0x135c47380ed09f5 0x146c01280ef0082 0x41c471803d002a)))))) (q (q (q (q (q (w 0x4b2012c8eb007a 0x41a01ec015052a 0x9400185390a86 0x13143db402591d6) (w 0x2c242f385e5089e 0x27cc29f800b0e96 0xdc47a40418006 0x3a01bc887007a)) (q (w 0x58404080791c9e 0xf6001853f026a 0x10e0018e5d0785 0x44c01480cf03bd) (w 0x131c0218a171c9e 0x14fc09a87491b0a 0x66c7ac88a7007a 0xa600a800306fe))) (q (q (w 0xf4014815f0005 0xdfc0cd8f59114e 0x23740128003002a 0x1042bf816e8053) (w 0x14fc44387491b0a 0x9401481b3025e 0x3b74671403d8006 0xa2c1af8dbb10ca)) (q (w 0x5847148991132a 0x361472781b3002a 0x1c9c29f812f0e92 0x26d2020c0030172) (w 0x36ec0c7860d091e 0x3e0a021ce4f0516 0x7642638cc30152 0xf0c08980230086)))) (q (q (q (w 0x2e46c287270082 0xf43a488751c9e 0x6cc09789f30a7e 0x238c01280290006) (w 0x574011c003062e 0x8c47440258016 0x7a014cfdd0047 0x5445081cb000e)) (q (w 0x239401283530046 0xc2200fc0030042 0x19cc4778261002e 0x2874003857f11ba) (w 0x229c26789a9006e 0x1cdc47888e5003e 0x8c04180150042 0x152c01283530016))) (q (q (w 0x9f447680030052 0x5400180290a96 0x5f45a14007804a 0x54400a8353177a) (w 0x8439b88e50652 0x17340038bbd0422 0xe4c01283530052 0x5400181470e96)) (q (w 0xc5c00140078016 0x1d4473800711c6 0x4014001c00b0046 0x55c00e803e800f) (w 0x1cc8268a9b07d2 0x5600388c08017 0x239200bc0030551 0x14d4572401f805e))))) (q (q (q (q (w 0x8600184e5006a 0x9fc16e80c9038d 0xc42078093042e 0xf64628831500a2) (w 0x2f7c0a0874909ca 0x8e00182db014e 0x5d4224877f15e9 0x644123827f0bde)) (q (w 0xf8c51682170c5a 0x166c5248c51027e 0x29c0fa802318c2 0x13941b3812317be) (w 0x50434582db0e92 0x14246a340238006 0x414085800f09ca 0x141c6a440258006))) (q (q (w 0x414085800f1492 0xbe402640298006 0x50c1b680250052 0x8c082810b001e) (w 0x1a2c02785bb11ba 0x254c4a783670d8a 0x13cc01c82db0e92 0x5c00380210e36)) (q (w 0x219a007c00311ea 0x2ef459e84a701ea 0xa9c7708d791e0a 0x3b2400186a70012) (w 0x253c4a9800f12aa 0x17e401080390e36 0xc00b88f509e6 0x1c01188dc801f)))) (q (q (q (w 0x23d40a285cd0826 0x69454d80ef0726 0x23bc00b800f002a 0x3c00a81450b76) (w 0x1712010c8f5002e 0x8447140238006 0x36c47840218046 0x9627281a50e92)) (q (w 0x25143a48ad101b5 0x84012802309ca 0x3e00b800f002a 0x23d4007833f11d5) (w 0x2a9a007c8f302ba 0x2a9c00740218006 0xd8c637400f8006 0x7c47840258006))) (q (q (w 0xbe03e88e48053 0x5fa018c0031381 0x49c55186030c4e 0x400e801b148a) (w 0x1f843f588110202 0x1f740ab881b01a6 0x2454d897b1e0a 0x23a2000c00300e6)) (q (w 0x12e463b401b805e 0x124c25f801b1e16 0x3c00488f1054e 0x1714471401b8006) (w 0x7c00d801d8006 0x400e401b802e 0x5c00784f30036 0x43c477401b802a)))))))) (q (q (q (q (q (q (w 0xc00780110052 0x26f200fc01b003a 0xc46f082710fba 0x46c001800917ee) (w 0xfac4bd81570016 0xc03980091536 0x5c00d801f003a 0x17e4279800f002a)) (q (w 0xd9c6cd822e8017 0x21241d0400f8006 0x353c38e800f0692 0x2c473400f8d16) (w 0x7e03d80848037 0xd1a014c00305f9 0xc1b3402f8006 0xde00182da806b))) (q (q (w 0x79a01cc00303b9 0xc1b4403d8006 0x106001836c807f 0x2f62021c0030155) (w 0xc62240458006 0xb6001802c808f 0x42025c0030399 0xc26840118006)) (q (w 0xe0018008809b 0x273c1a683550615 0x2c0b5400986c2 0x14602f804a809f) (w 0x202c3e781fb0095 0x14aa029c0f901e6 0x3d419d405589ae 0x3c1477086d3167a)))) (q (q (q (w 0xa9c00185f9177a 0x3c4a02bc6a7002e 0x1a9405387a103ea 0x22fc26686f913a6) (w 0xdc7508f1b0526 0xf7a02cc65d002e 0x201c025805f07ca 0xa7442288211036)) (q (w 0x12e00d80170bf2 0x89412987d30071 0x18340fa804b074a 0x17e402c837506f2) (w 0x6c6268f05006e 0x111a025c0170006 0x2a6c2db8c7d00a6 0x12c4ac805380e6))) (q (q (w 0x263c4be87b90b5a 0x6c00183930bf2 0x5c00a817311ba 0x63c26681c68097) (w 0x92435282870dea 0x5041c9832b1dc2 0x1145ef8037014e 0x4340078293007a)) (q (w 0x51c7828ea10742 0x1a2c00b80030036 0x1374260400f8cba 0x27e41ef87cb0b0e) (w 0x201c028403d9096 0xa74422881b007a 0x14600d80170bf2 0x17c129803d1e15))))) (q (q (q (q (w 0x1441d28229044a 0xdd41bc860d03ea 0x313478280370bf2 0xf600b80030036) (w 0x104c01e800f11e1 0x18a007c17311ba 0x7b40148e6f0392 0x13e42db80ef01e6)) (q (w 0x1e5c2bf85d709f6 0xe8402a878b0692 0x1d2401b80350bf2 0x6c00b80030b5a) (w 0x5c2fc80528053 0xf43458028806b 0x3c2b1803512aa 0x6c001800b0b5a))) (q (q (w 0x5cc46e8141028e 0x2e475804b002a 0x23ba007c3790089 0x32005c0110016) (w 0x44013881d0cba 0x2d642678bb4801b 0x66c1498349114a 0xc1bf8a33173a)) (q (w 0x9e00b868b0f52 0x1aec224871f0085 0x133c43b86f71f06 0x1ea414982a5114a) (w 0x1c7c2ee852a8053 0xdd46c98b59062a 0xd61d283a30692 0x9c04e88c30052)))) (q (q (q (w 0x4400b87490006 0x1ea401280070d16 0x131c4534007801a 0x364c3b085991846) (w 0x66c14983491036 0x28cc5ce8c0b021a 0x1a2c3d4801b06fe 0x5c0018f05000e)) (q (w 0x3e0c38f8448804f 0x1ea43a48d9316b2 0x60c45840298d16 0x6dc24a8e5b165a) (w 0xa1c18a86f70322 0x1040538bdf0512 0xa4c1528029007e 0x1d240018011006e))) (q (q (w 0x1ea4012868b002e 0x23740a080350282 0x1ea40068007004e 0x5c3a4800311ea) (w 0x1e00588f10022 0x7d41128253001d 0xe8c005c3750c1a 0xe9402b89071e0a)) (q (w 0xc00880371466 0x1e0038017054e 0x2a6c26e858d0981 0x17e44fc87cb07be) (w 0xe54004400d802e 0x207c0068def048a 0x206c4038039108e 0x1d642fc84c3189a)))))) (q (q (q (q (q (w 0x5478287dd12f6 0x3e00b80030036 0x3c15382450019 0x207c40388470072) (w 0x1f747828c4d1036 0xc2fc801512f6 0x8400380170036 0x8c4718021009e)) (q (w 0x361c084b2800f 0x3e00a802d002d 0x3bac22b85c1185d 0x117c1de8c370902) (w 0x2a6c08e8001008e 0x1cc76a800302ae 0x6e00388ec8023 0x967688c2b08c1))) (q (q (w 0x2b2007c007001d 0x13f2013c37f021a 0x54c26e80d717de 0x89402f89f9151a) (w 0xfcc5ba40298452 0x300c3e7821b10ae 0x4542f8829f0c0e 0x217400686b5077e)) (q (w 0x9c2e485c1112e 0x2f1c7488bf11816 0x23aa006cf05189a 0x3e47585b3001e) (w 0x55c796807307e9 0xfac08d84e11c02 0x5dc0e08d1e804f 0x643d4853b0992)))) (q (q (q (w 0x2eec0744019800e 0x194c18183e110e2 0x1ea429d84c907fe 0xbc61c402d800e) (w 0x278a017c00f0f52 0x12142e0800903c6 0xdfc51989cf17f6 0x6c3ac839d0fba)) (q (w 0x2dc00c8966806b 0xecc1714019801e 0xec461f8c5b003e 0xd2401780490ce6) (w 0x66c6b282931166 0x2584264837f1d22 0x1ea40b480b7005a 0x1200fc00f0a76))) (q (q (w 0x7c002c8dd060e 0x14ec05b89670032 0x65c0064019801e 0x23d429d8004801b) (w 0x3c00c8017001a 0x25640068010800b 0x252a00cc01b002a 0x641e4800d0022)) (q (w 0x140078d650692 0x3600b801b002a 0x2a6c1dc80f30375 0xc62688e500e6) (w 0x1400b800d029a 0x1600d8015001e 0x3a006c1970069 0x99c4f140118076))))) (q (q (q (q (w 0x941dc8ed106fa 0xe7400785cd11fa 0xf7a00ccc2b0eb2 0x30ac14f843d0b0a) (w 0xc0c1ff8012803f 0x241a009c53b0ca6 0x7c5ff4025803e 0x4c01281410a52)) (q (w 0x1f747828c4d103e 0x104c29d80110006 0x463ac839d001e 0x237443a80011295) (w 0x4e00a800d001e 0x25423e8c0311c9 0x18340fa8029072a 0x6400f800906ea))) (q (q (w 0x3c14626881f1036 0x30ac01b80030fba 0x3400b80110026 0x1d6400d8015073a) (w 0x23a401188e3000a 0x26019800591e2 0x1d6400d81e31c61 0xc40ac400d800a)) (q (w 0x26f4008ca8d00ce 0x206c42b800d004e 0x141f580751042 0x215c0138010800b) (w 0xfac410881b137a 0x3c143ee8004801b 0x6c3ac839d0006 0x7400b8009002a)))) (q (q (q (w 0x2372002c02111e6 0x3c145de83a30016 0x1400b82a7178e 0x260018037002a) (w 0x398c7c38f9300c1 0x29fc00d867514d2 0xc002800f0fba 0x3aa2005c0090eb2)) (q (w 0x25440158c4d009a 0x3c2e6818112be 0x2392003c007000a 0x2c00382590002) (w 0xe94249834d1e0a 0x5c1538e911842 0x240018015000a 0xcc000c01d11d2))) (q (w 0x43c0068014800f 0x124c1d2834d1e0a 0x140018017054e 0x74003800100ea) (w 0x2111e6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h27 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u91 := (R (R (R Z3945 u14 14) u27 27) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z960 u17 17) u27 27),Z1800,Z2560⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,(R u85 Z1158 85),(R u47 (R u37 Z1969 37) 47),Z2770⟩,⟨⟨(R Z484 u14 14),Z3971,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u92 (R u91 Z1369 91) 92),Z2145,(R u57 Z2925 57)⟩,⟨⟨Z751,Z4144,Z751,Z751⟩,(R u63 Z1569 63),Z2330,Z3188⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2606⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3866,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1195,Z2022,(R Z2803 u117 117)⟩,⟨⟨Z521,Z4031,Z521,Z521⟩,(R u92 Z1434 92),Z2198,(R u121 Z2941 121)⟩,⟨Z794,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2369,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1873 37),Z2643⟩,⟨⟨(R Z375 u136 136),(R (R Z3918 u14 14) u78 78),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1222,Z2048,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u91 Z557 91),Z4071,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u85 Z1488 85),Z2257,(R u121 Z3028 121)⟩,⟨(R Z824 u78 78),Z1732,(R u63 (R u47 Z2398 47) 63),Z3318⟩⟩,⟨⟨⟨Z150,Z3668,Z150,Z150⟩,(R u85 Z1107 85),(R Z1931 u166 166),Z2687⟩,⟨⟨(R u65 Z440 65),(R (R Z3944 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2080 57),Z2895⟩,⟨⟨Z613,Z4117,Z613,Z613⟩,Z1530,Z2274,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z922,(R Z1763 u97 97),Z2479,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z970 91),Z1810,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z183,Z3773,Z183,Z183⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R Z2778 u53 53)⟩,⟨⟨Z501,Z3977,Z501,Z501⟩,(R u92 (R u91 Z1375 91) 92),Z2158,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z761,Z4151,Z761,Z761⟩,(R u91 Z1584 91),Z2341,Z3198⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3548,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1849,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z335,Z3897,Z335,Z335⟩,Z1201,Z2028,Z2812⟩,⟨⟨(R u91 Z541 91),Z4039,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u92 Z1446 92),(R Z2218 u111 111),(R u121 Z2945 121)⟩,⟨(R Z798 u14 14),(R u92 Z1638 92),(R Z2380 u78 78),Z3304⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1889 101),Z2674⟩,⟨⟨Z402,Z3925,Z402,Z402⟩,Z1227,Z2054,Z2869⟩,⟨⟨Z566,Z4077,Z566,Z566⟩,Z1500,Z2261,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z883,Z1749,(R u63 (R u47 Z2402 47) 63),Z3323⟩⟩,⟨⟨⟨Z156,Z3691,Z156,Z156⟩,(R u85 Z1111 85),(R u101 Z1935 101),Z2692⟩,⟨⟨(R u65 Z449 65),(R (R Z3951 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1296,(R u121 Z2100 121),Z2899⟩,⟨⟨Z657,Z4124,Z657,Z657⟩,Z1544,(R u37 Z2281 37),(R (R Z3155 u117 117) u127 127)⟩,⟨Z928,Z1773,(R Z2485 u111 111),Z3424⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,(R u91 Z980 91),(R Z1817 u97 97),Z2586⟩,⟨⟨Z188,Z3816,Z188,Z188⟩,Z1180,(R u101 Z2000 101),Z2793⟩,⟨⟨(R Z508 u78 78),Z4019,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u92 (R u91 Z1423 91) 92),Z2167,(R u121 Z2933 121)⟩,⟨(R Z776 u111 111),(R Z1603 u127 127),(R Z2352 u14 14),Z3206⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3557,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1023 92),Z1854,Z2625⟩,⟨⟨(R Z347 u69 69),Z3906,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1206,Z2033,(R u63 Z2823 63)⟩,⟨⟨(R u91 Z546 91),Z4043,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u21 Z1455 21),(R Z2222 u111 111),(R u121 Z2977 121)⟩,⟨Z809,Z1656,(R u47 Z2387 47),Z3308⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1080 21),Z1905,Z2678⟩,⟨⟨Z406,Z3931,Z406,Z406⟩,Z1235,Z2058,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4106,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,Z1511,Z2265,(R u92 Z3094 92)⟩,⟨Z898,Z1753,(R u47 Z2439 47),Z3328⟩⟩,⟨⟨⟨Z160,Z3742,Z160,Z160⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2699⟩,⟨⟨Z462,(R (R Z3957 u14 14) u78 78),Z462,Z462⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2112 u97 97),Z2906⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4130,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R Z1551 u78 78),(R u47 (R u37 Z2291 37) 47),Z3178⟩,⟨(R Z932 u81 81),Z1785,(R u57 Z2490 57),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,Z1825,Z2591⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3823,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1189,Z2017,Z2797⟩,⟨⟨Z513,Z4025,Z513,Z513⟩,(R u92 (R u91 Z1427 91) 92),(R u47 Z2181 47),(R u121 Z2937 121)⟩,⟨Z784,Z1614,Z2358,Z3210⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3603,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,Z1867,Z2636⟩,⟨⟨Z353,Z3910,Z353,Z353⟩,Z1217,Z2043,Z2839⟩,⟨⟨Z551,Z4067,Z551,Z551⟩,(R u85 Z1475 85),Z2253,(R u121 Z2981 121)⟩,⟨Z813,Z1726,(R u47 Z2391 47),(R Z3313 u127 127)⟩⟩,⟨⟨⟨Z139,Z3661,Z139,Z139⟩,(R u85 Z1103 85),(R u37 Z1910 37),Z2683⟩,⟨⟨(R u1 Z421 1),Z3937,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1256 u17 17) u27 27),(R u57 Z2067 57),Z2887⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4112,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R Z1521 u14 14),Z2269,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z903,Z1758,Z2472,Z3376⟩⟩,⟨⟨⟨Z172,Z3749,Z172,Z172⟩,(R u21 Z1142 21),Z1958,Z2766⟩,⟨⟨Z474,Z3964,Z474,Z474⟩,(R u92 Z1328 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2910⟩,⟨⟨(R u47 Z728 47),Z4137,(R u47 Z728 47),(R u47 Z728 47)⟩,(R u63 Z1557 63),(R u101 Z2320 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z943,Z1796,Z2541,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z962 u17 17) u27 27),Z1801,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z179,Z3757,Z179,Z179⟩,(R u85 Z1159 85),(R u37 Z1970 37),Z2771⟩,⟨⟨Z489,Z3972,Z489,Z489⟩,(R u92 (R u91 Z1370 91) 92),Z2150,(R u57 Z2926 57)⟩,⟨⟨Z752,Z4145,Z752,Z752⟩,(R u63 Z1573 63),Z2332,Z3192⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1010 u28 28) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2607⟩,⟨⟨(R Z322 u5 5),Z3868,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1197,Z2023,(R Z2804 u117 117)⟩,⟨⟨Z530,Z4032,Z530,Z530⟩,(R u92 Z1436 92),Z2205,(R u121 Z2942 121)⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2372,Z3301⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u37 Z1875 37),Z2644⟩,⟨⟨Z396,Z3919,Z396,Z396⟩,Z1223,Z2049,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u91 Z558 91),Z4072,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1490 85),Z2258,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z825 u78 78),(R Z1734 u33 33),(R u63 (R u47 Z2399 47) 63),Z3319⟩⟩,⟨⟨⟨Z151,Z3670,Z151,Z151⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2688⟩,⟨⟨(R u65 Z441 65),(R (R Z3946 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R Z2086 u33 33),Z2896⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4120,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,Z1533,Z2275,(R u121 Z3137 121)⟩,⟨Z924,Z1765,(R Z2482 u111 111),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z971 91),Z1811,Z2579⟩,⟨⟨Z185,Z3774,Z185,Z185⟩,(R u85 Z1169 85),(R u101 Z1988 101),Z2790⟩,⟨⟨Z505,Z3978,Z505,Z505⟩,(R u91 Z1393 91),Z2164,(R u121 Z2930 121)⟩,⟨⟨(R Z772 u111 111),Z4152,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u91 Z1585 91),Z2343,Z3199⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1850,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z343,Z3900,Z343,Z343⟩,Z1202,Z2029,Z2813⟩,⟨⟨Z543,Z4040,Z543,Z543⟩,Z1447,(R Z2219 u111 111),(R u121 Z2973 121)⟩,⟨(R Z799 u14 14),(R u92 Z1644 92),(R u47 Z2383 47),Z3305⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u101 Z1891 101),Z2675⟩,⟨⟨Z403,Z3928,Z403,Z403⟩,Z1228,Z2055,Z2875⟩,⟨⟨Z567,Z4103,Z567,Z567⟩,Z1501,Z2262,Z3052⟩,⟨Z894,Z1750,(R u47 Z2404 47),Z3325⟩⟩,⟨⟨⟨Z157,Z3694,Z157,Z157⟩,(R u85 Z1112 85),(R u101 Z1936 101),Z2696⟩,⟨⟨(R u65 Z450 65),(R (R Z3952 u14 14) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1305,(R u121 Z2102 121),Z2900⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,(R Z1547 u78 78),(R u37 Z2284 37),Z3158⟩,⟨Z929,Z1774,(R Z2486 u111 111),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,Z981,Z1818,Z2588⟩,⟨⟨Z191,Z3817,Z191,Z191⟩,Z1182,(R Z2009 u111 111),Z2794⟩,⟨⟨(R Z510 u78 78),Z4022,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u92 (R u91 Z1424 91) 92),Z2168,(R u121 Z2934 121)⟩,⟨Z777,Z1606,(R Z2353 u14 14),Z3207⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1024 92),Z1855,Z2626⟩,⟨⟨(R Z348 u69 69),Z3907,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1214,Z2034,(R u63 Z2824 63)⟩,⟨⟨Z547,Z4046,Z547,Z547⟩,(R u21 Z1456 21),Z2250,(R u121 Z2978 121)⟩,⟨Z810,Z1712,(R u63 (R u47 Z2388 47) 63),Z3309⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),(R u37 Z1906 37),Z2679⟩,⟨⟨(R u1 Z408 1),Z3932,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),Z2060,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4107,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1513,Z2266,(R u92 Z3097 92)⟩,⟨Z899,Z1754,(R u47 Z2444 47),Z3351⟩⟩,⟨⟨⟨Z161,Z3745,Z161,Z161⟩,(R u21 Z1131 21),(R u101 Z1940 101),Z2753⟩,⟨⟨Z463,(R (R Z3958 u14 14) u78 78),Z463,Z463⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2117,Z2907⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4131,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R Z1552 u78 78),(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z934 u81 81),(R Z1787 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,Z1831,Z2592⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3824,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1191,Z2018,Z2798⟩,⟨⟨Z516,Z4026,Z516,Z516⟩,(R u92 (R u91 Z1428 91) 92),(R u47 Z2183 47),(R u121 Z2938 121)⟩,⟨Z785,Z1620,Z2361,(R u63 Z3226 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3604,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),Z1868,Z2639⟩,⟨⟨Z371,Z3914,Z371,Z371⟩,Z1218,Z2044,Z2842⟩,⟨⟨(R u91 Z554 91),Z4068,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1481 85),Z2254,(R u121 Z2982 121)⟩,⟨Z821,Z1727,(R u63 (R u47 Z2392 47) 63),(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,(R u85 Z1104 85),(R u37 Z1911 37),Z2684⟩,⟨⟨(R Z429 u137 137),Z3938,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 (R u91 Z1265 91) 121),(R u57 Z2070 57),Z2888⟩,⟨⟨(R u92 Z601 92),Z4114,(R u92 Z601 92),(R u92 Z601 92)⟩,(R Z1524 u14 14),Z2271,(R u57 Z3111 57)⟩,⟨(R Z906 u17 17),(R Z1759 u97 97),Z2473,Z3385⟩⟩,⟨⟨⟨Z174,Z3752,Z174,Z174⟩,(R u21 Z1144 21),(R u37 Z1959 37),Z2767⟩,⟨⟨Z475,Z3966,Z475,Z475⟩,Z1331,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2911⟩,⟨⟨(R u47 Z731 47),Z4138,(R u47 Z731 47),(R u47 Z731 47)⟩,Z1561,(R u101 Z2322 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z946,Z1797,Z2547,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,Z1808,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z180,Z3765,Z180,Z180⟩,(R u85 Z1166 85),(R u47 (R u37 Z1972 37) 47),(R Z2776 u53 53)⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,(R u92 (R u91 Z1372 91) 92),Z2154,(R u57 Z2927 57)⟩,⟨⟨Z753,Z4146,Z753,Z753⟩,(R Z1574 u27 27),Z2335,Z3193⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1845,Z2610⟩,⟨⟨Z331,Z3895,Z331,Z331⟩,Z1199,Z2024,Z2806⟩,⟨⟨(R Z533 u27 27),Z4035,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u92 Z1438 92),Z2211,(R u121 Z2943 121)⟩,⟨Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2377 u78 78),Z3302⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u37 Z1879 37),Z2645⟩,⟨⟨Z400,Z3922,Z400,Z400⟩,Z1224,Z2051,Z2859⟩,⟨⟨Z560,Z4075,Z560,Z560⟩,(R u85 Z1493 85),Z2259,(R u121 Z3039 121)⟩,⟨(R Z826 u78 78),(R Z1735 u33 33),(R u47 Z2400 47),Z3321⟩⟩,⟨⟨⟨Z152,Z3689,Z152,Z152⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2689⟩,⟨⟨(R u65 Z443 65),(R (R Z3949 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1293,(R u121 Z2093 121),Z2897⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4121,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,Z1539,Z2276,(R u121 Z3138 121)⟩,⟨Z925,Z1770,(R Z2483 u111 111),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R Z1813 u97 97),Z2580⟩,⟨⟨Z186,Z3810,Z186,Z186⟩,(R u85 Z1170 85),(R u101 Z1996 101),Z2791⟩,⟨⟨(R Z506 u78 78),Z3979,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u92 (R u91 Z1421 91) 92),Z2165,(R u121 Z2931 121)⟩,⟨⟨(R Z773 u111 111),Z4162,(R Z773 u111 111),(R Z773 u111 111)⟩,(R u91 Z1591 91),Z2346,Z3204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1017 92),Z1851,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z344,Z3901,Z344,Z344⟩,Z1203,Z2030,(R u63 Z2814 63)⟩,⟨⟨(R u91 Z544 91),Z4041,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u21 Z1449 21),Z2220,(R u121 Z2974 121)⟩,⟨(R Z801 u14 14),Z1646,(R u63 (R u47 Z2385 47) 63),Z3306⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u101 Z1895 101),Z2676⟩,⟨⟨Z404,Z3929,Z404,Z404⟩,Z1229,Z2056,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z570,Z4104,Z570,Z570⟩,Z1504,Z2263,(R u92 Z3088 92)⟩,⟨Z896,Z1751,Z2435,Z3326⟩⟩,⟨⟨⟨Z158,Z3697,Z158,Z158⟩,Z1128,(R u101 Z1937 101),Z2697⟩,⟨⟨Z455,(R (R Z3953 u14 14) u78 78),Z455,Z455⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z2901⟩,⟨⟨Z663,Z4126,Z663,Z663⟩,(R Z1549 u78 78),(R u47 (R u37 Z2287 37) 47),Z3166⟩,⟨(R Z930 u81 81),Z1775,Z2487,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z982 91),Z1819,Z2589⟩,⟨⟨Z192,Z3820,Z192,Z192⟩,Z1187,Z2011,Z2795⟩,⟨⟨(R Z511 u78 78),Z4023,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u92 (R u91 Z1425 91) 92),Z2169,(R u121 Z2935 121)⟩,⟨Z782,Z1608,(R Z2354 u14 14),Z3208⟩⟩,⟨⟨⟨Z87,Z3598,Z87,Z87⟩,Z1027,Z1865,Z2627⟩,⟨⟨(R Z349 u69 69),Z3908,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1215,Z2035,(R Z2829 u53 53)⟩,⟨⟨(R u91 Z548 91),Z4047,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u21 Z1458 21),Z2251,(R u121 Z2979 121)⟩,⟨Z811,Z1723,(R u47 Z2389 47),Z3310⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),(R u37 Z1907 37),Z2680⟩,⟨⟨(R u1 Z415 1),Z3933,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),Z2061,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4110,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1515,Z2267,Z3099⟩,⟨Z900,Z1755,Z2450,Z3357⟩⟩,⟨⟨⟨Z163,Z3746,Z163,Z163⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2764⟩,⟨⟨Z469,(R (R Z3959 u14 14) u78 78),Z469,Z469⟩,(R u92 Z1325 92),Z2124,Z2908⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4133,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1553,(R u101 Z2310 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z936,(R Z1788 u33 33),(R u121 Z2516 121),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2593⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3825,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1193,Z2019,Z2799⟩,⟨⟨Z517,Z4027,Z517,Z517⟩,(R u92 (R u91 Z1429 91) 92),(R u47 Z2188 47),(R u121 Z2939 121)⟩,⟨Z786,(R (R Z1627 u28 28) u160 160),Z2366,(R u63 (R u47 Z3227 47) 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3608,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),Z1869,Z2641⟩,⟨⟨Z372,Z3915,Z372,Z372⟩,Z1220,Z2045,Z2851⟩,⟨⟨(R u91 Z555 91),Z4069,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u85 Z1482 85),Z2255,Z2998⟩,⟨Z822,Z1728,(R u63 (R u47 Z2394 47) 63),(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z146,Z3665,Z146,Z146⟩,(R u85 Z1105 85),(R u37 Z1913 37),Z2685⟩,⟨⟨(R u65 Z434 65),(R (R Z3940 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u57 Z2074 57),Z2889⟩,⟨⟨(R u92 Z603 92),Z4115,(R u92 Z603 92),(R u92 Z603 92)⟩,(R Z1525 u14 14),Z2272,(R u57 Z3112 57)⟩,⟨(R Z908 u17 17),(R Z1760 u97 97),Z2474,Z3412⟩⟩,⟨⟨⟨Z176,Z3753,Z176,Z176⟩,(R Z1154 u151 151),(R u47 (R u37 Z1960 37) 47),Z2768⟩,⟨⟨Z479,Z3969,Z479,Z479⟩,Z1339,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨(R u47 Z734 47),Z4139,(R u47 Z734 47),(R u47 Z734 47)⟩,(R u63 Z1562 63),(R Z2325 u111 111),Z3186⟩,⟨Z955,Z1798,Z2548,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3491,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z969,Z1809,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z182,Z3769,Z182,Z182⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R Z2777 u53 53)⟩,⟨⟨Z500,Z3974,Z500,Z500⟩,(R u92 (R u91 Z1373 91) 92),Z2156,(R u57 Z2928 57)⟩,⟨⟨Z755,Z4150,Z755,Z755⟩,(R u91 Z1580 91),Z2340,Z3194⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1846,Z2613⟩,⟨⟨Z334,(R (R Z3896 u14 14) u78 78),Z334,Z334⟩,Z1200,Z2025,(R u63 Z2811 63)⟩,⟨⟨(R Z538 u27 27),Z4038,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u92 Z1439 92),(R Z2217 u111 111),(R u121 Z2944 121)⟩,⟨Z797,(R u92 Z1637 92),(R Z2379 u78 78),Z3303⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2646⟩,⟨⟨Z401,Z3923,Z401,Z401⟩,Z1226,Z2052,Z2863⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,Z1496,Z2260,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z829 u78 78),(R Z1737 u33 33),(R u63 (R u47 Z2401 47) 63),Z3322⟩⟩,⟨⟨⟨Z155,Z3690,Z155,Z155⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z2690⟩,⟨⟨(R u65 Z447 65),(R (R Z3950 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1294,(R u121 Z2096 121),Z2898⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,Z1541,(R u47 (R u37 Z2278 37) 47),(R u121 Z3150 121)⟩,⟨Z927,Z1771,(R Z2484 u111 111),Z3422⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3500,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u91 Z979 91),(R Z1814 u97 97),Z2583⟩,⟨⟨Z187,Z3813,Z187,Z187⟩,(R u85 Z1171 85),(R u101 Z1997 101),Z2792⟩,⟨⟨(R Z507 u78 78),Z4017,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u92 (R u91 Z1422 91) 92),Z2166,(R u121 Z2932 121)⟩,⟨⟨(R Z775 u111 111),Z4163,(R Z775 u111 111),(R Z775 u111 111)⟩,(R u91 Z1596 91),(R Z2351 u14 14),Z3205⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1020 92),Z1853,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z346,Z3903,Z346,Z346⟩,Z1205,Z2031,(R u63 Z2815 63)⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,(R u21 Z1452 21),(R Z2221 u111 111),(R u121 Z2975 121)⟩,⟨Z808,(R u92 Z1649 92),(R u47 Z2386 47),Z3307⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1078 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2677⟩,⟨⟨Z405,Z3930,Z405,Z405⟩,Z1230,Z2057,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z576,Z4105,Z576,Z576⟩,Z1507,Z2264,(R u92 Z3091 92)⟩,⟨Z897,Z1752,(R u47 Z2437 47),Z3327⟩⟩,⟨⟨⟨Z159,Z3703,Z159,Z159⟩,Z1129,(R u101 Z1938 101),Z2698⟩,⟨⟨Z459,(R (R Z3954 u14 14) u78 78),Z459,Z459⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z2903⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4129,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R Z1550 u78 78),(R u47 (R u37 Z2290 37) 47),Z3168⟩,⟨(R Z931 u81 81),Z1782,Z2488,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z985 u81 81),Z1822,Z2590⟩,⟨⟨Z193,Z3821,Z193,Z193⟩,Z1188,Z2016,Z2796⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,(R u92 (R u91 Z1426 91) 92),Z2170,(R u121 Z2936 121)⟩,⟨Z783,Z1609,Z2356,Z3209⟩⟩,⟨⟨⟨Z88,Z3601,Z88,Z88⟩,(R u92 Z1029 92),Z1866,Z2630⟩,⟨⟨(R Z352 u69 69),Z3909,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1216,Z2042,Z2838⟩,⟨⟨(R u91 Z550 91),Z4048,(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1470 u157 157),Z2252,(R u121 Z2980 121)⟩,⟨Z812,Z1724,(R u63 (R u47 Z2390 47) 63),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u37 Z1908 37),Z2681⟩,⟨⟨(R u1 Z420 1),Z3936,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1254 57),Z2064,Z2886⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4111,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1518,Z2268,Z3105⟩,⟨Z901,Z1757,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3372⟩⟩,⟨⟨⟨Z164,Z3747,Z164,Z164⟩,(R u21 Z1140 21),Z1957,Z2765⟩,⟨⟨Z473,Z3963,Z473,Z473⟩,(R u92 Z1326 92),Z2135,Z2909⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,Z1556,(R u101 Z2311 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z942,(R Z1791 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2594⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3854,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1194,Z2021,(R Z2802 u117 117)⟩,⟨⟨Z519,Z4030,Z519,Z519⟩,(R u92 (R u91 Z1430 91) 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨Z787,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2367,(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3610,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1050 21),Z1870,Z2642⟩,⟨⟨Z373,Z3916,Z373,Z373⟩,Z1221,Z2046,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z556,Z4070,Z556,Z556⟩,(R u85 Z1487 85),Z2256,(R u121 Z3027 121)⟩,⟨Z823,Z1729,(R u47 Z2395 47),Z3317⟩⟩,⟨⟨⟨Z149,Z3666,Z149,Z149⟩,(R u85 Z1106 85),(R u37 Z1914 37),Z2686⟩,⟨⟨(R u65 Z437 65),(R (R Z3943 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2076 57),Z2893⟩,⟨⟨(R u92 Z605 92),Z4116,(R u92 Z605 92),(R u92 Z605 92)⟩,(R Z1526 u14 14),Z2273,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z921,(R Z1761 u97 97),Z2477,Z3413⟩⟩,⟨⟨⟨Z177,Z3755,Z177,Z177⟩,(R u85 Z1156 85),(R u37 Z1961 37),Z2769⟩,⟨⟨(R Z480 u14 14),Z3970,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u92 (R u91 Z1368 91) 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨(R u47 Z743 47),Z4141,(R u47 Z743 47),(R u47 Z743 47)⟩,(R u63 Z1563 63),Z2329,Z3187⟩,⟨(R (R Z957 u17 17) u27 27),Z1799,Z2551,Z3473⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
