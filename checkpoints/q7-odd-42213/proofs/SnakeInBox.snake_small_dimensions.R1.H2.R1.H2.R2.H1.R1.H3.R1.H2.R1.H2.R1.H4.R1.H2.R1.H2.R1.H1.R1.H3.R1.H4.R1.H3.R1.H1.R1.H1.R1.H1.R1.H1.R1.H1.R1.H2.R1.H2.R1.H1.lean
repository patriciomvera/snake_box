import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2634916 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288703013) (lf 122610110881943) (lf 3457297)) (node (lf 92919001325701) (lf 104465954168998) (lf 69825498701855) (lf 3490121)) (node (lf 30238650327059) (lf 125908377182341) (lf 132506789388489) (lf 3359103)) (node (lf 123156108116112) (lf 13758931085) (lf 1007699) (lf 109963377180726))) (node (node (lf 4630585349) (lf 16040468655) (lf 119311441666201) (lf 3522847)) (node (lf 112711552966797) (lf 8254873627) (lf 1843297) (lf 3178845)) (node (lf 963853893275631750) (lf 127007083520135) (lf 7584194661) (lf 109961363914776)) (node (lf 125905692598437) (lf 16040714439) (lf 1007707) (lf 2031811))) (node (node (lf 1543626759) (lf 7583703081) (lf 8255135771) (lf 3309867)) (node (lf 82814444134824463330082835) (lf 69823216705567) (lf 1876069) (lf 3408231)) (node (lf 17044376608787) (lf 119310502125705) (lf 69826438291535) (lf 131951865233436)) (node (lf 127005875314855) (lf 62128917192721) (lf 141304358887615) (lf 2031828))) (node (node (lf 40134925950983) (lf 29140480991253) (lf 121510733455517) (lf 3277119)) (node (lf 117108257235077) (lf 581699) (lf 130857454854310) (lf 3539313)) (node (lf 103914386186381) (lf 1925339) (lf 62129722499121) (lf 1736867)) (node (lf 8560118009301034123428) (lf 132506252353681) (lf 3187075) (lf 15435915366)))) (node (node (node (lf 1204357) (lf 7315234829) (lf 999917878962077846) (lf 3375385)) (node (lf 110511187435657) (lf 101717107875993) (lf 69825364418639) (lf 3244363)) (node (lf 47830836371463) (lf 47834058006599) (lf 136905372803241) (lf 3473791)) (node (lf 1351843) (lf 5436465223) (lf 679987) (lf 125356540198966))) (node (node (lf 9463472261) (lf 12819226767) (lf 136903762026697) (lf 3211559)) (node (lf 43432789794823) (lf 12819325083) (lf 1585320401457348688) (lf 3408225)) (node (lf 153933305790484) (lf 7896134315035445444742) (lf 7584194605) (lf 126454038577176)) (node (lf 56628003282983) (lf 1712209) (lf 8255135803) (lf 125357748158536))) (node (node (lf 10134560903) (lf 97318524493969) (lf 122060556427418) (lf 3391797)) (node (lf 1220629) (lf 96114251522628260181950494) (lf 1603336999258325028) (lf 3539303)) (node (lf 10404369013426501148690) (lf 8560262138234951729288) (lf 110621361574202983892762670) (lf 13422362654)) (node (lf 8486285992611741450374) (lf 114912858284177) (lf 140754603065534) (lf 131955757547606))) (node (node (lf 22541666230281) (lf 1387137825643986964) (lf 121510330736797) (lf 3440961)) (node (lf 7822230220957683957892) (lf 1630403) (lf 130857387475110) (lf 3539315)) (node (lf 34636696870935) (lf 6241787981) (lf 1657386792661942320) (lf 2031779)) (node (lf 8560118009301034107016) (lf 6107586579) (lf 3260675) (lf 16107044971)))) (node (node (node (lf 1597575) (lf 3288719399) (lf 123709622509781) (lf 3490073)) (node (lf 9887797121270329483268) (lf 136901614280857) (lf 123710025195735) (lf 3342673)) (node (lf 100615582834835) (lf 56630687948871) (lf 8855486620552901755048) (lf 100065222246416)) (node (lf 55528357437477) (lf 6375989319) (lf 2039989) (lf 16644489270))) (node (node (lf 10000375941) (lf 3288719401) (lf 123709622395033) (lf 3408169)) (node (lf 10035389090457605750792) (lf 4228341791) (lf 141302345474209) (lf 3514795)) (node (lf 88520954929301) (lf 44535120453701) (lf 132507057823917) (lf 139648178307096)) (node (lf 56628540203047) (lf 53331750412305) (lf 208915397443676) (lf 139651399532616))) (node (node (lf 13355835527) (lf 132503030833297) (lf 6241869853) (lf 3522869)) (node (lf 29138736029701) (lf 139650796044462) (lf 1612349146651181094) (lf 3285391)) (node (lf 102265051635858) (lf 745549) (lf 140203907735727) (lf 15301640222)) (node (lf 1333091880732508196) (lf 132505178579145) (lf 141304358969585) (lf 131956428636256))) (node (node (lf 79791760605864921497911300) (lf 1396149973036711958) (lf 53332690034775) (lf 3547567)) (node (lf 30238247673875) (lf 11953832472922519257092) (lf 128108608659625) (lf 3219847)) (node (lf 10551960982613777399830) (lf 7315497029) (lf 141303419314353) (lf 117659019165736)) (node (lf 10994736881380318609442) (lf 1761367) (lf 3416479) (lf 17047576702)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 123709622509769) (lf 3490077)) (node (lf 112710479126669) (lf 1116994424628740248) (lf 140202833862863) (lf 3473751)) (node (lf 118209782161559) (lf 127007486189767) (lf 1007723) (lf 16644177936)) (node (lf 55528894341157) (lf 14027448519) (lf 17249018041) (lf 14362001475))) (node (node (lf 7231862348606289805445) (lf 3288703017) (lf 9150562459341049888920) (lf 3522857)) (node (lf 7674638256168252850312) (lf 8523341879) (lf 9445746397716005126304) (lf 3424613)) (node (lf 7969822186296669536392) (lf 1477224663142154248) (lf 1957999) (lf 14228357148)) (node (lf 88859811120685952352403462) (lf 53331750395921) (lf 1720444884832075838) (lf 15436775526))) (node (node (lf 1122313) (lf 3557187603) (lf 6241755165) (lf 3473719)) (node (lf 117108257235091) (lf 21475344432) (lf 131407277777095) (lf 3408241)) (node (lf 51129237069845) (lf 1679555) (lf 9372022478413690945710) (lf 17046683678)) (node (lf 101716705222823) (lf 132505178579089) (lf 141304291852528) (lf 15301697636))) (node (node (lf 110511187370119) (lf 105015777091735) (lf 69825498701911) (lf 3293511)) (node (lf 47830836387863) (lf 112713432342661) (lf 136904835915977) (lf 3441021)) (node (lf 123705863938201) (lf 14832771277) (lf 9445818464107209818288) (lf 139649252048936)) (node (lf 1532079) (lf 1540278906820018198) (lf 3383707) (lf 1532079))))) (node (node (node (node (lf 155653) (lf 3288702989) (lf 119311441649815) (lf 3358995)) (node (lf 110511187370117) (lf 104465954168982) (lf 69825364451415) (lf 3539273)) (node (lf 47830836371475) (lf 8412634141899923931268) (lf 132506789388457) (lf 3383707)) (node (lf 123156108083344) (lf 15906611405) (lf 1007667) (lf 14228570166))) (node (node (lf 2483134469) (lf 12819226791) (lf 136903762043033) (lf 3178789)) (node (lf 918828892453707908) (lf 11585104751532957909018) (lf 1585320401457348688) (lf 3342685)) (node (lf 963870385950048390) (lf 127008023109831) (lf 62129722662989) (lf 14228324376)) (node (lf 8412526040113556504708) (lf 13893165199) (lf 1007675) (lf 17047249022))) (node (node (lf 2617434119) (lf 62125695639569) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 10134659219) (lf 69823216672815) (lf 59930162274341) (lf 3424615)) (node (lf 32437673631771) (lf 114912455598217) (lf 69826438291503) (lf 16644276252)) (node (lf 127004935774343) (lf 101553901283135817486237712) (lf 141304358756543) (lf 17047388286))) (node (node (lf 22541666164741) (lf 169328347856932) (lf 123709890928845) (lf 3350935)) (node (lf 117108525670533) (lf 680003) (lf 1071984270166769830) (lf 3359091)) (node (lf 8117288054694580748428) (lf 1053962173398220994) (lf 1657386792662171728) (lf 1925283)) (node (lf 8560081976655523119240) (lf 8855446076609906966728) (lf 3195139) (lf 131956831289446)))) (node (node (node (lf 1335429) (lf 11879686309) (lf 122060287959190) (lf 3408153)) (node (lf 110512261177481) (lf 136901614297257) (lf 52232641437727) (lf 3293515)) (node (lf 47832447049751) (lf 56630151028807) (lf 132506789159081) (lf 3506559)) (node (lf 1368227) (lf 6376005711) (lf 1666398938913718322) (lf 126456051843126))) (node (node (lf 10000343173) (lf 16040583343) (lf 119311307448473) (lf 3227943)) (node (lf 113261375774854) (lf 103916332548268) (lf 193520556818512) (lf 3440993)) (node (lf 1261021641035644936) (lf 8486430125394151096454) (lf 7315693645) (lf 10201423896)) (node (lf 30239321546759) (lf 53331750412361) (lf 208915397443676) (lf 126457259802696))) (node (node (lf 11208302727) (lf 132503030849705) (lf 1810525) (lf 3424565)) (node (lf 29138736029715) (lf 140200551866551) (lf 1062977070777794724) (lf 3309933)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 140203907735783) (lf 1736734)) (node (lf 8486322024707295297670) (lf 132506252353743) (lf 140754602934462) (lf 16644751446))) (node (node (lf 40133852274697) (lf 169328347742228) (lf 1008927827197264028) (lf 3473729)) (node (lf 7822230220957885309060) (lf 1613893) (lf 132506789404901) (lf 3252619)) (node (lf 52228882882575) (lf 7315529805) (lf 1657386792527724592) (lf 17046986878)) (node (lf 385069) (lf 14564368581) (lf 3293443) (lf 16108052592)))) (node (node (node (lf 1335443) (lf 4228259887) (lf 119311441764553) (lf 3522841)) (node (lf 86321394720901) (lf 136901614182553) (lf 140202833862875) (lf 3359063)) (node (lf 118207768879251) (lf 56630687883271) (lf 9150634525732254580904) (lf 109960827043856)) (node (lf 29139809902597) (lf 7449731143) (lf 1876181) (lf 139650191573046))) (node (node (lf 13221601413) (lf 62125695688745) (lf 136904298930329) (lf 3424553)) (node (lf 6493974569610265067656) (lf 8523341883) (lf 9445746397716005191888) (lf 3539297)) (node (lf 6789122479188201341064) (lf 40136939708425) (lf 132507057627309) (lf 10469228572)) (node (lf 56628540137479) (lf 53331750395977) (lf 25502253148) (lf 14363033686))) (node (node (lf 11208417415) (lf 132503030800529) (lf 6510321741) (lf 3359031)) (node (lf 29139004465157) (lf 21475344432) (lf 1612345298024710182) (lf 3309935)) (node (lf 119859250954395) (lf 745551) (lf 140203773452495) (lf 15435874334)) (node (lf 1333088032240467976) (lf 114912724066449) (lf 141304358969569) (lf 16644833376))) (node (node (lf 92918464454791) (lf 1396146124410372118) (lf 69825498701915) (lf 3227973)) (node (lf 47830433718291) (lf 11953940561512599404548) (lf 136905372803303) (lf 3375485)) (node (lf 10551960982613777399822) (lf 7315628109) (lf 9445818464107210014928) (lf 123156577386536)) (node (lf 1433773) (lf 47834326425623) (lf 3449251) (lf 16644964464)))) (node (node (node (lf 872488965) (lf 7449600047) (lf 136904298930391) (lf 3522845)) (node (lf 112711552868493) (lf 1116994424494424216) (lf 140202699612375) (lf 3490135)) (node (lf 118209782145171) (lf 113812943986823) (lf 1941739) (lf 139647641436176)) (node (lf 55528894275589) (lf 14966989007) (lf 16711884985) (lf 16107044931))) (node (node (lf 1105927) (lf 3288702993) (lf 1794139) (lf 3162411)) (node (lf 7674638256168252833928) (lf 4228243487) (lf 9445746397715736690848) (lf 3457381)) (node (lf 7969822190145161576584) (lf 1477224663142137864) (lf 69826572574823) (lf 117658213859356)) (node (lf 100617059377319) (lf 62128917192777) (lf 1720444884831944766) (lf 1736811))) (node (node (lf 13745036271623) (lf 3959873587) (lf 12839366271999406604316) (lf 3506487)) (node (lf 117108525670547) (lf 21475344432) (lf 128108608413863) (lf 3457393)) (node (lf 1279072873654468628) (lf 1794253) (lf 1974385) (lf 12215148598)) (node (lf 128104447402121) (lf 132506252353737) (lf 141304291786976) (lf 131956697071716))) (node (node (lf 84122371432581) (lf 101717107859607) (lf 53332690001951) (lf 3408201)) (node (lf 30238247673863) (lf 117111478853765) (lf 136904835915945) (lf 3473789)) (node (lf 123705863938193) (lf 15906513101) (lf 9445818464106941382832) (lf 14228553780)) (node (lf 1925295) (lf 1540282755446259734) (lf 3178761) (lf 1925295))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 122609976533143) (lf 3178773)) (node (lf 110512261111941) (lf 101167352037526) (lf 52232909938719) (lf 3162443)) (node (lf 47832446984211) (lf 8412670172895966150788) (lf 136904835899561) (lf 3408255)) (node (lf 303139) (lf 8707854109071898083468) (lf 811091) (lf 117659958689846))) (node (node (lf 2483200005) (lf 11745419407) (lf 123709622493385) (lf 3227941)) (node (lf 25840603766799) (lf 12819341499) (lf 1585320401457348688) (lf 3318163)) (node (lf 1253401) (lf 118211393151111) (lf 62129722662957) (lf 117657945423896)) (node (lf 1368103) (lf 16040845519) (lf 8523833435) (lf 14228717640))) (node (node (lf 4764917767) (lf 7583703057) (lf 14967087323) (lf 3211569)) (node (lf 10403111059) (lf 69823216672799) (lf 1603340847750594628) (lf 3457383)) (node (lf 50029859676187) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 11274616862)) (node (lf 127005875364007) (lf 123709085573321) (lf 140203773386943) (lf 125358687682646))) (node (node (lf 40133852209157) (lf 169328347856916) (lf 123709890928797) (lf 3375425)) (node (lf 6641530511650192507012) (lf 811075) (lf 127558852591782) (lf 3391859)) (node (lf 8117414155484147122316) (lf 1679437) (lf 1657386792662171696) (lf 16107462768)) (node (lf 8560118005452542083208) (lf 6107619411) (lf 3227907) (lf 16644882534)))) (node (node (node (lf 1597573) (lf 15906250925) (lf 118761685827734) (lf 3424537)) (node (lf 110512261243017) (lf 136901614297241) (lf 69825364418591) (lf 3342667)) (node (lf 47832446984199) (lf 56630687899719) (lf 136904835670185) (lf 3539327)) (node (lf 1351717) (lf 7449747535) (lf 2040037) (lf 12214689846))) (node (node (lf 11074084997) (lf 16040452239) (lf 136903762026649) (lf 3309863)) (node (lf 44533509398537) (lf 1564735) (lf 193520556802128) (lf 3473761)) (node (lf 153933305790472) (lf 8486466157489704943750) (lf 7315693613) (lf 131951596797976)) (node (lf 56628540153895) (lf 62127843434569) (lf 25502367852) (lf 131954818023496))) (node (node (lf 13355786375) (lf 97318390276241) (lf 6510321755) (lf 3473717)) (node (lf 29139004465171) (lf 140200551833775) (lf 1892455) (lf 3211631)) (node (lf 120407060603027) (lf 8560262142083443753096) (lf 132507192058031) (lf 14362001438)) (node (lf 1384489) (lf 123709085573265) (lf 1153061708313116862) (lf 125359358771296))) (node (node (lf 40134926016521) (lf 1499191) (lf 995415378645057692) (lf 3506497)) (node (lf 1237015) (lf 55530505183301) (lf 136904835916005) (lf 3449251)) (node (lf 52231030431767) (lf 5436448781) (lf 141303419363565) (lf 100066832859176)) (node (lf 483373) (lf 14564368533) (lf 3326211) (lf 2031723)))) (node (node (node (lf 1597587) (lf 7449485359) (lf 136903762043093) (lf 3277083)) (node (lf 95117487743109) (lf 833265998702641304) (lf 123710025162959) (lf 3408215)) (node (lf 100615582834823) (lf 98530627489893313900199942) (lf 893035) (lf 14228258832)) (node (lf 55528894308389) (lf 7449862223) (lf 1745077) (lf 1736771))) (node (node (lf 11074183301) (lf 3288719377) (lf 136903761928345) (lf 3457321)) (node (lf 7674566190327676371080) (lf 4228309039) (lf 8302034753247350751392) (lf 3375461)) (node (lf 7969714099905612644488) (lf 1477224663142154308) (lf 1080994218402152620) (lf 10469531676)) (node (lf 88858040197222780681601030) (lf 62127843418185) (lf 2089087) (lf 15034122336))) (node (node (lf 13355901063) (lf 3691421747) (lf 53332555702301) (lf 3408183)) (node (lf 10182728842672787832836) (lf 21475344432) (lf 1612349146650951718) (lf 3342703)) (node (lf 119859250946194) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 16107044894)) (node (lf 1333091880732508168) (lf 132506252353741) (lf 141304358904033) (lf 139653010145376))) (node (node (lf 110510650499207) (lf 11437260579116744491030) (lf 53332690034719) (lf 3293509)) (node (lf 17044108140551) (lf 117111747322053) (lf 132506789404873) (lf 3391869)) (node (lf 10551960982613777367054) (lf 7315496973) (lf 9445818464107210014896) (lf 131952670539816)) (node (lf 1532077) (lf 1540282755446358086) (lf 3514795) (lf 139654083887216)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 123709622509721) (lf 3359007)) (node (lf 95118293049477) (lf 4228341787) (lf 140202699579599) (lf 3539287)) (node (lf 118209782145159) (lf 127008023060679) (lf 1958123) (lf 92369177608216)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 1153058409375531192) (lf 16107724912))) (node (node (lf 2617319431) (lf 7583703085) (lf 6376104027) (lf 3244331)) (node (lf 1204243) (lf 8523341871) (lf 9445746396616225063072) (lf 3539301)) (node (lf 7969822190145161560200) (lf 110514274869385) (lf 62129856897103) (lf 126454307012636)) (node (lf 127005338443943) (lf 53331750363153) (lf 1720444884026638398) (lf 1925332))) (node (node (lf 22541666164743) (lf 3691405331) (lf 123709890978005) (lf 3522871)) (node (lf 86321931657349) (lf 2621488) (lf 131407143297191) (lf 3482023)) (node (lf 1279072873654468620) (lf 1794255) (lf 62129856946225) (lf 1597603)) (node (lf 101716705222793) (lf 123709085524113) (lf 141303889133792) (lf 16644866148))) (node (node (lf 92918464454789) (lf 105015642742935) (lf 69825498701903) (lf 3424585)) (node (lf 47830433718279) (lf 125908377247941) (lf 128108608430249) (lf 3506557)) (node (lf 123705863905425) (lf 14832738501) (lf 9445818463007429755056) (lf 16644472884)) (node (lf 1053944579064430754) (lf 12617996332616565440534) (lf 3293453) (lf 1053944579064430754))))) (node (node (node (node (lf 1106053) (lf 7315234853) (lf 122060287959238) (lf 3211543)) (node (lf 92919001391241) (lf 104465886920854) (lf 69825364451359) (lf 3195211)) (node (lf 30238650327047) (lf 1630279) (lf 136905372803273) (lf 3441023)) (node (lf 319523) (lf 1695823) (lf 811059) (lf 123157516910646))) (node (node (lf 4630683653) (lf 16040452263) (lf 123709622493337) (lf 3309861)) (node (lf 43432789811215) (lf 12685107355) (lf 193520556818524) (lf 3375457)) (node (lf 1261021641035644936) (lf 127008023044231) (lf 7584194637) (lf 125354526933016)) (node (lf 30239724216359) (lf 16040714383) (lf 8523833403) (lf 117661166649416))) (node (node (lf 4765048839) (lf 91882494582086001678942224) (lf 14832853147) (lf 3375413)) (node (lf 84672462880915) (lf 69823216607263) (lf 1603340847750594596) (lf 3506535)) (node (lf 10404369013426366930962) (lf 7969930299079227113608) (lf 110621361578709332567638062) (lf 12214255646)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 140754603065566) (lf 126458199326806))) (node (node (lf 40134925950981) (lf 1387137825643986964) (lf 123709890863261) (lf 3408193)) (node (lf 7822230220957885309074) (lf 1614019) (lf 1071984270166769830) (lf 3506547)) (node (lf 8117414157133615890572) (lf 5436448837) (lf 13577312605488510795824) (lf 2031651)) (node (lf 8560118009301034123400) (lf 5839151123) (lf 3252619) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 122060220711062) (lf 3473689)) (node (lf 1155085) (lf 136901614280873) (lf 69825364353055) (lf 3178833)) (node (lf 84022336846697872777953286) (lf 47833655336967) (lf 9150666052579048063144) (lf 83572547584016)) (node (lf 29140078370853) (lf 5436465167) (lf 2040021) (lf 131953610063926))) (node (node (lf 13221568645) (lf 1450033) (lf 136904298930377) (lf 3375401)) (node (lf 10035389090457605750796) (lf 4228341815) (lf 141302345490641) (lf 3490145)) (node (lf 153933305774088) (lf 1646665) (lf 110016382146554406048989228) (lf 16644243480)) (node (lf 56627600613383) (lf 62128917192783) (lf 25502367836) (lf 16644636744))) (node (node (lf 11208351879) (lf 132503030833321) (lf 53332555816989) (lf 3506485)) (node (lf 29139004497941) (lf 105015844192430) (lf 1612349146651181126) (lf 3244399)) (node (lf 120409073885339) (lf 647245) (lf 140203907735759) (lf 15033171998)) (node (lf 26940786663461) (lf 123709085556937) (lf 140203706269886) (lf 15033262176))) (node (node (lf 40134926082057) (lf 1396149973036711974) (lf 1826911) (lf 3522881)) (node (lf 17044108140563) (lf 55530236715013) (lf 128108608659657) (lf 3187075)) (node (lf 10551960965571011592206) (lf 6241755205) (lf 141303419363537) (lf 14228455464)) (node (lf 876591) (lf 990910679573102740) (lf 3350935) (lf 2031851)))) (node (node (node (lf 873787397950718084) (lf 4228243495) (lf 119311441764505) (lf 3293467)) (node (lf 112709673787525) (lf 1116994424628740264) (lf 140202833862871) (lf 3424599)) (node (lf 118207768879239) (lf 118211393167559) (lf 909419) (lf 131951059927056)) (node (lf 55528088969221) (lf 7449731087) (lf 17249018073) (lf 1736899))) (node (node (lf 13221666949) (lf 7583703087) (lf 8265118743802991411352) (lf 3506473)) (node (lf 7674638247921714299016) (lf 4228309023) (lf 9445746397716005191840) (lf 3391845)) (node (lf 7969822190145161576596) (lf 12101424440460528091144) (lf 1067481769849749676) (lf 109961632350236)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 1720444884832075870) (lf 15302557796))) (node (node (lf 13356032135) (lf 3959857203) (lf 6510321693) (lf 3424567)) (node (lf 86321931657363) (lf 2621502) (lf 13208364209366475784230) (lf 3375473)) (node (lf 1286173) (lf 1695949) (lf 9372026984762365821102) (lf 2031646)) (node (lf 1333091880732491784) (lf 123709085556881) (lf 141303956250849) (lf 126459138850916))) (node (node (lf 92919001325703) (lf 105015777091751) (lf 53332690001999) (lf 3342661)) (node (lf 30238650343447) (lf 125907840344261) (lf 132506789404841) (lf 3416479)) (node (lf 88521223381137) (lf 14027432133) (lf 8892402629997261095088) (lf 16644374568)) (node (lf 1925293) (lf 1540282755446358038) (lf 3547567) (lf 17047683198)))) (node (node (node (lf 2483101701) (lf 11879702671) (lf 136903762043081) (lf 3408159)) (node (lf 112710479093893) (lf 8254906427) (lf 1008928926708973774) (lf 3359067)) (node (lf 819738705199775878) (lf 118210990497927) (lf 1941613) (lf 100065759117336)) (node (lf 95119098552453) (lf 14966972615) (lf 1040507) (lf 2031683))) (node (node (lf 4764803079) (lf 3288670225) (lf 6376087635) (lf 3260715)) (node (lf 1543675923) (lf 8523341855) (lf 6913040483) (lf 3359079)) (node (lf 1269787) (lf 119311039013063) (lf 62129856897071) (lf 10469859356)) (node (lf 100616656707719) (lf 62127843385361) (lf 141304358887647) (lf 16107864176))) (node (node (lf 40133852209159) (lf 1482805) (lf 123709890977949) (lf 3391803)) (node (lf 117108525703317) (lf 565315) (lf 130857454854342) (lf 3506545)) (node (lf 1279072873654419468) (lf 1925327) (lf 62129856716849) (lf 1736739)) (node (lf 6789194545579406164104) (lf 132505178546321) (lf 3162371) (lf 139653278580836))) (node (node (lf 110510650499205) (lf 855785096552431766) (lf 53332689936415) (lf 3457353)) (node (lf 47832447000599) (lf 117111747289221) (lf 136905372803301) (lf 3539325)) (node (lf 88521156264080) (lf 15906480325) (lf 1007715) (lf 139650057355316)) (node (lf 1417261) (lf 122610110881991) (lf 3326221) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd23fcc2b705ad 0x11dc1fa47fb861a 0x1bb435547fd8622 0x167c2dd47ff8c1a) (w 0x200e2c085ba9003 0x1b6435bc6f70d6d 0x17e434983fa900b 0x11ec403c12d0c12)) (q (w 0x202e23d83fa9013 0x1a4a406c49d080d 0x1c0c329480f8e06 0x204e37b86f49023) (w 0x129c2d588158d52 0x20662958453102f 0x55240dc53b0b71 0x5560b18167054e))) (q (q (w 0x58e1fb880f0c11 0xa9e2dd858304e1 0x17cc2fa87070cb6 0xfda40ec6970d36) (w 0x954138481f8b12 0x1c02411c10b1043 0x209e37988258e06 0x167c24685af0b76)) (q (w 0x125418b84089053 0x20b640986d89057 0x992417c5630b56 0x20ce2c48831819e) (w 0x133a405c0f91015 0x10d43d24835897e 0x10ac3e04837885a 0x1c8a41bc8370f5e)))) (q (q (q (w 0x20dc39787210852 0x20e637b8666906f 0x1a9a41dc6f10d0d 0x20fe380883d8e06) (w 0x1b8c2c548418956 0x1bb432546e38bf2 0x1b1436e86988c97 0x211640886469087)) (q (w 0x1672423c54b0b91 0x20f434948498a1a 0x1392252c4a51097 0x1ac4357484d8382) (w 0x12ac428c66d109f 0x192242ac2d910a7 0x216616988579072 0xa8622082a10291))) (q (q (w 0x16ea220c31d0819 0x1c0c332485b8572 0x217e38186f290bb 0x1992087c607021d) (w 0x141c2ce46079022 0x218e17a83ee90c3 0x1b5a432c65304dd 0x21a635f88678e06)) (q (w 0x1862435c60705b5 0x1a9c25546198bea 0x1904352868a90db 0x7f2437c1f106aa) (w 0x5a438c51d0aa2 0x17bc3214873863e 0xc7c206464383e2 0x21de40183f490eb))))) (q (q (q (q (w 0x132243cc1bf04fd 0xddc1a5487b8b0e 0x1bdc324487d8692 0x1da43d0801690ff) (w 0xa2414987908f43 0x220e358864e9103 0x221621084350f95 0x22143d784230f4d)) (q (w 0x11a406d83ee910b 0xb2c0fe488785ea 0x217642e87009113 0xba4439488b85b6) (w 0x223638186be90e7 0x7c2447c5a50b75 0x219c38048918c82 0x224e1d0855890cf))) (q (q (w 0xa1244ac37f0ae5 0xdf41b148978382 0x12ec25e839f088a 0x22660a68448888b) (w 0xfda44dc85d1035 0x17c432a48039006 0x57a44ec64904e2 0xa143ad489f88ae)) (q (w 0x44400b475b8316 0x22863d18793022a 0x9cc303c60705ad 0x17e432982729147) (w 0x192e32586f8914b 0x1bb437c48a784ca 0x192e32585ae9153 0x115c2d748ab84d6)))) (q (q (q (w 0x22be2348862915b 0xb72458c0890269 0xa443bd48b3845e 0xa343c142918e46) (w 0x199416b48b58e46 0x37406b8016916f 0x22ee303826e9173 0x20e437a48bd8572)) (q (w 0x18c245fc2d71073 0x98c0e886490dee 0xb72460c1950482 0x32409c48c3848a) (w 0x37409e48c581da 0x18cc3768668918f 0x232e15b874a9193 0x1b32325c64b04c5))) (q (q (w 0x20ee2a283551076 0x17d4383869b10ed 0x9bc32b865b0be6 0x1a5a43bc2b908f2) (w 0x216c1fa87070dda 0x11e443b85830b12 0x233615f82da90ef 0x1aac467c6ed0cf9)) (q (w 0x234e255833911a3 0x195e38386ed0cad 0xce246ac5bb04de 0x1c3a33ec5f30cfa) (w 0x1bac2f248d780da 0x18ca46cc0050c7a 0x1bd42d748db8dda 0x20542d748dd8be2)))))) (q (q (q (q (q (w 0x194a470c4ad11bf 0x11ec13a84ab107a 0x9541314275856e 0x238e3758688907b) (w 0xfd2472c57f098d 0x17e443248e788f2 0x23a62c3826e90cb 0x2aa475c25504dd)) (q (w 0x65426448ed844a 0x12ac41f85ba91df 0x17b2478c2bf0902 0x203c37945ed8bde) (w 0x23ce358869a8bdf 0x1a9c25348f58cb6 0x23e62c7872291ef 0x23da47dc19503a1))) (q (q (w 0xfd447bc6930bf2 0x23fe15c88ea91fb 0x2352480c59f0b5d 0x23562cf8481058a) (w 0xb5a481c8150959 0x16ba482c4a710a2 0x215c16b4907917e 0x954484c26510af)) (q (w 0x24361dd84ac9217 0x15d41cc853306c5 0x129a487c2e90af6 0x9dc2e448df91be) (w 0x15ec10685729223 0x24562c787b29227 0xffe2ce83ff0b8d 0x1dec07b82551145)))) (q (q (q (w 0x71c147858f0f06 0x1724156822304ee 0x6940c5891507fe 0x163c3a548a380ae) (w 0xfea451c8a3122f 0x90416d491991ea 0x1e0c0e0876f1237 0x17d4332865b1046)) (q (w 0x202c349869b0bf2 0x17243bd874b055a 0xc1c45185910b1e 0x15d232dc4dd09b6) (w 0x163c2c687bf0a6e 0x88c0ec82cf03ea 0x15cc48985368d37 0x163419f87bf123b))) (q (q (w 0xd8434d859d0b1e 0xe7c24f832906b6 0x88c0e382e90b8e 0x1efa1b0c0570316) (w 0x127e214833f0af6 0xd861f884a106c1 0x76610e81d9038d 0x244a1b0c3610b91)) (q (w 0x10dc3df81fd067e 0xb2c2ce858f0f7a 0xd840e285c904ee 0x136c0c584a107e2) (w 0x228c47c865b09ba 0xd8647c84dd09b6 0xb7432dc8390b59 0x228e12a88bc8d37))))) (q (q (q (q (w 0x17d431b824103a9 0x1bc1dd83390d02 0x23d647a827283ab 0x247e07f825507f6) (w 0x14a42d6492188f2 0x202607c88089247 0xce431b86b10d01 0x15762ae85ac8c6f)) (q (w 0xa3c3c188a30ef5 0x1d2a147c1a50382 0x1a062bd83a911e2 0x1a02309c5f70c25) (w 0x148434d46818b3e 0x102c3d948f18482 0x1abc255846f08f2 0x19b42b985f50752))) (q (q (w 0x8bc34d82dd0a3e 0x9ec47887bf0d02 0x167c147876f052a 0x16342cd87c30f6e) (w 0x137426d85910b1e 0x1bc33e428f86c2 0xcfc16e87a50cd2 0x15d42b9822f0752)) (q (w 0x1bc19c4295860e 0x17c41d487a50cf6 0x8bc37a857b093e 0xa5428f869b0b5a) (w 0xa5618388f10f7e 0x1dbc0e088a30f05 0x137426d81a5052a 0x18dc0e942958b3e)))) (q (q (q (w 0x163414a87b6867f 0x163c2ce85910ef6 0xa3c2c787c309b6 0x12147c36111f2) (w 0x1f1214ac5e70bca 0xdec29b43618b1a 0x1eb224fc5750af6 0x1b522b9c7a90a42)) (q (w 0x147c2bb459b8c86 0x8bc16d45e58752 0x17d62fb86388bcf 0x194231bc5f70cb9) (w 0x23640f846398bee 0x18f631e81f08cbb 0xd5233dc57f0989 0x20e42d9467d8d12))) (q (q (w 0x1a2636e86da8d03 0x1bdc30546d58d5a 0x90447d46db8c92 0x15ac2fb86e08f8b) (w 0x1b7433f45f78cde 0x2da46cc60f0cff 0x160c2dd49258156 0x17842ef8004924f)) (q (w 0x178633382dc8bbf 0xfe2494c6dd0c69 0x3fc12a88f591ea 0x1836376860c9257) (w 0x24be094892d8cd2 0x24c607f80f70e99 0x1d1a0ecc18b03b1 0xacc2cd493381f2))))))) (q (q (q (q (q (q (w 0x16dc2dd821b0a8a 0x24d612a82728b37 0x1d2a19fc195067d 0xbac19b49379016) (w 0xfe42c48272866f 0x4b2329c6530d26 0x1bc49cc2dd125a 0x167c15c89069277)) (q (w 0x24fe2c687b6927b 0x1bcc3df85ad0a42 0x194c3e185f90ba2 0x24ac07f89210b02) (w 0x17e434989368ca7 0x1dbc12082dd0cca 0xa3c32987830382 0x16443bd8307034a))) (q (q (w 0x1664141492191f2 0x24de068812e9257 0x20044a0c2ad1255 0x250e3df85d10f86) (w 0x12ac2d6822f0bc9 0x199435386f305ba 0xfec07689428bcb 0x17942fc86930e02)) (q (w 0x17443e1859f08f2 0x194c3c189210f7e 0x137426d81a5060e 0xa3c2c8877b11f2) (w 0x1e9418381d48bcb 0xea419f87b683ab 0x1e9418385770b1a 0x17e60ca81d2867f)))) (q (q (q (w 0x4b416b80ed1281 0x1bd42f8860b0cce 0x167c037851f0b5a 0x24fa329c5d10f86) (w 0x19a42f986330bf2 0x194c19f822f05ba 0x17443e188a30f06 0x69403781d50f7e)) (q (w 0x1dec47c84dd09b6 0xc743d2828f0b22 0x1f0a0eac5e50f66 0x229219fc5d11146) (w 0x12ac3a586a701ee 0x181c47545f388de 0x17cc2e782ad0ca7 0xeec45187c304aa))) (q (q (w 0x7043c1833f0f7e 0xc743d281d50ede 0x1dec14785e50f66 0x164447c84dd034a) (w 0x160c2d741d58b1e 0x1bd419fc265051f 0x1aa42f2c5f10c92 0x184444182648be3)) (q (w 0x212c25545f38252 0x2364096464987f6 0xc0618083ee8deb 0xcfa014c029002d) (w 0x12b219fc6fd0c9e 0x21dc3c1485190a2 0x220e1dd864890ef 0x21da452c7030c5d))))) (q (q (q (q (w 0x1e1243bc307034a 0x23660d288771146 0x235213ac10b04e9 0x6943e1874b04aa) (w 0xadc47548d58b1e 0x163c46a87829243 0x215e42b826291ab 0x11ec47bc8f707f5)) (q (w 0x250e2c787c29283 0x237a47bc48111ed 0xafc2dd49458b3e 0x1a5c3768707128f) (w 0x3b408c87b307f6 0x2526240859f060e 0xa94063802902c9 0x22e409c82d10552))) (q (q (w 0x237c22584570e72 0x16642c782e91256 0x2524240859f0b2e 0x16aa014c9430b1e) (w 0xa43a541658a42 0x62c2c788d5038a 0x1512014c1d500ae 0x1b3432081f11246)) (q (w 0x1bc435282c70582 0x1a1c34585b71002 0x1bb41aa86f30e0e 0x1a5c229844d0e06) (w 0x167c1fd88f70d26 0x12043af87950f76 0xa9615f8800838b 0xaa612a82b71175)))) (q (q (q (w 0xb72160c24505b1 0xb1e35786b10cda 0x245a168c23f05b9 0x24fa2cbc1a50552) (w 0x19a4376863311f6 0x1dbc120858f05ba 0x163c3c187bf0382 0xa42e88597034a)) (q (w 0x16b436e86fa8053 0x23043e285830c6a 0x42c3a545978a42 0x18ce08c840a8b33) (w 0x1644320c58f0ef5 0x1f0a014c0290d27 0xe7c2e3877b11b2 0x167421184350652))) (q (q (w 0x71c14985910b1e 0x136c02b82e90316 0x1abe01481d509ba 0x1a5c263858511cd) (w 0x1c1c38186ed0d6a 0x7143a546978e02 0x16ec156828301da 0x14840ca859f0d2e)) (q (w 0x1f0c3df876f08f2 0x24743bd87b30f6e 0xe1c1cf83990b8e 0x10d4194835f06ae) (w 0x16742c685910846 0x13340e0828d0b1e 0x136c02b82e9060e 0x71601481d509ba)))))) (q (q (q (q (q (w 0x11e434bc59f10b5 0x1f162c788768e03 0x127c3db85970f7d 0x108c2ce82910b1a) (w 0x4940d287c50f66 0x163c3b787c30b1e 0x8740de82230b92 0x71435781f303f6)) (q (w 0x136c26e81d50052 0x230424f87f48053 0x1de43ef825503e6 0x16343bf8793038e) (w 0x1644146829303b2 0x1f543f884330b3a 0xca20e2c18b034a 0xffc21a85c7073e))) (q (q (w 0x71a0eac2e90b3a 0x88c0ea828d0526 0x15c0c581c50b92 0x1e0c48f8722838b) (w 0x9920eac77b0f66 0x6940ea41d9908a 0x171c2c7846f060e 0x1ed20eac4dd0b22)) (q (w 0x229c2d641fb892e 0x163c0fd85c68523 0x244401484dd03aa 0x10bc3da41d589ba) (w 0x163c2e3839f0652 0xba40ea859d07fe 0xa426e84db00ae 0x137401481c51286)))) (q (q (q (w 0xbac1f741c589b6 0x7ee2c687cc83ab 0x18d436e860f0259 0x127e2c787b487ff) (w 0x127a26dc92f05b9 0xa40e289430ba6 0x13762468946838b 0x99c2c3c587098d)) (q (w 0x19c437686510d72 0x15d22cbc6ff0df2 0x133a1bdc57b06f6 0x19461fc86358b0a) (w 0x21ba357c53b0b6d 0x1c1a0a2c143028a 0x1c09047798dda 0x22a435c477f8012))) (q (q (w 0x101a3f8c5ad0f8b 0x1244203485b892a 0x229e08d840c90ef 0x1c4a454c11b0f41) (w 0x1d2a389c06f00d2 0x217c35f48b981f2 0x12fc29084d10b5a 0x15402b828490bf)) (q (w 0x15042a1886e9177 0x23062c284d28a87 0x4ea46ac2230391 0x22ec46a48d98096) (w 0x46420682850506 0x167c29d885e91ab 0x2446402856491ef 0x1ae248fc57f099d))))) (q (q (q (q (w 0x1f1426346b98dda 0x16c629681910b62 0x1b123bcc7790d85 0x4643ad46c58dba) (w 0x125425d48d591aa 0x117c25b492f8796 0x229435f49478922 0x1e9428387be8d7f)) (q (w 0x252604188c6914b 0x16b2052c0a50289 0x3b4142494b8a42 0x1b7435d494d834a) (w 0x4ec01581368d77 0x175c279859c929f 0xab4076828292a3 0x2556208840a92a7))) (q (q (w 0x255e3df853b0f71 0x25663e4830d0f59 0x15ea4adc04d09c9 0x124aec50107b6) (w 0x42c3aa45ed8bda 0x152c0e4495f8f1e 0x25862e482810aa2 0x2222414c2bf1051)) (q (w 0x21742de4889859a 0x259625f84d092c7 0x9fa4b3c4970815 0x1c5a4b4c1a5055a) (w 0x19ba38bc241047e 0x25ae16c866f8ce2 0xa0a4b6c3bf0ad5 0x12fc269496f9112)))) (q (q (q (w 0x13d41a54971861a 0x1bb4361497387b6 0x148434082d88d87 0x167c44584dc8ddb) (w 0x19c43104975857e 0x218621788608c43 0x13724b9c32112e5 0xab42e549778b3e)) (q (w 0xd54471867292f3 0x25ee246880091c7 0x1562027c04f11d9 0xba419645598a3a) (w 0x155628e8554865b 0xca2195c2e90655 0xb9c182432985d2 0xc0e1738302860b))) (q (q (w 0x71a415c4191055 0x62c0e541c78316 0x62e0c581c88397 0x14d20e4c51d0aad) (w 0x146c29b45358a36 0x6260c481a28a37 0x21820d1c51d1125 0x1454297451d8bae)) (q (w 0x6d60c381b48a5f 0x6da0dcc1870371 0xb7c1794187830e 0xbce1708314836f) (w 0xbc218ac5170a8d 0x145c2a442f185be 0x151628b85448a6f 0x22820c2c1850339)))))))) (q (q (q (q (q (q (q (w 0x107c43a419d8ed6 0x111617384448a8f 0x237a0fbc1f7121d 0x145c2a1454988ae) (w 0x155e13688d48a87 0x122f5c5eb0009 0x17a400245e38bc6 0x30630180c0800b)) (q (w 0x7c22f4c63b03e1 0x197c15141f18c7e 0x180e34283548547 0xd5231dc68706a9) (w 0x1a341aa463f8d16 0x110e34f844286ab 0x162a32fc6e50b15 0x1b9c2c546858dd2))) (q (q (w 0x1876381861c8b17 0x110a060c7030181 0x1bdc15144438e06 0x197e37b865e8547) (w 0x1842300c6dd0c01 0x19c430d46118d62 0x17a637785e88c37 0x178a301c6ef0c05)) (q (w 0x1bc431d45e38de2 0x189637586248c77 0x19ca315c6eb0c55 0x1b4400246718dd6) (w 0x7c636881f0800b 0x185a2fec6a50bf9 0x1a9433a46178d4a 0x19d635286788ce7)))) (q (q (q (w 0x18fa2f5c6a50bd5 0x198c2ff463f8d4a 0xb9e17380168bff 0x5a174c2e9002d) (w 0x1e5c00b435986b2 0x19e63d180168cc7 0xd8a00bc79d002d 0x1d741b14015802a)) (q (w 0x3600683628d0f 0x1a1a008c01106c5 0x1d8433143638ec6 0x19e63b586788cc7) (w 0x98a00bc765002d 0x25ca343c19510f6 0x95c32e468b80f2 0x1adc343468d84b2))) (q (q (w 0x543d0468790fe 0x1a7e3f7800d0022 0x15fc33386b7098d 0x65429088f105ba) (w 0x1ac62f286668d4b 0x1b4608a81110f41 0x18e435c858704c5 0x14842d686ff0df2)) (q (w 0x42c13846dd832a 0x18dc13846e5856e 0x82c0c446e78e1a 0x14844b646e983ca) (w 0x142c1a546eb848a 0xdc443746ef87b6 0x131c2648515040a 0xf9c18782948de3))))) (q (q (q (q (w 0x1e4a37bc3f707f6 0x1b92381c2bf056e 0xf2c259475d84aa 0x50406047638932) (w 0x2940ba40c184b2 0x2960ba80a702e2 0xadc12a81d91045 0x193435d84c68283)) (q (w 0x65436e82630afe 0x90435241758a42 0x1a961d480ba83b3 0x1b762d988151219) (w 0x6be0d481af0cb9 0x223a32ec0f10529 0xedc1aa476588e6 0x6b44b2476b875e))) (q (q (w 0x1e7623a84a68f2f 0x1e8e29c846f0b8d 0x159240ac24105b9 0x1a7a411c5150a2e) (w 0xadc3ab48618936 0x21ee15f875690eb 0x134a051c3810145 0xc5c406488f835a)) (q (w 0x12fc29d84ce9127 0x235633782dc9143 0x2ea476c1ab04e5 0x1972478c09300fe) (w 0x1bc096465d81f6 0x18dc41282a6921f 0x1312153c6b30d4e 0x14642d6496d8a42)))) (q (q (q (w 0x167c4a549738a2a 0xc0a4bfc7b712fb 0x16aa1c0c3810066 0x168c2d745ab8a32) (w 0x22a608e88a89303 0x260e1e186030d1d 0x19da4c2c31d080d 0x9c33bc2f10bda)) (q (w 0x104c205498785be 0x262e2a585c69313 0x134a2d5c5150b55 0x8444b24045808a) (w 0xe542674215842a 0x10c02243918722 0xd9e1b382f0808b 0xf0a4c6c4bf0989))) (q (q (w 0x16da1a8c35306a2 0x16ea1a9c5190a2e 0x137a2d3c2b30b4e 0x263e2a584f5063a) (w 0xb5a33dc67b0b59 0x940e949918562 0x265610285b29327 0x172c2e7854b0bb9)) (q (w 0x26662098440932f 0x139a4cdc6110251 0x11bc20444e78a96 0xaec16d499d860e) (w 0xf0c2ff8690933f 0x171a1e1c36d0122 0x5417445ff8a9e 0x18fc365852e8d23)))))) (q (q (q (q (q (w 0xb1e16384a69343 0x13824d1c7ff0259 0x22424d2c4f50a96 0xcea4d3c2310472) (w 0x16ea468c4ab11a2 0xb224d4c665104a 0x152c26f42c98cc2 0x26ae454840a8cc3)) (q (w 0xc7c4d6c11d0819 0xf4417a8346935f 0x103424d80490d3e 0x26c618f8893080e) (w 0xb5a4d9c8890b95 0x26a416b49b58cde 0x169e2d3886e936f 0x26e6306866905ad))) (q (q (w 0xb6a496c92d025d 0x19fc19d496392c6 0x1f14262433b8c1e 0x1e5c1c984d28f8b) (w 0x26124ddc1ad097e 0xc1c20449bd8826 0x22fe45f8900937f 0x241a364c6370d91)) (q (w 0x196c16b490788ae 0x11f4239863e8cb7 0x2196432862e9383 0x49a4e1c8c905a5) (w 0x115c25349c58c1a 0x2726193840c938f 0x1a4618b831f0d21 0x1fac00a8011002d)))) (q (q (q (w 0x19944088270802f 0x273634082dc9397 0x1d41a549cf8a52 0x21f4182834880eb) (w 0x137c11381c693a3 0xbc1a241c789ca 0xc141a249d38696 0x171c115855493ab)) (q (w 0x226c16d49d78b96 0x20fc2db489b8b3e 0x167c2db483f894e 0x276e2a7891c93b3) (w 0x277624082bf12c5 0xb6a4cfc235133d 0x14ac26249df842a 0x21d416b49e185da))) (q (q (w 0x3dc15b827090eb 0xe461c884aa93c7 0x9ba179c04705e5 0x9ca4f2c2b50362) (w 0x18f42f5865d0366 0xe24267465d9122 0xe461c889e7871a 0x12aa18ac6cd0629)) (q (w 0x126c20346cd88fe 0x152c27a84de93d3 0x137c0e284e093d7 0xe8419549ed8b6a) (w 0x101419444d989b2 0x12aa4f7c055073e 0xf1425d49f1877a 0x14ec2cf882e93e7))))) (q (q (q (q (w 0x27de409894a93eb 0xe7c19649f98e0a 0x27f6026832a93f7 0x4e24adc04b12b5) (w 0x16ca025c2850096 0xfda3e2c5210f8a 0x10324ffc4a71096 0x17442ce4a018232)) (q (w 0x28161e0856a9407 0xcaa503c47b13fd 0x10342058a09873e 0x14f418584ce9417) (w 0x283e29d85bc941b 0x284609b80490279 0x237c509c58113fd 0x240e48185b2942b))) (q (q (w 0x1382460c8c10ff5 0x12aa50bc4df0052 0xc341fd4a1988f6 0x172c20082829437) (w 0x287e2c7876e943b 0x17b2276c4ed142d 0xd5437b80f301fa 0x210c2674a218cfa)) (q (w 0x12fc4b64a2387f6 0x1abc433856292db 0x223432848678a76 0xf6c2be4651901e) (w 0x1de63bc85b8944b 0x27fa513c4bf098d 0x27fe226847107ca 0x1b7622985270db9)))) (q (q (q (w 0x9924cac99505b9 0x266c3274a2984aa 0x28ae2c787949337 0x4a2463c081118d) (w 0xae440e4a2d819e 0x15742dc4a2f88f2 0x1c1437982d50abb 0x95432f86e30cce)) (q (w 0xae42cf82e505c6 0xf6c20c84b285cb 0x38c17d83ee8cbf 0x28ce1f084b89463) (w 0x2752515ca2b0f3d 0xf3425d49d593a6 0x102c1cf840c946b 0x3dc15384a6946f))) (q (q (w 0xc8c4064a39856e 0x272e4e582d69477 0x28fe12a8a3d856e 0x162a520c23f05b5) (w 0x112c49e458b91e6 0xae42dc4a438966 0x101c02a840a948b 0xc961928408948f)) (q (w 0x2926029841f0819 0x201626288050ac5 0x292e12a82b904e1 0x1a5a526c3cf0969) (w 0x125c2594a4f904a 0xc9608b832494a3 0xd1a529c4930891 0x9042b44a558106))))))) (q (q (q (q (q (q (w 0x71c52484e494af 0x2ea0e3c4f9063a 0x132a04cc3d90132 0x7342894a49831a) (w 0x296618c834a8a27 0x101a52dc47b094d 0xab41434a5d8656 0x29861ed834c94bf)) (q (w 0x4ea531c1c103c9 0x299e08a8a6580f2 0x2352025c1150095 0x17544c548d58482) (w 0xbc01b813894d3 0x29ae0268a00805f 0x11022f3c2ad0bcd 0x23409d4a6d8842))) (q (q (w 0x17fe24c85fe94df 0x6e2538c41d12cd 0x5340634a738c56 0x1fe03f8346829b) (w 0xd144e9837f0609 0xd5c1e589da94eb 0x37433149db8baa 0x8840e44a7781ae)) (q (w 0xe84026832c94f3 0x6d253dc345069a 0x29f626784d30432 0x20fa53fc28b1091) (w 0xf3c008483f8b3e 0x22242e44a81878a 0x3fc40f82709507 0x5a542c80f1022)))) (q (q (q (w 0x77a00bc7eb001a 0x9923f5c0350056 0x167c456468d8d1a 0x4344768184915b) (w 0x224431e85eb0c4a 0x81e10385b291db 0x8b611683a70aa9 0x204c43f820704c5)) (q (w 0x7cc0fc82aa840f 0xe9e33282d48557 0x1c32435c2b710d5 0xafc26e89b5936a) (w 0x210c1fd44dd8b3e 0xa02421c30d12e2 0x26e40944a878382 0x2a261d484aa9373))) (q (q (w 0x2a2e27083a10651 0x1672546c54b13d9 0x3240ea4a8f8866 0xe6e1cd84bc83ab) (w 0x2a32548c2bf05ad 0x22cc5124a8d89e6 0x1d7e2c7875e9167 0x2a4e2cf86ff0b5d)) (q (w 0x1d9a220c1130881 0xa24142475f8ebe 0xf8425d47678382 0x164c1c04a9582fa) (w 0x234a0b3c16707de 0x170c141438180b2 0x10842204a978816 0x1a2e218868a8883))))) (q (q (q (q (w 0x3023b1c5d50ec5 0x3c50540c1819a 0xd7e1af89da9533 0x273a4d8c4131361) (w 0x2407549cf847a 0xdc4e840e781ce 0x22c38c40378692 0x12fc47740eb8eee)) (q (w 0x1c4c46b872091df 0x95431c82628e27 0x86c43281d08e43 0x8563cb81ad042a) (w 0x9c02280bf0bd5 0x204413384c904e6 0x18c4317887f0d6e 0x65425f8a2b04aa))) (q (q (w 0xbc2432c75f035a 0x131c010833306e2 0x74c39086bd0992 0x134c448867310ca) (w 0x95410a84bf035a 0x1d7c3cb8517032a 0x16a41f48684842b 0x19f433882f087d3)) (q (w 0x19da2d4c37105e3 0x81410a85a907d2 0x1324263833306e2 0x26ec51587210d7a) (w 0xfc0e887970a2e 0x12fc0d684d303a6 0x1754519403f8ebe 0xf9c07983f883a3)))) (q (q (q (w 0x23a42684333861a 0xeec290890287d3 0x19de18684ce8b53 0x10942594685897e) (w 0xf40da472187b6 0x219607983f68f2f 0x3a6007800701d1 0x131246bc30d07f1)) (q (w 0x148e2c282ed0a46 0x23a64b886c904e5 0x976082825d04e5 0x252a425c84b07f5) (w 0xe6c25b49bb91ca 0xf5423384b88737 0x84410c856893b7 0x210642086ae9467))) (q (q (w 0x1fa54dc31d10ed 0x120c2db407f85f6 0x12141fb4a9d8b4a 0x25ac37f4a9f81f2) (w 0x2a8e07c812c9543 0x2a962558369094d 0x5122cdc75f0b35 0x1d7c2a141458ebe)) (q (w 0x6be3af81ae8a87 0x177a378c75f0de1 0x1d7c00245df8ebe 0x178e3af85e2800b) (w 0xa522f6c75f0bd9 0x1d7c2f542958ebe 0x22463af88908bd7 0x190a052c75f0149)))))) (q (q (q (q (q (w 0x1d7c31e46438ebe 0x17a63af85e88c7b 0x1bda0f8c75f03e1 0x1d7c2d346f78ebe) (w 0x21be3af886e8b4f 0x261a4d3c75f134d 0x1d7c32e49878ebe 0x28863af8a208cbb)) (q (w 0x23b2346c75f0d19 0xeac437475f8ebe 0x1cbc20b87ca91db 0x10542168724954f) (w 0x108c3914725954e 0x3743d04aa78f66 0x18b40c34aa981ae 0x1040b941878bd6))) (q (q (w 0x17ac448404182e2 0x151414a86ce82e3 0x1fec4738393061e 0x260c11d886e8a8b) (w 0x2a9e3928aa68d9f 0x1d9a555c4810549 0x26d45554aad8232 0x177c2fd4aab857e)) (q (w 0x17ac313407180e2 0x21c09d45fb830a 0x18ac0da4aaf82ee 0xeec2b441b58c7a) (w 0x2ace2f683549563 0x99a55ac11b0815 0xb40f04ab7832a 0x33c39c402d83ce)))) (q (q (q (w 0x180c350845a9573 0x99401285fa8c07 0x178c08745fb84c6 0x70c19384e4821f) (w 0xc9e21088b08387 0x1a8623b84710cf9 0xfba458c8890b9d 0x2aee17d80e10856)) (q (w 0xbec1f7802b068d 0x95407f8270957b 0x2b060d284e0957f 0x4f2561c1190509) (w 0x23aa562c13b0186 0x167c40d4ac7835a 0x200424385429593 0x26fc26a45438b72))) (q (q (w 0x26fe294886e89ab 0x4f2565c19504d5 0xc3419a4acd81c2 0x41608283f6959f) (w 0x4e246cc05311b1 0x4ea568c11301b2 0x35c1744ad38232 0x2b560bb813501ba)) (q (w 0x1ef225cc4650971 0x9640d747bd8b1e 0x291c52e41af84ae 0x2b660c9826295af) (w 0x1b82460c30d1181 0x3e4403496b92d6 0x10344fe813495b7 0x203c44688c093fb))))) (q (q (q (q (w 0x2b7602b832a9183 0x1fba56fc53f10dd 0x9041d347bd8f7a 0x181e3038abe874f) (w 0x1a9c2bf888d0ced 0x14ec1dd84ab1082 0x2fc2fd467788f2 0x954563826504e2)) (q (w 0x23fc491894b0366 0x1c3431c86370b3e 0xae456487051026 0x210640788d68fdf) (w 0x29f4316c5eb0c59 0x2b861568ac8957f 0x2b8e2cf89f70d81 0x1b9a496c92d05b9))) (q (q (w 0x1b9e34b881d103e 0x98a40ecae31141 0x23240eb4ae5832a 0x2a844a548c985ba) (w 0x1976065865c9543 0x16da573c25704c5 0x269a23ec47d0a82 0x269c16e45418bd6)) (q (w 0x64411c81d68b6f 0x17c2f186448323 0x12d2123c24700ca 0x6ac14a464587ba) (w 0x11343b54ae98c7a 0x17b2575c4a70956 0x16b2576c0f301fa 0x167c3574aef8b46)))) (q (q (q (w 0x2bce12b82a295e3 0x2bd615e82b31121 0x18ca48fc91f1035 0x15fc2684af7883a) (w 0x2bee29d86af15f3 0x11ec085881f0dc9 0xb540e788ea95fb 0x85c10d84d0839f)) (q (w 0xb5607081388437 0x4b2537c42114dd 0x6e257fc0fd00ba 0x6e60e981d70422) (w 0x18f2580c19904d5 0x25a45074a7394e6 0x744c9496995f6 0xe241c985629327))) (q (q (w 0x1986275866095f7 0x2c0e15882bb0c79 0xa7c3714b0585ae 0xdc42b5426f84de) (w 0x17b214fc76b06aa 0x8fc387437184b2 0x7f63de81fc8dc7 0x2472222c7bd0889)) (q (w 0x1ef4444470f8f7a 0x24763de896e9113 0x42006c7bd0019 0x1ef400a40118f7a) (w 0x1a463de8690802b 0x2a0a4b7c7bd1365 0x1ef454049b38f7a 0x1ef63de88b09503))))))))) (q (q (q (q (q (q (q (q (w 0x43a12dc25b04dd 0x2242087ca2b017e 0x22c1a3426f856a 0x1160228a7c9163) (w 0x29f62d7858304c5 0x1322541c30f07f1 0x14e42e64b07897e 0x2c2644482808b9b)) (q (w 0x2892585c0870279 0x3e40944b0d8a16 0x21e608a8878961f 0x612588c0f91459) (w 0x42454146238c46 0x2c4e1d085c69507 0x4da58ac32d073e 0x142c2bd4b1781ae))) (q (q (w 0x6641314b1987b6 0x2c7610082dc9637 0xcd258fc53f0ad1 0x84316436986d2) (w 0x13ec54584e48c5b 0x2c8621788489517 0x1d5a591c47b0ead 0x174c5904b25891a)) (q (w 0x20b6416894a964f 0x1a7a2a6c54d09c1 0xf5c34f4b2988be 0x9143764b2b879a) (w 0x2cb62eb859c8ddb 0x11ec3a44b2f8a12 0xe64182834c9663 0x1b82182c9d106ae)))) (q (q (q (w 0x209440d49d18cde 0x1fae0e587ea9037 0x11dc1d783110c91 0x26fe29389be9667) (w 0x82c54580070311 0x5259ac1e503ce 0x251259bc45f08ce 0x1ba40f3494588f2)) (q (w 0x2ce63098aa28dd3 0x2cba19dc33b0259 0x3e43ab4b3b8866 0x2ca62338b28967b) (w 0x2cfe24984990d3d 0xcb25a0c58d0fad 0x2d0e1a4834d0732 0x288a450c30d1141))) (q (q (w 0x9925a2c4890622 0xca244ec0ed113a 0xf3c34f43298aa6 0x2d2640f8264968f) (w 0x9aa5a5c1c11515 0x1de44b24b4d9336 0xe64017834c8ef3 0x72a017c32d060a)) (q (w 0x230435341cb843a 0x1fea10ec47b1432 0x2c0a182c3bb094a 0xf5425e44a5852a) (w 0x2cee1498b3a92cb 0x1c9a5a7ca751449 0x256c59a4b518b1a 0x13ec14581c11696))))) (q (q (q (q (w 0x24ce07f893292b7 0x1ea24adc58d12b5 0xd040f347a98b1a 0x2aca59ac1c1109a) (w 0x7f2559c3130622 0xb72124c24d0492 0x9f42e54b53847a 0x2d5e51e875696ab)) (q (w 0x9ba5acc2451409 0xa2c44b426f855e 0x2d7621984ba96b7 0x1b562b186d50955) (w 0x1ad42fa888d007d 0x12fc0ca84c70d7a 0x204412d4b5f84aa 0x2d861ee871084b7))) (q (q (w 0x9aa095c6db0255 0x2c3c3ab4b638db6 0x193e327861116cb 0x11225b3caab0ead) (w 0x2174493414f829e 0x1640d285f896d3 0x178634385e096d7 0x2c5a488c911144d)) (q (w 0x25245338679033a 0xae43a3419d8f26 0x5e425e46798e06 0x14f456f47038866) (w 0x214e42982dc94cf 0x249a56fc18f04c5 0x2da44844927904a 0xae442c8264962f)))) (q (q (q (w 0xcc0514b6984aa 0x28e06f8a768067 0x18ca53bc4191535 0xa2443c4a9b882e) (w 0x2b4620b8ad090f3 0x2cd254fc3e5153d 0x14544df4b3589fa 0x2ace1708ab2937f)) (q (w 0xfa533c51714cd 0xd4c2cd403f832a 0x208c16f829e86a7 0x166e21a859c853f) (w 0x208e149828b0e3d 0xfa547c293151d 0x3201fc88d1252 0x134a5b6c3cf078a))) (q (q (w 0x12644f944d38d92 0x2c5e58b82d68933 0x2dbe11e82370c85 0x17ea584c1c11611) (w 0x5e407441ed83da 0x21ee43d8b1696e3 0x58a5b9c58f0cc5 0x1e925bacb0f01f2)) (q (w 0x182c5b24b778b1e 0x58e0b1812896cb 0x964079899b04cd 0xf9c079816284cf) (w 0x9ac0cd868c82c7 0x163c3df499b9602 0x1ffe3ff81289603 0x21320dcc1930371)))))) (q (q (q (q (q (w 0x2d2e27d8b4b00aa 0x784016820f0311 0x7c60f882c896f3 0x2bd2164c58f0f05) (w 0x2dee16b82dd047a 0x1bdc1f285230cf9 0xddc1814b7d87ee 0x2e0601084c896ff)) (q (w 0x1e825c1c25704c9 0x2c741354b8581b6 0x181e15b8606963b 0xb8617082e307e9) (w 0x2e1e02f830f100d 0x2a743b282bd0a89 0x11e41d58a2107ca 0x1d9607e8b868a8b))) (q (q (w 0x200a49cc2411271 0xae45258a2f0cae 0x8f4581465788f2 0x288644c80149007) (w 0x352517c25513c5 0x292e51585df0c0a 0x2e1e14a81090ded 0xfda082c3e70209)) (q (w 0x43e525810f07ce 0x214e1dd824110a5 0x2e261448111112d 0x2e2e1bb839d0021) (w 0x161e0ca858715c9 0x75634381d504d5 0x2b9242cc85915c9 0x9644c34b8d84aa)))) (q (q (q (w 0x8c0c24b8f84d6 0x182c43f88328047 0x2dd60678b1116ea 0x1b6e09486db1451) (w 0x17ca5c8c2eb1319 0x2e4e12a80ff019e 0x182443f880f1691 0x1b925a4c1290c16)) (q (w 0x1b9612a810b1232 0x2466408880f15f9 0x2bf638c806b0f5d 0x17d431c8993156d) (w 0x6545af8a270d7a 0x239a2fac1ad04aa 0x18e44078ae50b12 0x210a473c6bd0d6a))) (q (q (w 0xa0414181a501da 0x25c435f85f89327 0x2d7e5b1812e8d7f 0x1bd419c4b63819e) (w 0x9cc2c284d28deb 0x124c4c544d391ea 0x262e0378aa291eb 0x65e0cb82ef0991)) (q (w 0x22341fd894d12e1 0x1b6a264c30d101e 0x30c07246db81fe 0x2a143048aa2929b) (w 0x2d8e0ca8b62950b 0x12b256dc48d15b5 0x2e561d9845588aa 0x1b9a16dc23105b5))))) (q (q (q (q (w 0xb6a373c2c50216 0x246435342db857a 0x4160828a4a9233 0x2e5e21580890699) (w 0xb7416b823d04dd 0x11561db84549733 0x1bde37b8103170d 0x6545728b8f0d0d)) (q (w 0x2e3e0318aec970f 0x20d25cdc063126d 0x2ada5cec53d0622 0x8e416e4987930e) (w 0x161402283fa956f 0x1daa5cfc7fb061a 0x113e25584a7089e 0x145e28b86850fc1))) (q (q (w 0x25c431d82190629 0x15f218ac5170d0a 0x840db4517845e 0x29620dbc339066a) (w 0x18fc5cc43358792 0x34406585ec8793 0x24dc0cd8b808c77 0x29664278a888fc3)) (q (w 0x320b1c0cb02c5 0xfea1e3c3c707a2 0x2192544c0fd0626 0xccc55f486587ce) (w 0x5ec3224abf861a 0x2e062c28abe8c8b 0x2e020f6c25703d9 0x235c02f806505c6)))) (q (q (q (w 0x1d4a171c0f91546 0x2fc5254b818ff2 0x203c4468abe9733 0x12ac02f80650d4e) (w 0x201a55fc30d11a6 0x17607e805d0626 0x264c26482ad116d 0x20940cb85448627)) (q (w 0x246450c4545901e 0xd4c2d285a6916f 0x2bd412b885686a7 0xd4a2d2c239134e) (w 0xc24337882505b6 0x234c35986a705da 0xd4e23c84ab11a2 0x297a2d3c48d0dcd))) (q (q (w 0x46453646e7834a 0x167413c85ca91a3 0x1eea48cc41b092e 0x29b63f689938b1e) (w 0xb525d0c4971379 0x14742aa42d58106 0x291c16683a109b2 0x16742e585c7080e)) (q (w 0x136620d84970ba6 0x16f22e3c11914e1 0x9fc20582ad08de 0x106418b840694e3) (w 0x2e9615f865a9747 0x16b25d3c4f909bd 0x11fc2544ba98bde 0x69e0d38ae89757))))))) (q (q (q (q (q (q (w 0xa5433e84511495 0x1bfc2ae4ae99456 0x2da43238639104a 0x15762cf825504ca) (w 0xa1a048c3750121 0x22b43da43758232 0xb6412287bf1676 0x1efa16cc6650de6)) (q (w 0x25ec3e185d10dd6 0x223436286d70e12 0x16742c687b712e2 0x1ecc0d281db055a) (w 0x2a643dc82850506 0x1e9438a8b890222 0x23404380770cc6 0x76e3a5828b0102))) (q (q (w 0x16a2384c5091405 0x2da63d28a0388ae 0x1c544b888690dd5 0x1ed426c817d0f66) (w 0xa2c2c687b716d2 0x28c39c87a50f72 0x4ec14281a5037e 0x1c243df81db0272)) (q (w 0x25aa3b3c7670516 0x21e412286eb055a 0x4e455780a30e2a 0x2bec5be48698512) (w 0x192435b880f0d12 0x6435486a70d5a 0x1d2c3318a1908f6 0x1eec07681150222)))) (q (q (q (w 0x21e61dd85210f2a 0x16045ad87fb0f71 0x1a9c409880f0b5a 0x1edc29084ab0d52) (w 0x11ec3a549718776 0x1ed443c8971155f 0x1edc0928aa70866 0x5e443c87b492e3)) (q (w 0x4543d980a3027a 0x25c40ed88690232 0x299a434c7b70512 0x1b1451386850332) (w 0xfe434a86990d6e 0x16b457785810b42 0x19421fcc30d0a42 0x21e618684c90f46))) (q (q (w 0x1bcc35a89e107f1 0x1ee425f887907f3 0x1dec0ec876f12b6 0x1e943ca85d30b22) (w 0x49413688b50f66 0x25dc413897e90f3 0xb0c0d88778916b 0x159e4e885668587)) (q (w 0xcaa2fbc5f705b9 0x15c1434779948e 0x1c5403587a492e3 0x17e410881d693a3) (w 0x2e8a57dc19500de 0x12544f94b5b892a 0x125451a49f38832 0x268e03789a2946b))))) (q (q (q (q (w 0xb9e08e811b05cd 0x17ee29485210bf5 0x76096801d0251 0x2ea464c2391191) (w 0x4140874b7d84a2 0x8d411b8982820b 0xae42cf8aa0821f 0x2e2622585b29543)) (q (w 0x1dea5d1c1d90f7d 0x1edc5d6c59103b2 0x13cc3df8baf8b1a 0x2e8a5d8c4fb0ede) (w 0x2a1c3b74bb3951a 0x16744f681d90b82 0x1dec2c68bb10f6e 0x1f0c54687bf0b22))) (q (q (w 0x16444ad4a87851a 0x2a1c21a84231763 0x213c50c874a976b 0x13b429c8a570dbe) (w 0x16443bd81d90f6e 0x2ed43b783bb154e 0x10cc3da8125106e 0x1f0c54687bf150e)) (q (w 0x295e3a58aab0dbf 0x22d43b78aad0f65 0x16343a587b703b2 0x1b7e36f85910ef6) (w 0x1d2a543c43312a1 0x295c3da4aad9556 0xa3436f87bf150e 0x23cc38589768dbf)))) (q (q (q (w 0xc5252bc47b07f6 0x12fc4f089ff0722 0x1a9c52b858d0f6e 0x1a6440786b70d8a) (w 0xc3423d83fb0d2a 0x1e5421988370f6a 0x1d2c076855b024a 0x1b7c3dc81190f66)) (q (w 0x75c15689c28723 0x16343db819512c2 0x8fc4ba87c30ba2 0x1dbc02c807b0e2a) (w 0x1ecc3b088c7027a 0x444331874b0232 0xe4408a87390146 0x28e2c8877b051a))) (q (q (w 0x16743db83131149 0x2aac3e185d10b1a 0x28c0bc87b508f6 0x1ee414687390722) (w 0x4643d9855b0dbe 0x115c48240a38e96 0x270c0eb439188f6 0x2df2036c23f00da)) (q (w 0xf840be807b012a 0xe443da806d0e2a 0x6544b082ad1112 0x1c242ce876f114a) (w 0x4643d9855b0ec2 0x1dec08881150cc6 0x17443a580a30b22 0x1ee146858d0f6e)))))) (q (q (q (q (q (w 0xc3423d884b138d 0x1ec21988370f6a 0x3b436f87b9024a 0x28c3a581190f66) (w 0x1ec26e87c280f7 0x1ee3a581190f66 0x11ec2c683130f6d 0x1b7c3dc828d0e96)) (q (w 0x28e55687c2812b 0x62c0258b7111b1 0x2cec14182850446 0x28a025c28d0866) (w 0x20dc452859d0ba2 0x156c1468125012a 0x1b7c03d804b0f6a 0xa342ab40958b22))) (q (q (w 0x25455387b30dbe 0x1c24051484b824a 0x1ed404a8aa71096 0xa34092807b0096) (w 0xda025c6df0b22 0xa143b381bf005e 0x163449585c30816 0x76c09c86df0b3a)) (q (w 0x2da439c402f851a 0x14343db87a510d2 0x2aac3e1802f0a0a 0xb62017c04b0f7e) (w 0x255c15f85b9104a 0x1ee02586df0b3e 0x1ec3e18b270ecd 0x5e40be87390e2a)))) (q (q (q (w 0x76c09d802f0f6a 0x2ebc3b7402f851a 0x1d2c02587bf005e 0xa7c1208b9e805f) (w 0x28342f185ed0c52 0x2b3c2c283e50042 0x1a2401e81030ff6 0x1924407888d119e)) (q (w 0x1a9c35586ad11a6 0x1d2c50c847b043a 0xeec186826d0f2a 0x1efc36f87b9154e) (w 0x1ed409288370096 0x2522017c02f0866 0x1ee09287a5106e 0x26fc1fb85810b59))) (q (q (w 0xaec1588813101e 0x12ac42a86a90d4e 0x27fc23d82450782 0x115c5098548812b) (w 0x25438a81770e72 0x25623d80ed0f2a 0x114c03d8ab31105 0xf9c2a488df0e72)) (q (w 0x11ec00c87bb0b02 0xeec03d401993fe 0x115c35387391432 0x641fb8a07101e) (w 0x3b4599809508f6 0x1efc36f87b9051a 0x1d2c08c87b30096 0xbc08881150cc6))))) (q (q (q (q (w 0x1f0c593876e8033 0x16343db88b503b2 0xff43d1868480f7 0x256186880f111a) (w 0x1f0a0edc2411135 0x16343db88b510f2 0x1d2c00c87b500f6 0xbc07681190f66)) (q (w 0x16443bd804b0f7e 0x12fc1fc4019851a 0x16044fb860a805f 0x203c44688d705c6) (w 0x9b43ca81d9005e 0xbe3a580190e46 0xbc025c5910ef5 0x65c0d7402f8f6e))) (q (q (w 0x191c35a819115ca 0xfea03dc4bf0c5e 0x64640786510f46 0x2e41af804f03cd) (w 0xf840bd85090516 0x274439c876f04a6 0x2a8c516805900de 0xcbc0c886090e96)) (q (w 0x174c01787bf061a 0xc52017c0190e46 0x22344f088d7087e 0x18241c586b7101e) (w 0x201c09686f50c16 0x2e618684bf099a 0x1c8c45c802f0095 0x152c5d1402f8032)))) (q (q (q (w 0x15ea0c8c5d30b92 0x13cc2a583e104a2 0x76403687bf0e2a 0x174c3b082ad1112) (w 0x1dbc0258191032a 0xcbc01787b91762 0x1dea017c3f10f6e 0x2ec43b785911766)) (q (w 0x12e3dc83f1065e 0x1efc1dd8aaf157d 0x1e543b7828b0e12 0x10dc3da872304da) (w 0x1b600c83f1065e 0x1b403788090e95 0x1ed402584bf061a 0x1edc00c8723005e))) (q (q (w 0x1ec4738544805f 0x234c1d98677097e 0xc34037880701e6 0x2b6c3a5404b88f2) (w 0x1bc02586be80db 0x1e54189828b0ede 0x11e400c87230f76 0x1f0c3db85910ef6)) (q (w 0x2bd44b1404b805e 0x285c31f85390b4a 0xd4c279844d0756 0x232440c87bf11be) (w 0x1dbc0378195175a 0x16443bd895b0b3e 0xfc419787bb0f2a 0x1ee423c80190e46)))))))) (q (q (q (q (q (q (q (w 0xbc3db804b0f86 0x20944bb874a8097 0x1ae42c3407b8c5e 0x16b437f86f90c72) (w 0x1c541f0857d0a3e 0x1ec0eb822f047e 0x7643df859f032a 0x7643df84f30bae)) (q (w 0xbc3e185910ef6 0x1ed400c872300de 0x1b203dc7b70096 0x1bc03d87b9061a) (w 0xbc3e180190e46 0xa2c27d8a6280db 0x94c4e8812c80f7 0x6409687228323))) (q (q (w 0x19402f85ec835f 0x235c2918355035e 0x182435a88f30666 0x2d1432886c70906) (w 0x1efc4ab88a11446 0x6439187bb0f2a 0x6be3dc830d097e 0x18240c88b790ae9)) (q (w 0x175c28481a50a72 0x6bc4218a230992 0xc343a580f9091a 0x1edc19784cd097e) (w 0xbc3e180190e46 0x1dbc145804b0f6a 0x2ec2017c59100da 0xbc3dc404b87e2)))) (q (q (q (w 0xcbc036876f0096 0x203c41988d6805f 0x4a4305860910fe 0x65442b404b819e) (w 0x166a0c8c25500db 0xa7e2e881af8a0e 0xb663b4858f0ec1 0x6da171c36f06d1)) (q (w 0xfba189c5210ac2 0x282420643159712 0xcce20b81191536 0xc5617584c30629) (w 0x103a1a9c4671499 0x25ac558432b8656 0xdbe29d89dc86d3 0xbce26882f3099d))) (q (q (w 0x954323803f0c99 0xfde24b8954807f 0x15921fcc379096d 0x148429d859f105a) (w 0x124422e84b6886f 0x120e12a89ca887f 0x1312261c58f0f41 0xf7445843318662)) (q (w 0x137c11381c8898b 0x2dcc3d0422789ca 0x133e24a8a468993 0x1f02282c491148d) (w 0x86c4ef45238b26 0x345b94545897e 0x124c1e78a81002a 0x174c25b839b097a))))) (q (q (q (q (w 0x20e440a439b885e 0x27522c3c5b30aeb 0x29f218cc4f90632 0x1aa431c859b9026) (w 0xa3c57245a58d66 0x166a147c87f1026 0x15fc2d7459b90fe 0x18a622c886e8bc7)) (q (w 0x12b21ffc3ff03ad 0x19de1d9862f88a6 0xb42342c1ad1269 0x134a35ac3bd10a2) (w 0x1922269c1ad061a 0x252a35fc4770756 0x1bec13186df8b06 0x289c35e86bb0c72))) (q (q (w 0xe9420347098a42 0x1184006476789be 0xc8c42d477b88d2 0x2026248840a8f47) (w 0x9aa40cc46312c9 0x175c259482d819e 0x1b7c13448338796 0x1af435d86390df6)) (q (w 0x242236fc521144e 0x16e2421c255019e 0x20945748697072a 0x199401280cd0086) (w 0x215c48489cb08b2 0x95445e893d05ae 0x10e15c88430b3e 0x102a421c91912cd)))) (q (q (q (w 0x212e2e5827984f2 0x11ae1ab835d08d5 0x1a4634883170019 0x89c1ab839d0631) (w 0x268c2554227974e 0xe7615f88be8633 0x167c15f89f912f5 0xa9e15384a890a3)) (q (w 0xfa2072c00701c9 0x275a1f4c6370d86 0x125c2038317063a 0x20d2361c4190ba6) (w 0x1be444686b90662 0x1c1a198c4bf0de6 0xfa62dc870d07d2 0x2002383c3bb0ac5))) (q (q (w 0x1ffc25648359116 0x1de63bc89e88fff 0x2156032805f0529 0xd0c181c5930605) (w 0x18ca1a1c3ef06ee 0x19043be485b8842 0x1df61cc880c8c83 0x21ba434c20b1611)) (q (w 0x209448f47fd8ffa 0x102243cc53b111a 0x1e41a348838d22 0x226e04f83849117) (w 0x1032450c11b0509 0x11d4437404d809a 0x39600780e49163 0x1b3245ac17b0969)))))) (q (q (q (q (q (w 0x21c43de48bd8756 0x1adc409867a90e3 0x14842b186d90cf7 0x72611581c8918f) (w 0x8ae17d82e71331 0x122457a83730c7d 0x27642dc85ad0b5e 0x18e441286ff153a)) (q (w 0x1ba2173c59f0c8e 0x1644545800700ee 0x122627d84350846 0xfec1fa85850089) (w 0xe12022c88d101e 0x129204bc2ff012e 0xa522c2c0ef01ea 0x17a2374c0ef01ea))) (q (q (w 0x7c246bc2bb0562 0xb5a46cc237047a 0x239e42a82dd1006 0xd3216ac42b05a9) (w 0x21ba482c2f507a2 0xb5c2d9821306d6 0xdae4ca898105ba 0x23b20e8c17b03a1)) (q (w 0x2a9425384ab089a 0x1174231869e91db 0x24610480909233 0x1d9a104c2e50fdd) (w 0xc2435f42e58646 0x99e06582668647 0x43a170c2e10ded 0x28dc4fe410f83de)))) (q (q (q (w 0x1afe43f8b8683df 0xdaa087c10f0d9d 0x36c431436b8b56 0x2d410f80aa8b57) (w 0x10c41a540bb8176 0x15542e7421f811a 0x1bde2ea88f48d9f 0x13223b3c8950e1d)) (q (w 0x10f42d747ef801a 0x14cc1c248958b42 0x15543de40a18142 0xcaa299c1f503f2) (w 0x592007c00f0236 0x125c52341658b3e 0xae44da8a448657 0xf3424a84b48f7b))) (q (q (w 0xafc4d48a90879b 0x174c20d884291eb 0x12dc1bc84ba9087 0x78611781e0923f) (w 0x2a1249ac17d1615 0x28c24adc2b700de 0xd4c348496188ca 0x18dc33781ce86a7)) (q (w 0x258e2a58a16839f 0x113a4b2c4f50659 0x1084532444f8d42 0x44c4b3496b822e) (w 0x2e3c097497b883a 0x14b44e649a38252 0x1dac31749a98472 0x2bac23b847106aa))))) (q (q (q (q (w 0x1c862ea87208c5f 0x132203ac32100e9 0x4ec4a48ac500aa 0x224433983668643) (w 0x14fc0d484d086cf 0xbfe17f83ee8353 0xe0c53081dd1619 0x26d434b437d86fa)) (q (w 0x14fe09f80c68707 0x19ce18f808915a9 0x79410580350311 0x143401b802903ce) (w 0x12b446a86b28053 0x237201bc457006b 0x23f20c4c6a90b02 0x12b2105c47107ca))) (q (q (w 0x125c53448d588ae 0x270e1d584aa91bb 0x2aca4e6c3071281 0x202c07c8865003a) (w 0x3e41fd49d188f6 0xad615a85e893b3 0x1a422f4c4651169 0x764349436386c6)) (q (w 0x1414267801093bb 0x9e01382f0899f 0xc62178c411087d 0x14e4489443f88f6) (w 0x4040838a4a8a0b 0x215c48489cb004a 0x27de15b825513bf 0x2682485c2b71215)))) (q (q (q (w 0x20f24d0c86f046e 0x2da0e7c639039e 0x127443049f98126 0x8ae115834890c3) (w 0x27224fec46305fd 0x36c26449c9822e 0x22644394a0781c6 0x222c2644a098936)) (q (w 0x222e2108441063a 0x218a509c49b0815 0x11042ab486388c6 0x25ac537894f0992) (w 0xd322abc1190842 0x2af4015831d0a1e 0x10641e7846313fa 0x46c264446385f6))) (q (q (w 0xc744e9411d823a 0x2ae4320450f89ea 0x14062808a2492d7 0x46c45388090d21) (w 0x124432f48a78832 0x218e21288629447 0x1ce2516caef10dd 0x25ac5a64a3788ae)) (q (w 0x159c16e4a4584be 0x291e00c87228acf 0x16b22d2c5a5094d 0x13743a54a4d8b06) (w 0x298e2cf8ba494af 0x29963d98a570f85 0xd0453c886900f5 0x21342708b350742))))))) (q (q (q (q (q (q (w 0x70414584fb05b2 0x21242e081c880f7 0x2134270807b0742 0x70414584fb0502) (w 0x100c2e0859c80f7 0x225c1d08b4b0392 0x13ec140884d09c2 0x1e920e4c1c10516)) (q (w 0x1ec0e4402f805e 0x27045bd407b8592 0xd061eb84bc8393 0xe862d08471102d) (w 0x2402201c58f148d 0x277438e45758aea 0x16242c082908b83 0x1c7652682648523))) (q (q (w 0x1eda40bc1d9143d 0x163440b88498b1e 0x1eda03dc69300f6 0x21fc0ea481783b2) (w 0x112c14741d5832a 0x2a443aa484d83aa 0x1ee03d8b0090d3 0xb7411c823111d9)) (q (w 0x163c00c48979322 0x225e23d88969383 0x89a526c5ed0c5d 0x89e27c841f063a) (w 0x89a537c58f102d 0x285c203859d0b7e 0x163c27c841f063a 0x10fe07c843e844f)))) (q (q (q (w 0x13e62c68a6f1601 0x148435b88131375 0x1f364ee87cc9377 0x482017c02f0f65) (w 0x2454389510836 0x1dfa4eec07b000e 0x323bfc9dd051a 0x1b8a4edc94713b6)) (q (w 0x19bc30982dd025a 0xea419c87a48dc7 0x1bfc480844b0966 0x5ec38986e30d06) (w 0xb9418389ef13b6 0x163c3bf841b09ca 0x1ec27985d701da 0xb964ee827b051a))) (q (q (w 0xf6c217850f0241 0xce600380090243 0x1a0e233845f0019 0xa3403d833905c9) (w 0xb4438a42e593ba 0x112c2d786ff0cde 0x1d2a19cc17f096e 0x112c371c8bf057e)) (q (w 0x27bc19c83e10966 0x163c2cf841b09ca 0xbc03d84f30bae 0xb94090858f0b1a) (w 0x1ec4ee828d04f6 0x163c3c180070012 0x163c145876e8243 0xba19cc12105cb))))) (q (q (q (q (w 0x1c4e4a8851d0836 0x1ec2c7858d0672 0x1db459d811e8673 0x2403d81210672) (w 0x2a343e14121800e 0x1ec2c781210673 0x1ec2c783388243 0x1db62da8a648673)) (q (w 0x1543b6811b0cc5 0xce4090858f09ca 0x1c4c13d807b09e6 0x1ec2c7858d0592) (w 0x1634389411b893e 0x48603d849f0b1e 0x163c13dc58d005d 0x16b428f88b28673))) (q (q (w 0x21fc31c86670dfe 0x163c53247138b3e 0x215a3b6c07b151a 0x2a4415f8665124e) (w 0x1f0c3db874b032a 0x210c205846f0ede 0x46c2c6876d0836 0x127c2c886410b1e)) (q (w 0x484145807b09e6 0x28a08dc58f0f06 0x46c54680a38b1e 0x2aac48b407b80f6) (w 0xb6117802c8237 0x48616b885d1001 0xbfa0bac25502e9 0x1c1a17fc00d0ef6)))) (q (q (q (w 0x1c1e3db88370a42 0x1db6086830f07f5 0x114c3bfc5271205 0x28ac23b84710792) (w 0x2e2c1a543c98cde 0x23e2271c34909c6 0x24d438a48438526 0x157455080c9048a)) (q (w 0xae42da8b010bb6 0x163c2c687b700f6 0x1ed2459c84311f2 0x2a9c45985d7155a) (w 0x26d438048bf8b1e 0x1c0615c85d70f6a 0x1c042ed84331165 0x23e42c7807b117e))) (q (q (w 0x69445147018b6a 0x1c042c6859d0912 0x13ec42188f900f6 0x9943b681048e03) (w 0x1b5c31c83c9101e 0x1c1c082c2ef0dc2 0xeec29c8275118e 0x1ed44f681a51406)) (q (w 0x12243db8aa7106e 0x9542c6859d151e 0x2a3458087bb00f6 0x23e42c787011286) (w 0x17aa13ac4fb1086 0x2c6c137810d004a 0x9cc12e826304ca 0x28ac31b863911d6)))))) (q (q (q (q (q (w 0x22dc3a5410d84aa 0x1ec55388370776 0x174c3da8a8d1602 0x163c380894304ea) (w 0x231c082856284bb 0x9541dd8a03116e 0x232c4e541058a42 0x234014813901da)) (q (w 0x95412f81050f4a 0x1ed450b85390f76 0x16343db82750ba6 0x2c0447c858f04ba) (w 0x210c3808943151a 0x198a014c07b09f6 0x71415b8369005a 0x101c3d2874b0226))) (q (q (w 0x1ecc11381c30816 0x285c29c85bf0052 0x174c3da825d0b1a 0x250c5468b0104ea) (w 0x1ec47c858f0e02 0xa6349884309f6 0x28f2016c9231459 0xae42ae41058216)) (q (w 0x716089840a8387 0x250a113c1170991 0x2d7212ec07b0572 0x1d52137c43307f2) (w 0x9ce3a8874503b2 0x163415b85910c82 0xa412e807b151a 0x1f442c687cc84bb)))) (q (q (q (w 0x9d60148773151a 0x1dcc1208aa103f5 0x9d44a1807b0052 0x8c442c852e8793) (w 0x18fc41d86cb03d6 0x16e421e8373072a 0x24040f5c5ad0d2e 0x9540e786ff0e1a)) (q (w 0x28ac26685910c82 0xa43b987cf04ba 0x9d44a1859f00f6 0x1c5c16942758792) (w 0x1d743e4439582fa 0xe5425b849704e6 0x191c43f88110cce 0x174c54687db171a))) (q (q (w 0x7aa139c43300f6 0x1bfc386890112e6 0x954515859f039e 0x154c1cc84e883d7) (w 0x5c22e87be8733 0x5e5ae826f0732 0x5c24b895f0f91 0xe544758271034a)) (q (w 0x191c43f88110cce 0x9b413987db171a 0x250c54685d304aa 0x1ec12e802903d6) (w 0x163447c8275099a 0x102a00bc029143e 0x5c3494227844e 0x9c405f81a6802f))))) (q (q (q (q (w 0x95451585a311d6 0x18140ac80d484df 0x2fc0d385df0546 0x28ac47582710356) (w 0x994131819304de 0x204412a887f15be 0x9940c9826f0b5e 0x21fc4098adf04c6)) (q (w 0x199433387d91022 0x95450f891b03b2 0x5c2c685910c82 0x5e014825d00f6) (w 0x89a06ac5950c81 0xc544dd41a7838a 0x6ae40985210cf6 0x1d120e2c2b903d5))) (q (q (w 0x120c34941eb83d6 0x16343a882b70216 0x1902113c36100f6 0xadc0c8c5910322) (w 0x1ec0148771044e 0xae44b1894284bb 0x9ce279801700f6 0x16b212ec25d0e99)) (q (w 0x257c51f427591ca 0x1d12151c26d0eaa 0x95415181d9020a 0xc561dd88b6820b) (w 0xa412e81050d25 0x250a082c22700f6 0x1ec12e8a8d0b4e 0x1d22082c917020a)))) (q (q (q (w 0x71c34485391562 0x20543a8866b09da 0x5c03d826d03b2 0xa43a28241020a) (w 0x17ea082c7550d26 0x273c2d985af04de 0x242442b80251456 0x21fc332881104aa)) (q (w 0xb5c333881312e6 0x71c22b8a4a838f 0x215c01280bf020e 0x120c12a82b71212) (w 0x41403d82b70c82 0x1f6a05fc591002e 0x2fc3ba858d0322 0x1ec0148105056e))) (q (q (w 0x7aa082ca8d017f 0x190408289431556 0x1ec01484cd0b22 0x2fc139855b002e) (w 0x1a0c59b82e8802f 0x2fe5b689d28053 0x416024805309c5 0x117c008c0110fdd)) (q (w 0x420c8c467166e 0x5ec1a04011802a 0x251c51a8010838f 0x22d20f5c17b038e) (w 0x10543d3422787ae 0x107c3d9425d8852 0xda212ec25d0f4a 0x61a137c2110432)))))))))) (q (q (q (q (q (w 0x215c07880d1032a 0x28ac15c89cb1212 0x205c3df40f184aa 0x9ce303874a830f) (w 0x9d2174c3cf0021 0x193431c86bb0dfe 0x32c42a427584c6 0x232c03d4341825a)) (q (w 0x5c4f1874a86c3 0x204403d869304aa 0x163c1b082d70cca 0x1ee2c78738802f) (w 0x1ef21b0c2b90905 0x3ec07843698b3e 0x228c15c89cb0432 0x4b2078c25506d2))) (q (q (w 0x15c0f140fb90aa 0x29ec53a833d162a 0x6341178b19144a 0x21fc332826305a6) (w 0x1d7415b86551022 0x1d2c1ed83f104aa 0x5c3d2842f0b1a 0x174c2c886410b1e)) (q (w 0x25ac156889c8433 0xd7c01485cb12ce 0x1634203831f0cbe 0x9743d28761092e) (w 0x163c12a82190f66 0x1e0c2e985910c82 0x2a3c391828b0b1e 0x1e92014c5d30b1e)))) (q (q (q (w 0x174c2c780291642 0x1ecc13987228053 0x164432080290d86 0x174c5bb8a8f0b1e) (w 0xe6c24c81908053 0x1e0a0c8c42f0ba6 0x2ddc590828b0052 0x2dda014c5d30b1e)) (q (w 0x2b5a014c0290a1a 0x125c10cc4071626 0x25f43d4425d8836 0x1c1440980290f62) (w 0xa43d8859f0d5e 0x11bc00b87ab0f5a 0x250c2c7897e867b 0x22c461871a86d3))) (q (q (w 0x12bc4c682eb069a 0x1e4c3ef8a7f0a42 0x10bc28680170fce 0xe662c787b8872b) (w 0x209435c839515e2 0x1bfc37986f90cde 0x11bc19e858d06d2 0xcf658080170052)) (q (w 0x2bc41b4c82712f9 0x5c1048398872b 0x250c19e85910c82 0xae41c1439b8052) (w 0xa419e839b0fea 0x8440da433d88de 0x66c1b34211808e 0xb0c433898d15de))))) (q (q (q (q (w 0x1adc29d8521144e 0x1c14409859f1246 0x7744ae42c395e2 0xe7c1d289d50dde) (w 0x28921b3c3db06ae 0x68c11081f30a36 0xe0e1ed89d50e1e 0x1f0c2cf86790cb5)) (q (w 0x175c217802914fe 0x884512851f067a 0x5c01485d70346 0x29820d1c33d0a12) (w 0xf6c2bd876703ba 0x8840d18b4e83bb 0xd9c2c681dd0ab2 0x10bc2eb8509002e))) (q (q (w 0xa419e83db0a3a 0x2bd20d1cb770b1e 0x289c2b286750402 0x1ae434482f31592) (w 0x1be437d89e7104a 0x12fc0b2882f0de6 0x167c290853b15c6 0x12ec0bc846c83bb)) (q (w 0x8061ae83570966 0xd241d482eb1009 0x1a4a10fc08d043e 0x88600b87290412) (w 0x1bcc140882515c1 0x1c9c47b894b034a 0x884411871f0b1a 0x8862cf80170e52)))) (q (q (w 0x148440e8307043d 0x143449f853b097e 0x8843dc8b77085e 0x2c0210fc0170b1e) (w 0x290c41142219676 0x1cb42eb8b2f07b6 0x10bc0d1821f0442 0x12fc3e2421f96ee)) (q (w 0xa410f89428443 0x163c01487c2843f 0x10dc0d281e085e7 0xdf425941e191ee) (w 0x175c59783db0706 0xcf6217850d002e 0xafc548885d1591 0x6cf))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(7,69521425950597087592112275),(8,14631420108),(10,119860593524883),(11,2040039),(12,136903426236569),(14,153933305790469),(17,10773348923201055662093),(19,262470492037476336092465086485),(20,1148554809278013512),(22,63140804533562243253463204521834987566),(23,9187505487084370067639),(25,108313439338637),(26,508960090381484073),(27,508960089575858205),(31,93393320049403090404974596),(32,10551960982613777399815),(33,572015430483746845),(34,1022627332297918447693611843624),(37,31133049917337438513209366),(38,972895727079465095),(39,13825794191),(46,3800452665380647936007),(54,454897650782060585),(56,178283314408939000453610389508),(58,70126220906302428157190279),(61,16711385116),(63,65289853509024612403519621),(72,1207024624592855044),(74,8377269068681075484414153811632150),(75,71334740884036637108084869),(76,72845344589573134576918664),(80,72845898136035275568423069),(81,17047691361),(82,389300641935232441916208542080267184160785),(92,20937612818534210665118317191262027784),(93,62871743399174749788635270),(95,70125999554385140944257157),(96,124824616379946375282081811),(106,1744948),(114,810733705035423879),(115,954862087519273109),(116,954862087519248519),(117,1117003217700716560),(120,4685932417413246525465),(125,119996218102232281298157586),(130,574474001738252496559116836999),(134,130870131137938629398536230),(135,18611342099260499994968271632409772081),(141,16711147617),(142,118209782145156),(144,8523595838),(149,1391626030229389320),(160,391843407708020756),(162,2150128559605231334346751075393563),(166,986374640124461203),(167,999920078253678749),(170,66498963579883003948712076),(177,423386197285609491),(178,1711437684973281372),(179,544758907139040309621623595156),(184,262463237744553761983627837444),(186,508962286921490473),(194,10773348923201055662084),(195,1080989269121998889),(196,23690182739),(197,1035923583082487942),(200,9408960997607634895005),(203,13134536697924534214661),(206,5152266890179807130077861703041078),(209,1121520017240039496),(211,999917878961709188),(212,13208377720165357707305),(213,15385557452101199470693),(215,9445854494551147217049),(218,262460819745340580137078677510),(219,99143871148963304418385990),(220,6004321182253595136336352428212229),(225,572019278774444052),(226,4685977453959276044329),(227,77379554481080115515334801),(228,792320012706857735963286274114),(229,1035927981732978822),(231,1950092727203307561),(232,77077913344508114605678737),(234,126038634235112147944644649),(236,62129185398825),(237,572019281995743273),(238,314470926044064373018119028808),(240,574459795051856877574519840869),(245,77379554481080116186423441),(246,762601289780520574314646487046),(247,569517707998534876020811677844),(248,311992928758686608703401328670),(251,633898146676441616215547707565),(253,136904230862944),(254,102266259734690),(256,633893310382795286448174653593),(259,1878051625705553965),(260,572019281995685941),(261,436899747497435206),(264,262464748901864311817639362599),(266,886396201694690895436865437737),(268,77380661330763833635692744),(269,1612345298024652847),(270,31133418915284153847300127),(271,1121520013615366168),(272,508963389520445508),(275,68010268698602297154052241),(277,38552297649236088443385209427043041416),(278,131957436235919),(291,152458630924802334858062705820768063848457),(292,837766848812695697),(301,15237452002731508555814),(302,77380661416336625206223048),(307,391842307055493139),(311,4169401049958549151783),(313,954810953449775129),(314,486444288650395684),(316,8191327264456872239287),(317,1121513969188143287),(327,1878056576125149225),(328,59379198369812),(330,1787965337157812228),(335,9408961006403728113817),(336,1270082716897075218),(337,1080925489058996277),(338,210015244501023),(339,314466089898014505589604278294),(340,30240126844959),(341,12685050031),(346,14352044305545041469484),(352,175929444253713),(353,2576145826152975343765529655959605),(355,53332622934064),(356,16711598134),(360,21475172369),(362,7859218300090709098629),(364,163),(365,175930383654953),(368,119998505593084561550729220),(369,1477231810236194886),(370,136901614297128),(371,93394205533679064938201132),(372,1013429776953229513),(376,9445746396066402181280),(377,1121520013615808584),(383,65894427121817113412665477),(384,8449599696438547349637),(385,959378884239335556),(386,279805582297442758076450619465),(393,812186592932053340101060116529),(394,4169401057655868809247),(396,29319919473868719998050326),(400,534850852836352805511755931784),(401,436896997912944662),(402,8191327264457945718919),(403,64987179116064012466552977),(404,77077839584549018143350918),(405,1148541614534877319),(406,1035945575865442438),(408,115154243088435036375621705),(409,69521167687169556727668870),(410,70126220906301878401376392),(411,12101951365465422479368),(412,136903560593591),(413,2951807851951399550984),(414,5152348606313281767570497099866281),(415,235301662793748),(416,983009018693486863787871092757),(417,66498890031626076663390340),(424,12396716470724299653136),(425,37389040616189916651943964324111057053),(426,15053020595190753755202),(428,923326993851793540),(431,9408924972660719100111),(432,69822679785494),(433,8043748803320638677191),(435,69826572509215),(436,210565000470629),(437,114859759193977594887913538),(439,4685981958111477760031),(440,15089733919010300411908),(442,968378385771577497),(445,9445818464106941358256),(448,5054844777042687893574),(449,348491351604542345845388639070602047094985),(456,436896996771749917),(458,572019281996062814),(460,16711991398),(462,8523579423),(464,486442092244721751),(467,226506979131433),(481,277323052425788736680382013444),(483,1085487370991116421),(486,68010194893611054184792209),(500,38387896273771049448300582),(507,1148541614467752086),(511,1771072098453726347272),(513,16711606296),(539,572019281996062768),(543,29319661219451688064376857),(544,1040449724912705683),(545,124826092304153396034289690),(546,77379554463061318557016224),(551,67798660490777699302040510613112242205),(554,1585329197751574557),(561,41210936212205936385465825583246409861),(565,123160135065756),(574,14093884496543895789647),(577,34088551882774),(591,16711942240),(594,262463237929012188374643032068),(604,77379554490085665703985309),(609,117107787350148),(610,68010047252095123510861969),(612,9798992004),(615,1013428677844238471),(617,31133049917338539434254358),(618,886432171481282684980134993958),(620,77078208514932941027475639),(621,26389956968468),(622,8523538463),(627,9408924972660920205478),(636,136905304219689),(640,77380144848955216427032752),(642,9445818460806795599983),(647,72846304000439192561197189),(649,9150634525732254580777),(651,9445818463007429754929),(657,2031845),(665,631421964071223004234954236066),(666,131957302001836),(667,13503584176538181550126),(671,82473305399323),(672,262463237744567271133242507268),(673,63473212966837898922990863073946206239),(674,1612464595372122159),(675,1121514518205350023),(676,67076719624221),(678,1085495069048692902),(682,1080995317645164718),(683,7933005276387560652953),(691,508967238280806448),(697,1080989268317151304),(698,69826572419113),(706,262463237929012188375112933380),(707,62129655480361),(709,1544801748974714930),(715,14056905428455328612372),(716,116554071466007),(717,229254348840996),(722,436900847075893284),(723,69824827285535),(724,508962289740382281),(725,66498890031623881197068435),(728,4501460471429739159593),(731,1819630178432139305),(736,9187235237015222788120),(739,1148541614467506329),(742,1153061707239112815),(752,454900949316927529),(753,25502179420),(754,229254348840980),(755,21476401329),(756,68010268680586249578455185),(757,1823994134176776196),(758,1842008532686258180),(759,3121495),(760,194069976752148),(761,238718269719232532),(762,3984960646211910934569),(763,62129655382064),(764,10920927384338228887560),(766,3318029),(767,1153061708514468047),(768,3481873),(769,262472305979671133941301526556),(771,391843407708020761),(774,3449113),(776,3514649),(777,3547417),(779,3318043),(780,3514653),(781,3547421),(782,3383583),(784,3547423),(785,14315123785353289572356),(786,3252517),(788,2150165702038093076343659325390877),(789,3252519),(790,10883889788148015767558),(791,123323420617485105863778370),(793,999917878961954969),(794,1612349146651058246),(795,3547447),(796,3547445),(797,15089733919008555704326),(798,1783483730447679532),(799,14942340130748496445506),(800,1474612),(801,1842030525603495980),(802,68010268698602296885616785),(804,3579091736498750930966),(805,549489735631257636),(807,1391748630138003476),(808,15237506057473788264470),(809,34088551882790),(811,4685909891718528278550),(813,8188166206),(814,28317776302989068642130713966038496449290116964356),(815,77380144799411771899830473),(816,1148550411634647238),(823,3547457),(824,3252549),(825,4381532849361518494536726897410193),(827,193520556679241),(829,229255422976068),(830,14610298737421724516418),(831,3481929),(832,21542830172),(834,11437445226701668032534),(835,1878056574514536489),(836,3481969),(837,8892371098750474723463),(838,6247244621162274576897000062631940),(840,8043748802220925706402),(841,2039860),(845,8188166192),(847,136354073264332),(848,119687567288493311217205314),(850,6493974569610130817105),(856,176477790707732),(858,436899746289098769),(859,3416421),(860,3449189),(861,3481957),(863,126034243279441138448408582),(865,9408961005855583166665),(866,3481959),(868,2941239),(870,1585320400517718047),(871,77077876473537964384174254),(872,1116993323170717828),(874,4169459615997507649616),(877,391843407707971604),(878,62128917160009),(879,4169428086948872093716),(881,14228119644),(882,3468379737511575330847),(883,100615380787239),(884,14647012049144898576388),(885,1657386792057905169),(886,508962289404592145),(888,59152694578462176571797440854736879652),(890,2951807853050911178760),(891,1148550411634614491),(897,77380439947315850935247001),(900,508963389520125988),(905,93398965383690911682732159),(910,1711537190439657492),(912,77077913344508114606137545),(914,119311306506264),(941,101166009729078),(942,1396163716932083743),(943,28317776298909169624835092882556359134184931999748),(945,9408924968811891458255),(946,423386198627786759),(949,123314603042287727034376258),(956,631418941461512557183219908808),(957,995412629462950021),(958,1148536666665394383),(959,508960090381484109),(971,10846928735012546469897),(974,1585320401323122719),(976,136349240836228),(977,1040455223477985487),(994,508962289807491140),(1008,107604728577300715888910341),(1013,4665409825786960047547857780129925),(1016,23958863980),(1020,21475287071),(1021,12618036868861838114889),(1022,3813571725788089097428966604677465285943738412),(1023,3579082725447514112020),(1024,210015244501054),(1025,14610330271414202277919),(1027,3468379737509561810952),(1028,1013430327178879126),(1029,12618009843414641926169),(1030,1148536666665377990),(1031,3383639),(1032,3383607),(1033,3416445),(1034,21475762217),(1036,77380144799408472895103136),(1037,15237582629114559127614),(1038,572019281996062790),(1039,1540282755446104086),(1040,1396149973036736534),(1042,3383679),(1044,69825163091999),(1045,1013428127551529110),(1046,1387137824704405529),(1048,1387137825643929625),(1049,75264524615086170844102863),(1050,69825297104944),(1051,14563213336),(1052,3121473),(1054,169328482099236),(1055,572017632325910620),(1056,15237474523479968129046),(1058,2548021),(1059,1153061708514517182),(1060,16711975012),(1061,77380661294731738014490807),(1062,15385557452098044862505),(1063,3514721),(1064,572019281861730335),(1065,508960090515644457),(1066,14647043593583743614985),(1068,3726521555206640369705),(1069,999917328266616985),(1071,4501514521223076028454),(1072,1148554259388358860),(1073,1013427027905683604),(1074,1540282755445891091),(1076,175937967612016),(1077,170977749499935),(1078,226505905651792),(1079,262470492037476332793191841836),(1080,77077913330977522031362210),(1081,7933005284632488460420),(1082,21476868151),(1083,1013430327178879174),(1084,15237582624166085443646),(1085,1116962532884914196),(1086,8560262140434176327816),(1087,3416373),(1088,101716168220726),(1089,549711271869839665271319838870),(1090,119307279974472),(1091,7969952819276588228755),(1092,1148522920622260386),(1093,69823399119555766512722052),(1094,3383655),(1095,13208332681418425950249),(1096,1819512527466643500),(1097,1148536666665377993),(1098,25502146651),(1099,7140200494150643912596644860076063),(1100,999920078253432979),(1101,71334740861516989099909253),(1103,1279075622433488908),(1104,968375087236694163),(1106,1121524414547886152),(1107,68010010372119423368839315),(1108,1117010917370028164),(1109,549489735631142932),(1110,208915732897821),(1111,7969952819276588228756),(1112,17614238573113873849913672600012554271),(1116,116554071220247),(1117,109413756493959),(1118,1585320400450560031),(1120,15237474527328594370598),(1121,21475762193),(1122,7969822186295728988181),(1123,508967237811044420),(1124,24741763383304),(1126,175930383663135),(1127,3449161),(1128,1040449724912951449),(1129,3579091732649990471688),(1130,193520556703773),(1131,1751958533391613983),(1132,311995045965313444841175523358),(1133,3449129),(1134,1148550411634614487),(1135,67076719624284),(1136,67076719607888),(1137,11990861078954968186946),(1139,6490650879656640773282301852401673),(1140,255046176679795867854066466838),(1142,7139670653093635932187386523795500),(1143,13134545706772720951337),(1144,62871559003799854209179781),(1145,3514711),(1146,69827176415263),(1147,572019281996062758),(1148,16711352344),(1149,10920927384338698674214),(1150,3579091739247999860806),(1151,1396185707164639270),(1152,25502408796),(1153,59380138213456),(1154,72846340893926240267346056),(1155,67076719362077),(1156,34088417640468),(1157,30240126787604),(1158,1585329197751697481),(1159,1261048030589820950),(1160,34156213174254881670037540),(1161,9445818464106941382829),(1162,16711860310),(1163,2039838),(1164,1117016417478811854),(1165,175929444253737),(1166,9408668240540165488790),(1167,9445746397715736666272),(1168,1396146124611698719),(1169,208915397484589),(1170,515045322516465967765447049350),(1172,3481897),(1173,1157562006184059030),(1174,26389956952072),(1175,77380144799408473029337248),(1176,117651435364375),(1177,100061396803607),(1178,68010047175517984041107601),(1179,1261037034399662085),(1180,508929299559137288),(1181,328789163828781078),(1182,8523579447),(1183,16711843940),(1184,3579082729298824781846),(1185,17047691390),(1186,69825498677335),(1187,77379554476576516559077533),(1188,65289410679057909577621637),(1189,208915397484645),(1190,6641530511650326749316),(1191,7969822190145161576581),(1193,101167351193623),(1194,1013431976379195542),(1195,1080990368634232943),(1196,8855401035659521876039),(1197,28412966823205623187103769),(1200,8302007727800288780421),(1202,72846377778403339872559238),(1204,7748766889280406320438368174661726),(1206,1603343596663906372),(1207,9445881505702342918306),(1208,896320791733518471),(1210,69824827228191),(1211,210015244443679),(1212,140754602934335),(1213,1148541614467260563),(1214,208915733028965),(1216,25502122043),(1217,2271892346101135253292025345753104),(1218,1040453574210543817),(1219,51177326549277879107529656045695811590),(1220,999917329072070806),(1221,10330568534579856269337),(1222,1603340847884836932),(1223,1148550411634532553),(1224,21475319839),(1225,2039915),(1226,208928684867629),(1227,9408956497308086419646),(1228,1040449725718405270),(1229,762603104460553606615871422470),(1230,972895727079120967),(1231,175925014814737),(1232,18112881625602677411431079099358388268),(1233,123622995624126564679229460),(1234,1148550411634417830),(1235,1819512527466668073),(1236,55531511586857),(1237,9150584978438899556484),(1238,972895730301067399),(1239,972895730502393991),(1240,77078171670978891817230471),(1241,9445881514498435940514),(1243,69827176415294),(1244,34086538362900),(1246,1040453574143418569),(1247,34156176199688194714189870),(1248,16711606425),(1249,1585320401457242185),(1250,1896029188494884872),(1251,193520556818461),(1252,1040450275608043655),(1253,34088551858198),(1254,7342241041083630084118),(1255,7584055341),(1256,56830176156968597781785874137180528665),(1259,9445881515601102094542),(1260,12617996332615759814681),(1263,18740379584593130380558360),(1264,1603336999258398793),(1266,1396172513025081391),(1267,1612345298024800335),(1268,1148538315999994054),(1269,1148550411634417862),(1272,1585320401457192977),(1273,9445746393866841956512),(1274,4685981960860659843152),(1275,247727118644117528),(1276,62870636581019528467644549),(1277,1035950524204638342),(1278,8302007727800557142149),(1279,53332421566486),(1280,972895730301067417),(1281,508962289740226589),(1282,13577312604388260708369),(1283,117108525670534),(1284,5172559208745083154613084496306308),(1285,8486475169636828758150),(1286,13208377720165357969481),(1287,14093884491596093440062),(1288,7969822190145161560199),(1289,1148538315999994006),(1290,436900847076171798),(1292,1585320400987488287),(1293,12618036868861838041110),(1294,77380661272213188444094647),(1295,16711483432),(1296,8191345273908451582099),(1297,77380144799410672321093833),(1298,77380144848956865694474416),(1299,1603340847884836900),(1300,169328482099220),(1301,67),(1302,7707583076475975388282831354839084),(1303,1396146124611641369),(1304,8117540287063193264261),(1305,1657386790648406055),(1307,116558702321757),(1308,38386973864503722148880409),(1309,1148544913069760719),(1310,30239925461014),(1311,30240126787606),(1312,175926021529617),(1314,7822122077934193942550),(1315,136903426236440),(1316,1062977070777794597),(1317,1033125766064871882756),(1318,7139687986974379765158985110437892),(1319,227057674731575),(1320,77380661308244735987212496),(1321,1148541614803345562),(1322,65289669010057028514816133),(1323,14228119639),(1324,235859270705246),(1325,1585320401323089951),(1326,69521425955105635424600198),(1327,100616455241791),(1328,72846340934460285912645768),(1329,8523710495),(1331,279808000370424893023302664236),(1332,1148550411634614494),(1333,7969961814377993674887),(1334,107),(1336,7748415323678461416582051009650798),(1337,262474118076966323544475885574),(1339,1040455223679312073),(1343,9445854480807251861673),(1345,12617964804669790478343),(1348,12618036868861837647879),(1352,21475876895),(1353,28992069724),(1354,77380144799411771630887057),(1355,77682892722613245707739286),(1356,8486475169636828758163),(1357,999917329071923353),(1359,1540281106178498585),(1361,1261055726500126728),(1362,193520556818509),(1363,136903760986136),(1364,1116979029519540358),(1365,8523620383),(1367,116554742882391),(1369,262474421489161483201370275844),(1370,999917878961954963),(1371,21475205161),(1372,954848886466486293),(1373,990909029500002437),(1374,66498890031625530464845957),(1376,130857454854183),(1377,968375087236694169),(1378,7969822190145161552008),(1379,11437445230550093045801),(1380,1720444884228038718),(1381,1387164214124421140),(1382,65289853400915678338285701),(1383,12101528030949210136644),(1384,7933059319581075726472),(1385,65289927187904618030112904),(1387,8486502191785355886792),(1388,1387137825644027909),(1390,1035941177416278183),(1391,1387137825644060713),(1394,1387164214124494889),(1395,169328750534692),(1396,2150165698411241641351949769031684),(1398,15089828501747556081668),(1401,15385134030717125566490),(1403,1013431976378949785),(1404,1612356293946564646),(1405,89464237222577361268318233),(1406,1117002668414541833),(1407,1261055727171215367),(1408,16712073328),(1409,1783483730783207455),(1410,1783601381413060639),(1411,1603338098971279396),(1415,1261055726500126740),(1416,10330568523584068886553),(1418,9445881510102470025350),(1419,572008833883742228),(1422,1441321209106374676),(1423,13577312601638340788271),(1425,136345952182359),(1426,136347965448279),(1428,1117016417478754461),(1429,1117016417277452433),(1430,9187564043776003080376),(1432,900773258164101192),(1436,1950106469487812616),(1438,136345280520215),(1439,1148554259522642124),(1440,136904633532516),(1441,574473699433001609407595872390),(1443,9150598490336890831049),(1444,3468379728163712974868),(1448,136899399024664),(1449,21475762221),(1450,9445881505702342877335),(1451,136343133241366),(1452,1657386792527863825),(1453,123709488226505),(1455,238710573137821704),(1456,8301976196004551507984),(1457,3726481016211514793992),(1458,1873633790266646548),(1459,16644038753),(1461,10921224668097150361641),(1463,1842034377115516977),(1466,3468379728164115685401),(1467,16711745608),(1471,1026935627428962436),(1472,175937296318519),(1473,169328750534676),(1474,9150544413602230616196),(1478,1387164214258737193),(1480,1603389776487833701),(1481,391843407708004377),(1482,1585320400316342301),(1483,70125556787483128968192145),(1484,1033125767164584837124),(1485,1261037035473543173),(1486,13208377720165559361615),(1488,9408879932815282184393),(1490,69827176529951),(1492,23019339884),(1493,12986944727638283509791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2634916,get4 s2634916 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2634916 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1434384818d03c1 0xcf410487be83c3 0x1ee453f858d0f06 0x1eda19ec42f002e) (w 0x1e0c145858d03c2 0xcf42eb87bf0412 0x5c3dc85910c82 0xbcc5bb81a30052)) (q (w 0x66448840298b1e 0xad20d1c23d0a4a 0x119c0e341e1855e 0xa2e17d8b42838f) (w 0x6de2908527036d 0x16aa15ac0ed1041 0x472179c4690826 0xcf64c484131462))) (q (q (w 0x1121bec89506d5 0x12544194045861a 0x82e226820a8737 0x270a1cfc855126d) (w 0x84c3fe43a588ee 0xb5c16e858904ae 0x19b41328b1d089a 0x184443f85e5101e)) (q (w 0x1792132c60b0c12 0xf26305826508a6 0x1de21ebc3b70efd 0x4ba1fcc35d0936) (w 0x113446f426584ca 0x8f451644078b42 0x1aec16e85450df6 0x6ac4c686670d82)))) (q (q (q (w 0xee448144158a42 0x160c48443b98a56 0x3844fe4429920e 0x42c269443d884e) (w 0xa6e12f829a88bb 0xa5a14cc25f0531 0x97c155429784be 0x3a612f80e88557)) (q (w 0x2532073c25f01cd 0x97c072446d84be 0x97e00b87b881cb 0x10741fc44898f82) (w 0x42e0858a3e8933 0xcd604584fd0669 0x1cb419780290b81 0x12be397858d0e4e))) (q (q (w 0x23c0af80cf01a9 0x20543bb408f816a 0x1f945c88346816b 0x1f7404783350746) (w 0x230c38c408f8e86 0x186c35c80b5011e 0x16cc37f86f90cde 0x109425a844b1232)) (q (w 0x23e3f987dd0a42 0xe8e0d586671185 0x1e840628a5f05ad 0x1d40e0844905f6) (w 0x1e4448c869f069a 0x2d43fc833509fa 0x2cfc21281ab0cce 0x18a203ac7dd10c6))))) (q (q (q (q (w 0x2e744c881990436 0x33c36f82d70f8a 0xbec4d580d50f96 0x1a7c1f7843b05d6) (w 0x1e7c3f688631232 0x1fe43c886c1097e 0x10943f281ab0cce 0x116422884148437)) (q (w 0x263435d86fb0b66 0xc5c58a43358a42 0xfbc1a384b10636 0x86c1c3833505d6) (w 0x5fc3ab80750fca 0x1fb421284af011e 0x218c59f87f30f3e 0x1d63a185930fba))) (q (q (w 0x2d4047c1ab0ccd 0x22e3ee84250116 0x22c10dc3a30e31 0x86a045c7dd084a) (w 0x1094045807507ba 0x1d63f985930fba 0x109423286450435 0x1f7403a8863167e)) (q (w 0x205203ac7f30b26 0x163c03a408b8d62 0xba61e282e88437 0xa434981870edd) (w 0x54a014c21b065e 0x2d1c25e4187888e 0x27cc20c8b29128e 0xafc12288348637)))) (q (q (q (w 0xe8e29187dc866b 0x2004382881312fa 0x2d605a87f2878b 0x105618e8a551115) (w 0x1c843d080c300e9 0x1d624b83f70656 0xf5a21dc1990e11 0x12420643d788a6)) (q (w 0x2e12223c31f068e 0x104c44944af9462 0xc060708300897b 0x1c72269c5810a91) (w 0x1f2a271c87f1026 0x13a6237849716ea 0x1ebc09380c110a9 0x1f2c1fb89bd01da))) (q (q (w 0x8f458184e9161e 0xb5c16e860b0522 0x146406784e30cce 0x167c3fb879f0c8e) (w 0x1bfc2d984570fa6 0x160c3e088310c72 0x1fcc2ea88468183 0x199c16b82ad0182)) (q (w 0x115c3e980cf09c6 0x20c431c86ff0b66 0x3062cf87f70b06 0x172c24b8b0f0f95) (w 0xbd426244e98baa 0x109424b8b3f13f6 0xd1c03a832c898b 0x2dc0f980330062)))))) (q (q (q (q (q (w 0x13142e7822d0aaa 0x86c1ee80eb01ca 0xe1c50687af084a 0x8f440a871910de) (w 0x13a43f980b51186 0x55c09280c10fca 0x8bc15686c10c16 0x199c16b82dd0426)) (q (w 0x15fc28c80cf09c6 0x116422585a30b42 0x1f4c2cf87f70f3e 0x18e437f85b308ae) (w 0x1d5c2c187c11062 0x1d624b87208067 0x2d651880db06b1 0xba2060c1f31249))) (q (q (w 0x39620c8abd10ee 0x324116c87b0fed 0x11bc24b88630b1e 0x4c06a8ab5114e) (w 0x30429a40138832 0xac01880970492 0x1324231817f0a66 0xcf442d84b505b2)) (q (w 0x164c24b8ba100ea 0x4c5ad8419135e 0x25e2c78863079e 0xc41c2851f1749) (w 0x1fdc3ab87a10b3e 0xbd4431858f012e 0x4c20c89af079e 0x15c429985d8812f)))) (q (q (q (w 0x12d41a6817f016e 0x176425b40c18966 0xf6c1ee853302fe 0x5440fc80ab0182) (w 0x1244224802b0062 0x2aec17d800d07de 0x26bc005858f12c2 0x25c0098b5b0832)) (q (w 0x4c20c89af0986 0x2c53b80108017 0x1f92005cb5b012e 0x4453b800d8b1e) (w 0x124264401396b6 0xc7407280c3068e 0xbd4431800d1332 0x3620c8013079e))) (q (q (w 0x7cc10682990fd5 0xc423183850a6a 0x164c06184c91576 0x218c00684cd0016) (w 0xbd422380d50b1e 0x1e42009c419079e 0x1fb43ee87f70586 0xfdc4aa846f0fe6)) (q (w 0x2c2c9832f0026 0x3606a858f001a 0x2aec06c82d906b1 0x20c452786468027) (w 0x1e44257874304aa 0x163c005872f0fee 0x4c006807501aa 0x10641e782f5088e))))) (q (q (q (q (w 0x30c08f400d90c6 0x4c006846f12aa 0xf3c17a8863088e 0x1032006c00b0832) (w 0x133c08f880906c6 0x34005841916b6 0x20ac40480148017 0x2c00684190186)) (q (w 0x106426784c88017 0x2c06c8abb001a 0xfbc17d84c28017 0x1064006800b099e) (w 0x102c06284488017 0x2d6c00580150922 0x150a005c419001a 0x2d6c48c400d8b3e))) (q (q (w 0x1bc2005c00b0b1e 0x84477401395ce 0x24543e5401583a6 0xae1b48ac88043) (w 0x19641f486c515f1 0xc615c88ff0a76 0x2ea03ac1e10c45 0x5541ae835b07c6)) (q (w 0x2400380dd0126 0x8cc58f409782ee 0x30622b85e48177 0x1e12061c169024d) (w 0x25c2062c9331262 0x296c3ab40dd80aa 0x3962d986fd109e 0x2d2208fcb230f95)))) (q (q (q (w 0xdbc3ab4151967a 0x11e429d883e83a7 0x268c57f863a83c3 0x8ce54f89d083f3) (w 0xfd2124c1f90c5d 0xc44407888d0c6a 0x293214cc4770a7a 0x2a24308884f003a)) (q (w 0x123c301401d91e6 0x124456b42c3890e 0xb9c37f89228623 0x6d2173c59f0c72) (w 0xeb42b14047808e 0xc4620d8310836b 0xc42196ca3315f1 0x1dda188c01706ba))) (q (q (w 0xe2c1be433d943e 0xd8e348880c86b3 0x1f2a056c0ad05b9 0x24d21b4c7af1436) (w 0x91419e87191102 0x1cc3d0436f8482 0x904059833d00fa 0xd4c2044073845e)) (q (w 0x23b445e88b08167 0x136424b827886a7 0x139213cc0170836 0x2d7a194c4e10652) (w 0x5ca1bec0d100c6 0xd1a053c48f014e 0x7a419e4347878e 0x44c08b87a083d3))))))) (q (q (q (q (q (q (w 0xe1655787b4822f 0x1f021c5c5930fb9 0x1dc19e43c7948e 0x5c0898a9880ef) (w 0x76419e41138846 0x115c2d9421f843e 0xf8e2988578879f 0xdea0f2c1e50679)) (q (w 0x190a1bdc5c90bce 0xb5c16e82b30472 0x115c47042db85b6 0x10260128b9887d3) (w 0x109624d849d0021 0x101a223c5d514a1 0x142c19e4449912a 0x38e07182fe88c7))) (q (q (w 0x2612113c467044d 0x5c4eb42ff893a 0x10562108414890f 0x19ca248c017132d) (w 0xb7c01344c38842 0xb7e22683a0804f 0xc4a10bc21704dd 0x8144d0426f8a4e)) (q (w 0x9b43ad891c840b 0xa4e149833c8627 0x142419e43a18b3a 0x936126833c898b) (w 0xcf2127c24f0679 0x143419e419f833e 0x1366281833c899f 0xcf2274c4f10679)))) (q (q (q (w 0x13f419e44ed89ee 0x94e129833c89e3 0xcf2125c24b0679 0x23419e4087810e) (w 0x206040833c811b 0xcf203ec07d0679 0x6ec19e42898512 0x6f60de833c8377)) (q (w 0xcf20e0c1c10679 0x21419e41a18342 0x6fe0df833c810b 0xcf20efc1df0679) (w 0x78c19e41e783ce 0x62e0e6818a83c7 0xa6a19ec1cd0a21 0x73414b429b839a))) (q (q (w 0xa5e226879c839b 0x13ce210808d0691 0x150227bc1bf0509 0x10cc596406180c2) (w 0x2b0a27dc293098a 0x120451c44fd8512 0x93c12581fc8a07 0x17e403088fa8497)) (q (w 0x1ebc442888280c3 0xd741ab83f10ed2 0x9044358ac686af 0xc7c5004509856e) (w 0x108408c81391552 0x2eaa18fc289011a 0x10ac145450b875e 0x106c1cd428b800e))))) (q (q (q (q (w 0x6d629e81b48737 0x2b1409d81150991 0x403381b8822b 0x1322000c62b05c2) (w 0x21c09d406781ae 0x4dc53580668373 0x28c2033c1190276 0x1184504450d8ef6)) (q (w 0x118625e850d13d2 0x228414182cd0315 0x23403c84c90882 0x1e608c81390106) (w 0x13f2041c14b018d 0x92c2bb414b8382 0x272426484ed0106 0xbf41f742838a96))) (q (q (w 0x178c44742cd88d2 0x191c31c888d0dfe 0x14462e883a085fb 0x144228dc3d9016d) (w 0xc74115451d898a 0x69426a422b89e2 0x20944b48a7108de 0x21e226ac53b111a)) (q (w 0x148e4128a0f133a 0x132292cacd0229 0x88c0c540498092 0x7a40e581e4809b) (w 0x70427681e68397 0x88e24f87d283cf 0x131a018c1ad0061 0x14b43f8852d0332)))) (q (q (q (w 0x13b40de854c8333 0x14c4127857c837b 0xf2c10044c789b2 0x125c1958a5c8403) (w 0x14ce2088a3a8a5f 0x153c2bd83e30a25 0x206400843cb8796 0xbc6208892f05e2)) (q (w 0x1de03b80810991 0x7a6106820f03d1 0xb8a106c58505ad 0x2dbc1aa42e3860e) (w 0x1d229ac2dd07c7 0xeac5d54075804a 0x15061448ad28a73 0x150e11e80650b09))) (q (q (w 0x8040bc891f0021 0x125c2ea841d0932 0x15262ea85ca8933 0x1522100c2010a5d) (w 0x24c352452f892e 0x15361d786cc8a93 0x23414489490229 0x247208ac43102f2)) (q (w 0x125c319455381da 0x117c1b180108aab 0x197c20c82d908ce 0x72a1b1c4970baa) (w 0x1d3202bc1e500ae 0x70427041cb9216 0x1dc12581e68833 0xa1414081110596)))))) (q (q (q (q (q (w 0x26920f3c1c10512 0xf54008424b8382 0xca402a82848503 0x1560e084e909ca) (w 0x2ca165ca830949 0x42059c4971426 0x10540d389e905f2 0x69e210831d05fe)) (q (w 0xd4a17cc5310a01 0x12f44eb43298562 0x103c171867c86a7 0x91a171c0ed0dd2) (w 0x264429a406b80d6 0x10345688872848f 0xa2408c808d05aa 0x14c20742d58826))) (q (q (w 0x252c0f6405395ba 0x21cc443869083db 0x12f4209850d08c2 0x175410c440f85b2) (w 0x1056208800b11ba 0x137a22fc0e10991 0xddc1bf8283080a 0x11a407180df07de)) (q (w 0x105c24e849b0022 0xa0e16c854b09da 0x11b21bbc1c109cd 0x2141bc8343016a) (w 0x26641a48345020a 0xb6417a8413063a 0xb6c1aa40b589e2 0x1cba082c4730766)))) (q (q (q (w 0x2c7216dc2e50512 0x60a17ac66f0c72 0x1e00380ab13f2 0x1fda1bcca2f0ead) (w 0xf8c496446796ce 0x19f412c825710aa 0x136c15883e288db 0x22ec4d644739372)) (q (w 0x27dc3c882db0666 0xfc43e087250e5e 0x45c0a780e2894b 0x79c0de840b059e) (w 0x1c9414184911476 0x6f616c83f10e5e 0x12944fb831f0f21 0x12843978757037a))) (q (q (w 0x28f20dec7c10e86 0x9543ab828381ee 0x112c22b81bd0f22 0x8941148286859f) (w 0xf6403e80b7000e 0x27c0aa818304a6 0x296433640078012 0xab444482d70142)) (q (w 0x267c437400985b2 0x234c337830b1322 0x12ac38c8afd0d66 0x7fc05083a907b2) (w 0x6fc264808303fa 0x1c00482870376 0x1fb425083ed07d6 0x1d5c3d781250f3e))))) (q (q (q (q (w 0x127424d886108de 0x1e3f282d90802 0xb8c004c3411371 0x213c3f088bd0cfa) (w 0x19b435b88cf0c1a 0x114c16b86670cd2 0x11fc1c0407d889a 0x21bc01c83ab0616)) (q (w 0x21c40ff809d033e 0x1fb444d869f029e 0xa1a01cc2d90f3e 0xe445484c900a6) (w 0x153c2b6856f001e 0xaec15885cb0b9e 0x1f7425f807d055a 0x1fb42c983ed07d6))) (q (q (w 0x1d5c3d787e50f3e 0x1d0c0de82cf000e 0x114c22687c108ae 0xe7c37440078896) (w 0x22f433e800901de 0x19a4336860d109e 0x374505400985ae 0x127407188a9081a)) (q (w 0x153c2e7400f87f2 0xab400789ab01c6 0x1d5c003800907f2 0x1e7c3f687af059e) (w 0x1f043a1844d08a6 0x112c22b87f7037a 0x12bc457869e800f 0x104c4d8889308c2)))) (q (q (q (w 0x10643c8400f85b2 0x1e7c3f68009056e 0x1d5c2a584ed0f5e 0x1fdc0de800f000e) (w 0x1f0422684530896 0x1e5b384570e86 0x5dc2a088750f21 0x1b645ac8719010e)) (q (w 0x1f7429081ab0cce 0x1cbc39280df0b26 0x9ba01cc7f307e2 0x2c0c18581b50ce2) (w 0x1a2416e823d07c6 0x1aac356866f119e 0x159a029c2b10d66 0x26fc1f1846f0b9a))) (q (q (w 0x1f9203ec54d0956 0x20e3cf87ed00a6 0xa1c454840101c5 0x20c0e085cb0936) (w 0x19bc16e83e3070e 0xac43c8807d0d66 0x1fdc15682b70576 0x1e7c3f68aab0012)) (q (w 0x1ebc01c87f30776 0x1e4201cc7570f82 0x22a403ec0c91216 0x118434f840d115e) (w 0x2aac3fb8893081e 0x28c43ab82d90826 0x177401c80838826 0x11343e08743000e)))))))) (q (q (q (q (q (q (q (w 0x1284225845708a6 0x2402984aa800f 0x27dc3c140398776 0x26fc2fb4053878e) (w 0x11fc15d82b107c6 0x14c1dd80390012 0x11342298a3702ae 0xe63ca87bb0912)) (q (w 0xabc11e80250cb9 0xb744f2883d1452 0x19bc31b863905ae 0xe43a5402584aa) (w 0x1c2c787bf0f4a 0x1014042887c8073 0xb942ce8a97023a 0x276212841f099e))) (q (q (w 0x1b3a04fc2550505 0x6340f281bb04fa 0x224c08e8709010a 0x16342ce8a970f6e) (w 0x27c3c182e5013a 0x107c26787bf002e 0x2aac3e1805301c7 0x163c51b848902ae)) (q (w 0x1c48b8039000e 0x241568a1c8073 0x1314172859d0e96 0x14e2e887950f76) (w 0x1e0c08ec09f0e95 0x11342298053029f 0x5562c787c30f4a 0x5543918aa70a21)))) (q (q (q (w 0x13141f8858f0f86 0x1c08d80070072 0x1c8c172814e82ab 0x1f0c2e885110b3a) (w 0x107c01c84c50b1e 0x1c08d800702aa 0xc645cd8584800f 0x1acc1d5847f0c26)) (q (w 0xac415d832910de 0x154c49d40398012 0x1e4401c81ff0472 0x1e7c3f68009056e) (w 0x46e16c81250536 0x1d5a0aac18f1191 0x46e3d784670236 0x4641ba8b6b0269))) (q (q (w 0xb5c15682b70f22 0x1c640bb87570307 0x1a1c333863105a2 0xfbc2c982eb0fba) (w 0x46c397872501be 0x1f043a1808307e2 0x1bc0aa80388107 0x1eec3ca87a50e96)) (q (w 0x114c22680830b1e 0x46e225800708ae 0xbac1bf85170bc1 0x63e425859c82ab) (w 0x62e14385510315 0xd1444489b3080a 0x441e881550142 0x224c4d7818f0936))))) (q (q (q (q (w 0x76445287bf0ba2 0xb6420f832f002e 0x28dc04f8783127e 0x112c2c78aab0f86) (w 0x20c08d858f0e96 0x1c22b8453089a 0x27dc3a5409f8896 0x163c050c3c70f06)) (q (w 0x114c2268083013e 0x1e003844b08ae 0x1d62041c177064d 0x288c188409f8a12) (w 0x19ac466411b8bae 0x1a40eb87c31252 0x1d2c38a823f088e 0x46c00883d5038e))) (q (q (w 0xe6c2eb87b7032a 0x1ed4391858d0836 0x46c14041b58b1e 0xe6c2eb87030377) (w 0xd820dec58f0f6a 0x111c3a587c301ee 0x4417283d50f06 0xe6c2eb811b0b3a)) (q (w 0x163c3da87230836 0x3de0de81b5098a 0x121a0dac3670e95 0x174c24b84b30efa) (w 0x106c0da87c3037b 0x12243df87b5038f 0x1c22580f70b1e 0x1f5c0ec87e281ef)))) (q (q (q (w 0x6f620d81bc83af 0x1f0c23782a50e95 0x191c22384b3104a 0x1edc0088acb07aa) (w 0x16341cd85d70236 0x71c3df41e58836 0x1f0a0f2c1e5038f 0xf543c184470086)) (q (w 0x46c2ce801105ca 0x1eec262839b0bae 0x2ae40f281c70836 0x12243da87390e46) (w 0x20cc0dd41c78b1e 0x174c24b81bd0966 0x112c0e341bb8836 0x245a07bc0f7000e))) (q (q (w 0x12cc23789b7057e 0x175c08d801107aa 0x1d1a08dc4230736 0xc40ed82bf1382) (w 0xe642cf811b1602 0x6ec4a1849f002e 0x13ec580411b893e 0x71e10487c2837b)) (q (w 0x122400c81db8f06 0x6ec08d81bd0b1e 0x1c22580f7093e 0x26dc1b982c281ef) (w 0x1fb43ab82bf14c6 0x1c0ab859f0f3e 0x2ac039411b81ee 0x15ac04982ab00e7)))))) (q (q (q (q (q (w 0xea45bf81671132 0x17a40bd83cd1656 0x199c36c88c30e32 0x164c3ee85210356) (w 0x105450387f307de 0x46c3fb84970656 0x112c3e0800b0822 0x24e07b80070fa6)) (q (w 0xb740948543025d 0x46e333860b05ae 0x125c3fb859f11e9 0x7120ddc75708de) (w 0x19943c88811158e 0x1c6415f8a4115ee 0x12d42ea83e10fee 0x156c3ab81bb096e))) (q (q (w 0x19a0ddc41d02f2 0x4644a7812505b6 0x120a033c12505b6 0x79609a81bd81da) (w 0x33c23784970459 0x1f020fec7430e5e 0x3b44e241ff8822 0x1d5c548840b0cd2)) (q (w 0x1f4c0fe872f019e 0x3dc0498743000e 0x24241b88354844b 0x1d5c11682bf091e) (w 0x1fdc112806500be 0x1f0400584150f5e 0x1e7c3f6845108b2 0x7f43a1872f019e)))) (q (q (q (w 0x3dc00387d30126 0x3dc00387d303fe 0x242412c88548453 0x123c15f87af0cfa) (w 0x8b43ab817f07ba 0x116411284b70966 0x1e7c3f685d908a2 0x7f43a1872f019e)) (q (w 0x112c00387d30126 0x7fc07b82290b6a 0x7f607b80070fa6 0x18e400f805f0d19) (w 0x165c11e8237024e 0x16b434d860b0dfe 0x1f74290803309c6 0xfdc3d780ed0b26))) (q (q (w 0x7f43fb87c10016 0x1cbc06782290fe6 0x1e7c3f680070fa6 0x7e07b80930e86) (w 0x2ba2093c17d0371 0x5cc02085bd072e 0x564332861d104a 0x2c5c16b80cd01a6)) (q (w 0x1fb42378757057e 0x1d0c22c801f024a 0x1e42020c0f70126 0x1fb40208a9b0086) (w 0x24c3a187c1003e 0xafc1e2404181ee 0x24e3f9846f0eae 0xf5400886f707f1))))) (q (q (q (q (w 0x566223876307b6 0xadc16b808f0fb9 0x1d5c3c880e10602 0x1f041fb8a9b022e) (w 0x1fdc24b81590fe6 0x1f4c00f841d0082 0x1e225800701ee 0x7e20f84cf0b39)) (q (w 0xe2a020c14d0d21 0x18e437f83cf0a42 0x42047c0cf1452 0x3c25e846108d2) (w 0xd1a007c2d90826 0x21417d835d062e 0x23c3e040858a1a 0xde2047c7f30e5e))) (q (q (w 0x1ebc48686b30c6e 0x38600387d30fe6 0x4401280b50fc9 0x16cc25e84610dfe) (w 0x1f7449e85210fee 0x1fb400385930826 0xb643f9872f0f3e 0x23c3a180e10f82)) (q (w 0x1d5a047c7d30e5e 0xbd40978065041a 0x1acc33786130ffe 0x1ebc3f983bb121a) (w 0x1c3f6879f0fa6 0x4b407a8756816b 0x2d4c58140e180be 0x38414a82d70eae)))) (q (q (q (w 0x184c05a80d10196 0x1fcc48686b30cde 0x1fb43cf87d30f5e 0xd4c3fb40b5800e) (w 0x129c115846f0392 0xf04337884f01d6 0x240c37f86fd076e 0x17743ee85210b66)) (q (w 0x1fb400385930826 0xb643e987f30f3e 0x23c3c880b50f82 0x304305408f8e5e) (w 0x1c2818756816b 0x129c1ac84ac81c3 0x184c409866d0d66 0x1d5a075c60b0c22))) (q (q (w 0x1aa416b84a702da 0x3ac2f281290cce 0x3ea07bc0070f3e 0xa5c004867d02da) (w 0x3ac25386770a72 0x1ac2c2812c8013 0xb5c16e89950576 0x1acc354866f1026)) (q (w 0x34406587570012 0x1fb400380eb01ee 0x1ebc2ad87d30f3e 0x2182035c72f011e) (w 0x3b402c8989120a 0x1fdc05a8129025e 0x1f04067841316ce 0xbcc02040b588c6))))))) (q (q (q (q (q (q (w 0x22a4264840d01b6 0x2140708791135e 0x1d0c00784130fee 0x1ac3e082d9016a) (w 0x1063e9872f011e 0x1ae2c981d90fb9 0x1f0402080858fe6 0x18c0618148811f)) (q (w 0x17f430b80910006 0x10a416882dd134e 0x26041e785af0b42 0x186437f815b02be) (w 0xcfc333860b0c72 0x1f740ca80c1105a 0x1c3a180cf0b26 0x1043e9872f0fda))) (q (q (w 0x2d6075812e80c7 0x1e7c00387af00de 0x386007846681b7 0x1043e9872f01b6) (w 0x41206dc063011e 0x237c37f83ab0cde 0x3de2cf890111c2 0x19bc2f589910b6d)) (q (w 0x2448786b301ea 0x1ebc3ab80eb01eb 0x3843cf87ed000e 0x18c06d80d10196) (w 0x23c02087d30e5e 0x4ac51440418f82 0xb644444063819e 0x36e16c896e811f)))) (q (q (q (w 0x79a070c2d90985 0xb6405940fb85b2 0x41616c82d48167 0xc03280c30541) (w 0x8c45580330122 0x18f42fe86170c4a 0xb5c11b829d1122 0x56c0af88c305ba)) (q (w 0x273c30886190cce 0x1c260833f0bca 0x33c3f987af0fda 0x30a001c7430e5e) (w 0x18e44cd875700be 0x196c37f823702b6 0x16cc34d86110c32 0x1f74290833f0066))) (q (q (w 0x1c3a180cf0006 0x1ebc397879f0fda 0x58403940038fe6 0x2884529856b0556) (w 0x281c00883a902ce 0x125c19582270bd2 0x5ec0f583cd0bb2 0x19bc34488c30e32)) (q (w 0x14842d986ff0df6 0x104423285930fba 0x1c3f980030f82 0xe743ab40038082) (w 0x1052019c0070047 0xcc02fc7f7092e 0xe00187c10082 0x564011c0230fed))))) (q (q (q (q (w 0x104003841108ca 0x9441e540658f82 0x14cc3c8808f02fe 0x3b448c80630a5e) (w 0x17541fb815905e2 0x22c01987f30fee 0x1d0c06787c10822 0xc0378041000e)) (q (w 0xe8a019c72f0f5e 0xc031c7f303b2 0x1f02001c03300ca 0x10400180338016) (w 0x10626a86d68007 0x4941f887250f81 0x168c0b840658006 0x6cc10b810101a6))) (q (q (w 0xaa451e890b120e 0x1d5c039c255056e 0x1e7c3f68007139e 0xcca048c7e50e86) (w 0x1f04144811909ee 0x1ebc00180910f22 0x1c01a87d30fe6 0x1f4c3f987af0776)) (q (w 0x199c06481aa8123 0x164c3fc890b0fba 0x1fcc03287c10eae 0x4ae0a587908187) (w 0x24604880030186 0x164c3c881750fb9 0x213c254846f1536 0x90416e866d0f82)))) (q (q (q (w 0x1c3d783bb0122 0x2463e987f30006 0x2da097c49d06ad 0x1a7c055809b07a6) (w 0x7cc0c0824d025e 0x2d9c3fb83131426 0x155c082813901d2 0x1084197808d0512)) (q (w 0x24406187910232 0x18e03180030fa6 0x2d5a048c2090fe5 0x21d2055c3f701da) (w 0x1f0205bc87f0cce 0x1fdc12a80ab8156 0x2463f280630122 0x10629d80410ad1))) (q (q (w 0x1f9402085c70fed 0x49c38c83bf048a 0xc20e82890232 0x2443c887f30f5e) (w 0x1c49e404180c6 0x2ac3fb40918f22 0x52c3c882550122 0x10603180030082)) (q (w 0x1d5c15b88590745 0x104120879104aa 0x24c54d40418fe6 0x1f02049c7c10006) (w 0x46404987f707ee 0xcc00180630082 0x81c0b8404180c6 0x6c433380d30b46)))))) (q (q (q (q (q (w 0x242c48381070202 0xadc51e82a90ff2 0x1e7c3f680070eae 0x17a031c74304aa) (w 0x1043a187ed0086 0x125c2ea820080bf 0x1fb402f80430fee 0x1f4c20e80410e86)) (q (w 0x17e00187e500c6 0x604127809b0a35 0x46414485410626 0x2adc1d581448127) (w 0x199c15d815b0952 0x3042148619109e 0x1714489409b867e 0x144c1ec808f0b86))) (q (q (w 0x7bc2c9818101ba 0xd94049809b0192 0x2d9c3fb88610eae 0x1034024805108de) (w 0xfc439283331536 0x4943cf87ed000e 0x4643d780410e86 0x1f4c001805f0f22)) (q (w 0xfdc01140498f82 0xc08c8023800e 0xafc0a1800c80a3 0x1e4402887c0811f) (w 0xaa2028c04900be 0x1fdc2a587571582 0x1043a187ed0086 0x13b4095805f8092)))) (q (q (q (w 0x2ae02480410006 0x13ac3ee80b71719 0x2ac024804100be 0x17e23387d28093) (w 0x1fb43cf800701ed 0x2de3e980ab0f5e 0xb5c4c886e700c1 0x199c31880cd01a6)) (q (w 0x1f741b2828f0136 0x164c3ab846f10c2 0x1fb43cf80071536 0x46405587430f5e) (w 0x1f4c00180490f22 0x1263e080b70fee 0x1e443a187ed0085 0x23743fb80030296))) (q (q (w 0x186020804900a2 0xc08c80230091 0x156c0e287910f82 0x14426680610082) (w 0x8c46e87f68047 0x8e020804900a2 0x284c02780930d3d 0x1e4408c84fd025e)) (q (w 0xcbc020808d00c6 0x1f9400180230842 0x1692024c7d308ce 0x2a6c3ee846f032a) (w 0x1f0400180070b26 0x1f9402480630f22 0x27ac02f40498fa6 0x8c0208049063a))))) (q (q (q (q (w 0x1da011c0230066 0xce09d813701ae 0x55c00181250949 0x1782020c7570046) (w 0xfbc3ee823f05d6 0x5dc23482cd0e32 0x46454d81ef10c2 0x37c3ab89f70f22)) (q (w 0x55c00181250f82 0x10403284670046 0x8243c840498fa6 0x8c001831f009f) (w 0x14412081d280a3 0x1463f987d30fee 0x2bc1aa801b0bd9 0x4040b584750162))) (q (q (w 0x9c428584a90366 0x2044300884f1242 0xf04332866b0cda 0xadc12a82450582) (w 0x1c64070840c80c3 0x284c34f836500c2 0x1fb43cf8007025e 0xc7c3c88421065e)) (q (w 0xadc0de80030046 0x8c18f87910eae 0x26fa030c7f30006 0x142c05d84a908ea) (w 0x18e12183c1140a 0x1843f985090ead 0x1c644c0806280cb 0x20c4098689109e)))) (q (q (q (w 0x324333866b0cda 0x4643ab808b05ba 0x18412080650f22 0x1e7c00387f300a2) (w 0x1243e987e50046 0x6b415440518006 0x17c00787c080c3 0x3e011804900a2)) (q (w 0x5e420e8067009d 0x1fcc0118003001e 0x19c03e40498fca 0x8c0018179083a) (w 0x1dc3ab82b703ca 0x1e4402487f712f6 0x3c0bc841d00ce 0x242024c0230006))) (q (q (w 0xc20e817900ce 0x148c1d3404f8046 0x1e4408c8757057e 0xc20e87f70062) (w 0x1043f987e5001e 0x14242aa879080a3 0x1f943f980510eae 0x104001800f083a)) (q (w 0x1e4408c81ee80a3 0x18dc3ab82bf158e 0x1fdc55489010dfe 0x2ca424c8495064a) (w 0x10402881bb08ca 0x5e420e87e5000e 0x1060018023001e 0x1460bc85d90635))))))))) (q (q (q (q (q (q (q (q (w 0xc011800f0082 0x13e02787f680c7 0x3c020804906c6 0x14243c840498046) (w 0x1fcc03180b30232 0x1d5c0bc841d0fca 0xc011800f0082 0x7344a440638092)) (q (w 0x2ca44158119022e 0x10402480630376 0xc007841d02f2 0x1204153400f8046) (w 0x1d5c15b89de8083 0x9540118157024a 0x3c001814b0f22 0xd61dd80348093))) (q (q (w 0x199c31881770305 0x1f7435a884d0e32 0x1c06f84170b26 0x1f4c3d780230006) (w 0x18e3e080490eae 0x18e408384091451 0x9d432a86ff04e2 0x6ac12a82b70b66)) (q (w 0x19c3ee87910a42 0x37c3ab806b0b26 0x55c09280070f82 0x1fcc0118179083a) (w 0x246a032c00300c6 0x19e15f89011072 0x19400788dd009d 0x1e8c594404f80c6)))) (q (q (q (w 0x1074032804f0376 0x3c011800300c6 0xbdc524859a809f 0x1f74333851f09de) (w 0x1a7c0ec88150b0e 0x1c02f82ff13d2 0x13c18e80030842 0x12602487f3001e)) (q (w 0xc02480510045 0x125c0d34023809e 0x12453b82e90046 0x8e027800f0006) (w 0x45c02083a90a1d 0x1e44162840d01da 0x108400387f711a2 0x3c0118757063a))) (q (q (w 0x1063e98003009e 0x29dc34580bf0f41 0x8c27a898f0082 0x13c2108441063a) (w 0xb72001c003001e 0x11242bf8a0d040a 0x16a42d986dd11c2 0x19bc409888d1302)) (q (w 0x243435986a90d4e 0x1eec3ca80170f72 0x163c001400f8776 0x10649e878e8047) (w 0x3a024c58d0005 0x2c0400180070b1e 0x1d416b400f8006 0x1aa433785e50b36))))) (q (q (q (q (w 0x13e4e784ad0d66 0x3e0078b770005 0x59429d833113e9 0x19bc43440518a42) (w 0x1f0a02fc9010dfe 0xc00b87b9036a 0x18e01187bf0046 0x174c2e58279029d)) (q (w 0x18c39187b5092e 0x3e00780030046 0x19624b85d30431 0x1ae3f380670ea5) (w 0x272a033c0670e91 0x1f640274075918a 0x1cc4fb407d8776 0x28ac3dd874b0876))) (q (q (w 0x1e0a039c12500fa 0x1ee403980198032 0x163c3df858d002e 0x3c0018007093e) (w 0x1bcc08c84d480e7 0x14410489010f12 0x56a028c7b90f86 0x1d540648741011e)) (q (w 0x4642a0813902f2 0x1ae44f0893d0f1e 0x1bcc37c861b104a 0x12fc2d781990dfe) (w 0x1f8c3fa87db0b3e 0x1634515801700a2 0x108c149811300ee 0x1c03980650b1e)))) (q (q (q (w 0x3c0018423002e 0x27a028c00316ee 0x5c03540318062 0xae40e78a9280d7) (w 0x144018806a80e7 0x62018c0070006 0x15d40ec87df0b26 0xc00780510062)) (q (w 0x17c3fa4031800e 0x7ea018c0070062 0x5c032803503b2 0x1843aa40358846) (w 0x2a5c2ce405f8fc6 0x464146858d067a 0x17a032c423002e 0xd4032878f002e))) (q (q (w 0xc00780070062 0x19c3d8403180a2 0x14243a440358f5a 0x1e043d680170f56) (w 0x144018803500ca 0x3e0018007001e 0x1ca43f380f10fad 0x163c2c68017038e)) (q (w 0xb943c140318006 0xc42c785db003e 0x24fa018c003001e 0xcbc00b87b903ba) (w 0x87c5a8403594da 0xd43e14051865e 0x1c1f880310016 0x1efa018c00f0006)))))) (q (q (q (q (q (w 0x1d2a018c0310046 0x163c00b87b901c6 0x3c018858f0e46 0x5c1cc40318006) (w 0xc27c8030806b 0xafc40d86f28063 0x1f7c3a8859f1202 0x17e00b821f0fae)) (q (w 0x216c20582b50f1d 0x18dc41285bb08de 0x240415f86ff0de6 0x17c3fa87550b3e) (w 0x1634092832f0bb6 0x7e149841f003e 0xbac0c6805709e5 0x1484046896d144e))) (q (q (w 0x19604e885a80bf 0xadc12a80751215 0x1ae3a8878900cf 0x1ae402f8b810f15) (w 0x16cc37f86f90cde 0x17e046806b0a42 0x17c3aa80670f1d 0xa4c267801f00ca)) (q (w 0x107c00b808d0b1a 0x17e00b81d6803f 0x1d42032c1d90f11 0x19402f850903b2) (w 0x1e4064808a80cb 0x7c20f8065051a 0x1b042d1821480cb 0x17d4147864b0a5a)))) (q (q (q (w 0x19e00f819504aa 0x1aec37889e71755 0x16842d182dd0a8a 0x199c35486c10c9a) (w 0x324147826b1156 0x1e3c14680790eaa 0x654515841f00ce 0x1f42033c4bf003e)) (q (w 0x1943ed80670d86 0x7c024806300be 0xc003800f0062 0x7e37187c2801f) (w 0x22011c0070046 0x179409486a901de 0x1124029403181d6 0x1aa435b881313c2))) (q (q (w 0x12fc01880cb0012 0x1ee43ca87b70e96 0x1e940a78a6d002e 0x3d2004c58f0b1a) (w 0xc407580d10196 0x1e943dd87950e96 0x3c011858f0012 0x972004c0070006)) (q (w 0x163c3da85d1002e 0xc00780230012 0x1d3a004c00311f2 0x7c00587d5073a) (w 0xc00480070146 0x1014156818a803f 0x199c1a282d706f6 0xf443db828f02aa))))) (q (q (q (q (w 0x26bc0c7849b0022 0x1c08e878305ca 0x16742c6858f002e 0x107c44985070ba2) (w 0xc0078009003e 0x26001858f0e46 0x127a00fc0610eb1 0x62011c0a309f6)) (q (w 0x1f0c011858f00e6 0xadc03640318b1e 0x1e2c3a987d704aa 0x14e2c688488093) (w 0xfc35d81970f49 0x6425f8b8d0c9a 0x14742c7803500a6 0xa12018c4230062))) (q (q (w 0x6bc2a3892b009a 0x13600b8119051a 0x5c039801f0fcd 0xafc006401f8046) (w 0x1c143a38ae70b62 0xa3c1b28195097e 0x167c1c187890e26 0x1e2c005858d0bae)) (q (w 0x13400f87870f26 0x108c00b80a30046 0x2e01885071456 0x42006c0610e95) (w 0xf7c24d834d02aa 0xab438885cb0112 0xa3c33382d705a2 0x224c024800d0f12)))) (q (q (q (w 0x163428e858f051a 0x141c005829f0ba2 0x3c00484230062 0xe0038003002e) (w 0x1e067846d1061 0x1fdc004c4dd0ead 0x1d5a005c0030f96 0x18ec5a4400d8216)) (q (w 0x3e3b2832306aa 0x1e7c2268b23167a 0x1b7400187cb0fda 0x16a41c540118fe6) (w 0x1f043f987af0022 0x199c12340118e5e 0x7e29080270cf6 0xebc32483930da9))) (q (q (w 0x2d243ab8521003e 0xb7c19787ed0f3e 0x1f042c987dd0a42 0x2cf43f980030f96) (w 0x1f2c3978453023e 0x148407280110006 0x1fcc3e085930fba 0x4a2008c0030f96)) (q (w 0x18ec132401f8792 0x11dc350835510aa 0x47a011c30d0416 0xebc43640278006) (w 0x95c46c40318532 0x1262f989b909b6 0x12142458373000d 0x2d2443f84e30bca))))))) (q (q (q (q (q (q (w 0x138a003c0cf0236 0x13608d84730a4e 0x24e430581850b35 0x189c4e788551546) (w 0x1c31f86030cfa 0x122c02680cb01a2 0x2ce437f4053890a 0x180c33e85b310aa)) (q (w 0xcec33388e680bf 0x17c1da82ed0cf6 0x32c2c987dd0a42 0x44242848b009a) (w 0x1d5c3cf87ed000e 0x1f2c39787f30f5e 0x17bc4ec404d8006 0xd5422d83090b66))) (q (q (w 0x8dc16e40618d46 0x19ec46386670a6e 0x14841a783b505da 0x1a6c401865a80c7) (w 0x148403180610b42 0xa542c986d30fba 0x34406585eb0c76 0x1c0268b490eca)) (q (w 0x1f2c3f6879f0eae 0x1cbc00585b50fe6 0x2cf43d780110006 0x136001872f0f96) (w 0x32429084e316c9 0x1342c9821b0fba 0x1cbc00587f30f96 0x13600887d30006)))) (q (q (q (w 0x17cc30485891081 0xc3e580f9161e 0x18f42d1865a80c3 0x17dc11e82371606) (w 0x2ea2031c6f510aa 0x14c02f83690b42 0x1c1868063076a 0x1fb400187cb01f2)) (q (w 0x1ebc03080cb0f3e 0xa543378b0480cb 0x14c1b487650d3a 0x1fb43cf85270a52) (w 0x34400187cb01f2 0x14e3d780610196 0x14c03183ad00c9 0xc3407c87ed0f3e))) (q (q (w 0x18406580030f96 0x162c54f40538f5e 0xeb402f85a107ca 0x1c240318261076a) (w 0x32c02984bf0a42 0x1ebc186800700c2 0x1f2c07c87ed0f3e 0x138c30540078006)) (q (w 0x1f740648521161e 0x1d5c00385930436 0x2c3f987cb009a 0x443e980030e5e) (w 0x14ac4c340078f82 0x23bc5138a89103e 0x182443f86b7101e 0x29ca008c1950c16))))) (q (q (q (q (w 0x17e457d830f15be 0x24a457383fb103e 0x1824307887f101e 0x1360ca806f0c16) (w 0x1a9c4ff8aa5001d 0x3e423d880b101e 0x1e7c3f2830d0eae 0xc3d787cb0fda)) (q (w 0x3a029c72f0fa6 0x1e4407f8a1508a6 0x1ebc3e587ed0f3e 0x17e3978003080e) (w 0x70422989cd09cd 0x101c02f87f7001e 0x1d5c07c847b09ba 0x1fb43cf805309da))) (q (q (w 0xc3d780070f96 0x2d2007c72f0fa6 0xe2029c0cf08ae 0x24ec20383b30472) (w 0x1d5c07c847b087e 0x1fb43cf87d3001e 0x1cbc00187af0f96 0x1fdc53487e4801f)) (q (w 0x33c3ab84dd00c2 0x1ebc00387cb0e86 0x11bc007872f0006 0x17e25c84388073) (w 0x68426583a9066d 0x1f7426c84c70a62 0x156c3cf830d0172 0x1bdc0fb84e680c3)))) (q (q (q (w 0x1f9427681c10a96 0x1e4406d824f00c2 0x183c408867f0eba 0x3e43d78aa30c12) (w 0x1cbc26e87f70baa 0x3c00380030f96 0x17e02f84ba80c3 0x18457e83e102f6)) (q (w 0x1d5c26e87f70baa 0x1c00187cb0072 0xe6237800f0e5e 0xe40378b630745) (w 0xb4a030c72f0f5e 0x74438c823f12f2 0x1843a187c108ca 0x1fdc30885d50cda))) (q (q (w 0xe43ab84dd1316 0x1ebc00387cb08de 0xe6007872f0006 0x1d7427683770f21) (w 0xc1c18688110fca 0x2a8c40387f70c12 0x1f2c3ab80f909ba 0x1cbc00187af000e)) (q (w 0x243e540618072 0x19843ee40098006 0xc1c18687e5009a 0x3e44c5895b100e) (w 0x18400487f70eae 0x1ebc00387cb0fda 0x13601c872f0006 0x1d0c030cb750ead)))))) (q (q (q (q (q (w 0x1cbc01c80030f96 0x26459f805e8073 0x1fdc2ea803902f6 0x1bc1f082530012) (w 0x3c026805915fa 0x1c39780030f5e 0xc59287ca8013 0x2b41b68982801f)) (q (w 0x213c333889f11aa 0x14c19f85e50c32 0x33c238847708ae 0x2d8c231835e8073) (w 0x164c39087dd1232 0x1cbc00480070f82 0x78c13b85ca809b 0x93c512820f03d2))) (q (q (w 0x17e2ea80db08c6 0xbe43ee864f1595 0x17c034871904a2 0x1e4406d804d00b2) (w 0x2400187cb0db6 0x1c2ea872f019e 0x3c3fb80390fa6 0x1f2c3f6879f0e86)) (q (w 0x1cbc003855b0006 0x1362378009065e 0x18ec1aa84530771 0x1194390405b80b6) (w 0x9c3e987c100bf 0x11bc026800f0fee 0x184007c0070012 0x1cbc00187cb0e86)))) (q (q (q (w 0xc0a887ca809b 0x16a030c00f0e5e 0x101c40386490762 0x2acc2298a1480b7) (w 0x1fb418383770fca 0x12fc26b4063880e 0xf4362824b0fca 0x1a642298983071a)) (q (w 0x2504324805b00e2 0x118c031880707f6 0xcbc2ad87ed0f3e 0x101c00580cb01a2) (w 0x1f042c987dd001e 0x3e4003800900c2 0x1cbc3ab86070f22 0x2b92031c0030f96))) (q (q (w 0x182443f880f103e 0x1afc35440658c16 0x1ae35f869480cf 0x12ac03583891015) (w 0x2bfc0fc835500ce 0x6542d2845300ca 0x101c3ab80f900c6 0xc3e587ed0f3e)) (q (w 0x164c3ee800f065e 0x3e004872f0f82 0x1f4c4318b3f00bd 0x3243e0800b001e) (w 0x1c004804d00c2 0x263688132800f 0x15a40db853d11c5 0x624182400f8ad6))))) (q (q (q (q (w 0x2e32026c3bb0946 0x96c10a405f85fa 0x191c360852d07e6 0xa3c2fa84bf00be) (w 0x1a1202fc1ad171a 0x1d5a030c2150d92 0x36422f4063862a 0xeec501804e80cb)) (q (w 0xeec01b404f88ae 0xf9c084862c806f 0xda4567804511a6 0x11ec3cf830d0ff6) (w 0x203c3d783bb0f96 0x15450187dc808b 0x1aac46780450fca 0x1fcc1dd8a190d4e))) (q (q (w 0x1e4414487af08ce 0xc3e587570216 0x134c47e4067800e 0x1f94186806b88ae) (w 0x119c003806701f6 0x42c3c8847b0f5e 0x19e00187cb0eae 0x8e40c9880f0595)) (q (w 0xb1c2d286a70206 0x134c4e38391142a 0x1d5c033847b08ae 0x1f2c3d787ed0f3e) (w 0x18c3c840678006 0x1fcc00187cb0f5e 0x21c04b800880c7 0x112c06f828902ee)))) (q (q (q (w 0x1bac2d487c10e32 0x1143f280550fba 0x1aac35688cf0d12 0xa243ab8a190d4e) (w 0x119c003806304da 0x1d0c25080030f96 0x1ebc3f983bb00ce 0x1ebc59188528013)) (q (w 0xc3e587f30012 0xc00687ca8013 0x69410e400d8f22 0xbbc583404583be) (w 0x68413487dd1496 0x1560038125031a 0x162402a83810089 0x203c18983f5049e))) (q (q (w 0x40c08486390d6e 0x1acc35486a701da 0xa241de89f10c92 0x2407d87e5061a) (w 0x1d5c23d87af08ce 0x1f2c003800d00ce 0x152432440458006 0x94c09980ed0da2)) (q (w 0x11438c8177010e 0x1f943ab830d08f6 0x1ebc23380fb0512 0x3400480030f96) (w 0x1c033874301be 0x2c0c0c982e08013 0x203c16b826315be 0x1acc353866f0c72)))))))) (q (q (q (q (q (w 0x21fc56c82e0808b 0x1994333867d101e 0x11444b8677074a 0x2022c47b080e) (w 0x19f440788db0ff6 0x225c1d286650cd2 0x21ba000c47b080e 0xfd411882390612)) (q (w 0x1a9c337880f05ba 0x237c22980010d66 0x1142c1858904ae 0x243ab847b080e) (w 0x1f2c3d787ed0f3e 0x1f04006826d0006 0x2627b80648003 0x5142d083e50885))) (q (q (w 0xaec32183b70ed6 0xb5c4c8850b0952 0x1bcc37e866f109e 0x115c1e789cf0dfe) (w 0xb742258680808b 0x1c6436882451576 0x1d0c06f81770272 0x1f2c3f6879f008a)) (q (w 0x14943ab80270006 0x1484046842b0512 0x1f743f98007001a 0x1f740ec80010b26) (w 0x9e3e087f30b26 0x1b44004c0090271 0x3ec14484630516 0x119c0068003011a)))) (q (q (q (w 0x1c000842b004e 0x5a41c483fc808b 0x160437f815b06d6 0xcfc45586390c32) (w 0x166c34a86671596 0x25945cb4055832a 0x2aec17d807f08d6 0x572031c3df0856)) (q (w 0xdac1e186ff0c36 0x14fa033c16f0152 0x18c26480670da2 0x34c14a803b0212) (w 0xd4402a80c9019a 0x2c0c46b84a90d1e 0xb5c38c875708f6 0x199c30f86a905a2))) (q (q (w 0x1d0c22b89a90b36 0x1f2c25087ed0f3e 0x1c2ad832f0006 0x164c3ee8045032a) (w 0xee00680270002 0x1142c9884d0fb9 0x15600080070856 0xf7c47886d10269)) (q (w 0x1c6411781770112 0x15433382d105ba 0x10ac022803b01be 0x9c0068001000e) (w 0x6fc13f40018f82 0xb040328131055a 0x1b8436c866f0356 0x1c642c987dd0dd6))))) (q (q (q (q (w 0x1fcc144852502fa 0x1c3e084270f5e 0x9e00087d3001a 0x54c1f7835b0605) (w 0x1fdc18981f5030e 0x4441b780c712ea 0x9c03b808101b2 0xa2413680030f96)) (q (w 0x1f043ab84270fe6 0x1c00087d3001a 0x14940888076804f 0x109c01381790066) (w 0xa2400087d30f82 0x1d5a013c007001a 0x234004403b90a2 0x25e437640458512))) (q (q (w 0x2aec59f844b0962 0x1fdc02286d1087a 0x1f740be87190076 0xc3e585930a4a) (w 0x23421887f30512 0x3400087d3004e 0x22013c7c1000e 0x1f4c00684270512)) (q (w 0x292004c0070002 0x1c3422c823b0c42 0x25dc246882912ea 0x2d540ef403b857e) (w 0x2cfc06d824f033e 0x10f401d87f70baa 0x1d0c00480ed0da2 0x14940be81790e32)))) (w 0xc3e587ed0f3e 0x1d5c21380270512 0x1c00087d3001a 0x13)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16643792949),(1,1761333),(2,1805979735667294212),(3,16644243509),(4,1117009814703480872),(5,17047683125),(6,16644489269),(7,4103783585772530560229411767034493419821482032),(8,382494496278336692717694206057682636554258),(9,484613267822020124653179815578582208856100),(10,7221270710536817952140875106910213),(11,2040039),(12,136903425990710),(14,583943319131961328194944951292746591813650),(15,2150190462954831009665334947004436),(16,1753174),(17,1182079707976110946377330966188307905595457542),(18,1072090230086717082012446269465),(19,136355548405800),(20,631424684523279050668852314260),(21,572019281996062782),(22,63140804533562243253463204521834987566),(23,9187505487084370067639),(24,4169428084752600719439),(25,65288783381671362860073000),(26,2039910),(27,508960089106096157),(28,18611342116595892117355622311963893785),(31,93393320049403090404974596),(32,1080963974650789980),(33,572015430483746845),(35,262464748901864310168371920935),(36,2555863416547515676214389228355604),(37,31133049917337438513209366),(38,34155954870293305429254217),(39,279806488991712873112909709341),(40,75263934211150930992603160),(41,3578965617014063964168),(43,574473698805677192465142054952),(45,1182076985717155296458205960478623339982790673),(46,3800452665380647936007),(47,255046176864326358986146521111),(48,255046175609803645685705547798),(53,436900846740488221),(56,178283314408939000453610389508),(59,84122438541352),(61,16711385116),(64,84121834528808),(66,1117024663277838377),(67,84122371432488),(69,508957338984849428),(70,110511187370024),(74,8377269068681075484414153811632150),(80,116551789543448),(83,86442881931259165720920081),(96,1878054374484451348),(98,117659958190103),(106,1744948),(109,1153061707239055532),(115,954848893111279669),(117,154487894016066),(133,47832447229983),(134,130870131137938629398536230),(135,18611342099260499994968271632409772081),(138,8301940157310250983464),(142,116551923965977),(144,8523595838),(160,391843407708020756),(177,423386197285609491),(195,121508518396059),(200,9408960997607634895005),(206,5152266890179807130077861703041078),(209,4169459613248996679725),(212,13208377720165357707305),(225,572019278774444052),(229,963817602948702228),(234,126038634235112147944644649),(236,62129185398825),(237,9371900852628597039157),(240,4685981958111478120535),(246,63144577084032952852694270713702531078),(248,311992928758686608703401328670),(258,2211045120312826832450082897870897),(260,572019281995685941),(261,53332421566534),(264,262464748901864311817639362599),(271,75263933814806123486027800),(272,508963389520445508),(273,1835104),(281,6937277362911205783907758458003481),(292,58491711169031809867262145437702103065),(303,16711843942),(307,391842307055493139),(313,954810953449775129),(317,1121513969188143287),(324,101717107744808),(328,59379198369812),(329,136901614051368),(330,1787965337157812228),(337,1080925489058996277),(356,16711598134),(370,136901614297128),(371,93394205547192064118808642),(393,1148519072331563158),(394,4169401057655868809247),(400,534850852836352805511755931784),(406,911232072313303401007386591279),(410,572019281391509521),(412,136903560593591),(415,235301662793748),(417,66498890031626076663390340),(426,15053020595190753755202),(432,69822679785494),(446,238713322655129605),(450,123159530168407),(453,16644743268),(458,572019281996062814),(464,9445854489604351270952),(487,208914457829405),(491,7584096333),(500,67076719509533),(511,1771072098453726347272),(513,16711606296),(515,6510329947),(532,436883252272406548),(539,572019281996062768),(541,508963389520125997),(546,77379554463061318557016224),(551,67798660490777699302040510613112242205),(554,1585329197751574557),(558,31133049917338539434254367),(574,14093884496543895789647),(591,16711942240),(610,136905372803112),(615,136904835670056),(637,1121528813467148328),(642,9445818460806795599983),(648,77078208564476385286103080),(654,9408961006404734492712),(697,1080989268317151304),(707,62129655480361),(716,116554071466007),(717,229254348840996),(723,69824827285535),(758,1842008532686258180),(760,194069976752148),(767,1153061708514468047),(774,3449113),(777,3547417),(780,3514653),(784,3547423),(789,3252519),(791,123323420617485105863778370),(796,3547445),(797,15089733919008555704326),(804,3579091736498750930966),(808,15237506057473788264470),(809,34088551882790),(811,4685909891718528278550),(823,3547457),(830,14610298737421724516418),(836,3481969),(841,2039860),(859,3416421),(866,3481959),(877,391843407707971604),(878,62128917160009),(882,3468379737511575330847),(890,2951807853050911178760),(900,508963389520125988),(942,1396163716932083743),(943,28317776298909169624835092882556359134184931999748),(971,10846928735012546469897),(1027,3468379737509561810952),(1029,12618009843414641926169),(1031,3383639),(1032,3383607),(1033,3416445),(1034,21475762217),(1036,77380144799408472895103136),(1038,572019281996062790),(1044,69825163091999),(1051,14563213336),(1054,169328482099236),(1058,2548021),(1063,3514721),(1071,4501514521223076028454),(1074,1540282755445891091),(1079,262470492037476332793191841836),(1087,3416373),(1094,3383655),(1103,1279075622433488908),(1106,1121524414547886152),(1110,208915732897821),(1116,116554071220247),(1120,15237474527328594370598),(1127,3449161),(1129,3579091732649990471688),(1130,193520556703773),(1140,255046176679795867854066466838),(1145,3514711),(1147,572019281996062758),(1148,16711352344),(1153,59380138213456),(1164,1117016417478811854),(1172,3481897),(1183,16711843940),(1185,17047691390),(1186,69825498677335),(1193,101167351193623),(1195,1080990368634232943),(1196,8855401035659521876039),(1210,69824827228191),(1211,210015244443679),(1216,25502122043),(1217,2271892346101135253292025345753104),(1221,10330568534579856269337),(1224,21475319839),(1225,2039915),(1236,55531511586857),(1247,34156176199688194714189870),(1248,16711606425),(1251,193520556818461),(1255,7584055341),(1281,508962289740226589),(1286,13208377720165357969481),(1288,7969822190145161560199),(1290,436900847076171798),(1300,169328482099220),(1301,67),(1305,1657386790648406055),(1314,7822122077934193942550),(1315,136903426236440),(1317,1033125766064871882756),(1318,7139687986974379765158985110437892),(1323,14228119639),(1328,72846340934460285912645768),(1331,279808000370424893023302664236),(1348,12618036868861837647879),(1354,77380144799411771630887057),(1361,1261055726500126728),(1369,262474421489161483201370275844),(1398,15089828501747556081668),(1401,15385134030717125566490),(1404,1612356293946564646),(1408,16712073328),(1415,1261055726500126740),(1416,10330568523584068886553),(1432,900773258164101192),(1439,1148554259522642124),(1440,136904633532516),(1444,3468379728163712974868),(1448,136899399024664),(1456,8301976196004551507984),(1473,169328750534676),(1478,1387164214258737193),(1481,391843407708004377),(1482,1585320400316342301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2634916 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x18840538af310dd 0x114422c82350476 0x167c4ba870d0e0a 0xee15f89771052) (w 0x61c24983430965 0x175418981f502a6 0x5e43a1803b0fee 0x1c640638137027e)) (q (w 0x20404380d90222 0x109c3ab800900ee 0xc3e587ed0f3e 0x3414480010fa6) (w 0x263e08027000e 0xe2a006c7c1010a 0x1f04333842703aa 0x43e9800705ba))) (q (q (w 0x2462004c009047e 0x2c00685d50bfe 0x1f0400087d30012 0x206459f8a948013) (w 0x1f040be85d5084e 0x1f4c00380090e32 0x6006800b0002 0x1cca003c2a30f1d)) (q (w 0x115c2f84009862a 0x82005c3bb11aa 0x1464027400d8006 0xa8c01b83bb07d2) (w 0x299c2b44027801a 0x14a429382050d12 0xfa448186ad0b46 0x11c423b8a03095a)))) (q (q (q (w 0x1e2c1dd8457009a 0x34013878d0f1e 0x9e00080171456 0x28344df8a670659) (w 0x168c294888d0d12 0x1a9c356857f0b42 0x12b41f489030dba 0x1e643e383bb08ae)) (q (w 0x400b80030f92 0x1ca4067800a806f 0x28cc268400b802e 0x26fc533888d0d12) (w 0x149c35386ad08ee 0x1342bf85a30a52 0xfa41058903095a 0x2c1868a2b08ae))) (q (q (w 0x2e54011400b8776 0x30407980fd0d52 0x1fa43cd804b00d6 0x5c3f1800312b2) (w 0x2c39680cf0002 0x2005c0370002 0x270400540238b1e 0x1cca005c001004e)) (q (w 0x9043cb402788f6 0x19f40078a330c56 0x1ab446088cf0d12 0x234c25586a70d56) (w 0xc341dd820b0062 0x24013804d08a6 0x1d0439e87350e7e 0x5c001800b0e76))))) (q (q (q (q (w 0x16342b940098002 0x129c3548813079e 0x1cdc598800108ae 0x88c00180090f4e) (w 0x2e0c9837c8013 0x3cc5768295089d 0x1e4a007c45501fa 0x9e22b8b93128a)) (q (w 0x1cc438f872b0085 0x10d426783a08063 0x204c4568942806f 0x1fd201dc8150cce) (w 0xc401b803b0082 0x9e22b80270bb6 0x12444f801b001d 0x1aa430c878d0f1e))) (q (q (w 0x2e4c0758053161e 0x115c06780c1067e 0x15c1a4400f9456 0x88438482eb031a) (w 0x1634149808d0f6e 0x20dc2c787b90e46 0x133c22b832f002e 0x3c0008b010002)) (q (w 0x6a43af400f8b6a 0x15fc2c787b90f06 0x166c2d7898104c2 0x199c408888d1026) (w 0x33406985150cca 0x161c0ec8815139e 0x6e00b8a2b0116 0xabc02f89a900c1)))) (q (q (q (w 0x1efa018c1ad0ca6 0x1e3c01887db0b26 0x9c007801b0fc6 0x5c00684570012) (w 0x264c0f840098002 0x56c1098203053a 0x186416e8b11113e 0xcfc21486670c16)) (q (w 0x115c06789450182 0x34000840304da 0x213c12440098012 0x2054334866d0c1a) (w 0x6e03d8000801f 0x26000849f0012 0x33c00181cb0f09 0xc062804a804f))) (q (q (w 0xee36d878a8063 0xec01886db0f01 0x33c0008017004e 0x40018338804f) (w 0x42c3a54027804e 0x84000858f0f06 0x100c00040318006 0x1f7a013c0270062)) (q (w 0xa2018c7890412 0x1ee407381db0b1a 0x2d0201dc017024a 0x174c01b4041802e) (w 0x1042c687270062 0x4011803b043e 0xc6013832f0012 0xc01880070f91)))))) (q (q (q (q (q (w 0x10dc5c18210800f 0x68c173885f103a 0x255c3dd87950f6e 0x1ee43e180cf0b3e) (w 0x5c00187b3148e 0x174c2c6858f04da 0x10bc26782e50b3a 0x1c2c787bf0002)) (q (w 0x1e0048001004e 0x2601181d9127d 0x45808001000e 0x2a2452640078036) (w 0x1a7435980d10196 0x7b200dc0250db6 0x84c11e81f10b46 0xb74544823310ca))) (q (q (w 0x18e4409880f05ae 0x1aa4353866f0c26 0x6e00d83d70d66 0x11a012c25508b9) (w 0xac47b82bd0566 0xd82013c43b103a 0x9ec3c1402b81fe 0x8c12f80008063)) (q (w 0x1eec45c801e806f 0x1eca01dc0230f2a 0x1060118003070a 0xb2021c395127d) (w 0x8dc2af856115f2 0x1bf4363803d05ba 0xebc00e88070cda 0x18bc2558aed0c76)))) (q (q (q (w 0x2acc02080430036 0x32c06883d7089a 0x1ee43dd87950076 0x8c00187b3002e) (w 0x6c253401d8002 0x1ee400e81e10082 0xc3d98001002e 0x3c01187950f76)) (q (w 0x8c3d987bb0f2a 0x3e01187b50006 0x8c00381570141 0x3e01187bf001e) (w 0x400182730061 0x191a00dc00d0046 0x765148291012a 0x292c50880bd0245))) (q (q (w 0x6cc0cd801d0192 0x1edc29088e90e12 0x3b43e185d30b1a 0xa4c01982550412) (w 0x1e943c1843302f2 0xc3dc8a470e46 0x1c0ab8001002e 0x6c006800f0046)) (q (w 0x163401387b68037 0x1eec00b87b90412 0x3240a08782803b 0x167401482e50e96) (w 0x743e185d30b1a 0x7609284cf085e 0x1e2c09e80c90385 0x5e408a8293011a))))) (q (q (q (q (w 0x9e21780170e52 0xc8419a8b610695 0x5e4149808d091a 0x133c217871f0e8e) (w 0x142013c0270412 0x672013c027022a 0x4f406487590282 0x5e4149808d0322)) (q (w 0x7410f802716a2 0x3400d832f085e 0x3c01180070002 0x3e00c8722800f) (w 0x1efc0008009000d 0x8c08e40078046 0x2416480008013 0xf41c684d68013))) (q (q (w 0x1a6403889830d8a 0xfec403864900b6 0x114c06880cb1566 0x3e42038a151692) (w 0x10bc3da874b070a 0x1e5401784bf065e 0x163c3db87b90f76 0x24172859d0b1a)) (q (w 0x342ad80170006 0x660008007098a 0x4006802b0591 0x400c85d11286) (w 0x8c018401b800e 0x6c1368003065e 0x11f4087401d8002 0x23cc337870b05ba)))) (q (q (q (w 0x2acc32483fb0d3a 0x167c00f80d10196 0xacc4a28453080e 0x1e544a984790242) (w 0x11e409080230f76 0xd400682e50ab6 0x4003801b003a 0x400c85d7093e)) (q (w 0x642e88943000e 0x4b200cc001000e 0x460ca82670022 0x6e0118a570019) (w 0xea4328850501b5 0x201c37a860908de 0x13fc3a580f91316 0x250c2e88023005e))) (q (q (w 0x400480070006 0x64037832f0036 0x260068037061a 0xe406086a9138d) (w 0x11c4203401d819e 0x5bc4c88146803f 0x1a741c7866f0c42 0xd5430a880b0c92)) (q (w 0x17b422980051566 0x3e402e8163142a 0x2c00e874b070a 0x8c3dd8795003e) (w 0xd400c855b0942 0x3400080070012 0x21fc35b8012800b 0x182c24584850462))))))) (q (q (q (q (w 0x654551801107fe 0x1112005c0f9097e 0x29841a5871502f6 0x2914005805900d2) (w 0x24fc0ca874b01f2 0x1ed42e8842f07b6 0x1f0c3ca88a50f4a 0x156c01a80050046)) (q (w 0x400c800d000e 0x3a002c0090036 0x8c3e1874b0b4e 0xc00280210002) (w 0x1ee421685108013 0x2e26280170e52 0x3c1c286e50e95 0x4005830d0046))) (q (q (w 0xc0028021000e 0x1d2a004c0090942 0xdc011800f004a 0x1401080010012) (w 0x166432b40098006 0x401187c3001e 0x2e00180050042 0x4005851d11f1)) (q (w 0x140048837000e 0x1af449480148013 0x20f4086864d007e 0x6b42c687b7032a) (w 0x8c3dc87bb001e 0x8400080170012 0x1d72004c003000a 0x24fc5c6874b108a)))) (q (w 0x8c391800f09f6 0x1c00080090446 0x600180050042 0x4349400381aa) (w 0x400187c08003 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h42 h44 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2634916 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1077 21),Z2203,Z3395⟩,⟨Z181,(R (R Z1389 u89 89) u123 123),Z2392,Z3658⟩,⟨Z524,Z1758,Z2685,Z3880⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1938 101),(R u57 Z2924 57),Z4053⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1159 85),Z2258,Z3467⟩,⟨Z293,(R u21 Z1467 21),Z2435,Z3742⟩,⟨(R Z560 u79 79),Z1801,(R u62 Z2764 62),Z3928⟩,⟨Z922,(R u101 Z1996 101),(R u62 (R u57 Z3111 57) 62),(R Z4098 u60 60)⟩⟩,⟨⟨(R u1 Z99 1),(R u32 Z1200 32),(R u37 Z2296 37),Z3524⟩,⟨Z429,Z1569,Z2541,Z3786⟩,⟨Z619,Z1853,Z2823,Z3957⟩,⟨Z971,Z2031,Z3246,(R (R Z4121 u42 42) u60 60)⟩⟩,⟨⟨Z151,Z1296,Z2362,Z3610⟩,⟨Z500,(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u113 113) u123 123),Z3832⟩,⟨Z705,(R u101 Z1901 101),Z2875,(R Z3996 u42 42)⟩,⟨Z1037,Z2057,Z3318,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1086 21),(R Z2218 u105 105),Z3432⟩,⟨Z185,Z1428,Z2399,Z3665⟩,⟨Z530,Z1770,Z2691,Z3884⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),(R u57 Z2928 57),Z4057⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1169 85),Z2263,Z3500⟩,⟨Z318,(R u85 Z1487 85),(R (R Z2459 u16 16) u64 64),Z3759⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1813,(R u62 Z2768 62),Z3933⟩,⟨Z943,Z2011,(R u57 Z3124 57),Z4106⟩⟩,⟨⟨(R u65 Z116 65),Z1214,(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨Z459,Z1579,(R (R Z2565 u52 52) u58 58),Z3792⟩,⟨(R Z644 u5 5),Z1868,Z2832,(R Z3969 u79 79)⟩,⟨Z985,Z2044,(R (R Z3259 u123 123) u125 125),Z4129⟩⟩,⟨⟨Z158,(R (R Z1313 u30 30) u58 58),Z2373,Z3616⟩,⟨Z510,(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123),Z3841⟩,⟨Z736,(R u37 Z1907 37),(R (R Z2884 u52 52) u64 64),(R Z4012 u60 60)⟩,⟨Z1041,(R u57 Z2083 57),Z3323,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1130 21),Z2250,Z3437⟩,⟨(R Z270 u5 5),Z1436,Z2409,Z3696⟩,⟨Z541,Z1782,Z2696,Z3902⟩,⟨Z896,(R u37 Z1969 37),(R u122 (R u121 Z2976 121) 122),(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1187 32),Z2267,Z3509⟩,⟨(R Z378 u16 16),(R u32 Z1556 32),Z2477,Z3763⟩,⟨Z592,Z1819,Z2792,Z3939⟩,⟨Z954,Z2020,(R u62 (R (R Z3183 u30 30) u58 58) 62),Z4113⟩⟩,⟨⟨(R u65 Z127 65),Z1224,(R u62 Z2339 62),Z3570⟩,⟨Z473,(R (R Z1603 u79 79) u96 96),(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1875 37),Z2841,(R Z3973 u79 79)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2049,Z3295,Z4137⟩⟩,⟨⟨Z164,(R (R Z1364 u28 28) u59 59),Z2383,Z3620⟩,⟨Z515,(R Z1734 u42 42),Z2677,Z3868⟩,⟨(R Z747 u16 16),(R u37 Z1911 37),Z2903,Z4024⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2170,Z3331,Z4161⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),Z2254,Z3456⟩,⟨Z288,(R Z1443 u96 96),Z2416,Z3721⟩,⟨Z548,Z1797,(R u37 (R u21 Z2720 21) 37),(R Z3915 u60 60)⟩,⟨Z901,(R u101 Z1985 101),(R u122 Z3091 122),Z4083⟩⟩,⟨⟨Z87,(R u32 Z1193 32),Z2273,Z3515⟩,⟨Z404,(R u32 Z1560 32),Z2485,Z3778⟩,⟨Z615,(R (R Z1843 u44 44) u52 52),Z2806,(R Z3950 u42 42)⟩,⟨Z962,Z2026,(R (R Z3233 u59 59) u64 64),(R Z4117 u42 42)⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u62 Z2349 62),Z3577⟩,⟨Z489,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2626,Z3827⟩,⟨Z678,(R u101 Z1890 101),Z2858,(R Z3980 u79 79)⟩,⟨Z1020,Z2053,(R (R Z3312 u96 96) u126 126),Z4142⟩⟩,⟨⟨Z176,Z1373,Z2388,Z3649⟩,⟨Z519,Z1751,Z2681,Z3876⟩,⟨Z816,(R u101 Z1933 101),Z2909,Z4033⟩,⟨(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3341,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1079 21),Z2205,Z3401⟩,⟨Z182,(R (R Z1390 u89 89) u123 123),Z2394,Z3660⟩,⟨Z525,Z1761,Z2686,Z3881⟩,⟨(R (R Z828 u79 79) u96 96),(R u101 Z1939 101),(R u57 Z2925 57),(R Z4054 u42 42)⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1166 85),Z2259,Z3488⟩,⟨(R Z298 u69 69),(R Z1470 u30 30),(R (R Z2456 u44 44) u64 64),Z3749⟩,⟨(R Z564 u79 79),Z1808,Z2765,(R Z3929 u42 42)⟩,⟨Z934,(R u101 Z1997 101),(R u62 (R u57 Z3112 57) 62),Z4102⟩⟩,⟨⟨(R u1 Z102 1),Z1201,Z2299,Z3525⟩,⟨(R u65 Z434 65),Z1571,Z2560,Z3787⟩,⟨Z621,Z1857,Z2824,(R Z3958 u60 60)⟩,⟨Z972,Z2034,Z3247,(R Z4123 u42 42)⟩⟩,⟨⟨Z155,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2366,Z3613⟩,⟨Z503,(R u37 (R u1 Z1677 1) 37),(R Z2643 u113 113),Z3833⟩,⟨Z719,(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u52 52) u64 64),Z4008⟩,⟨Z1038,Z2058,Z3319,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1103 85),(R (R Z2219 u105 105) u123 123),Z3433⟩,⟨Z186,Z1429,Z2400,Z3668⟩,⟨Z531,Z1771,Z2692,Z3885⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4058⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1170 85),Z2264,Z3501⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1548 u96 96) u126 126),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3760⟩,⟨(R (R Z589 u28 28) u44 44),Z1814,(R u62 Z2770 62),Z3934⟩,⟨Z944,Z2016,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4107⟩⟩,⟨⟨(R u65 Z117 65),Z1215,Z2329,Z3566⟩,⟨Z462,Z1592,(R Z2590 u113 113),Z3816⟩,⟨Z650,Z1869,Z2837,(R (R Z3970 u42 42) u79 79)⟩,⟨Z988,Z2045,(R (R Z3260 u123 123) u125 125),(R Z4130 u60 60)⟩⟩,⟨⟨Z159,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2379 u126 126),Z3617⟩,⟨Z511,Z1712,Z2674,Z3854⟩,⟨Z742,(R u37 Z1908 37),(R (R Z2885 u52 52) u64 64),Z4016⟩,⟨(R u21 Z1044 21),(R u122 Z2157 122),Z3325,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1131 21),Z2251,Z3439⟩,⟨Z284,Z1440,Z2411,Z3716⟩,⟨Z542,Z1785,Z2697,Z3906⟩,⟨Z897,(R u37 Z1970 37),(R u122 (R u121 Z2980 121) 122),Z4064⟩⟩,⟨⟨(R u65 Z68 65),Z1189,Z2268,Z3510⟩,⟨Z400,(R u32 Z1557 32),Z2482,Z3764⟩,⟨Z612,Z1822,Z2795,(R Z3940 u79 79)⟩,⟨Z956,Z2022,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R Z4114 u42 42)⟩⟩,⟨⟨(R u65 Z128 65),Z1227,(R u62 Z2343 62),Z3572⟩,⟨Z476,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R Z2618 u52 52) u59 59),Z3824⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1879 37),Z2849,(R Z3974 u79 79)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2050,Z3296,(R Z4138 u60 60)⟩⟩,⟨⟨Z173,(R (R Z1365 u28 28) u59 59),Z2385,Z3635⟩,⟨Z516,(R Z1737 u42 42),Z2678,Z3873⟩,⟨(R Z748 u16 16),(R u37 Z1913 37),Z2906,Z4025⟩,⟨(R u85 Z1060 85),Z2185,Z3333,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1144 21),Z2255,Z3458⟩,⟨Z289,(R Z1446 u96 96),Z2420,Z3722⟩,⟨Z554,Z1798,(R u101 (R u85 Z2736 85) 101),Z3917⟩,⟨Z903,(R u101 Z1986 101),(R u122 Z3094 122),Z4095⟩⟩,⟨⟨Z88,(R u32 Z1196 32),Z2276,Z3517⟩,⟨Z405,(R u32 Z1561 32),Z2486,Z3780⟩,⟨Z616,(R (R Z1844 u44 44) u52 52),Z2811,Z3951⟩,⟨Z967,Z2028,(R (R Z3234 u59 59) u64 64),(R Z4118 u42 42)⟩⟩,⟨⟨Z146,(R u57 Z1248 57),(R Z2351 u42 42),Z3578⟩,⟨Z492,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2630,Z3829⟩,⟨(R (R Z694 u16 16) u30 30),(R u101 Z1891 101),Z2859,Z3986⟩,⟨Z1025,Z2054,(R (R Z3314 u96 96) u126 126),Z4144⟩⟩,⟨⟨Z178,Z1375,Z2389,Z3653⟩,⟨Z520,Z1753,Z2682,Z3877⟩,⟨Z818,(R u101 Z1934 101),Z2910,(R Z4039 u42 42)⟩,⟨(R u85 Z1068 85),(R (R Z2195 u44 44) u59 59),Z3351,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),Z2214,Z3412⟩,⟨Z183,(R (R Z1391 u89 89) u123 123),Z2395,Z3661⟩,⟨Z528,Z1763,Z2688,Z3882⟩,⟨(R u21 (R u1 Z836 1) 21),Z1957,(R u57 Z2926 57),Z4055⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1167 85),Z2260,Z3491⟩,⟨Z308,(R u85 Z1475 85),(R (R Z2457 u16 16) u44 44),Z3756⟩,⟨Z565,Z1809,Z2766,Z3930⟩,⟨Z936,(R u101 Z1998 101),(R u57 Z3117 57),(R Z4103 u42 42)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1202 32),(R u101 Z2304 101),Z3546⟩,⟨(R u65 Z443 65),Z1572,(R (R Z2562 u52 52) u58 58),Z3789⟩,⟨Z622,Z1865,Z2829,(R Z3963 u79 79)⟩,⟨Z980,Z2042,Z3257,Z4125⟩⟩,⟨⟨Z156,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2368,Z3614⟩,⟨Z506,(R u37 (R u1 Z1678 1) 37),(R (R Z2644 u113 113) u123 123),Z3835⟩,⟨Z722,Z1905,(R (R Z2881 u52 52) u64 64),Z4010⟩,⟨Z1039,(R u57 Z2076 57),Z3321,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1106 85),(R (R Z2220 u105 105) u123 123),Z3434⟩,⟨Z187,Z1430,Z2401,Z3670⟩,⟨Z532,Z1773,Z2693,Z3886⟩,⟨Z883,(R u37 Z1961 37),(R u122 (R u121 Z2974 121) 122),Z4059⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),Z2265,Z3505⟩,⟨Z372,Z1553,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3761⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1817,(R u62 Z2771 62),Z3936⟩,⟨Z945,Z2017,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z4110⟩⟩,⟨⟨(R u65 Z118 65),Z1220,(R u62 Z2332 62),Z3568⟩,⟨Z465,Z1597,Z2594,Z3820⟩,⟨Z651,Z1870,Z2839,(R Z3971 u79 79)⟩,⟨Z989,Z2046,(R Z3261 u125 125),Z4133⟩⟩,⟨⟨Z160,Z1341,(R Z2380 u126 126),Z3618⟩,⟨Z512,Z1724,Z2675,Z3861⟩,⟨Z743,(R u37 Z1909 37),Z2887,Z4018⟩,⟨(R u21 Z1046 21),(R u122 Z2159 122),Z3327,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1133 21),Z2252,Z3446⟩,⟨Z285,(R Z1441 u96 96),Z2413,Z3718⟩,⟨Z546,Z1787,(R u37 (R u21 Z2710 21) 37),(R Z3907 u42 42)⟩,⟨Z898,(R u37 Z1972 37),(R u122 (R u121 Z2982 121) 122),(R Z4081 u42 42)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1190 32),Z2269,Z3512⟩,⟨Z401,(R u32 Z1558 32),Z2483,Z3775⟩,⟨Z613,(R (R Z1839 u44 44) u52 52),(R Z2801 u126 126),Z3947⟩,⟨Z957,Z2023,Z3211,(R Z4115 u42 42)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),Z2344,Z3574⟩,⟨(R Z481 u42 42),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3825⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R Z1888 u5 5) 37),Z2855,(R Z3977 u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2051,Z3298,Z4140⟩⟩,⟨⟨Z174,(R Z1367 u59 59),Z2386,Z3639⟩,⟨Z517,Z1749,Z2679,Z3874⟩,⟨(R Z749 u16 16),(R u37 Z1915 37),Z2907,Z4030⟩,⟨(R u85 Z1062 85),(R (R Z2191 u44 44) u59 59),Z3337,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1156 85),Z2256,Z3460⟩,⟨Z290,(R u21 Z1461 21),Z2425,Z3724⟩,⟨Z558,Z1799,(R u101 (R u85 Z2742 85) 101),Z3922⟩,⟨Z906,(R u101 Z1987 101),(R Z3103 u123 123),Z4096⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1197 32),(R u37 Z2278 37),Z3521⟩,⟨Z406,(R u32 Z1562 32),Z2487,Z3783⟩,⟨Z617,Z1848,Z2812,Z3954⟩,⟨Z969,Z2029,(R (R Z3236 u59 59) u64 64),(R Z4119 u42 42)⟩⟩,⟨⟨Z149,(R u57 Z1251 57),Z2356,Z3579⟩,⟨Z496,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2639,Z3830⟩,⟨(R (R Z695 u16 16) u30 30),(R u101 Z1895 101),Z2863,Z3992⟩,⟨Z1032,Z2055,(R (R Z3316 u96 96) u126 126),(R Z4145 u60 60)⟩⟩,⟨⟨Z179,Z1384,Z2390,Z3654⟩,⟨Z521,Z1755,Z2683,Z3878⟩,⟨Z821,(R u101 Z1936 101),Z2911,(R Z4047 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2196 u59 59),Z3378,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1083 21),(R (R Z2217 u105 105) u123 123),Z3424⟩,⟨Z184,(R (R Z1393 u89 89) u123 123),Z2398,Z3663⟩,⟨Z529,Z1765,Z2690,Z3883⟩,⟨(R u21 (R u1 Z842 1) 21),Z1958,(R u57 Z2927 57),Z4056⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1168 85),Z2262,Z3495⟩,⟨Z309,(R u85 Z1481 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3758⟩,⟨(R (R Z586 u16 16) u28 28),Z1811,(R u62 Z2767 62),Z3932⟩,⟨Z941,(R u101 Z2000 101),(R u57 Z3118 57),Z4104⟩⟩,⟨⟨(R u1 Z104 1),Z1205,(R u101 Z2311 101),Z3563⟩,⟨(R (R Z455 u89 89) u105 105),Z1573,(R (R Z2563 u52 52) u58 58),Z3791⟩,⟨(R Z643 u5 5),Z1866,Z2830,(R Z3965 u79 79)⟩,⟨Z983,Z2043,(R (R Z3258 u123 123) u125 125),Z4126⟩⟩,⟨⟨Z157,(R (R Z1312 u28 28) u58 58),Z2370,Z3615⟩,⟨Z508,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3840⟩,⟨Z723,(R u37 Z1906 37),(R Z2883 u64 64),(R Z4011 u60 60)⟩,⟨Z1040,(R u57 Z2080 57),Z3322,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),(R (R Z2222 u105 105) u123 123),Z3436⟩,⟨Z247,Z1435,Z2402,Z3689⟩,⟨Z533,Z1774,Z2695,Z3895⟩,⟨Z894,(R u37 Z1962 37),(R u122 (R u121 Z2975 121) 122),Z4061⟩⟩,⟨⟨(R u65 Z65 65),Z1182,Z2266,Z3508⟩,⟨(R Z377 u16 16),(R u32 Z1554 32),Z2469,Z3762⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1818,Z2776,(R Z3937 u60 60)⟩,⟨Z946,Z2019,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R Z4111 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),Z1221,Z2333,Z3569⟩,⟨Z471,(R (R Z1600 u79 79) u96 96),(R (R Z2615 u52 52) u59 59),Z3821⟩,⟨Z654,(R u37 Z1873 37),Z2840,(R Z3972 u79 79)⟩,⟨Z990,Z2048,(R (R Z3263 u123 123) u125 125),Z4135⟩⟩,⟨⟨Z161,(R (R Z1363 u28 28) u59 59),Z2382,Z3619⟩,⟨Z513,Z1728,Z2676,Z3866⟩,⟨(R Z746 u16 16),(R u37 Z1910 37),Z2893,(R Z4023 u42 42)⟩,⟨(R u21 Z1052 21),(R Z2165 u105 105),Z3328,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1140 21),Z2253,Z3447⟩,⟨Z286,(R Z1442 u96 96),Z2414,Z3719⟩,⟨Z547,Z1796,(R u37 (R u21 Z2716 21) 37),Z3914⟩,⟨Z899,(R u37 Z1974 37),(R u122 Z3090 122),(R Z4082 u42 42)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1191 32),Z2271,Z3514⟩,⟨Z402,(R u32 Z1559 32),Z2484,Z3776⟩,⟨Z614,(R Z1840 u44 44),(R Z2804 u126 126),Z3949⟩,⟨Z959,Z2025,(R (R Z3232 u59 59) u64 64),(R Z4116 u42 42)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R u62 Z2345 62),Z3575⟩,⟨Z486,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z2620 u59 59),Z3826⟩,⟨Z671,(R u101 Z1889 101),Z2856,(R (R Z3978 u60 60) u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2052,Z3307,Z4141⟩⟩,⟨⟨Z175,Z1372,Z2387,Z3641⟩,⟨Z518,Z1750,Z2680,Z3875⟩,⟨Z814,(R u101 Z1932 101),Z2908,(R Z4031 u60 60)⟩,⟨(R u85 Z1064 85),(R (R Z2193 u44 44) u59 59),Z3339,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1158 85),Z2257,Z3462⟩,⟨Z291,(R u21 Z1462 21),(R Z2430 u79 79),Z3733⟩,⟨(R Z559 u79 79),Z1800,Z2753,Z3924⟩,⟨Z921,(R u101 Z1995 101),(R u62 (R u57 Z3106 57) 62),(R Z4097 u60 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1199 32),(R u37 Z2287 37),Z3522⟩,⟨(R u1 Z408 1),(R u32 Z1563 32),(R u57 Z2490 57),Z3784⟩,⟨Z618,Z1849,Z2813,Z3955⟩,⟨Z970,Z2030,Z3245,(R Z4120 u42 42)⟩⟩,⟨⟨Z150,Z1288,Z2359,Z3591⟩,⟨Z498,(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u123 123),Z3831⟩,⟨(R (R Z697 u16 16) u30 30),(R u101 Z1896 101),Z2869,(R Z3995 u42 42)⟩,⟨Z1036,Z2056,Z3317,Z4147⟩⟩,⟨⟨Z180,(R Z1388 u89 89),Z2391,Z3656⟩,⟨Z522,Z1756,Z2684,Z3879⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1937 101),(R u57 Z2923 57),Z4049⟩,⟨Z1076,Z2201,Z3380,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
