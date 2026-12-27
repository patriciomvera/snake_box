import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033761888) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 53331750363153) (lf 25099698262)) (node (node (lf 113810124972175) (lf 14227955796) (lf 113810124972175) (lf 113810124972175)) (lf 1387139475112755220) (lf 136904298930377) (lf 3383707)) (node (lf 1761415) (lf 12953575599) (lf 15101321435) (lf 3178845)) (node (lf 53328528777241) (lf 1477224663142154308) (lf 16711983305) (lf 11275534360))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 123709085524113) (lf 139105067180253)) (node (node (lf 1269907) (lf 136354475212896) (lf 1269907) (lf 1269907)) (lf 4228358203) (lf 14967070875) (lf 3326245)) (node (lf 1269787) (lf 106115691421857) (lf 53332690051105) (lf 3457381)) (node (lf 123705863938201) (lf 1925327) (lf 62129722662989) (lf 10469269532))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 186923151433748) (lf 17249050873)) (node (lf 117108257235091) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3211583)) (node (lf 121508719763613) (lf 1728707) (lf 9445746397715736690848) (lf 3506553)) (node (lf 55528894275589) (lf 15906611405) (lf 9298226494919463764140) (lf 98966650126366))) (node (node (node (lf 110512261243017) (lf 16643981379) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 123709622509781) (lf 141303956250817)) (node (lf 7822230218758660702340) (lf 139100905906333) (lf 139103053717661) (lf 3457353)) (node (lf 10671579279) (lf 8412634141899923931268) (lf 1958055) (lf 105562780467216)) (node (lf 11745419399) (lf 14966972615) (lf 16175194349) (lf 1597475)))) (node (node (node (node (lf 1204359) (lf 16107503728) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 123709085573321) (lf 2072827)) (node (node (lf 26939175837705) (lf 138552693194836) (lf 26939175837705) (lf 26939175837705)) (lf 103366241173652) (lf 9150593986187843240136) (lf 3375385)) (node (lf 31338296188937) (lf 12819325087) (lf 15101321423) (lf 3342685)) (node (lf 35736342700049) (lf 13490495625) (lf 16174882985) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 8855378520966094717072) (lf 1153060609606779068)) (node (node (lf 29138736029715) (lf 131956697071716) (lf 29138736029715) (lf 29138736029715)) (lf 12685107355) (lf 68725987057755) (lf 3260715)) (node (lf 102815008792731) (lf 141300197630113) (lf 12986944728738600452128) (lf 3408241)) (node (lf 106113677861009) (lf 1679437) (lf 68726792429645) (lf 13087506460))) (node (node (node (lf 9739988966106397196292) (lf 14362001475) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106114751783081) (lf 121510599237781) (lf 17249018097)) (node (lf 86321931657349) (lf 103916399665309) (lf 123709890977949) (lf 3440961)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 59930162274341) (lf 3391869)) (node (lf 95119098552453) (lf 1695823) (lf 16175194319) (lf 116558836432926))) (node (node (node (lf 86321394720901) (lf 116561655005256) (lf 86321394720901) (lf 86321394720901)) (lf 1482931) (lf 123709622509769) (lf 3162371)) (node (lf 10671562887) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3244363)) (node (lf 18144022470681) (lf 12027664488512300269574) (lf 2040037) (lf 116557896908816)) (node (lf 11342766245) (lf 14966972559) (lf 16175177937) (lf 15301640227)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 132505178595473) (lf 2056379)) (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1564839) (lf 9150593986187708924056) (lf 3490073)) (node (lf 1261038683667202056) (lf 12819226783) (lf 14967070879) (lf 3408225)) (node (lf 88521357631633) (lf 745551) (lf 893035) (lf 123155503644696))) (node (node (node (lf 1006706695) (lf 117660629778496) (lf 1006706695) (lf 1006706695)) (lf 12819226767) (lf 14698586323) (lf 17248936127)) (node (node (lf 46731190542357) (lf 16108052592) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311931) (lf 68725987057749) (lf 3211569)) (node (lf 981871590655615122) (lf 9445602264933595480224) (lf 123709890961617) (lf 3506545)) (node (lf 7084274890716363292816) (lf 5167947789) (lf 139104396091565) (lf 123155772080156))) (node (node (node (lf 84122371432581) (lf 15301640259) (lf 84122371432581) (lf 84122371432581)) (lf 132504104607919) (lf 990909030104334484) (lf 17248952513)) (node (lf 117108257235077) (lf 106115557138589) (lf 123709890928845) (lf 3178821)) (node (lf 52231030448159) (lf 117111747322053) (lf 1603340847750348836) (lf 3506557)) (node (lf 125906229502117) (lf 5436465167) (lf 16040714415) (lf 10604077086))) (node (node (node (lf 112710479093893) (lf 13422649416) (lf 112710479093893) (lf 112710479093893)) (lf 1466515) (lf 119311441666201) (lf 3252619)) (node (lf 14429659271) (lf 1432179320012783646) (lf 53332690034719) (lf 3178833)) (node (lf 18144022437905) (lf 118210990497927) (lf 1974473) (lf 9664552976)) (node (lf 876591) (lf 53331750412361) (lf 2056419) (lf 16912449571)))) (node (node (node (node (lf 2483200005) (lf 117659824472116) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 132506252353741) (lf 208915598639164)) (node (node (lf 1812111379) (lf 125359358771296) (lf 1812111379) (lf 1812111379)) (lf 66524279119897) (lf 14967087323) (lf 3359007)) (node (lf 10268876937) (lf 11806208975238779502624) (lf 14966972575) (lf 3514795)) (node (lf 106113677910161) (lf 1794253) (lf 1925347) (lf 131951596797976))) (node (node (node (lf 1171591) (lf 15772155968) (lf 1171591) (lf 1171591)) (lf 1450033) (lf 14698569875) (lf 140754267521214)) (node (node (lf 46732801187861) (lf 16913358972) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311925) (lf 68725987057693) (lf 3424565)) (node (lf 85837127663781805736230924) (lf 565315) (lf 9445746397716005191888) (lf 3408249)) (node (lf 8265006124671624741008) (lf 15906513101) (lf 139104127393965) (lf 131951865233436))) (node (node (node (lf 110511187370117) (lf 1597547) (lf 110511187370117) (lf 110511187370117)) (lf 106114751766673) (lf 122610110881991) (lf 141304224751809)) (node (lf 117110136348821) (lf 139101174472861) (lf 123709890863261) (lf 3293511)) (node (lf 10551960982613844549646) (lf 125908377247941) (lf 15369543845) (lf 85771570872336)) (node (lf 11745435815) (lf 14027448519) (lf 13577312605488510795824) (lf 138549069316126))) (node (node (node (lf 9961593105863934074886) (lf 138551887888456) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 31339638464533) (lf 123709622493337) (lf 3416479)) (node (lf 1761427) (lf 12953575599) (lf 52232909938719) (lf 3473749)) (node (lf 53328528793617) (lf 7896134315035445444742) (lf 1646761) (lf 138548129792016)) (node (lf 1925293) (lf 53331750395977) (lf 1859763) (lf 1597608))))) (node (node (node (node (node (lf 1106053) (lf 15302197348) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 62127843385361) (lf 2039929)) (node (node (lf 113811198713999) (lf 15772319828) (lf 113811198713999) (lf 113811198713999)) (lf 11363464596172608667668) (lf 123709622395033) (lf 3211529)) (node (lf 963857191877623942) (lf 12953575583) (lf 123710025162959) (lf 3244381)) (node (lf 35736342732817) (lf 1477220814650114056) (lf 16711983273) (lf 98966247473176))) (node (node (node (lf 13221568645) (lf 131953475846196) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 132505178546321) (lf 141304224522429)) (node (node (lf 1466515) (lf 138553498501216) (lf 1466515) (lf 1466515)) (lf 4228341787) (lf 9224371956933029675162) (lf 3162411)) (node (lf 32437673631771) (lf 106115557105825) (lf 1585320401457348688) (lf 3506533)) (node (lf 106113677893777) (lf 1794243) (lf 62129722662957) (lf 11275567132))) (node (node (node (lf 40133852209159) (lf 13423370312) (lf 40133852209159) (lf 40133852209159)) (lf 62126769446929) (lf 186922681532436) (lf 17249050865)) (node (lf 99516339626131) (lf 106115557187765) (lf 105181121517887267174711324) (lf 3277119)) (node (lf 6936696433977169445004) (lf 1859779) (lf 9445746396616225063072) (lf 3539321)) (node (lf 10773132750418740527108) (lf 14832738445) (lf 1957999) (lf 105563719991326))) (node (node (node (lf 7379454317793297612932) (lf 16644595832) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132504104607889) (lf 119311441764553) (lf 141303956119745)) (node (lf 10671562899) (lf 7084401006900703232156) (lf 139103053652125) (lf 3490121)) (node (lf 14966579355) (lf 1630279) (lf 1630375) (lf 9664225296)) (node (lf 1433767) (lf 16040714439) (lf 132507192107217) (lf 13422362659)))) (node (node (node (node (lf 1597575) (lf 16644374648) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 114912858284177) (lf 16980599003)) (node (node (lf 82209907429036952849055752) (lf 123159664394326) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 99517749035156) (lf 8265118743802991411352) (lf 3408153)) (node (lf 10330428900450345582600) (lf 12819226783) (lf 15101321375) (lf 3211615)) (node (lf 53328528744465) (lf 14564335817) (lf 16711753897) (lf 109961363914776))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 8855446076609906933904) (lf 1139548160517701820)) (node (node (lf 46730922074131) (lf 136354743648356) (lf 46730922074131) (lf 46730922074131)) (lf 9224227824150620029082) (lf 53332555816989) (lf 3309867)) (node (lf 120407194837147) (lf 869299194305052832) (lf 1585320401457250336) (lf 3441009)) (node (lf 123705863905425) (lf 6241787981) (lf 68726792429613) (lf 109961632350236))) (node (node (node (lf 92918464454791) (lf 14362894422) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 990910679573217476) (lf 17249018081)) (node (lf 99516339658901) (lf 139100906021045) (lf 139103053766869) (lf 3506497)) (node (lf 8117414155484147122316) (lf 55530236715013) (lf 195720318328900) (lf 3416479)) (node (lf 99517145063557) (lf 5436465223) (lf 16175194287) (lf 117658348077086))) (node (node (node (lf 112709673787525) (lf 117661166649416) (lf 112709673787525) (lf 112709673787525)) (lf 12550840499) (lf 136904298930391) (lf 3187075)) (node (lf 1302681) (lf 1564735) (lf 9298154428528259072156) (lf 3260747)) (node (lf 18144022470673) (lf 118211393167559) (lf 1876169) (lf 117657408552976)) (node (lf 11879653543) (lf 16040714383) (lf 132507057660081) (lf 1925155)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 123709085556937) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12752142502) (lf 1794139) (lf 3522841)) (node (lf 1261038684137005064) (lf 1581121) (lf 14967038159) (lf 3440993)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 909419) (lf 125354526933016))) (node (node (node (lf 4764803079) (lf 123158187999296) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 14295916691) (lf 17248805055)) (node (node (lf 29138736029701) (lf 16643981419) (lf 29138736029701) (lf 29138736029701)) (lf 68723570860085) (lf 53332555767837) (lf 3309873)) (node (lf 981886983952621714) (lf 1153027620231053472) (lf 123709890961569) (lf 3539313)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 139104127590605) (lf 125354795368476))) (node (node (node (lf 92918464454789) (lf 15302418532) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849681) (lf 990910679573102740) (lf 17248821441)) (node (lf 117110136316053) (lf 139101174472885) (lf 139103322218709) (lf 3227973)) (node (lf 10551816850933027127310) (lf 112713432342661) (lf 125909316706469) (lf 3539325)) (node (lf 125906229436549) (lf 6375989319) (lf 1974385) (lf 15771877406))) (node (node (node (lf 112711552835717) (lf 15772221512) (lf 112711552835717) (lf 112711552835717)) (lf 1482805) (lf 136903762043033) (lf 3293443)) (node (lf 1761433) (lf 12953575611) (lf 53332690001999) (lf 3375445)) (node (lf 35736342749209) (lf 14430101703) (lf 1974441) (lf 15771762704)) (node (lf 10994736881380318609442) (lf 62127843434569) (lf 2056403) (lf 12080971828)))) (node (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 123709085556881) (lf 1711436585126035516)) (node (node (lf 1220755) (lf 15033262176) (lf 1220755) (lf 1220755)) (lf 66524816023577) (lf 16846135515) (lf 3522847)) (node (lf 14563877013) (lf 11806208975238511067168) (lf 8265145767599913156766) (lf 3539297)) (node (lf 123708011454623) (lf 1925325) (lf 2056427) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 1744981) (lf 140754267390142)) (node (node (lf 46732801122309) (lf 136355548954736) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311917) (lf 68725718556749) (lf 3506485)) (node (lf 88521223397525) (lf 581699) (lf 8302034753247350751392) (lf 3424633)) (node (lf 303139) (lf 14027432077) (lf 9298240007368016167084) (lf 136349911810076))) (node (node (node (lf 92919001391241) (lf 1925315) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607917) (lf 14967054551) (lf 141304224686305)) (node (lf 117110136283269) (lf 103915996946589) (lf 139103322218653) (lf 3342663)) (node (lf 10805829787) (lf 117111747289221) (lf 130307497435301) (lf 86871082516496)) (node (lf 11745435815) (lf 14966989007) (lf 13577312605488510795824) (lf 1376291))) (node (node (node (lf 87420906365063) (lf 117661971955796) (lf 87420906365063) (lf 87420906365063)) (lf 33538661720085) (lf 136903762026697) (lf 3449251)) (node (lf 1302663) (lf 12953575583) (lf 52232641437727) (lf 3490133)) (node (lf 53330676293663) (lf 1646665) (lf 16712081637) (lf 85772107743256)) (node (lf 1532079) (lf 62127843418185) (lf 1728691) (lf 13423149128))))) (node (node (node (node (node (lf 1204357) (lf 1376363) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 62128917192721) (lf 25233924152)) (node (node (lf 927837191354310790) (lf 131955623329876) (lf 927837191354310790) (lf 927837191354310790)) (lf 103915996881045) (lf 136904298930329) (lf 3326223)) (node (lf 1253401) (lf 12819325087) (lf 15101321431) (lf 3277149)) (node (lf 53328528777233) (lf 1477224663142154248) (lf 15369576617) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 136351522422836) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 132506252353681) (lf 1153060609606910172)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 12819341499) (lf 1810525) (lf 3195179)) (node (lf 50029859676187) (lf 141300197728433) (lf 12986944728738600452128) (lf 3285391)) (node (lf 123705863938193) (lf 1925339) (lf 68727060930637) (lf 98966515908636))) (node (node (node (lf 40133852209157) (lf 14227767363) (lf 40133852209157) (lf 40133852209157)) (lf 11215908654132681342992) (lf 1531274456545656852) (lf 17249050849)) (node (lf 117108525670547) (lf 106115557187741) (lf 123709890978005) (lf 3350935)) (node (lf 8117288054694580748428) (lf 1613893) (lf 1876195) (lf 3187075)) (node (lf 10773348923200854310916) (lf 15906480269) (lf 1648378493627121710) (lf 13087522846))) (node (node (node (lf 1155085) (lf 16912449603) (lf 1155085) (lf 1155085)) (lf 8855301943827497320616) (lf 136903762043093) (lf 141303419248833)) (node (lf 1253523) (lf 9298023808194401697964) (lf 9298167940976811344076) (lf 3162443)) (node (lf 8191210140627843104910) (lf 47834058006599) (lf 130857051930790) (lf 13087408144)) (node (lf 1368199) (lf 13893165199) (lf 132507192107185) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 16912810108) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 132506252353743) (lf 16980598971)) (node (node (lf 6493974569610265067656) (lf 125358687682646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 9150562459341049888920) (lf 3424537)) (node (lf 1261025489527668744) (lf 1564847) (lf 14967070935) (lf 3318163)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 1117024664285675688) (lf 116558433779736))) (node (node (node (lf 13221666949) (lf 109964048269376) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 8855446076609772716176) (lf 1153060608667254972)) (node (node (lf 46732801122323) (lf 138553766936676) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 68725718605909) (lf 3326251)) (node (lf 120407060603027) (lf 1153027620231151792) (lf 1585320401323032608) (lf 3457393)) (node (lf 123708011454617) (lf 7315529805) (lf 139104396091621) (lf 116558702215196))) (node (node (node (lf 92919001325703) (lf 15033172035) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849705) (lf 990910679573217428) (lf 17249018049)) (node (lf 117108525703317) (lf 139100906021021) (lf 121510733455517) (lf 3522881)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 195720318328868) (lf 3441021)) (node (lf 125906229469349) (lf 6376005711) (lf 1958095) (lf 123155906297886))) (node (node (node (lf 95118293082253) (lf 123158724870216) (lf 95118293082253) (lf 95118293082253)) (lf 12148170899) (lf 123709622509721) (lf 3195139)) (node (lf 14429708441) (lf 35738356244511) (lf 1826911) (lf 3293515)) (node (lf 35736342749213) (lf 113812943986823) (lf 1876137) (lf 123154966773776)) (node (lf 792726454291169416) (lf 8781650092566125265038) (lf 17248952497) (lf 16107044899)))) (node (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 132505178579145) (lf 208915598770268)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737953542169) (lf 6376104027) (lf 3490077)) (node (lf 10330428900450345582600) (lf 11806208975238779568176) (lf 122609976598687) (lf 3473761)) (node (lf 123705863954589) (lf 1695949) (lf 1941739) (lf 10201423896))) (node (node (node (lf 9597689991) (lf 125357211287616) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 14698602707) (lf 16040845503)) (node (node (lf 46730922074117) (lf 16644923512) (lf 46730922074117) (lf 46730922074117)) (lf 35738221977645) (lf 68725987057741) (lf 3326257)) (node (lf 1286173) (lf 1153027620096835744) (lf 141302345474257) (lf 3252619)) (node (lf 8265006124671624773784) (lf 14027432133) (lf 139104127590573) (lf 10469859356))) (node (node (node (lf 110510650499205) (lf 876611) (lf 110510650499205) (lf 110510650499205)) (lf 106114751766697) (lf 1761367) (lf 141304224751857)) (node (lf 99516339626117) (lf 106115557073053) (lf 123709890928797) (lf 3211591)) (node (lf 10551960966121102983182) (lf 125908377215173) (lf 15906676933) (lf 3383707)) (node (lf 1026915284316102788) (lf 7449731143) (lf 1657386792662171728) (lf 131951999451166))) (node (node (node (lf 918828891648401540) (lf 131954818023496) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538930286629) (lf 123709622493385) (lf 3326211)) (node (lf 1302675) (lf 106115691405471) (lf 53332690001951) (lf 3391829)) (node (lf 53328528793625) (lf 13893165191) (lf 2040009) (lf 131951059927056)) (node (lf 1433773) (lf 62128917192783) (lf 2056371) (lf 12886278208)))) (node (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 132505178579089) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 15772418144) (lf 10403094675) (lf 10403094675)) (lf 1405189058262892568) (lf 14832853147) (lf 3227941)) (node (lf 14563942553) (lf 11806208974138999439392) (lf 1843297) (lf 3391845)) (node (lf 88521223381137) (lf 1695939) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 1368199) (lf 136352327729216) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 51132995510293) (lf 140753462083774)) (node (node (lf 86321931657363) (lf 138554572243056) (lf 86321931657363) (lf 86321931657363)) (lf 68723839311901) (lf 68725718556701) (lf 3522869)) (node (lf 103914654638235) (lf 1614019) (lf 9445746397716005191840) (lf 3449251)) (node (lf 1351717) (lf 14832738501) (lf 8855504637150434525356) (lf 138548935098396))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 106114751733905) (lf 14967038151) (lf 141304224686273)) (node (lf 6641530511650192507012) (lf 139100905971885) (lf 139103053717709) (lf 3408201)) (node (lf 105014166282395) (lf 125907840311429) (lf 1062975421309026468) (lf 11275468816)) (node (lf 11342766215) (lf 16040730831) (lf 1657386792661942320) (lf 12080021539))) (node (node (node (lf 113809185431687) (lf 123159530176596) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674337476644) (lf 119311307448473) (lf 3514795)) (node (lf 14429708423) (lf 1581247) (lf 12913148743045081579550) (lf 3539285)) (node (lf 18143888220177) (lf 40136939708425) (lf 16175112393) (lf 86871619387416)) (node (lf 1925295) (lf 62128917192781) (lf 137454121795762) (lf 14228455508))))) (node (node (node (node (node (lf 1597573) (lf 1925288) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 101553901283135817486237712) (lf 17181909208)) (node (node (lf 1187857) (lf 136353669906516) (lf 1187857) (lf 1187857)) (lf 103366241173668) (lf 136903761928345) (lf 3522833)) (node (lf 31337759285257) (lf 1564859) (lf 123710025162911) (lf 3293533)) (node (lf 53330676293661) (lf 1477224663142137864) (lf 16712081609) (lf 10201096216))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 8855446076609906966728) (lf 1153060609606910140)) (node (node (lf 15944596496403) (lf 15772450916) (lf 15944596496403) (lf 15944596496403)) (lf 12685107379) (lf 53332555817045) (lf 3244331)) (node (lf 87421711769747) (lf 141300197728417) (lf 1585320401457348640) (lf 3342703)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 68727060930605) (lf 105563585773596))) (node (node (node (lf 40133852274697) (lf 14228676692) (lf 40133852274697) (lf 40133852274697)) (lf 11216124826914795126800) (lf 1531274456545656852) (lf 17249050817)) (node (lf 117110136283283) (lf 139101174472891) (lf 139103322218715) (lf 3408193)) (node (lf 8117414157133615939732) (lf 55530505183301) (lf 1876069) (lf 3219847)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 1974511) (lf 109961766567966))) (node (node (node (lf 24740957921293) (lf 16913031292) (lf 24740957921293) (lf 24740957921293)) (lf 8855234388183685070992) (lf 119311441764505) (lf 9482761497348356702400)) (node (lf 14429659283) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3195211)) (node (lf 1318945) (lf 47833655336967) (lf 1974501) (lf 109960827043856)) (node (lf 97318121824421) (lf 16040845519) (lf 17248952557) (lf 14362001443)))) (node (node (node (node (lf 106662426886276) (lf 105565196386356) (lf 106662426886276) (lf 106662426886276)) (lf 15906250925) (lf 123709085573265) (lf 2056411)) (node (node (lf 7674566190327676371080) (lf 14362173526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241058964) (lf 9150593986187843141784) (lf 3473689)) (node (lf 1261038684137005076) (lf 1564831) (lf 122610245099679) (lf 3375457)) (node (lf 53330676293649) (lf 647245) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 14430150867) (lf 17249034463)) (node (node (lf 29139004497941) (lf 16107044971) (lf 29139004497941) (lf 29139004497941)) (lf 35738222026805) (lf 53332555767885) (lf 3178801)) (node (lf 837756402579759250) (lf 1153027620231151776) (lf 123710025179297) (lf 3482023)) (node (lf 123708011454609) (lf 6241755205) (lf 139104396091597) (lf 117658213859356))) (node (node (node (lf 110511187370119) (lf 15033983072) (lf 110511187370119) (lf 110511187370119)) (lf 106114751783057) (lf 972894631594852500) (lf 17248952545)) (node (lf 99516071190661) (lf 106115557138605) (lf 139103053766813) (lf 3547567)) (node (lf 1302559) (lf 97926681115943859833552900) (lf 195719848296484) (lf 3473789)) (node (lf 99517413499013) (lf 7449747535) (lf 1958063) (lf 125354929586206))) (node (node (node (lf 112710479126669) (lf 125357748158536) (lf 112710479126669) (lf 112710479126669)) (lf 1532083) (lf 136903762043081) (lf 3227907)) (node (lf 1253511) (lf 35738356146207) (lf 53332690034775) (lf 3342667)) (node (lf 53328528793629) (lf 14430052551) (lf 2040049) (lf 125353990062096)) (node (lf 876589) (lf 1712209) (lf 9445818464107209818288) (lf 16643981347)))) (node (node (node (node (lf 2483134469) (lf 116560312827956) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 114912724066449) (lf 208915598770236)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524816023605) (lf 6241869851) (lf 3522845)) (node (lf 10805780629) (lf 11806208975238779568160) (lf 14967038111) (lf 3490145)) (node (lf 88521357598865) (lf 1679555) (lf 1958123) (lf 15771828248))) (node (node (node (lf 1122439) (lf 12885778496) (lf 1122439) (lf 1122439)) (lf 8781505959783715618958) (lf 14430134419) (lf 140754267521246)) (node (node (lf 46732801155093) (lf 16912449643) (lf 46732801155093) (lf 46732801155093)) (lf 35738221977629) (lf 53332555702301) (lf 3391797)) (node (lf 85837127663781805736280084) (lf 1597507) (lf 141302345474209) (lf 3309943)) (node (lf 8265006124671624773776) (lf 14832771277) (lf 130307497500845) (lf 15771861020))) (node (node (node (lf 92919001325701) (lf 1925187) (lf 92919001325701) (lf 92919001325701)) (lf 97318390276241) (lf 188022797295686) (lf 141304224751841)) (node (lf 117108525670533) (lf 139101174472877) (lf 139103322218701) (lf 3227975)) (node (lf 10551960982613844549658) (lf 117111478853765) (lf 15906676901) (lf 83572547584016)) (node (lf 1026919682631049348) (lf 7449862223) (lf 1657386792662171696) (lf 136350046027806))) (node (node (node (lf 918828892453707908) (lf 136352864600136) (lf 918828892453707908) (lf 918828892453707908)) (lf 33538930286613) (lf 136904298930389) (lf 3350935)) (node (lf 14429708435) (lf 12953575611) (lf 53332689936415) (lf 3424597)) (node (lf 35736342749201) (lf 14430036103) (lf 2039977) (lf 136349106503696)) (node (lf 1532077) (lf 53331750412305) (lf 1859795) (lf 1376323)))) (node (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 3288719375) (lf 132506252353737) (lf 141304224768221)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 16846151899) (lf 3309861)) (node (lf 972865490711117960) (lf 106115691421873) (lf 53332690051153) (lf 3424613)) (node (lf 106113677893785) (lf 1794255) (lf 68727060930661) (lf 86871887822876))) (node (node (node (lf 1630343) (lf 138551351017536) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 186923151433796) (lf 137454927200446)) (node (node (lf 99516071190675) (lf 138555109113976) (lf 99516071190675) (lf 99516071190675)) (lf 68723570810925) (lf 105180088500219139439820828) (lf 3326265)) (node (lf 121506840682645) (lf 1630403) (lf 9445746397716005126304) (lf 3473785)) (node (lf 55528894341157) (lf 15906480325) (lf 9298240007368015970476) (lf 11275583518))) (node (node (node (lf 110512261177481) (lf 16107724912) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 999917878962176198) (lf 141304224555201)) (node (lf 7822122132367603810436) (lf 139100905971869) (lf 121510330736797) (lf 3424585)) (node (lf 14966595743) (lf 125908377182341) (lf 1958087) (lf 98965710602256)) (node (lf 1384615) (lf 14027448463) (lf 1657386792527724592) (lf 12885426211))) (node (node (node (lf 96217938927759) (lf 125358553464916) (lf 96217938927759) (lf 96217938927759)) (lf 1387141674337476628) (lf 136903762026649) (lf 3547567)) (node (lf 1761439) (lf 106115691307167) (lf 123710025195735) (lf 3359063)) (node (lf 35736342732825) (lf 44535120453641) (lf 16175112361) (lf 10200834072)) (node (lf 128655344124076) (lf 62128917192777) (lf 991319) (lf 14362673238))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eea1c5c38b084d 0xab415b862b09c2 0x1a3439e87129183 0x73c16d828e9187) (w 0x1d3430a48c581aa 0xc040ff48c78cf6 0x1d2c38e42f785ee 0x1a0437f84568e3b)) (q (w 0x115a340c1130d12 0x2dc13f48c989ea 0x233616882889197 0x1bfa467c51308bd) (w 0x1d2c3a448d18eaa 0x185446ac71111a7 0x23662f9863691af 0x11342d6802d06c1))) (q (q (w 0x10c430586250896 0x4ec04e812e91b7 0x53415481328277 0x17cc22648dd828a) (w 0x1892470c62511bf 0x3a400748e38c12 0xd5c22748e581c6 0x2bc13f48e781b6)) (q (w 0x238a475c2b711d3 0xbfc0ff48ed8c82 0x121443642f585ea 0x120c43b42ff890e) (w 0x18a217fc2ff1142 0x1132477c6090c8e 0x1d2c36348f181a6 0x1934320883e91e7)))) (q (q (q (w 0x1b9e3a386e691eb 0x23ba47bc6090c51 0x1d5438748f985a6 0x1ae639e86b88e1f) (w 0x23ee33c87110a51 0x1b2c33e87170a55 0x22fc323883c91fb 0x1d2c37a48f591ea)) (q (w 0x1bfa480c71111ff 0x1c4429646ff8e1e 0x1c5a387c6f50cf2 0x240e36587178e32) (w 0x1ada47ec8fd0631 0x23ec37a490591e6 0x1e2c2bc878091f7 0x242639e86f6920f))) (q (q (w 0x189a485c3510895 0x191447b490d8c12 0x244612a81fe921f 0x1a52489c35108a5) (w 0x1c34376467d8cfa 0x1a560f983930d56 0xa3a48ac371001d 0xb4c3144917838e)) (q (w 0x246e18183329233 0x1ab60f986770d59 0x113248ec2df0c51 0x9a4144491f89c2) (w 0x248e10581fe9243 0x3a492c74b0d6d 0x16bc316486390c6 0x1c6435d492789c6))))) (q (q (q (q (w 0x1be2495c6fb1253 0x110c496c7210e5e 0x314229492f8a9e 0xa22498c35109be) (w 0xc1c0ff493385be 0x19e437a8442926b 0x24e63878446926f 0x245237dc7190df5)) (q (w 0x6b44184915867e 0x1cf439d493b9116 0x128a49ec6c90e77 0x1aac0f9493f8c16) (w 0x2506269890e8d57 0x4b621c812d0945 0x47a21cc25f0665 0x3a4a1c19f0196))) (q (q (w 0x3c407387c58f8a 0x23943e5494581da 0x24ca472c9451096 0xb6419a493384d2) (w 0x1ae43a64945833e 0x18644a3c27f0d73 0x2bc25c82c11293 0x253639e874c9297)) (q (w 0xa0c35cc6b90c31 0x25462cf861c929f 0x244a4a9c4b90c31 0x1ca42ef491389be) (w 0x23ce479874892ab 0x1df24abc0c9023d 0x1294225495982f6 0x257639e86de92b7)))) (q (q (q (w 0x14ac1c2895f8e26 0x258e304863692c3 0x259616582dd03fd 0x235430c49678512) (w 0x185a4b5c52d12d3 0xa2a3a4c6790e92 0x1d2c36e496d84d2 0x240421f474b8dea)) (q (w 0x128a4b8c52d12df 0x7fa4b9c12b099e 0x19d2166c2cd05c2 0x1bd421f46758cee) (w 0x9bc2fe46778cf2 0x25de06a893292eb 0x11024bcc60b0bf9 0x14b24bdc4b30172))) (q (q (w 0xbcc197497d91aa 0x149c481831692ff 0x20d41a4882c9207 0x240648085269303) (w 0x9fc482c905062d 0x261605b84409307 0x149a4c3c3ff0a59 0x262e15c898992d2)) (q (w 0x185a4c6c61103fd 0xae418e898f91e6 0x1b8e38c86e29323 0xbd2349c67f0d25) (w 0x64c19a833305aa 0x264e202852a85eb 0x10fa4cac0850129 0x2c43d249978692)))))) (q (q (q (q (q (w 0x266e484874c9333 0x18624cec615088e 0x232a33dc67b0e9a 0x110235cc2b90d72) (w 0x18644cfc7510df6 0x2dc25882b91343 0x19c433780009347 0x19c615686188cdf)) (q (w 0x21be437859f10e9 0x1fca4d2c2b91291 0x9a414349a79242 0x26ae13488209353) (w 0x1fcc05b82951349 0x26b60948148934b 0x26a233fc67f0d79 0x257c29646bd83a2))) (q (q (w 0x26c61ff8808935f 0x11024d2c9a50fe9 0x1c4437ac6790dea 0xe024dac52d1367) (w 0x1a9c0f949b787fe 0x12c41ff89b48d4f 0xbac31f49b9831a 0x231e46386f69377)) (q (w 0x12c44cfc99f0c29 0x1ba63748392937b 0x7fa4dfc2c303fd 0x1872164c2db0592) (w 0x1cbc39648f391e6 0x177c4e0c7150e5b 0x6f44b649c38a5a 0x271e1a48380938b)))) (q (q (q (w 0x272632086491179 0x183c288812b0945 0x27361a484429397 0x18a4e7c02b0511) (w 0x84414449d18042 0x275605b828093a7 0x1a3c370c72f0dc1 0x266605b899893af)) (q (w 0x1d724ecc9d70229 0xd1422149db808e 0x6340c087a693bb 0x278647f868a93bf) (w 0x19a400049e38886 0x12cc22046698cd6 0x279625985268cd7 0x26324f3c2fd0c71))) (q (q (w 0x2784087498d8b36 0x278422049e98882 0x27ae338828893c3 0x1bda4eac1bb13a9) (w 0x1cf4346467b8cf6 0x43c37bc6c90d1b 0x18e24f7c31b13db 0xbac48249f18c12)) (q (w 0x19643fa49059196 0x19e435b827e93e7 0x1ade13489668cf3 0x18fa4b3c3ff12d5) (w 0xae430b496b861e 0x27de093814693eb 0x24a6348892904fd 0x1bfc29549f9821e))))) (q (q (q (q (w 0x275c089445788ae 0x27ee054810e8dff 0x11424fec35f08a5 0xaf430e49ff814a) (w 0x1aec13f4a018b3e 0x2816028808e9407 0x25404683bb084d 0x12cc387897a940f)) (q (w 0xb0405c89488e1f 0x28260bd89889293 0x2622505c0a50881 0x1852506c2c102de) (w 0xafc30b4a0f8b3e 0x1b9c38542bf8b4e 0xb9227ec4fd0726 0x90c18c42e58552))) (q (q (w 0x1f542cf87ce8dcf 0x26fe16789be8e17 0x114a508c21105cd 0xae418e4a13868a) (w 0x285e4f6831c942b 0x286615e817f0639 0x10fa4a4c4bd1291 0x231e2cf8349118e)) (q (w 0x12f42cf83491339 0x167c30b499d8162 0x1cf438f854a9437 0x287e30b874d143b) (w 0x2e4510c4bd1341 0x212512c2c11447 0x93c4df4a27845a 0x1102514c333065e)))) (q (q (q (w 0x16d417b4a2b897a 0x18241698627065e 0xcd412c82f6945b 0x82c1434a2f865e) (w 0x28c610786270bea 0x1a52519c4030709 0x181a091c123024a 0x28d6331812588ee)) (q (w 0x28de00280030205 0x99a51cc5cf03fd 0xccc197822b041a 0x110c3a583869477) (w 0x185c4a6871e8e97 0x140c22f494d8aa2 0x4cc16a814a947b 0x26a2039c1f700e6))) (q (q (w 0x28fe13489cf939e 0x290621a84ff08bd 0x18ea521c0f910c5 0x26fa522c2fd0a0a) (w 0x7fa523c2d31172 0x18ea524c2c505aa 0x27840864a4b8a16 0x29364c0844293c3)) (q (w 0xa1a527c0b11441 0x29460fb826b03aa 0x294e1c289d70219 0x26a404d802b10c5) (w 0x53252ac2690512 0x1cf43954a578426 0x47c010828a94b3 0xbe45244a5b819e))))))) (q (q (q (q (q (q (w 0x25fa52ec333066a 0x96c12881ff1492 0x266c30d497f94ba 0x1c7e39e871e9337) (w 0x150239ec92d0a95 0x255a496c40d0a06 0x15841494a5f80b2 0x298e17e863914c3)) (q (w 0x25361a4859f1299 0x2842390c72f0e41 0x1cbe1458289054a 0xcca36fca590dbd) (w 0x96c0ff4225844a 0xcbc19a82f305f2 0x29660f182929423 0xa4a532c1290555))) (q (q (w 0x841474a6785fa 0x194c5224a69803e 0x248e1138922948b 0xcd4144828f04d6) (w 0x29b6069844e94d7 0xe1a537c5f9050d 0x10bc5364a718806 0x29d6115863894e7)) (q (w 0x150a53bc2f70666 0x19d40004a798772 0x29ee12889be8ceb 0x89617c82250525) (w 0x26fa53ec5ff1121 0x29fe19a833305f2 0x24d2540c5c70c71 0x74c1454935861a)))) (q (q (q (w 0x2a1611782929507 0x2a1e304830d0c72 0x18fa4e9c9d30515 0x14dc08f4a898b86) (w 0x1b3636786cc9517 0x992546c4030bbd 0x2a1c4b2420b8416 0x263431c4a8f84d2)) (q (w 0x2a4e33186069523 0x113254ac03d0525 0x8ac4c64a9789a6 0xb5c16381fe9533) (w 0x2a7605c8a2a9537 0x2a7e54d822b13e1 0xc62550c5f50c71 0x1a6a551c59f11e6))) (q (q (w 0x24f418d469b8d9e 0x18ec2e5898c954b 0xbac31d4aa78c7a 0x29fc53d8a109553) (w 0x7fc184863a9423 0x16543134a7b931a 0xcbc1448a6b0bea 0xd244564a6b85a6)) (q (w 0x84c0ea4a7f90f2 0xec5134aab804e 0xde619f83788077 0x16f21b0c33d06c1) (w 0x16542df45bd8b2a 0x16ee2ca85ba8b7f 0x29ca2e0c5950b81 0x32c4664a2788ce))))) (q (q (q (q (w 0xd3e19c834e919b 0x70a1b4c33b06d1 0x164c2e241c38376 0x7160dd81c48b8b) (w 0x236a518c2dd1461 0x12e450648db8746 0x1ce1cc8072941b 0x2192c325153d)) (q (w 0x19b400046738ce6 0x19b635181f28003 0x7ca351c6a503e5 0x1b941c941f38d52) (w 0x1aa637583928d4b 0xe4a372c6ed0725 0x1cdc30043938dde 0x1a663aa86988c03))) (q (q (w 0x1a5a348c7190d21 0x1b3c34346978d9e 0x19b63a2866c8d0f 0x2352c7450d49) (w 0x1d1c35140018e8e 0x1a7639a869c8d47 0x1b5a367c7350da5 0x1c940f946d38e6a)) (q (w 0x1aa639286a883e7 0x1c1a36bc70d0db1 0x1c3433946d98e1a 0x1b9638686e48ce7) (w 0x1a82342c6c50d09 0x1b1435a46a18d8a 0x1afe36286be8d6b 0x3a362c85b001d)))) (q (q (q (w 0xd04007439d873a 0xcf619e800e8683 0x3a375c7e1001d 0xcdc00746ed90b2) (w 0xcfe19f800e866f 0x3a1a1c343001d 0xe8c0074397872e 0x1bbe3fc800e8747)) (q (w 0x3a383c853001d 0x211c007470d9086 0x1c96415800e8e33 0x3a39ac867001d) (w 0x212c007473790be 0x1d1e3c4800e8e8b 0x3a3aac84f001d 0x1d9400747899026))) (q (q (w 0x3e3d4800e8ecb 0xe9a006c00d074d 0x2c1d34007800e 0xe9e1cc88da8017) (w 0xc92039c00500e5 0x191c5164325863e 0x10cc1ab83408f53 0x1f86269844d08a6)) (q (w 0xa2c4e9802103a9 0x2c00688628ff3 0x218a409c8b5000e 0x18a2415c0ef01ca) (w 0x211e2de8843842e 0x114c425c3bf0be6 0x213e26988e1089a 0x2a32429c93d062d)))))) (q (q (q (q (q (w 0xa2a42cc2430b3e 0x217e134885b8396 0xefc423c8470c49 0x238c30488678896) (w 0x234c50d48db89a6 0x1bba539c729145b 0x2632546c0ef01ca 0x83454c4a9f83b6)) (q (w 0xccc197863b0c7a 0xcca556c5170606 0x2a6c19283018602 0x2ac62ce88c0955f) (w 0x28bc54d824f0601 0x2abe557832e8603 0xa1a559c18d130d 0x2946528826b0056))) (q (q (w 0xcbc518822703fe 0x532518ca6b066a 0x1532535c28f1556 0x2c42234ab58e3a) (w 0x2ade1ff8386888f 0x2ae625980b11271 0xe1a4ecc9d9070d 0x6f42a749af935e)) (q (w 0x2af623286069577 0x28c255fc6090c75 0x8540ea4a3185a6 0x17d414382890056) (w 0xa22560c62d0c52 0x7fa135c26b14a2 0xe4a12cc259049e 0x1752528c3f507fa)))) (q (q (q (w 0x13c42934ac38b42 0x16442c985d6958b 0x143c21a8972958f 0x2c4220450f8c16) (w 0x129c21f49738966 0x2b2e2538ac49593 0x16f2566c0ab021d 0x26cc2934acf8782)) (q (w 0x2b4628688129367 0x191c28b8303157d 0xdb61b6838c95a7 0x233a56ac3c10c51) (w 0x13744854ad786d6 0x2b6636f83869217 0x1c005800d0e49 0x2b6e3238abe8e4b))) (q (q (w 0x1fa256ec3fd0a59 0x1f0a56fc1bb0a9a 0x167c2a54ae181fe 0xce4428886515c7) (w 0x2196258852c90a3 0x2b962c88617116d 0x2ad2573c2fd0655 0xbf431f4ae98b3e)) (q (w 0x2bb6231844c95d7 0xffc4e14aef81b2 0x3dc07e886295e3 0x290e0808a4295e7) (w 0x243257ac339087d 0x16c417b4af78c8e 0x2bee1878abe95f3 0x101e20386a50de1))))) (q (q (q (q (w 0x258a378c36f08bd 0x190c55f4afd8c86 0xcb41678aa695ff 0x1cd2580c65105fa) (w 0x1852581c10101f2 0x81430e4b058b22 0x2c261588618960f 0x1f0a2d4c5a90c29)) (q (w 0xb4c4904b0b8a2e 0x2c3e3498742961b 0x26a2588c2d31219 0xbf41964b1385a6) (w 0x2ac05384c2962b 0x1ba4354866f0e0a 0x2bb62178aec814f 0x2c5e14685f50c51))) (q (q (w 0x87e10e821f02b1 0x181258cc3b30a95 0x2c760898b1b961e 0x114258fc5c70c79) (w 0x81430b4b21885e 0x10bc57745ab8b56 0x2c8e1f8838495df 0xc5a592c02f0679)) (q (w 0xe1a593c2b105da 0x2c3834b298802 0x2c1a595c007001a 0x171c3334b07840e) (w 0x1cd2596c63b0c7e 0x1b8c3a04b2f81b6 0x10bc06c84509663 0x24f649e86049667)))) (q (q (q (w 0x20e43924b35863a 0x2cde0de85508e4b 0x152a59cc2ef0635 0xef42744b3b8b22) (w 0x17244b14b3d889e 0xb742d8890c967f 0x2d0e32188f69683 0x18fa5a2c00d067d)) (q (w 0x96c5534b478522 0x2c0632882fd1602 0x34003800b0e89 0x2140484b499122) (w 0x14ac4af83869697 0x1b0e36182f092bf 0x204c20a83510719 0x2b5c22f850d006e))) (q (q (w 0x18ea5a6c371085e 0x18243218b41126a 0x1a343648316969f 0x1bde37b811496a3) (w 0x2d4e27184cf1025 0x2d5632882f7154d 0x1b8634786e1070d 0x96c12882f71521)) (q (w 0xd2c1c14a918ca2 0xb4406c892096af 0x2d6e46c845e96b3 0x1bc6231842f0de1) (w 0x113422783bd06c1 0x258c1198a7a96bb 0x75253dcb41157e 0x26a25afc9a9147e)))))))) (q (q (q (q (q (q (q (w 0xd825b0c1bd055a 0x263c18b4b63800e 0x2d9605889b2931f 0x1f2258bc2df162d) (w 0x145c3e34b678a2e 0x2dae320890c96d3 0x19da5b6c641157d 0x2dbe3048629094a)) (q (w 0x18fa5b8c59f0bbd 0x12c42934b7387c6 0x96c12881fe96eb 0x96e5a082f684a3) (w 0x14aa5a0c2510659 0x19da5bbc1151186 0xdc45a24b798962 0x31c19f4b4586d6))) (q (q (w 0x239e21788e696f7 0xaec2d388f30639 0xdac28a845e91e7 0xd0c31785fc8a2b) (w 0x113a317c0f908be 0xb7c06f4b7d818e 0x2daa5bfc96d1352 0xdc1c64b8195aa)) (q (w 0xd4c20b838c9707 0x1374471435380aa 0x1fc0494b858b5e 0x2a3c5af425384a6) (w 0x364164828896bf 0x2e2603d808c970f 0x2d7c31382151351 0x2d7e3208609151e)))) (q (q (q (w 0x2ca2135c26b1681 0xf4c2954b29808e 0x2ce25a0c3f10702 0x234c2d44b398476) (w 0x25400e80928b53 0x2e2e11f831c803b 0xa4a5c6c4f70a55 0x143422f4b8f83b2)) (q (w 0x82610481c29723 0x1c4c5c9c73b0c09 0x20344fa87f4972b 0xf8422e8378972f) (w 0x284099445d807e 0x2e6e23986069733 0x1d025cec3ff0a45 0x10042954b9f8e2e))) (q (q (w 0x32c1444ba18316 0x2e9620485409747 0x181a5d3c6570c0d 0x17fc3ff4ba98c96) (w 0x202c5d6c0f31757 0x2ec62ff880a975f 0x18925d9c485174d 0xbf45574bb58b5a)) (q (w 0x2ede2428ba8955f 0x9a45dcca831519 0x2ef601781d49777 0x1fcc13480cb1771) (w 0x288615e8a209773 0x2b662018ad910b1 0x2efe5d68bb71015 0x2a4a39ec73d0885))))) (q (q (q (q (w 0x171c5484bc1890a 0x2f0e5d5880a9523 0x2d6a5e2c3490705 0x181a5adc3d907ba) (w 0x2f264058bc78c9a 0x3445464bcb8fea 0x1fd442c880c979b 0x200c4048bc70c82)) (q (w 0x1c5439685690ade 0x13d420084a50a46 0x181c3fd875d08a6 0x16402880230f7e) (w 0x3cc54680eb0ffe 0x2eb44058059823e 0x2f365df8801179a 0x101430c88d50a51))) (q (q (w 0x1d7440688090582 0x6a432c86610f46 0x2032294c167033e 0x196429487a30972) (w 0x3ac3df4529833e 0x1ffc5e7c4f50cc3 0x2efc40080f317a3 0x2f5615c8a1a97a7)) (q (w 0x234c5ea86411019 0x2f5e1ff852b0e22 0x2f5c324c6491011 0xd5c1af87fb1006) (w 0x20342cf8b9697af 0x234c2b788090c82 0x129440085270e22 0x181c3fa8bd708a6)))) (q (q (q (w 0x200a5cbc80102ce 0x2efc5cb8bd78ad2 0x14a45e98a8d179a 0x2f345df88010c0e) (w 0x45c5e6452997a6 0x190430345298a52 0x2f3632c8606972f 0x1ffa5e9cb971019)) (q (w 0x2f6e27a8bd981e6 0x2f7625c82c11311 0x2bda5efcb9f0a55 0x172c54d832d0bca) (w 0x14a45d745e593e2 0x2f863238aae8a53 0x25ea5f1c64713e1 0x18625f2c71111fe))) (q (q (w 0x2eb45e44be78582 0x26ce25989b29793 0x181a5f4c0511519 0x12c44c446558caa) (w 0x5ec29487fd0572 0x2f243fa8bbf1002 0x1fd414b880b17a6 0x2efc4008bdb1792)) (q (w 0x10142ef45298cc2 0xb5453b8a489793 0x1bbc13688cc94ef 0x250c168803714d2) (w 0x90c20289c2919b 0x10044b849438b3e 0x20242c387fb0692 0x1bba4a1c4b11286)))))) (q (q (q (q (q (w 0xdc3fc805104da 0x25c6065819d023e 0x23343fa818f1285 0x2ebc3f987fd17a6) (w 0x200440189710eba 0x25c629487f3177e 0x25c64b885291771 0x1bba4e1c1d11269)) (q (w 0x47c07180e900a2 0xffc32440e3832e 0x1fec1a4896f0a5a 0x280440641978ffa) (w 0x192638888d30c82 0x2b2c52886bf0539 0x41440287f70a5a 0x2efc40081870966))) (q (q (w 0x161c40486490c06 0x61c2598b9b032e 0x25c43d185691006 0x1ff45df88010a52) (w 0x161c3248808832f 0x10fc1a486070ff6 0x13d4293871111fe 0x61c25981970ffe)) (q (w 0x25c43d185691006 0x65e3fe8bbf1002 0x38c06780bf0ddd 0x1d740cb87bf01d2) (w 0x2032071c5290fe6 0x15ec32a88031286 0xaf430c40e98ffa 0x234c320880d032f)))) (q (q (q (w 0x10140c3852d0e22 0x38c30380e91012 0x20040c387fd0966 0x38e4b887a3177e) (w 0x2eba074c2bd1311 0x1a8452840e381c6 0xd340e1852d1596 0x38c5d68bca853b)) (q (w 0x1fcc4038a8e81c7 0x156c5de434d8a52 0x17ec3138a6d042a 0xd34144828f0bea) (w 0x14a43f980e301a6 0x38c0698920869b 0x2a322bdc5290fe6 0x114c2fd828b005e))) (q (q (w 0x15ec311858791e2 0x1fcc07180d3069a 0x15640ea434d8a52 0x15bc1054623805e) (w 0xa4c0db803b0122 0xf0c0fd87f901d6 0x2eec3978395076e 0x10c40a084e905ce)) (q (w 0x1643118a6d08a6 0x274c14582891002 0x2efc5d780d304d2 0xd3429487f301c6) (w 0x47c01b86ee8077 0x10cc144832714b6 0x75202cc0d30bf6 0xa2c4e985fd0aa6))))) (q (q (q (q (w 0x6de01b811e8283 0x126c06982690281 0x233453683bd09d2 0x1644788bbf069a) (w 0x14a43f980e30076 0x47c193828e8283 0x29b40a08023005e 0x38c069803b00b2)) (q (w 0x1e8a01dc5290fe6 0x5ec0b787f5119a 0x506156898880b3 0x3b43df805917b6) (w 0x14a43f9834d101a 0x202c5d58bbf1002 0x161a01dc03b0c0e 0x1fcc07180d3094a))) (q (q (w 0xec2bd40598a52 0x25f430e403b80b2 0xa2c4e981d480b3 0x82e16c87a281c7) (w 0xec24384711785 0x67c323832e85cf 0x2f0a193c2fd05b2 0x12221a6c47f08ce)) (q (w 0xf0e1a6860301e6 0x2afa243c11b1619 0x23fc388852309da 0x196424387f312f6) (w 0x1ff425983c31016 0xc9c3d182fd069a 0xb9c3fd83ff0076 0x2eaa193cbbf1002)))) (q (q (q (w 0xd245eb434d88ce 0xf0e38888ff087e 0x1ff45e784b10a46 0x2ebc239847f0ffe) (w 0x20041ff8327101a 0xb9c3fd803b177e 0x20242b78bc2864f 0x1efa193c0f3064e)) (q (w 0x28bc181875d02f2 0x121e0b38807065e 0xffc294c56f1011 0x12942a9c3c30a46) (w 0x11fc3fe86090c52 0x1fec01d8bbf1002 0x273c546457b85ce 0x202c14b87f304d2))) (q (q (w 0xc9c3fa857b0b0f 0x192614b89a68af7 0x17541a486770e51 0x20242da83ff1006) (w 0x12942e185e103fe 0x18dc2ce83090622 0x2dac31d87bf0c52 0x1ffc3fe84f50c12)) (q (w 0x13b4403847308fe 0x202c08d86488613 0x2efc400857b0612 0x1fd417387fb0076) (w 0x161c3fa411b864e 0x61c3874309864e 0x110c13c854e8af7 0xc222c3c8ff0e3a))))))) (q (q (q (q (q (q (w 0x14aa08dc11b0c82 0x18e2184c17b09ea 0x15a424446498b9e 0xb9c22a803b0876) (w 0x161c3f94655977e 0x265c25987a305be 0x23fc32a88030692 0x200417387fb0236)) (q (w 0xc24330411b977e 0x1fec1ff811b0e22 0x200419387f505ce 0x10ec2448529177e) (w 0x1154173803b177e 0x1ff423f8bb08237 0x46e5ec803b0236 0x2ebc01d847317a1))) (q (q (w 0x154a193cbbf1002 0xec23f87fd0962 0x1fec08d880d175e 0xc9c5df880105ce) (w 0x46e1868a588077 0x1ff43d182e7970e 0x201c29384b10972 0xa543f98269031a)) (q (w 0xc9e388803b0f02 0x1efa294c2331509 0x201c173455381f6 0x1e0414a87f304d2) (w 0xb9e25c87a30076 0xa543f9826913d5 0x195601d87810b0f 0x195406c81970f45)))) (q (q (q (w 0xec3c082950fe6 0x65e173832711a6 0x226044808d0eb9 0x12c419388d30b0d) (w 0xec3c081970ffa 0x12c419388ff1416 0x1bba0cbc1970ffa 0x6d404442e78186)) (q (w 0xc2c11882270632 0x194020831305d6 0x1904547408994b2 0x20341348289100e) (w 0x202c14a87f3032e 0x8c601d87810536 0xc9e06d80c70ddd 0x1a5c08680890271))) (q (q (w 0x149c38d86cd0d26 0x1e8c15689650966 0x14744038977147e 0x65c4068269031a) (w 0x8c419387fd014a 0xec3c082950fe6 0x30c4d987a28113 0xc9c3fe80890dde)) (q (w 0x1fcc0c68231014a 0x22601d8781052a 0x2d7a2c3c2691529 0x201c4e14655900e) (w 0x10ec5bf85870caa 0x65c40682950fe6 0xec3c0829b1016 0x22604480090006))))) (q (q (q (q (w 0x18243208a8f0c51 0x202c0cb880d100e 0x1e0414a87f30536 0x11245cb46618076) (w 0x2243fe82310cc2 0xa6c4058197101a 0x6ca044c03b0f02 0xb6419280770122)) (q (w 0x12641c588ef05ae 0x146c01c80370732 0x57c22d8103146e 0x83c12c82668073) (w 0x201c5f1832d0456 0x65e12d85e480ef 0x1d72115c349088d 0x2d643f942318346))) (q (q (w 0x96e01d87810532 0x1cb42ef82391629 0x167c1ff852b0e2a 0x202c243856f1012) (w 0x1fd425c87a304b6 0xe2e25887fd0112 0x78c2e78aa114cd 0xb5452482f7088f)) (q (w 0x12e43d188070716 0x11ec3fd80890fea 0x96c405864d0c0e 0x12c425c87fd0f46) (w 0x2bc21c5c0890fea 0x2924243832d0472 0x15bc404859f088e 0x1fec326880705fa)))) (q (q (q (w 0xe2c2ba80890fea 0x3e44e786ee8893 0xf416885ff0ffe 0xa643f9826914ce) (w 0xec3c084491016 0x9aa224c0890fea 0x2243fa82fd100e 0x167c46b426b8a8e)) (q (w 0x9ac50788088cc3 0x604293871111a6 0xec3c084490f46 0x1984404426b8716) (w 0x19c413546a18ca2 0x149c350871111a6 0x1e0422487a30302 0x2243fa838b0076))) (q (q (w 0x9ac5f387f284d7 0x604293871111a6 0x1e041c584490f46 0x96417a426b8076) (w 0x1efc3ae87a3058a 0x5d40c58181090e 0xbd601d8781100e 0x1e8a135c26b17ad)) (q (w 0x12c425c87fd04b6 0xe2e0f189be84b7 0x1fcc40383271242 0xf401d87810532) (w 0x2d92224c0890fea 0x96c01d87810302 0xb9a12dc0890fea 0x1e8c1688921139e)))))) (q (q (q (q (q (w 0xf422487fd04b6 0xa643f9826914ce 0xec3c0826b1016 0x23ba12dc0890fea) (w 0xe2135c2d909c2 0x17942e88a8704e2 0xbdc1998be3157e 0x201c16b8a9b064a)) (q (w 0xe63238bcd0076 0xcb42e182390bad 0x202417e864717c6 0x2be42f243258b3a) (w 0x149c38a872d064a 0xe45b588ef094a 0x191c17a851d100e 0x2243fa825b101a))) (q (q (w 0x4fc24c81308073 0x1dc0af82ab0136 0x2c3457b8abf0bca 0x23e417e8269155e) (w 0x202c14c87f305a6 0x203432386090072 0xec3c0880704b6 0x1bba01cc0890fea)) (q (w 0x1de149809b007a 0x1ba2044c20f0659 0x15bc40541318d3a 0x1e043fa829b027f) (w 0x2944dc425b8076 0x2a3c35e8b5e85eb 0x201c4e982f5101a 0x1ff412d880904d2)))) (q (q (q (w 0x1ffc23787fb157a 0x1fcc303803909ea 0x1fd414d880b052a 0x2632192c03b0f02) (w 0x24d431e863b0a52 0xc3c530863c8893 0x201c22483250f7e 0x1fcc134803909da)) (q (w 0xec3c087f5052a 0x121e2ba87fa864b 0x274c19387fd05ea 0x1904406825b1012) (w 0xc3c2c38269064a 0xa6c40582950fe6 0xbd601d87810fea 0x13b44c685610c7d))) (q (q (w 0xc3c13482930072 0x1e043fa82950fe6 0xa4c0f182f50076 0xa543f98269061e) (w 0xbd601d87810fea 0x63425883c3130d 0x1904406825b1012 0x202c2ba87fb064a)) (q (w 0xec3c087f50536 0xa2c4e9862284b7 0x11942178327089e 0xa6c405825b0ffa) (w 0x1fd414a87f304d2 0x13d43ff803b0f02 0x40401c82f50f7e 0xbd43df84f50ffe))))) (q (q (q (q (w 0x41c49c425b8072 0x193431d4107935e 0x17d42b08a6685eb 0xbf4326863b0c7a) (w 0xe612d803909da 0x96c53388070715 0x202c14c87f304d2 0xc9601d87810072)) (q (w 0x9a44e780771241 0x1fcc17e8325064f 0x96c01c880b0532 0x111a01cc03b0f02) (w 0xbe401c88010ca6 0x112a12dc807137e 0x29c2192c47506aa 0xbf4193438b808e))) (q (q (w 0xd243a5425b84b6 0x248a1e1c5691006 0x18b22e8c9a905e6 0x9d430b45e589a6) (w 0x1bec39087510aa2 0x2a4c40046718df2 0x1fcc14c880b0072 0x1a8601d878104b6)) (q (w 0x96c3f98299027d 0x110a35fc03b0f02 0x2dc1a4859f0ce2 0x4943fe84810ff6) (w 0x198c35086bf1012 0xa6440580391002 0xec3c0825b0fe6 0x1fcc14c880b17ae)))) (q (q (q (w 0x19c601d878104b6 0xf0a180c1af0601 0xc043ae80470806 0x120435f87fb1012) (w 0x2dc338880d174e 0x202c33181250ffa 0x201c12d87f30532 0xe4400803b0f02)) (q (w 0xc0616d86bc84b7 0x6f440689651351 0x201c2a5854f0b3e 0x1c840fa856f1012) (w 0x274c05284430df2 0x12043fd834904d2 0x1fcc30385691006 0x200409287fd052a))) (q (q (w 0x1fd414d880b0072 0x24d401d878104b6 0x28fc03b43c3900e 0x78c40389650d6e) (w 0x1fcc13483c30526 0x1e0412d87f5052a 0xc9c3f940778076 0x1e0412d87f5052a)) (q (w 0x266c51543278076 0xb243d180b1097a 0x20342cf8327055a 0xf0c14981e300ee) (w 0x15bc2b488091006 0x200440381250ffa 0xa543f982690072 0x96c3fa829b1016))))))))) (q (q (q (q (q (q (q (q (w 0x202c325803b0f02 0x200412d87f50536 0xe601d87810072 0x51201dc0d505cd) (w 0x187203bc15f02c6 0x12d42d2898711aa 0xaec583831c82c7 0xb9e24a844084b7)) (q (w 0xc9e225802d0899 0x2bd21e1c05712ad 0x2bc08744818962 0x1a86495827e8ce3) (w 0x14e235bc1791325 0x114a35fc41f08d2 0x26da387c0d706ae 0x14fa397c3390676))) (q (q (w 0x171c31b474b884a 0x233603888dc8ff3 0x1ce246ac5090c79 0x2e413f48d78cee) (w 0x248e16c862c91e3 0x1812495c5cd0ac9 0xd5422749399662 0x255e270862a9287)) (q (w 0x16d430482d70c4d 0x11341de844e92df 0x25de59e844c92e3 0x1fda4bec373119d) (w 0xfc22f49938aee 0x269e1df85bc9337 0x110a4d7c1950a79 0x44a4d9c339016e)))) (q (q (q (w 0x29413f49b7808e 0x270e15b827e9373 0x242a397c9390e5d 0x247a4f5c42f08c6) (w 0x28062178467019a 0x255a515c5c90c79 0x26cc4224a5b8b3a 0xce44f1810e94c3)) (q (w 0x2a1e1aa8452950b 0x1132550c5050a71 0x89c2f74aaf8866 0x2bd610c85be95e3) (w 0x24fa4a1c4331285 0x197c48c4af789fe 0x2c1e350844295f3 0x2cf61ed83dd0c79))) (q (q (w 0x112c5afc5f30c49 0x17725b2c3b50772 0x16fa5bfc2430806 0x11bc30345bf842e) (w 0x2ee615c827c975f 0x107620e806f012d 0xc5a53dc64314f5 0x13d42934bbb830e)) (q (w 0x2efe3978840977b 0xe0a5e5c6091489 0xce619c833b1272 0xc7219dc0c11285) (w 0x190c31249398d9a 0x21822d6c6090b5a 0x181a4a1c9930bfe 0x3cc424499388fe))))) (q (q (q (q (w 0x134c22549439286 0x134c32288e2979b 0x2f46069828a979f 0x24325e9c7390c09) (w 0x141431b40898112 0x2cfe2848b3e97b7 0x1fda5f3c1cd12d9 0x15e45df4beb8ae6)) (q (w 0x2914408884d0532 0x77c14985f504d2 0xbf45f5885d0fee 0x17fc42489430f0e) (w 0x118447f8a60977f 0x1cbc302884d0e72 0x20a414d85ff1092 0x29864a18787177e))) (q (q (w 0x298653085791081 0x11c0f682570ec5 0x15e442083390082 0x9a41498935038e) (w 0x215c0ef8a611022 0x1e1c5df88290536 0x217219cc7f71286 0xc5a19cc33917d6)) (q (w 0x3438c47638572 0x2046441800b000e 0x2f605e80c90e31 0x2402488c2491221) (w 0x2986259897b02de 0x2efe1d984950725 0x2dc3d3891d101d 0x364145491d8162)))) (q (q (q (w 0x6344ac4beb84d2 0x194c0cd8aac92b3 0x2b405d8674955b 0x2fbe14b860497db) (w 0x1c005800d0e8d 0x10d457b4bf18f2e 0x19145254af7898e 0x104c0054bf38be6)) (q (w 0x24d44f84bf58812 0x85c15281fe97ef 0x19c2152c6290c4a 0x7c0f64bf982d2) (w 0x10d45c84bfb8056 0x10040bc852a9723 0x2ffe2db855c97fb 0x29dc112c5f50449))) (q (q (w 0xbf4329832f1492 0x2ee60dd8bb894ef 0x1f9a600c5770fb5 0x12e40744c0381e6) (w 0x30160ef829281d3 0x43a603c0cf1505 0x8345fd4b5196a2 0x7a449a82929813)) (q (w 0x302e17c8b8e83d3 0x1dfa606c1df0fb5 0x36c42d4c0f81e6 0x40407c86ea90b7) (w 0xa2c4e981e88dd7 0x1f9a0f4c2690fd6 0x30043f786eb0bfe 0x239e23188e68dd7)))))) (q (q (q (q (q (w 0x1bac06d81e90fb5 0x15e43ed41e98fca 0x1fbc2ff8c028dd7 0xd242a74c039802) (w 0x15b43f44c118376 0x1ce438e8c111827 0x300c3bf829b0c0a 0x30043f786eb0fc6)) (q (w 0x299a0f4c7db03d2 0x9a40f487df181a 0x30042ff87ee83d3 0x77405081028dd7) (w 0x1f8e0b6831683bb 0x27c2606c5fb0515 0xab43154c118b8e 0x2cd4252859d182b))) (q (q (w 0x10140c7852d0bbe 0x11ac5d44c178486 0x306e200852c9833 0x1fa63f4859f15bd) (w 0x2ef221cc2fd0871 0xa5c5dc4bbd82ea 0xa4a5dcc1e90fba 0x8642de4c1d84de)) (q (w 0x12bc56e4c1f878a 0x308e26d86289843 0x2a6a612c5f308a1 0xf6c2a14c278b96) (w 0x29961378a649853 0x30ae27683ef0a55 0x16f2616c26f1221 0x2942274c2f841e)))) (q (q (q (w 0x30ce3208b9a9863 0x181261ac5b10c59 0x1fbc0f487dd0532 0x249439c8c379802) (w 0x1fbc0dd82990502 0x303c0f487dd1802 0x303a61cc6eb0fce 0x303e37587e70532)) (q (w 0x7a43ee8c010fde 0x1f6c2a78c129877 0xd1461b87390e3a 0x1e843f284e11642) (w 0x300c3bf80af016e 0x1f9c0dd8c39014a 0x1fc40f487dd0dd6 0x30de4928bd29827))) (q (q (w 0x30e660087ef1876 0x77c1968c2d0525 0x1f7c15682fd0fb6 0x1fac61c8bb904fa) (w 0x304c0f487dd0376 0x1fae60087ef1876 0x304e60086050fdd 0x190c3ef8bb90fe1)) (q (w 0x304c3a1867f0ca2 0x1f7e3f58c010fde 0x1c743f8856d0fd1 0x1fb43ed8c130e72) (w 0x16742aa8ade8fb7 0x13843048b2112ae 0xab439c871d0fb6 0x27543f280a504fa))))) (q (q (q (q (w 0x2bc3d086eb0fce 0x304c3a1867f0502 0x1f7c0f487dd0376 0x6ec601877e8377) (w 0x1f7460087ef181e 0x250c3c341bb83d2 0x15561e28af483d3 0x25ba375c9b303d1)) (q (w 0x190c608477f8c8e 0xcee23e833a8f0f 0x2efa3d0c3b716c9 0x132c1d347db8b22) (w 0x1f7623a87e0874f 0x2e0225dc4bb0b51 0x5dc59c45a98c12 0x1f8632288da8fbf))) (q (q (w 0x28423f2c4631699 0x2a140f447e78ca2 0x1fae0cf8a768fd3 0x23ca3f6c1811571) (w 0x19440cb47ef8482 0x1fc63208b6e832f 0x10ae21683950855 0x111a216c6410b51)) (q (w 0x71c5894447861a 0x129c25783928b53 0x23ce60f814c91b7 0x70414049438c5a) (w 0x25be32289628383 0x236a3a5c64f0e95 0x6ec4cb844317da 0x14fc20f848c9367)))) (q (q (q (w 0x15641b049d58a7a 0x167c02c4559805e 0x229c5954a1187fe 0x29de30485fc914f) (w 0x167c4c38ab50e21 0x2ad606d8b7a950b 0x47a256c4ad087d 0x216a55cc479035a)) (q (w 0x173c31f485b84d2 0x2bd62ff88a095bf 0x1e7a595c5ff1115 0x1d620c2c75b030a) (w 0x6160c2816f02f2 0x1d662b285971471 0x2c003800d0ec9 0x30a429e4a398ee6))) (q (q (w 0x2d361818a4a9673 0x2e2a5b2c1df14cd 0xdbc5204b6f8312 0x2dee3228afa9483) (w 0x149a5c0c1730225 0x48a5c5c52b0756 0x6ec33441238376 0x60dd80008cd3)) (q (w 0x19ba33ac1bb0ce9 0x6ec339466f8376 0x1aae0dd86aa8ce7 0x1a9a356c1bb0d59) (w 0x6ec33646a78376 0x1a8e0dd86a28cdb 0x1a520f9c1bb03e5 0x6ec05346958376))))))) (q (q (q (q (q (q (w 0x6ee24c851a814f 0x1bba5dcc3f10d29 0x119c44a4bbf818a 0x11fc3c74bed8f36) (w 0x20aa5f6cbed08ca 0x1aa43824c0180ae 0x101c11f86949807 0xa5405b8982847f)) (q (w 0x30462358ba6981f 0x20aa609c3ff0bb9 0x2c3aa43c38786 0x1d5644e800d000e) (w 0xe02614c6750725 0xcc2616c3f106ca 0x309c5f14c398346 0x30ee1db838c984f))) (q (q (w 0xd444b88327003e 0x30fe2fa8624987b 0x310610c82170299 0x12fe3528701097d) (w 0x310e0fa81fb05c5 0x23c2622c9350c7d 0x11f422948f1856e 0x1142623c35701a2)) (q (w 0x15dc4034c4981b6 0x7ae0f588069897 0xa242fe809f0d89 0x27e2cc859b139e) (w 0x1b162ca859b0c4d 0x1a52626c09b023d 0x193431c45a78b4e 0x2ae60688ab8989f)))) (q (q (q (w 0x22e452386470d89 0x34408f46c583fa 0x166c21785fc948f 0xa4a628c2690b32) (w 0x9743b949ab9356 0x314e1c28807008e 0x279e2cd859713cd 0x314e439840318a5)) (q (w 0x201c0ef82991355 0x15e46298a389357 0xe941d0839b04ba 0x165c2b28363100e) (w 0x1b8c2f688b10b32 0xbf44d586050e82 0x2fc462588b513ce 0x7ac1cd83a1074a))) (q (q (w 0x22e44ab87b68bdb 0x17fc62588b49473 0x2d2407985ec98a7 0x314c1cd83a1074a) (w 0x165c0f585648737 0x15e413241eb8b32 0xe6c0fe81f90ae2 0x18fc18787d283f3)) (q (w 0x165c2cd84ed09ea 0xb404e833e874b 0x15dc30288b48b33 0x134c21783268bdb) (w 0x17b41758aa498ab 0x1e5c0b9829b0c7e 0x166c07f80f30fa6 0xe6c41c82390b2e))))) (q (q (q (q (w 0x29f44038577116a 0x11744038577116a 0x28e20f5c1eb03f2 0x166c15682b70572) (w 0x145c31f41f98b2a 0x166c282863e8737 0x9a414945ed8b2e 0x165c2cd8bda9473)) (q (w 0xabc15a86ac954b 0x524012814697b7 0x52615d8694804b 0x18fa62bc18d0635) (w 0x1ab43934c598a16 0x316e5bc87108e4f 0x148a62ec1bd0505 0x19e262dc34918b6))) (q (q (w 0x318614a8c5f816e 0x168e2d185a10d29 0x9fa37bc6f70639 0x8242a54c63855a) (w 0x15cc40342098a9e 0x118429d48b19162 0x2c642964c658a0e 0x1ac258cc3f9068e)) (q (w 0x91c02280430002 0x319e210853a8d63 0x20e43db82d912ad 0x16542cd818d0302) (w 0x31661878c5898d3 0x1f4c2ff839b1121 0x165c2cd8b7502ea 0x29421cdcc4b116a)))) (q (q (q (w 0x31ae293852b0952 0x9f2636c2b30c2d 0xbac2f64c6f8a92 0x22443228aa498e3) (w 0x31ce45c889d18a6 0x31662cb859b18b1 0x314c4488c711139 0x9a4080809e98e3)) (q (w 0xab415c882118eb 0x18143a186cd062e 0x20e43e9829b02e6 0x1e5c2cd8a4518b2) (w 0x312c45a8c73113a 0x31c66388c531122 0x175218ac2410629 0x21ca63bc5dd040e))) (q (q (w 0x63429583ff0af2 0x1d0438b8be31072 0x22c440385970c0a 0x1e5c62588b518e2) (w 0x312c45a89ab05d6 0x26ae17588b90f2e 0x30524f3c64713cd 0x6342938317094a)) (q (w 0x1e5c63885950b36 0x1d0c36689ab1172 0x22e22cac7410e2e 0x18142ca883913ce) (w 0x20e22cacc4b116a 0x165414d89ab93ce 0x1e5c62588b51172 0x312c53e88b48b2b)))))) (q (q (q (q (q (w 0x68c080899493cf 0x1edc439877300be 0x2f741f783ff080a 0x20843b9c1750a56) (w 0x279c28b8c510fa6 0x18fc31c88830cce 0x165c2cd82eb0736 0x174c0f583a103fa)) (q (w 0x1654309851d100e 0x1e5c30287410e2e 0x22c462588b518e2 0x63417e883890e7) (w 0x1d8a1cdcb750736 0x1dcc3e94763831a 0x20e417e863f0a2e 0x220c62888210ec6))) (q (q (w 0x166c43989e70736 0x7ac1d081fd0b2e 0x1d0c3668595100e 0x1e5c30287410e2e) (w 0x22c462588b518e2 0x27e156809e83d7 0x220c0ba84b11312 0x3fc62881010fa6)) (q (w 0x20841348c531122 0x31c42ca81eb0532 0x7ae3cb8c4b116a 0x1eda0fec3b30ba9) (w 0x1e5c63a82df12e6 0xe6e0f583a51122 0x1a521d0c4af0a59 0x13dc15a82af047a)))) (q (q (q (w 0xbac3e983170636 0x2dc31f830f05ce 0x165c2cd839b1042 0x7ac27688570b1e) (w 0x1ce447f87430d9a 0x1d0438b818d1842 0x312c45a87970c0a 0x22e463989ab1162)) (q (w 0x314c628889085cf 0xc5a1cdc2e71106 0x165c2cd81f91376 0x1b344d581eb09da) (w 0x312c45a86050e86 0xe6c410879718d2 0x22e463982e71106 0x20e4362882083f3))) (q (q (w 0x312c45a829b0532 0x1f4a0fcc1f90f2e 0x1e5c173c17318b2 0x166c522439b913a) (w 0x163e1e98380874b 0x279c1cd83a51071 0xf342c7439b913a 0xc5a2c7c345074b)) (q (w 0x18143a186cd013e 0x312c45a82690202 0x20e42f682eb0736 0x22744f38aa50ca6) (w 0x312c49e88b4813f 0xe6c17383168737 0x194c17588390572 0x27c4108aa50bda))))) (q (q (q (q (w 0x7e43cb889d13ce 0x18fc17e8666813f 0x174c2cb859b0c6e 0x147430981eb09da) (w 0x312c45881f9013e 0x165c2cd8aea813f 0x1e5c04f829b1072 0x7ac2768c4b116a)) (q (w 0x7ae011811e813f 0x7e632f84db1245 0x9f2173c0d713f9 0x214c302439b8406) (w 0x165e33f88f08b2b 0x314c44880f3013d 0x166e05d866e813f 0x17b61eb83cd0bb9))) (q (q (w 0x2afa362c50b16f5 0x136c58b47738c8a 0x1c1426047978cb6 0xe4426046a98d52) (w 0x2c4c01580de8983 0x197c5604705961a 0x27544a147b785a6 0x1f4e0d3865f09b6)) (q (w 0x1f4a403c5d5115d 0x1c03a47d385b2 0x182c24684090842 0x53429e82190b66) (w 0x7e416c86290a7e 0x27c0d3865f09b6 0xad40df828280eb 0x1f1e36287c6837f)))) (q (q (q (w 0x29aa410c0eb0f99 0x32c499483985b6 0xf2c1ea85d490a7 0x215e04f893487ab) (w 0x21ce17682ef0d4d 0x3172260c38f0981 0x136c3da4883855a 0xbf456d48919136)) (q (w 0x20ca458c835113b 0x18ea45ac6470c8a 0x20843c848b985fa 0x203c30488b89043) (w 0x25ba491c80f0c8e 0x27c17b49338b9e 0x7fe04f81fe85ef 0xb22166c09f0599))) (q (q (w 0x27c4df42c9813e 0x25ce04f8a48926b 0x29723d4c09f0f51 0x27c54d4995813e) (w 0x259604f89649357 0x28a24ddc09f151d 0x27c00349bf813e 0x275604f8a30800f)) (q (w 0x9624f3c09f145d 0x27c0054259813e 0x3604f800c8017 0x29ea4fec09f169d) (w 0x27c5aa4a29813e 0x28c604f8b62945f 0x65a524c09f170d 0x27c1284197813e)))))))) (q (q (q (q (q (q (q (w 0x1f9e04f87e684a3 0x2f8252ec09f1521 0x27c4bf4a7b813e 0x29f604f8b4492ff) (w 0x1742224c09f0891 0x27c3f545d1813e 0xa9604f82a48fd7 0x2442547c09f17ed)) (q (w 0x27c5fa4911813e 0x2a6e04f8c449523 0x1e2204fc09f184d 0x248c4134aa5800e) (w 0xf1462085bc95b7 0x18240a68b430c56 0x9a45b24aeb85be 0x2d1602f838c962f))) (q (q (w 0x2d3e3298651113d 0xcba5aac2cf05ed 0x26345324b6385ee 0x2b9c12482551222) (w 0x2a925bdc1930606 0xbda552c00d0016 0x2e1e197833504aa 0x2442553c857154d)) (q (w 0x343774bdd858e 0x24441994be1800e 0xb5c1638bf585ee 0x30563238bf7970e) (w 0x56c0ee4c27835a 0x7fc13782ab0526 0xaae15c861c83bb 0x311615782b50d55)))) (q (q (q (w 0x206a625c2bd0f45 0x1e0a628c791016e 0x26664cc877b0172 0x18f256fc31115bd) (w 0xb343164c538b86 0x31762cf855098b3 0x2e3a41cc3011071 0xb2448b4b8f90ae)) (q (w 0x2fd248bc30d10ae 0xb165c382c505aa 0x92c0464bf58ca6 0x5140a68161059a) (w 0x1fc046416180d2 0x191416688f698d3 0x31ce18682a498e3 0x191463ac6090c76))) (q (q (w 0x1b409481fe98f3 0x31ee166814d028e 0x2fd263ec2ef0d29 0x22743fa4bf5834e) (w 0x7344d44c7f901a 0xc2c18281fe839b 0x2f765ee891a860b 0xcb4124825503b9)) (q (w 0x172c62c41dd85fa 0x71c4d445e38bc6 0x34005800e98b3 0x3543a34c81800e) (w 0x7b2641c77b0186 0x24cc6384c85806e 0xbf412a8332990f 0x136c6434c898ca6))))) (q (q (q (q (w 0x2f860058be0990f 0x197c0cd8bdd170d 0x322e2bc870c97bb 0x32364b2822703d9) (w 0xe024bfc66512fd 0x1d43e943ab8756 0x1f4e0cf82c480eb 0x323e07d80f510c5)) (q (w 0xa4c0ec82c91241 0xa4a648c269122e 0x324e16481d9061a 0x177264ac5771049) (w 0x83442b4c979382 0x326e14981ed1933 0x32760e5828f03be 0x9a44e988571809))) (q (q (w 0x302e6058934993f 0xc2c18282c918b1 0x31661428c8c8617 0x32361a4804715b1) (w 0x2a22650c1c7050d 0x324c5d14ca389da 0x32140814ba384d2 0xa4c1858227190b)) (q (w 0xa1413482c903b2 0x2a7c2fe42278186 0xd0c1a082930617 0x161a54fc0fb060a) (w 0x71c54f810310ae 0x9a422a82271352 0x2e8c64880d50186 0xa446048304844f)))) (q (q (q (w 0x2a7e42b82928b0f 0xa1413481191935 0x37c2c381028233 0x215a08cc09b0232) (w 0xa4c08c89a9038e 0x115421d81df04d2 0x37a08cc227193e 0x46404d800301de)) (q (w 0x37e113843b193e 0x23da08cc2691815 0x37c64a42278c82 0x195c61140df8bfe) (w 0x103c20d8812850b 0x23de0c78c1a8b0f 0x2ed25d1c2430eed 0x90c5514bb58cb6))) (q (q (w 0x30260d1832a9547 0x32c605c2c9051d 0x308e36687329837 0x324621685bd16d5) (w 0x322d2c5a50b4d 0x175a2d3c4c909b2 0x2e021e7c5df079e 0x1b840894c938d26)) (q (w 0x327e11982cc8dc3 0x25ba162c1a70589 0x14244094ca58b9a 0x135c5524ca78a02) (w 0x6841e14ca9898e 0xaaa17fc51d05fe 0x2a7425e86fb0ea2 0x2dc14a827e953b)))))) (q (q (q (q (q (w 0x152c1a482ff0f36 0x1d4c3a6867f0e3e 0x167c15c85ff1436 0x167c06f8a9d0f76) (w 0x193c17fc5ff1176 0x192c2ff88bf1156 0xd9c614471f8ada 0xc4c2b98666953b)) (q (w 0x13d4504471f8e3e 0x1c7e2bb871e9413 0x20f2614c03f067d 0x32ae2ff88a10ca6) (w 0x32ac325864d1065 0x2dec3dd4cab8e3e 0x2dee45f82ad0582 0xf0a13cc2790a99))) (q (q (w 0x15e43dd8489033e 0x3ac3eb84f514c2 0x32b628e84550876 0x2ef430c8b7b0fad) (w 0x23fc37d87110ea2 0x32b43cd80b70882 0x12c438f883d01be 0x1c7e65585ff117e)) (q (w 0x2dee0c584050a59 0x22aa38fc5770e3d 0x15cc17f8cab8ada 0x17fc45088bf0bfe) (w 0x1f5a17fc5ff107a 0x37c15c8a0901d6 0xbfc2ff88bf0962 0x28262ff883d0f36)))) (q (q (q (w 0x62402382430ded 0x28244d182fe8def 0x17fc45f80df107a 0x28263e987ba85ff) (w 0x1ddc4bd840111f5 0x59c0cf81a90f76 0x1eec1568a2291f7 0x288e45f82c5170e)) (q (w 0x3ac3cd4cad835a 0x1e6c65688a0995f 0x13d45308a08995b 0x32b43cd8caf0fae) (w 0xbfc2ff871f01be 0x32b620c85429413 0x1ddc25e804713c1 0x59c0d381af0f76))) (q (q (w 0x32be05b85ff0872 0x432658c25f1235 0x59c0cc8777008e 0x110437e86931962) (w 0x32bc45084b1016e 0x1492658c5ff01be 0x5d446489e106fe 0x1c4465887d709ea)) (q (w 0x110437988ff11a2 0x17fc65788a10962 0x21da379c0df016e 0x22fc38f86f30b12) (w 0x162650482ff0bfe 0x11c379c57910ed 0x1eec3bb84bd13c2 0x288c0b381a7035e))))) (q (q (q (q (w 0xbfc2ff88bf0e3e 0x232606f8a09016e 0x1ddc12e81991235 0x1c445de8b7b0fae) (w 0x2284258844111fe 0x2dc2c488bb1192 0x1c7c06f82ff1412 0x2d9217fc5ff117e)) (q (w 0x5cc087458984de 0x23261a48b068e3f 0xbfa468c92511e1 0x142c4d742ff8aee) (w 0x246e095814491e3 0x22824d7c2ad1435 0x27862ff82ff0c8a 0x30b44e383671365))) (q (q (w 0x1c4c47f895d138f 0x22ec1ff83090e22 0x3ac3eb88f50c86 0x218417f861301be) (w 0x27842ff88770692 0x17fc65585ff0f36 0x63c121831a9413 0x28262bc8a089447)) (q (w 0x23d236fc6df0ba9 0x90418e48f58c26 0x110c1a486f2960f 0x634087868b11fe) (w 0x2dc2ff82950887 0x23d450489e101be 0x17fc65585ff05fe 0x136c2768c7891eb)))) (q (q (q (w 0xbfc06f80b90f76 0x1eea4f0c5ff1142 0x3ac3eb816d190e 0x282627685ff05fe) (w 0x182422084a50549 0x7b25bdcabf061a 0x7244154c2d83be 0x90c3bb805b185a)) (q (w 0x1bf436683190472 0x321c3dd82b716f6 0x282455f82eb10ae 0xbfc06f85731176) (w 0x2284276879b11ea 0x204a18cc9e10bfe 0x173463a84c709ae 0x20f237ec96f0bfe))) (q (q (w 0x228418c879b184e 0x1f5a18cc5ff05fe 0xc644f0c4f515f6 0x17fc47a82ff09da) (w 0x1eec64382fe8633 0x17fc45080df0172 0x394466882a9413 0x140440981a109b6)) (q (w 0x1eec504850b0a12 0xbfc06f80a50172 0x23362ff88a10f36 0x228417f88f50df9) (w 0x300464d46fd8bfe 0x6f42ce862d187e 0xd240ef892f0e7a 0x204c26b86f30bfe))))))) (q (q (q (q (q (q (w 0xbfc37e85090a02 0x1e6c45088cd11ea 0x15e424446fd8bfe 0x147422a843b0786) (w 0x90c5e443c38bfe 0xd2447f89b28913 0x21dc1b383650e22 0x10142bc84570a56)) (q (w 0x59c43085731176 0x37c1e1819d0eee 0x61c48043c38bfe 0xf0c3dd897b0966) (w 0x1bca1e1c0df0bfe 0x30543dd84b311f6 0x37c1e1883d0fa6 0x17fc3cd88f505fe))) (q (q (w 0x27c218cc6fd0632 0x238a1e1c5cf0622 0x136c63846fd8b3a 0x17fc18c8caa8e7b) (w 0x233627689e08633 0x17fc45086c505fd 0x9fc156890e91f7 0x43c34589251203)) (q (w 0x136c47d87d702e6 0xc6414a80b705fe 0x24be2ff88a101be 0x23ec3eb892917f1) (w 0x17fc49787bb056e 0x37c18c8295016e 0xa5405b844291f7 0x17fc47d80df0632)))) (q (q (q (w 0x110e49c873281bf 0x37e2ff80df1955 0x26aa47dc4ed1139 0xbf40ee86390b9e) (w 0xc6408284550c12 0x23d406f883d17ee 0xcb217fc2ff0bfe 0xc6612f85b105ee)) (q (w 0x7765fb860903b9 0x1aa247ac4010709 0xb3431446a987f6 0x17544e0852a925f) (w 0x25ee16c82849273 0xbda4d9c5690f65 0x270631d877f8efe 0x1e024f0c2d911dd))) (q (q (w 0x67c5b149f18aee 0x26ac17b8648833f 0x2826304864985ae 0x15bc4a2820f1921) (w 0x26ca4a2c90d0f46 0x25142da8547033e 0x31fa0cfca09121a 0x10b447784e70932)) (q (w 0x4d432486130876 0x15dc3048bb3033e 0xf9c55f419f93e2 0x1fd21f3c6090c72) (w 0x2b020cfc577033e 0x192616989d50a66 0x67e2bb89f3033d 0x279c19982c704b1))))) (q (q (q (q (w 0x122a163c2fb0332 0x115421d86070aea 0x147432c819f020a 0x11042528900928b) (w 0x43c34588ff124a 0x1e8c058803902d2 0x18245a687bf12f6 0x1922480c6591002)) (q (w 0x23e430385330f52 0x251440089010fe6 0x1fd40cf85770cb2 0x16c417b419f8aee) (w 0x66e0cd87be8a67 0x14ce3c385331219 0x67c2ff82ff1015 0x1e1e2e78be28c93))) (q (q (w 0x19240cf85ff1165 0xb5c17b8786833f 0x16a417b46499356 0x1c005870c8b53) (w 0x135c3924787801a 0x17fc41e47a9898e 0x251653281fe9203 0xb3417085cb151d)) (q (w 0x17862f08a8e92f7 0x17824d9c17f0f61 0x136c48745b18b62 0x2a3c2e782cc8bc3) (w 0x27ce2e78a8e93ab 0x211a4eac2e113a9 0x1efa504c62514f2 0x8a41324a6595f6)))) (q (q (q (w 0x251253cc097011e 0x16d631585b5060a 0x25162d984e30c49 0x1efc31483c30599) (w 0x18242918309094a 0xffc1a489c68787 0x1c4c4ae871111fe 0x1fdc40283c317ae)) (q (w 0x67c1ff857b0f46 0x13b427a8a648787 0x211a1e1c8090786 0x7d44f943b98772) (w 0x232440149c78e7a 0x271c3d182b70ad2 0xf0c400819f0072 0xee61dc86249193))) (q (q (w 0x232405b8bb30f01 0x18b21e1c3c31002 0x16e616681ff0b72 0xf0a464c23d1889) (w 0x4fc24387f30c82 0x2b062e6896a8787 0x2f25b1c5cd11b1 0x11a452040bd819a)) (q (w 0x2dee1348c069483 0x2cfa5d9c46118a9 0x194c5a64b3f8c8a 0x28a628b8a28969b) (w 0x25fa18fc31f0ba1 0x194421c45d1834e 0x25ee321897a8873 0x1d8a2d8c5e70b61)))))) (q (q (q (q (q (w 0x190c2f145e7852a 0x16962c885a48bc7 0xc622d1c5910b45 0x191c0ee43198cba) (w 0x197632b812483bb 0x5822dac2cd0b69 0x15a432a41618322 0x24cc15243c38786)) (q (w 0x15dc1e14763957e 0x62402381148787 0xadc14287a292ff 0x30bc19a4285855a) (w 0x22cc06f43358c4e 0x202a06fc19f0786 0x2b54486419f8786 0x2b560bf810e8787))) (q (q (w 0x171206fc0df033d 0x2c43d1419f8e4e 0x61c0c6877a8b8b 0x17162e287808e4f) (w 0x9045e4c23d0d59 0x37e2ff80de97af 0x43a600c29b0f05 0xa5c6004c07961e)) (q (w 0x175426e86fc9803 0xf9c28885c317c2 0x1efc1878afb0c72 0x1c54349872d0e3e) (w 0x182406f87fd0e36 0xc242768a648dfb 0xffc32086fd0a56 0x202c40485750ff6)))) (q (q (q (w 0x2d2c3ae46fd831a 0xf141328003003e 0x37437b83950f42 0x211c2198c43042e) (w 0x1f8448789c7050a 0x213c30486c5179e 0x11dc32b84d30ff6 0x1ff440088090aea)) (q (w 0x1bf418980df1016 0xe43c0813f0fe6 0x132c26e8be0827f 0x195e2b4880a850b) (w 0x325c295413f827e 0x314219891e8def 0x1e8625289868dfb 0x43a3f0c2fd07cd))) (q (q (w 0x13d4295890f9186 0xb1e163875c938f 0x271c5bb87bf008e 0x1efa47dc8fb0072) (w 0x23ec0ba818b058e 0x15d440087fb07fe 0x19642b7865d1012 0x4fc06f87fd0fea)) (q (w 0xb1e32488ee827f 0x114a09fc13f0f01 0x4fc405402b8056 0x1c7c4618bbc827f) (w 0x197658d81148cb3 0x210e304884311c5 0xc6a0f1c1e303fd 0x4fa461c3171192))))) (q (q (q (q (w 0x35c0a6413f8bfe 0x15dc44348c980d2 0x270c3dd48fb81be 0x204c56087d6938f) (w 0x23362bb88cc94cb 0x233430f864114c9 0x1c6c2938bbd09da 0x13744ef810f0d26)) (q (w 0x187e25284e10996 0x55c356849714a1 0x8f427a86590612 0x15cc18788bb0fae) (w 0x2d4462b82b5055e 0x1a6443088b305d6 0x1c6c34886cb0d12 0x55e0c6810f0d26))) (q (q (w 0x1ddc43b805f02c1 0x2e8a0b0c40507fe 0x170c47985db0322 0x13b456f863f0b6a) (w 0x182406b81610a56 0x323c2ce85731176 0x7ce0f986c282c3 0x1a3c3968161138d)) (q (w 0x63408786930e36 0xc241ff86f282c3 0x18ac45d81610fae 0x1c6c0ab86090ae6) (w 0x20f40c6810f0d26 0x4fc47d861f0aee 0x132c26e881282af 0x55e631815682c3)))) (q (q (q (w 0x20f424bc18d021d 0x55c35d86910aee 0x15dc4504157827e 0x4fc64a813f02ae) (w 0x187e2bb883c82af 0x55c30f82951929 0x1b143eb4157827e 0x196614a89f88c3f)) (q (w 0x1b0e06f8941110d 0x5cc36182ad0cb1 0x15dc412883d0c3e 0x7b20abc13f02ae) (w 0x123c2278023164a 0x9bc4888bfb0af2 0xa4c07a8c8f0bf6 0x187e0ef80fb05f6))) (q (q (w 0x1ddc12e8abb03d9 0x434020804706fa 0x1c6c38886930e3a 0x22ac1ff852b08ae) (w 0x15e42b688bb10ee 0x1f5c27a81750ae6 0x77c22a88a10c3e 0xdf606f8577110e)) (q (w 0xdf430fc4d3058d 0x55c06f8577110e 0x136c3d64157827e 0x210c4f9437d89a6) (w 0x134c32286c38e7a 0x191428587628de7 0x17fc0ab473d8c12 0x17fc2bb879a82af)))))))))) (q (q (q (q (q (w 0x1e2209fc13f02ae 0x3144fb4157818a 0x233606288628ec7 0xad414182030639) (w 0xa0e270892e8407 0x238247dc475150d 0x138448f84531096 0x238605787a29097)) (q (w 0xd64005800d0679 0xd04228435986be 0x2c0038a31001a 0xa6414a883c925f) (w 0x27de0c68594938f 0xe1c1c283471539 0x10c1b3868094cb 0x15c42b5894286cf))) (q (q (w 0xf144088b39091a 0x1d40a3814d0942 0xb641be81a703f2 0xffc5ef40758f5a) (w 0x17fc41241478c0a 0x12860ba87c083f3 0x1eea340c189136d 0x10c41ac4a878bfe)) (q (w 0xf9c48f84531096 0x1bcc247884310ae 0x212e270837b08aa 0x296a54ec24110e5) (w 0x191457a4a5b859a 0x2bc0528a871096 0x106c408484b827e 0x321c59c85430a02)))) (q (q (q (w 0x2e040238769034a 0x1d43e48693105e 0x19141be88f10e86 0x21f424682990c0a) (w 0xdec42588870f5a 0x2bc05280df08aa 0x23ec4274075827e 0x1eac32284d308ea)) (q (w 0x27cc141437d8f62 0xa0e30484e11086 0x1d41be86f315e9 0x1d609f80a5015e) (w 0x1d41bec5ff110d 0x1404640407581be 0x2f3c3fc8b3f0b5e 0x11d632187b10c12))) (q (q (w 0x140400587dd125d 0x1fe459f85ad0b5e 0x138457a8609179e 0x4fc05780a508ea) (w 0x249a03ac0750c86 0x1d41be447592f6 0x2bc543407581be 0x1dc560892e8b5b)) (q (w 0x323c01482e706b6 0x296c2a5407788a6 0x15b42b288ab0b9e 0xd8c38e880b03be) (w 0x13d418484570e22 0xffc0c680770fae 0x18242ff88bb107a 0x247c21885f704d6))))) (w 0xdec2478453068a 0x1384052851d08aa 0x1d609f80750b5a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(14,7674638256168252850309),(18,8117414157133615939717),(21,8117540287062857785477),(28,1376313),(29,815243902068105350),(44,37782916796576829731733536),(57,544755581855044992760196268165),(58,42041865998555270893237509667271647257),(68,9445872482560639467693),(79,1139543209829449917),(83,168797668150216573936684183442075429158916),(94,707149264137011284),(111,16979255381),(113,8412530547011919970436),(116,4612122919272651685917),(131,1967621538214066015756288323223577),(140,106115557138601),(141,1458351),(145,2150128559605231334346751075393563),(146,140754200305877),(150,9224371956933029240979),(152,10810269458237556883522),(157,837758051981418645),(159,1139509671972495380),(160,6973432263148254756896),(163,36574175444404036694376480),(164,20771337592410081520240230993746149422),(171,64381941429492603098791988),(176,9335169515514951745656),(177,37783101264009320020279328),(194,711654512695975969),(203,139104395731125),(205,1013416030306050078),(207,4095654608808867905580),(219,972865490711117959),(221,8265145769249180598430),(223,93091014645394101443600404),(224,11363649243757330726917),(225,1315079681447600132),(226,1315106069726666756),(230,125906699329705),(238,9335016377732780335256),(241,12483657895),(244,548888),(245,7969880736940317376645),(249,3910993502291873857566),(252,136351522152500),(254,13577312605487504162893),(255,12483674284),(257,792374714829082662683344633876),(260,13135396887102293966852),(261,1139516821281767452),(271,10551960975468025610271),(274,1153059506269577376),(275,139104932823228),(277,102762421323924269040902169),(280,869287097865052176),(287,1248986025796747394734326425294449235749904430),(296,132504104681649),(297,72845455265533977341075596),(300,106115355779217),(301,940931148534558564588303261728),(309,139102516682909),(316,13134568224770119606293),(321,140754468642973),(322,1139532216055480488),(334,263407994123715282749315435502526718220154641978753055),(338,9445872513898734149806),(341,14020088505352482988085),(351,1711436585461260333),(354,1153045212618367133),(355,16980345025),(356,103915996954781),(358,139100905914525),(370,9298023808193998979227),(371,8449599696438547423365),(378,1126036810940031166),(379,12953575596),(383,1116985623434682453),(384,125906229502109),(386,12819202207),(388,12986944724889504325663),(389,8338874175106544115879),(394,96718234826099057001693229),(396,9335137999112310849705),(399,106115691356337),(402,8449622216635707965641),(403,990910679573217413),(410,5192923331761425220952177470046368),(411,80273342496835),(412,14563614787),(413,1031441426146336915),(414,108311694327940),(415,109411205955716),(416,116008275722372),(417,124804368744580),(422,977398228403298425),(423,11953940565911115702276),(425,7969916788280344584325),(428,1031444175731146949),(432,1026932878649892996),(435,28412966823206172338888711),(436,1468220762757849094),(438,65289669037080275546341511),(444,963883583378350214),(446,136353669636180),(453,12101573059248096747537),(457,15053020595190753755202),(459,112709740839044),(461,11363464596172608774189),(462,113809252466820),(464,12986944723789992796192),(465,120406322233476),(466,1477232909882040388),(467,77380587593325485431103688),(469,12101482989454908506180),(476,77380587633869427754893521),(481,1153060609606656188),(487,1657386792527716400),(490,1657386792527716423),(499,140754468593854),(515,2271892346101135253292025345753104),(526,72845344589573134576918664),(533,1080987069898621072),(534,139104932700348),(540,132504104542368),(545,13613989893362535497760),(547,17181450415),(548,140752387981484),(555,3579091736498750930976),(558,14966915271),(570,1153060609002676381),(576,1531292599292960835),(579,16711483464),(580,13577312604388260847633),(587,10330613566179090046996),(592,6641539488606366998553),(598,1531292598890307652),(605,1878069770868924493),(607,2150173130585465956269840052797468),(608,12839492374438441771036),(638,262472003637517751443241058334),(647,1139531116677685405),(650,7969961829225025052831),(660,16040476847),(665,1153060609002578108),(681,11275395102),(682,138554573168781),(684,112163609419941),(701,3579051200252807127069),(707,9150598490336890331256),(708,12953542825),(711,1477288986048847945),(714,4464404833902378024992),(715,15975263209538684624925),(716,896324638145159302),(717,119989023840511190087385094),(721,279807395833728110513388732462),(722,309519165997544756919495245870),(723,1013431426018943123),(724,1139516821416091817),(725,1711436584655921197),(728,16980517101),(730,76473782494107422701117597),(732,77380587498742194661343389),(733,1135039063399366828),(734,1080994217999302828),(735,1135039063399170237),(736,1135037413527748780),(738,756690509506453525),(744,132506252222621),(752,139103321948317),(753,9335138000213634588829),(754,9445872506202488479932),(755,96718677692073663508422681),(758,1657386791655301168),(768,27112964182),(783,139103322153153),(785,108313439436965),(791,636366470119990467754036609156),(804,16980123837),(810,1139547610224697512),(811,15369306232),(812,2398346974699089764372),(814,4464364285010708168712),(816,1589839395522650204),(820,1751936540138848260),(821,1531277205324406804),(822,1751958533056086060),(823,1787965337157812228),(824,10330428911995687510041),(825,1823994134176776196),(826,1842008532686258180),(827,229254349103172),(828,1878034033720860692),(829,187475121897532),(830,3514653),(831,3547445),(832,10330505479788033155089),(834,3350799),(835,3547409),(838,3449113),(840,3514649),(841,3547417),(842,262470492037476332793191841836),(843,3547421),(844,3383583),(845,3547423),(846,3252517),(848,1535760462040702996),(849,1769972931565568044),(850,14352044320389790793794),(851,1783483730447679532),(852,168798831488399070400004514319924462108700),(853,1819512527466643500),(854,1842030525603495980),(856,18610672720312785016853349397329739785),(858,3350833),(859,12987016787982039638033),(860,37782326446708430479990809),(862,125906699329709),(863,77380144799411771899830473),(865,1153060607929057437),(866,16980385951),(870,3547457),(871,3252549),(873,3252551),(875,3318087),(876,3318109),(879,1481746407194722384),(880,24181209923202908223119368),(881,3514697),(882,14942340130748496445506),(883,96718234826099057001496593),(884,14610298737421724516418),(885,186922681524277),(886,80273342496875),(887,92368775725188),(888,122060220833993),(889,139103322153117),(890,229254349103124),(891,34156213124710336557350944),(893,3514709),(894,1139529467276009619),(895,1481715065878159368),(898,76472380379406792505098386),(899,1026900988382969956),(901,8855464062965433344030),(902,900800198816596040),(903,8117540287063193264261),(907,3514721),(908,954843394345042004),(910,3416421),(911,10330469446041534144532),(912,3481957),(914,981897982156210240),(915,702645111263600673),(918,3481969),(919,4464621025926817800248),(922,1134987379439861884),(923,1080944183911415920),(925,3449209),(926,139103322210463),(930,963850593599782998),(931,684627416702812184),(932,229256563884092),(933,8892344075504718184593),(938,1008926177124515936),(940,1017922379920539814),(945,66498779238544706425299091),(946,657604719426961424),(953,139103322226878),(959,139103590424767),(963,981897982156275784),(964,810728206269186100),(971,76473450434678256271859860),(976,12987503185538090344480),(980,9335065932723052347456),(987,76472970819353782246613160),(994,711649014467035166),(995,1139534414205222942),(1001,1153027618821611673),(1005,15053034108739421585474),(1007,11806208971939372064785),(1008,140754468593857),(1009,96716463925156082222358557),(1010,74962293115141568198664312),(1011,132504104640672),(1012,382842805724381204),(1013,123708011421849),(1014,3579051200253008257049),(1015,37783101241484723672686624),(1016,15385724105081305604164),(1020,140754267545822),(1027,13577884562641187070032),(1032,981901280825409620),(1033,1117012568181407864),(1040,123151745007640),(1045,136349710581880),(1052,66497598579374392717058196),(1057,140754468700333),(1059,77380587633869427754893516),(1063,633901773527669425848832401556),(1064,1603420021110743107),(1065,139100368904345),(1067,1564844),(1068,111225787599526599590420497),(1069,117110136447109),(1071,99517144924293),(1073,1116972980930379896),(1074,12987070831176964505632),(1075,42540427933789595742189732397735125202),(1079,8855464086055177527368),(1081,14610298723676822274079),(1089,11364045620448124641300),(1096,1139532208941039644),(1102,16980361409),(1107,1026940575633997924),(1112,1139536064949289024),(1114,141304223498304),(1116,140754267390145),(1120,5132068674705623946038599567777845),(1121,8194885795656482901275589967519776),(1122,99517413433477),(1123,4612194980716792684617),(1124,66498779238544706290983045),(1125,11363577188362517651481),(1126,74961259836229473207877752),(1127,972895731106570438),(1128,15384967399179978973213),(1129,3416445),(1130,1153052361591742654),(1131,207264116547652),(1132,140753462083795),(1133,123314344747336099095494722),(1134,544759509646406076895413289100),(1135,1130524467246309524),(1136,756690502862184469),(1137,140754468831452),(1138,84121498599454),(1139,968391031363379333),(1140,11363464596172608610329),(1141,11363487114170745462809),(1142,139104932954332),(1143,139102986444988),(1144,9445746396616224661661),(1145,594282856124500891624589729940),(1146,12101501001654192971784),(1147,12986944727637813633041),(1148,139102986444981),(1150,240188780329896536974230421536),(1151,3416405),(1152,136352327458880),(1153,240188780772618394743259725856),(1154,472918787079029052231194509337),(1155,10201137176),(1156,3449173),(1157,9335025395928628043977),(1158,140754468831420),(1159,1589801456935051284),(1160,106115355779241),(1161,7969952819276588228756),(1162,968384434159108228),(1163,860287045972762772),(1164,9445872513898734166197),(1165,66499000473372251483439244),(1166,5192923331760687188994212902412309),(1168,12617949332),(1169,1139532763595538484),(1170,3416373),(1171,9445872508949925167261),(1172,1265544484398473236),(1173,124258707095718),(1174,77380144799408473029337248),(1175,564567156877952006079993413780),(1176,7969952819276588228755),(1177,139103322226863),(1178,106115557138606),(1179,229253879201812),(1180,34156213174251582665654304),(1181,7895931627206777421888),(1182,21542936632),(1183,9335052421375286984858),(1184,139103322153148),(1185,5192923328738667914020240177209492),(1186,9445872513899338244253),(1187,1715904447135522836),(1188,562996686424023069),(1189,4612122898381125427225),(1190,37783101282028116576272420),(1191,37782326334113491791937556),(1192,14020088508101866258492),(1193,1711436584387575837),(1194,1873559574641508400),(1195,9335178530960543547549),(1196,711652310518341665),(1197,972894631594852445),(1198,3449161),(1199,29319919473868721810046984),(1200,29319919473868721944264712),(1201,140754468847838),(1202,139100905971886),(1203,37783101264017566357487648),(1204,194072191664188),(1205,137454927200415),(1206,12148048020),(1207,139104194666718),(1208,972894631594926228),(1209,106115557081245),(1210,137454121795771),(1211,623989487689483388551901184148),(1212,1139534965237235890),(1213,139104395698333),(1214,118761685926095),(1215,84627500890423567606513681),(1216,8412616123095850721344),(1217,19647332235249631598215188),(1218,1531274456545533977),(1219,12987016787981905764384),(1220,4612122919274463854624),(1221,37782510954696408232796192),(1222,16845750444),(1223,37782916652445147639250976),(1224,37782916652441848634540064),(1225,140754200207513),(1226,1153027619291398301),(1227,1531279404817883209),(1228,810733705034899477),(1229,999917878962176135),(1230,37783101282028116576018457),(1231,563009333223923732),(1232,563000536660934676),(1233,4612122914324849532953),(1234,58035080926042198874169369),(1235,1080994217999245484),(1236,12617949348),(1237,139101174472878),(1238,66497856896837421320347788),(1239,1711471770639147109),(1240,1080956276055875657),(1241,8264843959344669401113),(1242,3579082728199984250900),(1243,10330505474838620217361),(1244,1387190602873372725),(1245,140754468446389),(1246,563009333559468052),(1247,9445602264933125587089),(1248,9445872513899338383553),(1249,11363487114170745462804),(1250,12147916837),(1251,1116998264529788953),(1252,141303955292272),(1253,990912328638914717),(1254,1531279404348022804),(1255,103366241173637),(1256,7379454324941129851014),(1257,99517749108884),(1258,140754468446365),(1259,2695449),(1260,198092471690878224163793960968),(1261,756683907134595081),(1262,186930197864468),(1263,864776896871931929),(1264,139102986444957),(1265,154487088513044),(1266,12986944728738130296861),(1267,1153027620096704657),(1268,3394583746319357255700),(1269,1139528917520589001),(1270,1445686268859195412),(1271,19647332217230833632878612),(1272,16711352344),(1274,1711436585125814325),(1275,36573585004460896854409241),(1276,2213861519563484766228),(1277,10330428911995687477267),(1278,139104395968693),(1279,990909030104334357),(1280,1139528917520195737),(1281,1927573629621936148),(1282,62870046267194771252543621),(1283,4868332964281059952614886513688712),(1284,5192923331761425220963724154306720),(1285,186926976696405),(1286,4612122919271846371357),(1287,1711436585461653596),(1288,309519165702428384634585186336),(1289,990910679572709445),(1290,96718677547953527026221088),(1291,19647258430254538794672148),(1292,96718677547953526690521113),(1293,1711436585461653564),(1294,231454446231620),(1295,563009333827764284),(1296,562996687027806228),(1297,96718234970215894479208465),(1298,68725181423645),(1299,968391031027835033),(1300,1139543211305771167),(1301,1153054010657857726),(1302,1878069771674361916),(1303,132506050896044),(1304,8412697195593711812805),(1305,12101573059248230899720),(1306,136904298897601),(1307,117658348617861),(1308,12752167078),(1309,633897844481704544924962390160),(1310,8302007728900404797638),(1311,12617949317),(1312,123709756727497),(1313,136353871331448),(1314,137454054727873),(1315,7969952794534355206277),(1316,959366238379032733),(1317,1153058958661370015),(1318,102767107283366575700705300),(1319,562996686692261913),(1320,123314603042287727034376258),(1321,24181209932196912868524040),(1322,1116996073828696184),(1323,66497856833789775383339156),(1324,12752142511),(1326,16174817457),(1327,7969898751339095335045),(1328,3579091735397427044381),(1329,140754267152562),(1330,3657466509065925752195006043365936717879115780),(1331,12953469094),(1332,103366240837765),(1333,564567155771003225575670390932),(1334,7969952822025031950489),(1335,124807187701924),(1336,12101573059248096681992),(1337,1661896989560578108),(1338,1153058956312453295),(1339,139103389237426),(1340,4868293345967529398097962876371080),(1341,16980123808),(1342,8043748802220925706372),(1343,9298185943824139460677),(1344,140754267545790),(1345,1031423832416747653),(1346,309519165702428384634584989728),(1348,137453853196399),(1349,77681785940487368946647176),(1350,11275542660),(1351,140754468847788),(1352,1013429776953188487),(1353,136904298922177),(1354,12752142471),(1355,9335065929974743187604),(1356,138004749754540),(1357,137454927200428),(1358,119687825583426245512011807),(1359,11946786982),(1360,9445746396616225120464),(1361,2535581005434108737882547497992209),(1362,981897982156111924),(1363,140753663410348),(1364,140754267390015),(1365,125355601207437),(1366,123709488111775),(1367,990910679572709523),(1368,5132068674704774976970396268994613),(1369,106389641527147772022104089),(1370,959376134184804486),(1371,12101573072442572177416),(1372,8301994206003068993669),(1374,140754200223957),(1375,140754468716734),(1377,13577312605488041033805),(1378,12986944727639021322271),(1379,202317723689008),(1380,1531277205727518788),(1381,12986944727088862855199),(1382,10330559518034148663315),(1383,1080994217999442092),(1384,9150589481488167305336),(1385,139102650900639),(1386,10330469446041399926804),(1387,972895731106570441),(1388,309519165702320285048851537928),(1389,999898081644773428),(1390,12987016787981905797152),(1391,137453853073567),(1392,118210385412126),(1393,1603350194404761668),(1394,208924121587772),(1395,106115489988768),(1396,1878069771674361892),(1397,76472970796814341418229908),(1398,990910129817329812),(1399,8117535783463566090397),(1400,77380144857966262831538351),(1401,1117010915759259768),(1402,136354475016279),(1403,1139534415481462938),(1404,9335178524913699397813),(1406,139104396099806),(1407,139104395968702),(1408,132506050896053),(1409,138552894587004),(1410,208915598762076),(1411,96718234826097957221539872),(1412,1711436584052072507),(1413,1004420927289032734),(1414,139101174407316),(1415,3088665),(1416,1153060608667033781),(1417,139101174407332),(1418,140750441906352),(1419,12953493673),(1420,107607384908446781919535136),(1422,544966343385096200),(1423,140753663410366),(1424,990910129817288852),(1425,12101501004952929615880),(1426,108312969494662),(1427,96718677547955176494858271),(1428,12101501001654058819601),(1429,123159664599136),(1430,76171551124774360572231870),(1431,76170185763930494244798588),(1432,3088713),(1433,8117535783463230546077),(1434,4464404832802597896224),(1435,1603372184301772868),(1437,195720251220036),(1438,140751515803838),(1440,106397573627092320303743008),(1441,139104395952316),(1442,65289669010057028514947217),(1443,137454927200423),(1444,981902380337037398),(1445,4219251282054889266484086431613062),(1446,137454054547615),(1447,141300197097568),(1448,19647332235249630188871700),(1449,9335169515514481582200),(1450,106115691421877),(1451,12101519016052702380037),(1452,117110941851805),(1453,9445732883618252595407),(1454,68916741670855888258367620),(1455,1153060608667254995),(1456,12147204133),(1457,140752388251855),(1458,12953469097),(1459,1004420928631373854),(1460,1004420927825969182),(1461,139104932954300),(1462,139104932839614),(1463,96716463916146683206115345),(1464,13577366650332836921392),(1465,1126021966526472382),(1466,12987070831177568526368),(1468,1878069770600489028),(1469,125906229338245),(1470,7969952822025031950483),(1471,13577312605486161862673),(1473,7969930299079227113607),(1474,1153060609002741965),(1475,1153027620096778400),(1476,53198639737299335484866695),(1477,1585320401457225760),(1478,12986944721041146249247),(1479,97868280332457),(1480,120411020517574),(1481,28253823032),(1482,23690420280),(1483,16980582616),(1484,119859250970779),(1485,140754200223897),(1486,12987016787982040137801),(1487,3088737),(1488,12986944728737324933137),(1490,77379554490087314904653984),(1491,139104932864216),(1492,16711950552),(1493,14362673273),(1494,11275542649),(1495,140754200223945),(1496,16644374615),(1497,1139534415213011077),(1498,9335178533710396661980),(1499,16711950489),(1500,17614238560735380151456110419145769004),(1501,96717644530288698296041501),(1502,12986944727638752878617),(1503,7859069666459330330756),(1504,136904298733721),(1505,16644751528),(1506,12101519022649973981192),(1507,16711876801),(1508,123616834497173789994262572),(1509,139103322169537),(1510,9335065929974743187652),(1512,959366238378950809),(1513,27918278712),(1514,14020088508101866037301),(1515,15089945617330784911409),(1516,11275542614),(1517,15089914069593136472110),(1518,1139534413736255647),(1520,119860593524904),(1521,139104194404542),(1522,1589824000480419869),(1523,125906229469332),(1524,92369245577353),(1525,117110136406173),(1526,977398225181523992),(1527,206716306726965),(1528,981897982155882520),(1529,1139534414944387231),(1530,123708011520157),(1531,1153060605781156000),(1532,10330428911995620401177),(1533,792726454291046533),(1534,12986944728737324982289),(1535,8449626711987856973988),(1536,810731503931105337),(1537,12876304794493026664514),(1538,12752142505),(1539,1697887847991943188),(1540,7121298999746992775313),(1541,815247201072816276),(1542,116010624778388),(1543,25692072022796618007052313),(1544,139104932864215),(1545,13577312605487772540976),(1547,61151627840759837748313713554005360657),(1548,16711950551),(1549,815247201072816281),(1550,12752216230),(1551,131957302001805),(1552,12987016787981436035104),(1553,3023169),(1554,1130524467044843668),(1556,13355860100),(1557,1585389678407458848),(1560,972894631594852373),(1561,139104932782233),(1562,9445872508950931800237),(1563,20737630264),(1564,77378373754336014173970577),(1565,66801121450496542247518344),(1566,65289853518034010883276933),(1568,8744747577974843482260),(1570,14905446628856040955950),(1571,990909029500002437),(1572,8117526774614708363397),(1573,756690507694350397),(1574,972865490711109768),(1575,1126036812013772990),(1576,8264952076524132671509),(1577,140752388079727),(1579,96717644530288698027540505),(1580,626455393059973521956687487112),(1581,309515538777382077359308013641),(1582,13134644792563807584292),(1583,15384967396431199903769),(1584,15384967399180247408665),(1586,68010194889106355112902815),(1587,68010268698602296885641361),(1588,53199193144132843315757192),(1589,8276094665860639745236720700375072),(1590,1711436585125765173),(1591,93091309955436014677196853),(1593,1153060609606779071),(1594,140754468716764),(1595,1657386792661942317),(1596,139103322226908),(1597,626464157218668824716580651153),(1598,17614096554156082120668585983861948447),(1600,981897982155915292),(1601,6678405983748827086872),(1602,529891535785952985963042111634),(1603,139103322226845),(1604,1013416030641660064),(1605,761188610368110664),(1606,309519165702374330993159118865),(1607,136350113235064),(1609,15975173132596656939016),(1610,98967388880948),(1612,12819341489),(1614,6678523088335195406469),(1615,1139542110183596189),(1616,846776247694762153),(1617,137451705065567),(1618,139103322226895),(1619,1117016417612955768),(1620,9335065932723052249140),(1622,77380144799410672119685280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21dc03bc5791015 0x37c1be85ff00ea 0x1eec321828280eb 0x1d409f80af0bfe) (w 0x238203ac0df06fa 0xa0e32085770506 0xdf61ca83990a35 0x4fe03a8283027d)) (q (w 0x1d4141c5770ff9 0x1cf203ac13f01be 0x2e7c559413f89a6 0x1374552451b8c0a) (w 0x7e603a81f88b5b 0x1fca2d6c4cb0b59 0x1d40fc873d8aee 0x7e60c88c7a80eb))) (q (q (w 0x27c403a85ff0f35 0x90c3ae407580ea 0x5e00b81c48ed3 0x27e2299c6490a65) (w 0x17ec14947dd815e 0x1ddc02388769097 0xb5c17b809e91c3 0xd0406e8450813f)) (q (w 0xd6400680070016 0xc4415248fb8b66 0x1bfc1c2491f8c12 0x27c62f9844a8dff) (w 0x26da4f9c5010ff1 0xa6c4074a5b82fa 0x26c06e4a878532 0x23bc04f88469577)))) (q (q (q (w 0x2d7c5e648478c12 0x23be269835911f6 0x17cc4a2800b0681 0x23bc5e686fd05ce) (w 0x3292173c4d306b2 0x12dc29646fd8a12 0x17602e838c91df 0x112a0d4c1a90665)) (q (w 0x18a247dc35508fa 0x51c3fd49f193e2 0x23be1fe88ee9583 0x255a57dcc030985) (w 0x2f82479c4e111e6 0x201a205c4170816 0xd3a403c5910b26 0x561c28381002a))) (q (q (w 0x165258dc0650299 0x2a433a4b39856e 0x2e3c4b24b3f8166 0x43a5afc26905ba) (w 0x1a4c5af8921014a 0x2d7e14d86050e86 0x1fd204ec09d01b9 0x247c5f9419b8336)) (q (w 0x10c44e5491f8c8a 0x1f8e15b87e296ef 0x2ce614d817f1671 0x319a5abc04516ad) (w 0x77c51c4b81834a 0x74c1af855c971f 0x2ec432a8074973f 0x2e8c4c98bb09747))))) (q (q (q (q (w 0x2de24c9cbb10c82 0x11a422f4ba38692 0x2c5c40f4bcd8a0a 0xa6c14c8837100a) (w 0xcc41568ae4979f 0x141432981af113a 0xffc201889b0ee2 0x15e44024bdf85fa)) (q (w 0x201c11c8bdf10e2 0x1cfc469872d158e 0x223c45786050e72 0x2fce2b9880497bf) (w 0x15e44384bdf97be 0x22bc403880507fe 0x181439f872d17e6 0xd24599888097e7))) (q (q (w 0x2292601cb3b068a 0x12943da8c030602 0x2c1415e8871103e 0x2b9442b857113ea) (w 0x193c4b7863d116e 0xc0628285910b8e 0x1ed444881a50a7d 0x2afc3e882eb0fc6)) (q (w 0x27d445b86c50c8a 0x2cec2a6801b0386 0x90c3b8856d114a 0x201c563880507de) (w 0x234c3968301115e 0x1ce439f86cd0e3a 0x226c28286050e86 0x16445ef883717e6)))) (q (q (q (w 0x1e5200dc88f03de 0x6c0e1cbcf01e6 0x6e447869f0c02 0x13840218aed10e1) (w 0x1ed445b88810ce6 0x27d405280b70152 0x234c087811317f2 0x2fbc3a187390d26)) (q (w 0x440b988550b22 0xc061348c9c83df 0x44c0528041100a 0x18143a18693021e) (w 0x20dc0b981ef103e 0x1f443ca86ed17be 0x3fc07980f90202 0x6e44781c30036))) (q (q (w 0x70e45783ff100d 0x6c45985771009 0x7be28286f08037 0x16f22c8c0db1505) (w 0x10b42ab82150b62 0x155e4dd89a916d6 0x16c6217846108bd 0xcb20a8c151021d)) (q (w 0x2dc08741e783ce 0x1dc60c7852a8c03 0x4ba3cac4b91421 0x56c05082a9027a) (w 0x10a23dac62902b7 0xe9e1cc839f074e 0xe9c20f83250771 0x2bda1d3c4c70c16)))))) (q (q (q (q (q (w 0x10c41d347b58f6a 0x1f462f48428874f 0xee22edcc230bb5 0xe7c3e8841f0b02) (w 0x182c26386250732 0x14f40ae8a4a8fa3 0x128a0aec60b098e 0x131c305815d123e)) (q (w 0x14f430587b482bb 0x16143ff4807898e 0x37c30588070772 0x107e2638539083e) (w 0x14f40d587f90851 0x131c305839f0a72 0x258a40fc41f0732 0x57429e81b10bc6))) (q (q (w 0x131c29c8425103e 0x18b418c87808363 0x37c3c78af702b6 0x207c263853d0362) (w 0xbcc2f5832c8633 0x2840ad812f0c5a 0x69c0ae853915ee 0x2762097c4c70a7a)) (q (w 0xa6443580470692 0x4bc3b5888d1032 0x24640d389990632 0x182c5da84250362) (w 0x14e41f7853d02ce 0x107c40f80df098e 0x18140588c06825f 0x20c43c787af0536)))) (q (q (q (w 0x6bc0d287b501be 0x107c40f812f0852 0x14e43058399073e 0x4be263853d02ce) (w 0x16f20adc4250fa1 0x189410b815b0ad2 0xe6440388950c52 0x37c26385390c16)) (q (w 0x17fc43d412f825e 0x6ac0d8c3a702b7 0x4bc26385390a7a 0x17fc4184217900e) (w 0x128c165813a85e7 0x17fc2188a971032 0x2afa165c4c70c16 0x1e3414d859505d6))) (q (q (w 0x182c31482ad0596 0x85c0d881af05e6 0x14f429c816702ba 0xb2e0978807098e) (w 0x2a5c193809d0945 0xb2c139815b0862 0x182c10b81b1034a 0x4bc263853d0a72)) (q (w 0xaa409d409d900e 0x182c2188a970946 0x160c3fe413b898e 0x189429c85e90772) (w 0x274314813b110e 0x574263853d0c16 0x1a4c089409d825e 0x5cc3ad412f8e86))))) (q (q (q (q (w 0xa6444a413b8312 0x140445c415d8f1e 0x85e32f860b0363 0x1ff2154cbf71015) (w 0xaa45d3847717ee 0x2272154c5ff0cbe 0x156c4f842cb8a5e 0x197c58982d30bca)) (q (w 0x1f84173431989a6 0x85e10b865f0632 0x16a430689110659 0x1d457c87b705a6) (w 0x197c26982cb042e 0x26c38242178552 0xaa40d382cb961a 0x21ea10bc075042e))) (q (q (w 0x85e10b861f1796 0x1c74154c3490a95 0x7765e581dc85a7 0x3212173c29913f1) (w 0x160c14981d704e2 0x76451b82e7112a 0xb5c19083231356 0xb2c40c81dd055a)) (q (w 0x2fdc3d781670162 0x2f2c3c782c517ba 0x85c06f843b0cbe 0x77606f87fe83af) (w 0x75e5e581d7042e 0x78e2a281e30ac9 0x2e9210bc9db0ff5 0x29ea165c4690a06)))) (q (q (q (w 0x1ff20ebc1d7035a 0x37c40841dd83ba 0x17dc2b242e79692 0x13fc04e431988be) (w 0xc8e2668b768643 0xe9e08080f90679 0xee60898013021d 0x18aa20fc5050ee5)) (q (w 0x17ec4b844258c12 0x8ec11e84068ab7 0xcfc1a0845e8477 0x1c64599800e880f) (w 0x16a625284b10972 0x298a1fec3fd1585 0x8340ff898d054e 0xbf42238333065e))) (q (q (w 0x178e2008960854f 0x26522f2c09b0205 0x69c168832f063e 0x17a615c827e863f) (w 0x17ae289850d1549 0x1bba2fbc5ff1031 0x11b42a0460d8b06 0xeae1d783aa8c3f)) (q (w 0x25ba32fc17b0b29 0xaf42ca47058a0a 0x1ed62d9855c8ee7 0x117a2cdc0ad0b35) (w 0x13dc29147b789da 0x194c282861e8fa3 0x199c304863e8c3f 0x12944cb48078c7a))))))) (q (q (q (q (q (q (w 0xffc2588c5a9023 0x20de2328bc6903f 0x185242ac5ff10c5 0x167430b46158952) (w 0x226e60386049123 0x114a452c9250381 0x62418e48af89aa 0x11ac22f48b78486)) (q (w 0x244607f87c488d7 0x117c236874702e6 0x24662828341067e 0x6340bd88e517e1) (w 0xe741d189190eaa 0xaa2472c455072e 0x1cd45f387070b3e 0x1e2405282eb083e))) (q (q (w 0x1bbc39c871d016e 0x1c3414d889b0c0a 0xd042358863179a 0x101c236874711ca) (w 0xcfc28285b10e32 0x178415887349233 0x90411e82ad0d4e 0x19bc48c831b062e)) (q (w 0x1b3434981130086 0x2ac05a87431902 0xa6c44d86050162 0x218c38c846d0e8e) (w 0x11ac2d884070e1a 0xcdc3768505179a 0xe5c1ce833f0746 0x1eda158c8e50682)))) (q (q (q (w 0xdec30181470922 0x160c15487068bc3 0x129455987110e3a 0x2dac320859d0c52) (w 0xcfc08285e11026 0x10ec30488e50682 0xe5c1ce82b10eaa 0xab407987470746)) (q (w 0xaa647286ef062e 0x178622f8c2b0719 0x1a4c3008b5f0f11 0x11c43a386050e86) (w 0x18143a087170bc2 0x1e1c02f858b10c6 0xd0419f833d0552 0x23943778a230eca))) (q (q (w 0xe5c1ce82b10eaa 0x29444d42a98746 0x2d122c5c33d1642 0x14b43c383ef08c6) (w 0xcf42c584a51566 0x1d0438b88e5067e 0xe7415887550c0a 0x1e223dbc3a3072e)) (q (w 0x2804513800f056e 0x24663208abc801f 0x1d1c3db891f9026 0xcf41548719001e) (w 0x1bbc5118765062e 0xe74158875511ca 0x3202007c3a3072e 0x1294259862913aa))))) (q (q (q (q (w 0x11bc3a3870d1566 0xe74158875508e6 0x182432083a3072e 0x3c5cb86cb0e2e) (w 0x1ede64586ee8553 0x1cec154860510c5 0x247a154c00f0d92 0x1cec15487190c0a)) (q (w 0xe741d1800f0d92 0x155c3c4400f872e 0x19046198747052a 0x155e0798bf08553) (w 0xaa4431891f8536 0xe5c1ce83a3001e 0xe5c1ce891e801f 0x73437742a98746))) (q (q (w 0x240c33082ad114e 0x239419e85a90a4e 0x240e1d18397073a 0x1cd4154893d0bcd) (w 0xe741588755001e 0x1c1a48fc3a3072e 0x1a540e68c210cc2 0x2c9c156823d0dde)) (q (w 0x1c6449e83170636 0x13dc3c3840708c6 0x146c3f784ed09e2 0x247c3c485a91206) (w 0x3cc3a380ff0f8a 0x239419e83370dda 0xe5c1ce82b10eaa 0x3c39a82a90746)))) (q (q (q (w 0x181c134862e8553 0x18be30688a6866f 0x1c644c387111746 0x239423784650e1a) (w 0x16a41d18397073a 0xcfc19b8735067a 0x3c15887550682 0xe8c1ce82a91026)) (q (w 0x268c38c46ed872e 0x11ce23984650e8e 0x12c45a88c310e31 0x13b407985270e8e) (w 0x1b2c38b847308be 0x1bb43c482b9062e 0x23941a0833f067a 0x3c39a82b10eaa))) (q (q (w 0xe8c1ce82a91026 0xa542ab46ed872e 0x229c15681cc9207 0x1c444698ba30c32) (w 0x1c3438c89870dde 0xd0419b846f08ca 0x1e2419e85a911ca 0x3c39a86ed1206)) (q (w 0x204c19f82b10eaa 0xe5c1d1839d0552 0x146c252858a801f 0x1bba154c4630e1a) (w 0xcde00782eb171e 0xd0419e895b1315 0x3cc3a389a30e32 0xd0419f845f09da)))))) (q (q (q (q (q (w 0xe74158875511ca 0xcdc3c483a3072e 0x268c154871888df 0x218c14b80f30e8e) (w 0x1d54472846f08e6 0xe8c1cb839d0562 0xaa2237c3370f12 0xe74158875511ca)) (q (w 0x1e2414a83a3072e 0x2db44318407066e 0x3c175846f0e6a 0xac605b889a8553) (w 0xa5447282a90e32 0x2db443183370f12 0x3c175846f0e6a 0x2dc2278718801f))) (q (q (w 0x2e5c431889b014a 0xd0419e800f08b6 0xa54237873511ca 0x3cc3a383370f12) (w 0x2ac05a8672801f 0x2d6230844e8157 0x1e2464082d11241 0x2d438c80b70162)) (q (w 0x24d414440b5814a 0x79c4d442a984d2 0x79e13481190526 0x1bbc3c481190399) (w 0x183440943378532 0xe740078725066e 0x3cc3a383970746 0x2adc084852c866f)))) (q (q (q (w 0x12c45d186dd0e22 0x18a2084c34907fe 0x1f140ba8107094a 0x18243238ad305b2) (w 0x4243f687351902 0xe7400787250692 0x3cc3a383970746 0x41e19b870707fe)) (q (w 0x4645338ca10615 0xa64377878904d2 0xd041a1883710c6 0x1c6408387b68617) (w 0x1c9407987470616 0xe5c1d1839d001e 0x1e2417e81e6820f 0xe432988630532))) (q (q (w 0xd0419f850508d6 0x68c1c5876483cf 0xb643f883350dba 0x79c08387548617) (w 0x3c39280f30e8e 0x41e1cb83a3073a 0x174c423830b09cd 0x1c341a485470876)) (q (w 0x3c392864d175e 0x79e1cb83a3073a 0x1cd440f84ed1171 0x2ebc386851d03ce) (w 0xe7400787250c9a 0xe7431783970746 0x20dc38c83970746 0xe8c1ce800f0e4a))))) (q (q (q (q (w 0x158431e41e7872e 0x181c17e8a6708b6 0x1c9432681e70bea 0xe5c1d1839d001e) (w 0xc2e282846a83cf 0x1d540f38b9b17e1 0xd0419f864d0616 0xe8c1ce800f0e4a)) (q (w 0x11c402e41e7872e 0xffc20287870eca 0xcfc19e83a307de 0x1bba02ec397073a) (w 0x1cd464086470fa6 0x1c5c29184b10966 0x13b400787250e82 0xe74282875500ba))) (q (q (w 0x41c30283a3072e 0x3202185c1e710c6 0x12940b78453017a 0x1d0438b85230a56) (w 0x13b4083833d0c0a 0x79c43185170f8a 0xe74282875500ba 0x1c6423383a3072e)) (q (w 0x1042f0405d8616 0x1d0434987170226 0xcf430284630e86 0x51c3c38341067e) (w 0x41c28b87c502ea 0x218c02e874709da 0xe8c282875503ce 0x181205ec397073a)))) (q (q (q (w 0xc2e0f38863020e 0x1cd425289e11901 0x1c5c5ba852713ca 0x2f438c830b0e82) (w 0x1f1402e874702ea 0x13b428285170eaa 0xe8c1ce800f0e4a 0x1e84228405d872e)) (q (w 0x117c19e84630e1a 0x2f61a0833f00ba 0x2f424885850ddd 0x79c083810f014a) (w 0xd0419f805d08be 0x1d0438b87430d26 0x244205ec1050a3a 0xe742ab80bd02ea))) (q (q (w 0x1bba05ec3970746 0x226c0b48c8117ea 0x1f1205ac747016a 0x1d5423680b5155a) (w 0x79c431845f017a 0xe5c0078725020e 0x1741d1833d073a 0x1cd205ac341067e)) (q (w 0x1c64169859f03ae 0x1c945e684610e1a 0xe5c1d1839d001e 0xd0419f805d08be) (w 0x294252892e817b 0x1f140ba810f0a5a 0xffc24880ff0e8e 0x1a4c22f810706f6)))))))) (q (q (q (q (q (q (q (w 0x1d540f387170e86 0xcfc39c8741017a 0xe8c1ce805d0682 0xb4e05a8707072e) (w 0x294156828f0f11 0x267c30e81bd04f6 0x118c38c84b115d2 0x1cd42cf82d30f0e)) (q (w 0x1c9405e8755113a 0xe5c1d1839d001e 0xd0419f805d08be 0x2d4383873911a6) (w 0x218c083860501e6 0x11dc5d4405d83ce 0x11242858102816b 0x15dc37740bd84d2))) (q (q (w 0x15741088a56820f 0x77c2c641e79882 0x11e445742118aca 0x2d24083885485a7) (w 0xe8c1ce839700ba 0xc2e281899a820f 0x27219ac4ff1335 0x344227409d8c8a)) (q (w 0x9a401e8a66866f 0x33c02b8300867f 0x1e3c07280ef0e8a 0xa6c01c83019032) (w 0x1d121a1c60517de 0xc021cec0e501de 0xc0614d8039052e 0x113a1d1c64b11e1)))) (q (q (q (w 0xbc2235c9710ab2 0x12d429642f1843a 0xaa239c3f908df 0xf7c046402b805e) (w 0x93c4b943df812e 0x84545802a89cf 0xfc422b402181a2 0x1334003445789e6)) (q (w 0xdcc51e450389be 0x15662688cac8aaf 0x28604d80a10285 0x2df224ec49d0265) (w 0xb940a6458b8866 0x60c18e42e5828a 0xfcc3544183857a 0x16a605486728b1b))) (q (q (w 0xb4a19bc357066d 0xa644a442d3819a 0x165e2cb871a8bc3 0xc9c227853703d5) (w 0x28c2358bd083d7 0x6dc08f833d0712 0x28e2268a6d0a6e 0x6dc311853708a5)) (q (w 0x10cc1a089d317a2 0x7aa051c0a30bf6 0x860518021181a 0x1a051c29b0c09) (w 0x2a920f5ca7d06d6 0xcf624c83db076e 0x2d8a11ac2350109 0x28ec31c43418c96))))) (q (q (q (q (w 0x3f407b84068713 0x37600180dc8867 0x2a92235cabb16b9 0x1b82306c40d0832) (w 0x231a311c40302e2 0x32543f9462f8962 0x1bb64b485228d53 0x261a383cb3d0a81)) (q (w 0x13f238ccba30e22 0x139c4f3473587ea 0x15b43f944e7932a 0x8d61f582348ecb) (w 0x19ba0a9c2ed02a5 0x1e8602283eb8086 0x1e0a3dbcb950a59 0x5ec0c687c101da))) (q (q (w 0xcf44b18647101e 0x12941f787b707ba 0x119c22f47d39036 0xcf44b74467885e) (w 0x3cc60047f187ba 0xcf43f889230fa6 0x3cc2fb47d38bee 0x1edc14d89228fe3)) (q (w 0x6044da481f8302 0x1e943f887831332 0x32a426788171036 0xfbc3e98aa50b5a) (w 0x2a922d6c3b7094a 0x17da3e9c4091482 0x1d9440e484781fe 0x5d4296866110ab)))) (q (q (q (w 0x208c25283ef1036 0x1f043c185ad104e 0x23642ab48a7908e 0x14d419e83dd0bee) (w 0x2a1a457c8a70a62 0x5a440c889b148a 0x205c3d289990bfe 0x2a94262849b0992)) (q (w 0x211c3e088a7115e 0x211e3f883b70f06 0x14d4306849b0ff1 0x1eda306c847067a) (w 0x229e4078a87031a 0x1e0c45386510ff1 0xcf425283ef01e6 0x139424d881b108e))) (q (q (w 0x126e2d683b70c1a 0x1e940c080f30f05 0x15cc01c45ad899a 0x62c453c7b70ff3) (w 0x1044233875f0f06 0xcf425283ef07b2 0x211c24d860d1036 0x2a942d688a6867b)) (q (w 0x12941f7849b067a 0x183440d8847076e 0x2364467433d8bee 0xcf619e86a888cf) (w 0xf9a24dc0f70f11 0x191c4e043e78efe 0xf9e32383e68b5b 0x30e2306c5790fe5)))))) (q (q (q (q (q (w 0x144c57e477f84c6 0xcc1b448478b92 0x14f21b4c381070e 0x1f02453c541067a) (w 0x112a457c17501fa 0x17ac1a8838d067a 0x118c1b880371336 0x229a46cc42f102a)) (q (w 0x1a52472c5050ca6 0x35c0ab48f189e2 0x126e07e849a82af 0x372481c6650ab1) (w 0x166425140098012 0x133448d40dd8896 0xfae1f586e88b33 0x26da102c2050635))) (q (q (w 0x25cc4d649118316 0x1fca127c24f04b2 0x1fc3c4808d00a6 0x5340a28973024e) (w 0x1184472414582ae 0x22bc127814491cb 0x239440d81750f82 0x516079878302ce)) (q (w 0x1f040a280690935 0x59c472881b02ea 0x6043d280f30f06 0x239440d818b0ebe) (w 0x516079878302ce 0x129425c82c7104d 0xed421448af8f4a 0x29401c84530ae6)))) (q (q (q (w 0x20540238a530dfe 0xfbc1ec83630f06 0x104c3e943d98ebe 0x229c29c81af07b2) (w 0x118428286530b62 0x11321ecc14501e6 0xdec23188d902ae 0xd7c59046ff885e)) (q (w 0x1cac1a28a1c8fa7 0x20742cf85d51642 0xbf431f85c30fa6 0x208c1ff80f90f12) (w 0x9ac41388b90ca2 0x1bfc40a83d91036 0x26bc0a5472b82ae 0x3fc50e8b990e9a))) (q (q (w 0x1e243e9881d0b3e 0x194451548a782ae 0xbf401488a71046 0x184413588270f12) (w 0x2c841a2860f154a 0x40407c81570e56 0x229e3288b1e8e57 0x16ec0d1842b078d)) (q (w 0x1c41ad807311ba 0x3fc07c88a70f12 0x55c1cc826b05fa 0x1d941ec86ff0202) (w 0x3e446e40718e56 0x10ae0d1807380de 0x257c1a2845b08a5 0x10ac3af8401008e))))) (q (q (q (q (w 0x145c2f5850d0f06 0x5141ec881b09da 0x4040ab46ff81e6 0x55c22946ff8dfe) (w 0x205446c846306a2 0x22bc03885eb0dfe 0x1c625283d91036 0x112a1e8c3d10d29)) (q (w 0x5221ecc327074e 0x2c9c62b831d05de 0x190c5c24149831a 0x1cae3d081128dff) (w 0x31d23b2c3f11719 0x1cac37448af8c86 0x236658c8afa8e57 0x1ca2472cbed0899))) (q (q (w 0x246e2cf85d50e92 0xa4a48fc8ff1399 0x442491c63f0bea 0x2bc3d74217842e) (w 0x61c074493d8f1e 0xde41f08b7281d3 0xd6c03583c686f3 0xbbc176866c80d7)) (q (w 0x20bc15e87ac878f 0x256e083873687c3 0x25862b3856d1011 0x1ed24b4c43512f1) (w 0x1ed60e9800706ba 0x1ed402e843714ed 0xddc134854512d2 0x28e221bc96106e6)))) (q (q (q (w 0x16dc42b45638ac6 0xd742ae45638ac6 0x3e402e435d83a6 0xddc2a2856306ba) (w 0x16fc2ae435d92c2 0x74c54189cf005a 0x9a42a280f91852 0xb621b835d0ace)) (q (w 0x15b45d5856d0cad 0x5fc3b9402d805a 0x17602e873686bb 0xa3431083c10b7d) (w 0x36c3e981d3173e 0x17607c805c886f 0x10bc2fe8101086e 0x10de2b382690a8a))) (q (q (w 0x78a2b1c9011061 0xb0c49a81e38a52 0xb4134892113a6 0x16fe2b687f48b6f) (w 0x202c21b856d1755 0x2ffa21bc56d0ad2 0x24d435e41d183a2 0x5cc3cf45fd85ee)) (q (w 0x2a5429485fc8c43 0x15140f2856504d2 0xb3c0f14529805a 0x256c4e782c3126a) (w 0x9a42db85290136 0x256a016c02d0ace 0x78e2b38b7b01de 0x1e8418e8a9d062d))))))) (q (q (q (q (q (q (w 0x44c56682ad0a53 0x1efc0e98173051a 0x1e0408080ff12b6 0x1b3434980f903c6) (w 0x1fec3ff86050e86 0x9a42ff801b0fee 0xe44b085670ad6 0x15b421b87fd0ada)) (q (w 0x78e05f81e2851b 0x5cc21bc0ff0f7d 0x1e042ff889b0ffe 0xa3405281e30072) (w 0xb42df41e38ada 0x30c06a895a805b 0x202c0f1802c851b 0x3072016c56d0ad2))) (q (q (w 0x17dc41241e390ae 0x221c06f88948acf 0x7941ba892a8b6f 0xd2446b860483cb) (w 0x13142688be086eb 0x8741d686948b7f 0x2c2418e83170c3a 0x9b408343ad84b6)) (q (w 0x17f614781d30512 0x195e41d85730fe9 0x2ee235ec1a50e95 0x2e2c293852b0952) (w 0x1a7c05589cc8e6f 0x4a40b240ab8086 0x1a7e32387e082cb 0x2721cec0f30739)))) (q (q (q (w 0x3640ab409d8a02 0x187e0d6861e82af 0xcd20d8c60f0361 0x14241a04335886a) (w 0x1d2e2898b5a8683 0x16e2299c6470a65 0x144c23345b989c6 0x115e1b2845688cf)) (q (w 0x8ea127c1a3049d 0x11c31141f183e2 0x7c60f8823e8477 0x24da11fc29511d5) (w 0x2c141d64623816e 0x23c1148084875b 0x2dc413408f812e 0x310417242298f3a))) (q (q (w 0x183c4f945558aaa 0xaec5b747738c9e 0x1f86003895a8577 0x1862093c12b024e) (w 0x141463c412b892a 0xe861fc83a091af 0xe8a474c2c111d1 0x266a1d1c4d508ee)) (q (w 0x13443c349018a0a 0x3145574787898a 0x24de16689569243 0x9960fb81fb04c9) (w 0xc924abc5771019 0x22fa192c431098a 0x99a4b0c9570bfe 0xcbc1068389044a))))) (q (q (q (q (w 0x18ea106c2fd0666 0x226a112c60f0a22 0xd8c495426782ea 0x25840798896865f) (w 0x22616b80888713 0x11ba16bc6dd14e1 0x13cc277839314a2 0xf142e0446f98d6)) (q (w 0x96400e42198432 0x2a94040849b02ca 0x13343af85170606 0x62c3e0833d09be) (w 0x1e0c0b38175028a 0x1fe4302414581e6 0x1c4c330873b1046 0x128429342598d52))) (q (q (w 0x1e9219ec4ed0a2e 0x3cc3c18181028a 0xf1617e88a6828b 0x1e0c19e89871046) (w 0x516038814501e6 0xcf40a286f11029 0x516079878300e2 0x1c40a2825910a9)) (q (w 0xffc2f5881e828b 0x14cc163882309ba 0x3cc3c186a900e2 0x183440a826b0f4a) (w 0x2b6a038c145104e 0x184c18983c10bd6 0x514324890c828b 0x14b20a2c647058e)))) (q (q (q (w 0x177212cc40502f2 0x1d0438b85231946 0x60a163c73f0e5a 0x63443241838486) (w 0xd961b28b22867b 0x139224dc35b08a5 0x1e52250c395073e 0x159a272c187057a)) (q (w 0x2c3c34044ef8e7a 0x203c54384f38c0a 0x144639e882504aa 0x206a279cc0109e5) (w 0x44c48881671912 0x209430287430d26 0x42440b45338e7a 0x206c0a28071104e))) (q (q (w 0x14cc2ff8819148a 0x209440a856d103a 0x2d942fa88230e7a 0x1d7c2b984f3101e) (w 0x10402b80530f06 0x1c640a873d104a 0x1d7c28887f10f05 0x20940ef81ed04ae)) (q (w 0x3e42fb41098e7a 0x42401b80710f12 0x1c639e8825102a 0x13bc07c8101001d) (w 0x1e2408085f68213 0x4244078b6504e2 0x1c40e485731046 0x18fa038c73d104a)))))) (q (q (q (q (q (w 0x7fc3ac85cf08ba 0x30142fa85f904de 0x15e40ef807110ae 0x42632981b080e3) (w 0x5160ff898d12e9 0x1caa038c0710fe5 0x2b2c1d08765159a 0x14461d6852c89df)) (q (w 0x552299c4b9057a 0x83203cc0790132 0x2663298bf509ce 0x2d220aac17509dd) (w 0x2d22277c5010a12 0x14f42a084c5081a 0x31c597440d8ab2 0xcd4185800a8ab3))) (q (q (w 0xcd6307863a8617 0x2c6a2b3c4b31111 0x29445b808b055a 0x1d0c32e86cd0d0e) (w 0xa6c3028189008e 0x93c634408b8486 0x11ec1b0424f92e6 0x21aa23dc44d08a2)) (q (w 0xce443045eb8bfe 0x17de03480908673 0x126a306c51315a1 0x26c4292465d89a2) (w 0x26c2b4847b094a 0x122c51b810306fa 0x2f1c276815f08b6 0xbf4627863d0be6)))) (q (q (q (w 0x8340b3851d06f6 0x1a4c38d85610c9a 0x414149803d0226 0x59c4ed803905fa) (w 0x176201ec64d041a 0x200c40683ff0b3e 0x1cb419682391012 0x44c0d9868f12e6)) (q (w 0x15843ac808902be 0x41422385690abe 0x276c01c851d05fa 0x19342e1820d02ce) (w 0x17e413782f5189e 0xf617e803d0bea 0x83607180bf12b5 0x256a17ac961112d))) (q (q (w 0x140a062c0d7018a 0x3dc4ad870f0a2a 0x3f6231842f01fa 0x183c286812d1229) (w 0x122e2ff889288f7 0x1456404857910e9 0x172292c2991135 0x17fc3c7405d8202)) (q (w 0x17662b885148abf 0x1ffa330c5ff0f5d 0x3e41cb4681858a 0x17ae2ec85ea872f) (w 0x1c32162c2c50ff5 0xc2c3c380f9064e 0x11842ab842f08c2 0x1344550430b885e))))) (q (q (q (q (w 0x17ac230830b0832 0xc2e2ec85150cca 0x176428a86650589 0x17ae08c8b14858b) (w 0x97c2f585e100e1 0x1e2c16287ab0ff6 0x75c43c85150cca 0x3cc2ec830b10d2)) (q (w 0x97e2ec85ff10d6 0xb1628a85730ff5 0xcb2185c2991295 0x57c0d982630282) (w 0x19443f38b0109da 0x17661c4879c8283 0x178625884b90f59 0xcb22f5c1191001))) (q (q (w 0x2d3c2f5868794ba 0x17844c445eb85fa 0xe2408b811d12ee 0x1541cb411d82ce) (w 0x8642e0809106fa 0x6cc21185ef0afa 0x57c2f9849f023a 0x1f9c5808a8109da)) (q (w 0xbdc16882ad0ca2 0x7841618251059e 0x17ac49a822f045a 0x1a1a08ec26914ce) (w 0x145408e82fd0ca2 0x65c03882c504be 0x2f8208ec51500e2 0x176c18e4197899e)))) (q (q (q (w 0x8661ee842683c3 0x315a116c5010669 0x2842117c29513da 0x2ada128c2b9031a) (w 0xd2c05988a50dba 0xeec10c425f808a 0x4564f181148587 0x181c3c080d30041)) (q (w 0x198c3fa40218aee 0x2fa408f40d3824a 0x21643ae81ab1372 0x1d4c3a7867f0e5a) (w 0x1e042ba87fb1436 0x8403880d30572 0x286a010c5770072 0x185a069c039128e))) (q (q (w 0x4964e686fb0ea2 0x34a162c2b901a5 0x2b62167c2b90aee 0x1443fd875d0692) (w 0x47c546804114be 0x29405c87a30342 0xa0c2bb8781059e 0x25343c542cf8042)) (q (w 0xa240de82ad176e 0x1c4134828312da 0x2fc07781068697 0x15d41a58781019e) (w 0x842bb82cf00e2 0x842bb87f48043 0x15dc2b488031526 0x2fe331831e8043))))))))) (q (q (q (q (q (q (q (q (w 0x247c62e80a51389 0x1e02167c3490e3a 0x862bb8021090a 0x2f52092c59f0249) (w 0xae401c80b7128e 0x8ec0d2875c863f 0x28c43fd83b50a86 0xe8c1a085750f7e)) (q (w 0x135423b80390c96 0x113422983450862 0x11dc26a82c5014a 0xb16401831f0ffa) (w 0x1d74201891f12a9 0x15d44f382390ff6 0x1fd433181a7132a 0x200c2cf82c5055a))) (q (q (w 0x8405b85690aee 0xd244ed82d6863f 0x139c3fd875d18be 0x1fd433181a70aea) (w 0x200c1628039063e 0xb5e01085690aee 0x1ff218fc1a70131 0xb1416b87f5146a)) (q (w 0xb1601085770ad2 0x135406c802b01c5 0xae134847717d6 0x294146871f0aa5) (w 0x2f4252883885af 0xb5c07180050006 0x6943258c19118e 0x3234167875d0d16)))) (q (q (q (w 0x200c3fa87fb0ffa 0x2fc13481050072 0xb14038802b0aea 0xae01085770ad2) (w 0x1d442a88b610c35 0x8ac37c86fb0e42 0x1fec3fe8349097a 0x200c3d1859f016a)) (q (w 0x842bb85690aea 0x34c40140bd8056 0x15a43d182c1015e 0x1c401580210aee) (w 0x30440ee4021817a 0xae01089570aee 0xac4c98c110ffd 0x15dc2b4802112ae))) (q (q (w 0x1792010c5771012 0x1584154863d02be 0xbf42238a67054e 0xae134864d067e) (w 0x296205ec2c90511 0x15dc40440bf85f2 0x38e1b28a6481a7 0x57e15c8a2d0db9)) (q (w 0x38c05489290215 0xae41ff818d02be 0x38e12884a904be 0x31b42ef8bc908dd) (w 0x1a4c469872d0e36 0x42e0c6868b0d1e 0x2a43d084570dd1 0xc746368bd682bf))))) (q (q (q (q (w 0x1c5c363875308de 0x63435d89250cfe 0x173431b425f8572 0x18a42678be10a26) (w 0x190430489d5085a 0x1fec27287a28553 0xb5e193805c858b 0x121a17cc42f08ca)) (q (w 0xaac3a88717130e 0x167c3fe82f9094a 0x1fd4406818d1346 0x46c52442f99006) (w 0x12c438c434184d2 0x13943d183410ffa 0xbe403885750ff6 0x203440187f5031a))) (q (q (w 0x15d431787fa85f3 0x1ff21a5c8030683 0x203417c834b106e 0xaa43f687a285f3) (w 0x24643fe834907fe 0x200c17c85750ff6 0xbe607987808553 0x34c2bb85690552)) (q (w 0x22617e80888553 0x9a451f80bf1269 0x37c4c98282817f 0x39402881068507) (w 0x674028c11f036e 0xa9a083c0cd08fe 0x264c0ee41b78c9a 0x11fc5e342a78ffe)))) (q (q (q (w 0x63c22188588697 0x1e8c083875d0ed2 0xd2c3fa84e50572 0x6fc08541078072) (w 0x58c254815f092e 0x97c12882b901c6 0x38e1ff859f031a 0x1e8c0db81a30079)) (q (w 0x167c02c84b9007b 0x1663c087fb07fe 0x16602c8167036d 0x1fd402c82c10079) (w 0x1fec083878101c6 0xe43fb88050aea 0xaa4153880d0ffe 0x15dc2b4880301a6))) (q (q (w 0xf41a087fc807b 0x15a440182a7101a 0xf615480d30aee 0x13943d1811b0591) (w 0x28fc05f880d0fea 0x3bc10687fb0506 0x16640182690aea 0x267c05280bd0b89)) (q (w 0xb1205ec2690962 0x2f43fe85751492 0x195408d880d0b3e 0x1fd205ec80304d2) (w 0x1ffc02c80bd0056 0x15a4154803d00e2 0x50a015c0d30aee 0xac400403d893a)))))) (q (q (q (q (q (w 0x862b785770042 0x21aa015c0f90ddd 0xc9a02cc87900ea 0xae409240bd8a06) (w 0x4ac29940bf816e 0x10bc232844a81a7 0x41e4e587c281c7 0x42e00385030935)) (q (w 0x2352092c0f112b5 0x3c173415f8b9a 0x134c003800b001a 0x39c092400f89ae) (w 0x279c5aa89be824b 0x6de1448070831f 0x6fe3fd83490ff9 0x836295849515f5))) (q (q (w 0x293a128c64118e9 0x312c406425f857a 0x1f82144c7f50507 0x169c26482a78016) (w 0x3415342a989b2 0x17342898962854f 0x133c27182a6858b 0xd06157898285cf)) (q (w 0xd2e26584dd054d 0x1e821b2c413054d 0x286a1bec1130152 0x5cc3fa439784ea) (w 0x13fc5f043a38f7e 0x11a42a1853d0826 0x37422642cb8596 0x1fd206ec60b0996)))) (q (q (q (w 0x5d40b9880103ae 0x1d744ed88f4876b 0xf7614286288777 0x18b2209c50d17c1) (w 0x82e25284b30416 0x258a211c90f0a59 0xf8e28988cf07c6 0x10b64018a111011)) (q (w 0x8e420282310661 0x2c82118c5d70baa 0x232218c0d706b6 0x845d8408d846a) (w 0xe4c4fd86748887 0x10c349845389ee 0x18140978743008a 0x3cc3c080ff0f7e))) (q (q (w 0x2d6403884430ffe 0x12c425a87a30ffa 0x125444e880d0972 0xe43fb84ed0a42) (w 0x8440587fb100a 0x3341a6805088df 0x194425888090ffa 0x1e8c53d84e7101a)) (q (w 0x59c0ba816f0f02 0x17ba028c0211016 0xab44b985cb1122 0x194425c87a30efe) (w 0x27c1ee434d84c6 0xd3440686090d3e 0x6a43c081550ffa 0x20241f7865104c6))))) (q (q (q (q (w 0x1d7402881470a56 0xbf440287f717fa 0x234c3a1869308de 0x18143a087170e72) (w 0x8440587fb0072 0x202c5698baa80a3 0x3fc3ff41a98042 0x14602887bf0886)) (q (w 0xf742d7841303b9 0x1824323809f0c5a 0x1cfc3968230813f 0x1e8c2ce82d90c0a) (w 0x27ac3fe84b30416 0x202c01c850d17c2 0x2eac40486470042 0x22745f185c3013e))) (q (q (w 0xbf4010880b0d3e 0x1c3c015420b894a 0x1ffc118c4630202 0x12c43d187fd0886) (w 0x144105880d0972 0x4040154051894a 0x5d405b89e88057 0x200c5748bd28417)) (q (w 0xec14785fd037a 0xe4038811d05a2 0x82a01dc0211016 0xbe421b820b8072) (w 0x1ff401580030076 0xae1bd80510462 0x82c038833f0075 0x133456b8be08077)))) (q (q (q (w 0x82e217846309be 0x1efc17c803b0ffa 0x1441bd802b01fe 0x1d7416a877e8057) (w 0x10042768651154e 0x261c3db85271012 0x1d0438b82fd02ea 0x8440580390c0a)) (q (w 0xac3fd805105f2 0xed4293402b886e 0x18143a0871705f2 0x22740d484ed0f7e) (w 0x202c01c802b101a 0x1c2015c0510042 0xf043fe8b1114c2 0x6a43df864709ba))) (q (q (w 0x1ff44f58ac08077 0x27c038880914c2 0x2f840b7803b11f2 0x6a4276850d0f7e) (w 0x202c01c869f113a 0x171444d403b8042 0x5be0c082f8813f 0xab43fd81410859)) (q (w 0x14744738591139e 0x1bbc134810502de 0xc2c03880f9067e 0xbf43d180211016) (w 0x50404f87fc8283 0x844058039020a 0x1e8c0b7803b101a 0xae028802b05f2))))))) (q (q (q (q (q (q (w 0x2eaa01dc9cf00e1 0x17cc227402b8056 0x84015880a80a3 0x11405981108057) (w 0x4462828baa813f 0x20040d385d30131 0x2a6419840998056 0x268440182ad03a2)) (q (w 0x17141de899d00e2 0x1ff427587fb1292 0x11a425285f10c1e 0x1e0431d880d08c2) (w 0x107c2a0853f0c7a 0x194c01c85050c3e 0x2643d1802b1002 0xbf4010880b1756))) (q (q (w 0x25240c780708283 0x131c4068a410852 0x14c41db874b17c2 0x1e8c2e986530072) (w 0x17fc3ff81410132 0x84405802b1002 0xe40b4889a82df 0x2643d180211016)) (q (w 0x276c0be812e82d3 0x2f8420d86050eba 0x1efc1818b3d044a 0x1fec3c085c502d2) (w 0x5bc29e82cb08da 0xe42ff87ff0a0a 0x200432980211016 0x50404c87a30056)))) (q (q (q (w 0x202c2308baa82df 0x1ff401588010042 0x44429e417d82de 0x194c17e8b3d0b7e) (w 0x5f40a0802b1002 0x84405816f0ffa 0x2642e281688223 0x6b43c083130336)) (q (w 0x50601588010222 0x5043fe81ef1755 0x84405802b1002 0x1d0c3498a5a8283) (w 0xe40a087fb0c0a 0x2643d180211016 0x6bc3ae81ad0f02 0x26601588010222))) (q (q (w 0x17fc3ff85050789 0x26440480211016 0x19aa015c02b1002 0x18a04cc7a30b8a) (w 0x29a00ec095003a 0xfe421f89cd0962 0x2b241c0804307e2 0x18e1a48b57178a)) (q (w 0x44646487630ddd 0x1e84087821f00f1 0x1bfc40640798086 0x50624984a917c2) (w 0x10c599845300e1 0xe041c28b57068a 0x1d0c349851f002a 0x1d0437183ab094a))))) (q (q (q (q (w 0x1e408940158876 0x52434286d1002a 0x2bec1c986a50dd2 0x1a6c34986cd031a) (w 0x1d0437183ab0e86 0x202200ac1350876 0x5424a8141028e 0x63440287f70eca)) (q (w 0x1b8c1dd80870e2e 0xac3fa86050e82 0x91a00ac3630072 0x12a41c986b50736) (w 0xb34164880d00e2 0xfbc1f8801d00fe 0xe43fb81470a56 0x644043837b100a))) (q (q (w 0x87411c82ad0f7e 0x1c44ff827e803b 0x147c1c083451666 0xab459a89f7003a) (w 0x543df81910222 0x1d0c33f818d020a 0xeac25283bb0e2e 0x18143a086e306c6)) (q (w 0x84405802b0fea 0x10bc1bb83730072 0x2ad44e18070802b 0x22bc4d8401d814a) (w 0x11341a284590702 0x1d0c33f801d1642 0x1d043718363094a 0x202c01587f50c0a)))) (q (q (q (w 0x10bc1bb80390042 0x543d184b9101a 0x3dc3da86ee802b 0x220c212401d8a1e) (w 0x27742d985450aba 0x2f8400e8071016e 0x1e8c406850f0a8a 0x12cc25887bf1006)) (q (w 0x543fe815500c6 0x20143fb837306ee 0x23fc3a1867f0d26 0xd8c25287170e72) (w 0x202c30287410dc6 0x202c5d580390042 0x166449740158042 0x312400ec7d306b6))) (q (q (w 0x10bc377850300d2 0x1ffc1b9837701ee 0xdec3fe80d90bfe 0x1d0437183bb0322) (w 0xe4010880b0c0a 0x302a03cc07106c6 0x1a40e980d504a6 0x12443ff88030866)) (q (w 0x1e421d85ff00c6 0x147440287f700e2 0x1ce447f837b020a 0x14b41f7851b1012) (w 0x63400a852709da 0x1b8c1dd81910e2e 0xac3fa86050e82 0xd8c01c80211016)))))) (q (q (q (q (q (w 0x1a400e8b2080c7 0x1bba00ec1910a06 0x4ac1d6407981ee 0xddc00e807881ef) (w 0x35c5df407986e6 0x2eac1bb80790223 0xdec03189850ffa 0x1b8c1dd873911fe)) (q (w 0x18143a0801506c6 0x18e01c80211016 0x1fdc0698a291019 0x234c3a186cd031a) (w 0x18143a087170e72 0x1e601c80211016 0x146c4048a290505 0x202c01c801500c6))) (q (q (w 0x1e401587f50042 0x149c33f88eb00e2 0x18c3d1851b1012 0x5429683f10f7e) (w 0x18143a187410e2e 0x634010880b0072 0x202c5d5802b0fea 0x2aac04840638042)) (q (w 0x214147802d13a2 0xae410d807102ae 0x1a5411c82ad0506 0x2c2412d8149075a) (w 0xddc2e38afd101a 0x13c43ff87fd06e6 0x18c0a78bbd02aa 0xfbc1f883f909da)))) (q (q (q (w 0x146c29685271012 0x1b8c38b83bb002a 0x1d04366869311a6 0x202c30287430e72) (w 0x201401c87f70042 0x1fd40c68363020a 0x104a00ac37b0056 0x18e42388af0dfe)) (q (w 0x1bba03cc0211015 0x10bc4b88c3d0136 0x112c01b8c3a81a7 0x2b5c5f0835101a6) (w 0x118c5c8842f08c6 0x36606c807081a7 0x24b45f084d71959 0x172c57886388283))) (q (q (w 0x4c6098820882af 0x1c20b4c68b021d 0x9b403840cb8196 0x5f6254898882df) (w 0x34623c80d10cb9 0x1c20c7c30f0449 0x73c038419b85b6 0x6be0e380708353)) (q (w 0x1c20e3c28700e1 0x231403841cf8516 0x74e147807083a3 0x1c2070c27301c1) (w 0x30c03840d581aa 0x31e06380708187 0x1c2067c0cf00e1 0x72c03840db81b6))))) (q (q (q (q (w 0x86e13480708397 0xb8a112c27305d1 0xb7c038423184e6 0x98e16e807084a7) (w 0x2692134c9a900e1 0xb24038426d84e6 0xa2e5348070850f 0x1c2147c96500e1)) (q (w 0x295403842c99376 0xb4653780708597 0x1c216cc85f00e1 0x2ccc03842db93fa) (w 0xb7e524807085bb 0x1c2171ca6b00e1 0x239c03842e995de 0xd3655a807085f3))) (q (q (w 0x1c21b1c85b00e1 0x1e5c038437790a6 0xeae1398c508737 0x1c208cc11900e1) (w 0x320c03843ad962e 0xeee62c8070876b 0x1c20e6c1cd00e1 0x245c03843bd95d6)) (q (w 0xf1660d80708783 0x1c21eec273150d 0x9cc03a43f9971e 0x104e1398aba80eb) (w 0x1c2172c27305c9 0x9cc23544298b16 0xcfe19f8070885b 0x1c2114c2730451)))) (q (q (q (w 0x9cc004428d851a 0xb601680708013 0x13ca219c2730aa9 0x1564038443f84e6) (w 0x1661398058889f 0x221a038c2cf00e1 0x59c4f442738042 0x12f40d6878f0162)) (q (w 0x75c17a81a70cc2 0x5741d642cf90f6 0x180c0d682cf0072 0x114e1d68038859f) (w 0x32245c385890449 0x114c0ae86530fd6 0xe416781d70c06 0xb3e1d687fe844b))) (q (q (w 0xb3c4a48bf50cc1 0x75c17a887b0ffe 0x3d43a24225844a 0x199434043ad81f6) (w 0x6b421c44539126 0x10e6301803902ba 0x6b423c84ef0819 0x1e3a206c665044a)) (q (w 0x1ebc206845991d2 0x1d0c33f81d7112e 0x1eba206c4390c0a 0x11660eb889708b2) (w 0x11640d684791205 0x18143a1867f081a 0x89444984530872 0x137c15342cf859e)))))))) (q (q (q (q (q (q (w 0x194c383440d899a 0xe7221cc50905fa 0x10e40d882a701a2 0xb3c2e984790ca6) (w 0x222c189893b044a 0x6c45e088948363 0x2d403b41b19116 0x2d6204836480ef)) (q (w 0xfe2167c223033d 0x290405a43658782 0x26c4cd8406873b 0x14142178bb3152e) (w 0x2d1c18c440788c2 0xdbc22f85f30b9a 0x12641db88128633 0x114e38788cc8813))) (q (q (w 0x1166217846315ad 0x104a235c5cd100d 0x37c4b0446f864e 0x24742b68a4c81bf) (w 0x182445a86fd0f52 0x260457144778a3a 0x20fc2b6847f906a 0x1ce438e88ff08ee)) (q (w 0x8441e86570c0a 0x129406b8a1288ef 0x167c50787a70a96 0xd8c41f883517f2) (w 0x20bc2308bb30ada 0x1a4c38e88d308ee 0x17430287430e72 0x15e432b857315c2)))) (q (q (q (w 0xd9223bc021107a 0x181450d80a504ee 0x1ce43a787a7149a 0x1c7439084bd0df6) (w 0x20d423f88c70e46 0x15b4010883d105a 0x9de2bc8657107e 0x1bf449987a90549)) (q (w 0x9dc304841f116a 0xd8a13bc51d0a0a 0x1743c2847707ba 0x15cc13b882f01e6) (w 0x9de3fa8021107a 0xbfa152c6610f75 0xbfe2ff880b1166 0x22201ec03d0299))) (q (q (w 0x3cc44a40898c8e 0x251c155414d85fe 0xf76539885885ff 0xe7c1cc8427011d) (w 0x324075806911ba 0x3260ce80050006 0x10bc2c285811785 0xede1db84e8833b)) (q (w 0xa9a23bc2c10cf1 0xc942688a9106da 0x256c02788fb06aa 0x11f40ce83370676) (w 0x6762698b2a809f 0x41e39281070f4d 0x6342f382f10639 0x18cc63942f18572))))) (q (q (q (q (w 0x193c29c43258c12 0x2f84282841908c2 0x10bc2ab85bf0ee6 0x23a4406433788c2) (w 0xd3408880dd0f46 0x106c15385b11336 0x43c10b816718ca 0x7bc230842f0072)) (q (w 0x44628380a50b7e 0x44401583a3021d 0x1d0c33f8693014a 0x3cc3c080390c0a) (w 0x10bc2df844d066e 0x11842ab411188c2 0x4465d58111085e 0x1dc20f7c0330ce9))) (q (q (w 0xe430242178802 0xc7410389f4866f 0x1d943ed42078572 0xae44fa861905e2) (w 0x1ab435186c1031a 0x8743fb88050e6e 0x81c2f382b9063a 0xac3fa8801031a)) (q (w 0x2c9c21b42f18072 0x1ffa19dc7f50072 0x91a1a6c5ff0de2 0x2e2c52881f107ee) (w 0xd34276817d0a56 0x1ab417886af0ff6 0x874103833b0cda 0x1e040c685e7063a)))) (q (q (q (w 0x1d043668717175a 0x1fd415c83370e86 0x1fdc01c88050056 0x17fc3ff81111002) (w 0x18145988b2882fb 0xba416e87fb068a 0x1ffc08888010072 0xbc0e741f18bfe)) (q (w 0x1ffc16e821b01b2 0x1ffc16e83a70bfe 0xdfc089402f8bfe 0xbe0be802e848f) (w 0x541f6808305bd 0x202428984110b92 0x137c266851b17c2 0x17fc3ff802f094a))) (q (q (w 0xac3fa817d0436 0x4444008bad0f02 0x1eda00ac7fb0072 0x4444008039094a) (w 0x543ae840103e2 0x1fd40c6817d0ff6 0x20045d687810056 0x82c17440158222)) (q (w 0x5f42ff87ff002a 0x1e8c1448952802b 0x444400802b002a 0x1cec19b40158c26) (w 0x1d3200ac0150e9a 0x2c64401402f9726 0xe9457d805d0fa6 0x226c0528451068a)))))) (q (q (q (q (q (w 0x125438e86e30e2e 0x28c28d87390e82 0x1fd4404818d028e 0xe4402826b00c6) (w 0x1fec217843b0fee 0x138409a81111002 0x544068a010f02 0xa120bec5ff0ffe)) (q (w 0x1142031c063108e 0x2b5405280a70b1e 0x1b8c09780450086 0x129425b84ab0d26) (w 0x146c0a387430e82 0x201403188090146 0x1ffc21787f70072 0x1fec00a880d0bfe))) (q (q (w 0x20040be87a30302 0x18e01587f50222 0x18e0318bad0f01 0x372051c02b0fe9) (w 0x34c1b881eb0a1a 0x118c00a880d1216 0x17fc3ff842f00c6 0x2d429c401580f2)) (q (w 0xab4465825280c7 0x5446b81dc81a7 0x22e201808a8223 0x31820bec0b712fd) (w 0xae446541dd8572 0x18140f8c7430cfe 0x1fd400a80390ffa 0x84405802d0056)))) (q (q (q (w 0x4463c08111101a 0x4444008155086d 0x1d0c3a086930e2e 0xe440286051756) (w 0x8440587fb0fee 0x3cc3c080150ffa 0x446010880b1756 0x442105c0211785)) (q (w 0x9b401641118ad6 0x9b6175880684d7 0xa16010851d1446 0x1652144cadf0b69) (w 0xaf44d04205840a 0x129400a87fd0f46 0x171216ec0a30222 0x17fc3ff82dd01e6))) (q (q (w 0x543fe80211016 0x131c37e8be085bb 0xb74406811109ae 0x1bbc2fd803a85bb) (w 0x3c432280e707c6 0x110c5ec40e788da 0x2034135878085d3 0x1ff418984a509b6)) (q (w 0xb741748111002a 0xbc30c426b8146 0x1294010880b0572 0xac3fa80390222) (w 0xbac57f402f805a 0xffc5dd880905bb 0x149c29686c709da 0x2e415b85970dea))))) (q (q (q (q (w 0x543fe8039030e 0x1efa174c02b0fea 0x2acc0bd878101da 0xac3fa84a50a5a) (w 0x181403c42f187fe 0x202417887130e76 0x133c2718be1108e 0xe401682e90f46)) (q (w 0x9ac4008111094a 0x37c3ff880d0ff6 0x15ac00a87fd005e 0xf3415c80f6805f) (w 0x1fbc155829c81ef 0x167c2588b7915d2 0x2f82088c17b11a6 0x1d74092831906a6))) (q (q (w 0x2024293825909da 0x11c407687bf1722 0x55c16640ed86de 0x49620a85af124e) (w 0x122417684f70b45 0x1cb451187df0d6e 0x1cfc25386cd0e2e 0x18143db87430e82)) (q (w 0x1fdc01c8809080a 0x543fe802f1006 0x7ac2e4846682af 0x15c418c82a884b3) (w 0x175a135c50508d2 0xc6c15d83cf059e 0x1cfc366872d164e 0x1efc2cf86050e86)))) (q (w 0x59c0ca880d1016 0x1914325875d0ed2 0x9ac29c8b810a76 0xbc4018039100a) (w 0x15c440480f30f02 0x1414234802b0fea 0x135c571073a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(4,702645114753835061),(5,119860593524871),(6,119860593524883),(7,76472860120873842840051777),(10,1745064),(11,1315106069726666765),(13,876630),(14,4361245489508903837087314719416453),(16,249),(18,8117414157133615939717),(21,1581224),(22,1876020),(23,1876136),(28,1376313),(29,103366039478324),(30,465521675725584822268471689356),(39,8855468603404606578841),(40,1130522268021588116),(44,7896107267044367990837),(46,16107888772),(49,633897843965326331746319007945),(53,71334740884036637108084869),(56,126035128889805807785943092),(57,4462669919647822609087602692882577),(58,139098422173749),(59,123709353959544),(60,1376376),(68,16980123821),(69,4462526301070741855843290250944529),(70,591788537418144567137638875270),(71,515045321926098099812703469702),(76,12544542660632001650773),(78,139103322202328),(79,10330505474840029503493),(80,846764701413171340),(81,1376320),(83,168797668150216573936684183442075429158916),(85,841887784256970507512711421961),(90,1080987620258488521),(94,7969952822025702842501),(95,309519165702374330993159348249),(97,86321663205428),(98,1080981019094589574),(99,117107988783156),(100,4868332968512300235693847414374533),(101,86321931657268),(103,84122639835188),(104,1013427027905290373),(105,93096623014094390426009625),(106,86321663090740),(108,117108525670452),(109,117107988668468),(110,626464763342037829934531534982),(111,8322211925),(112,7822104116319625445429),(113,1121517267924459716),(115,626465669888788042173375520820),(116,563003286044024861),(118,7140002456691424123854189960593440),(123,517282369375194297971451101774061398040608),(126,8855405546411947974813),(131,544757093492074487237017059356),(132,15101288641),(133,65894427121817113412665477),(136,4650184512237739215265094128671418881415774239),(138,25692182676224067458203656),(140,106115557040180),(141,1458351),(142,869261256052768820),(145,2150128559605231334346751075393563),(146,77380587633869975967047837),(147,72543150154257864512987270),(149,1711436584253612092),(150,9224371956933029240979),(151,1697887847991943176),(152,59152795997937835065906883735360798724),(157,711647910324084761),(159,139103322153119),(160,5192923329040788679467652812701856),(162,124258908225708),(163,36574175444404036694376480),(164,29231426687488808817556849196952186265974580961305),(166,136349710483541),(168,84628312538155611974737940),(169,86440594444905540514693134),(170,58491711151697928791387780509860093977),(171,594261998205955297114759356433),(173,117661972242516),(174,9150548914448850427957),(175,140752589545662),(176,9335169515514951745656),(177,37783101264009320020279328),(178,67102393593621030745907342),(180,1873528233459392532),(183,12013690932),(190,693272114366997164340728242193),(193,96718677764131257143500817),(194,711654512695975969),(199,17181663391),(203,9335047910078071242909),(205,103915459944500),(206,9335047914476721348704),(207,4095654608808867905580),(212,95118829854772),(215,95119098552372),(216,963876433397809238),(219,103366039601204),(221,8265145769249180598430),(223,954873083440439365),(224,11363649243757330726917),(225,1657456611449118793),(226,1315106069726666756),(227,103366039732276),(229,92919806599220),(230,125906699231284),(231,97867541938228),(232,95118292983860),(233,103365100077108),(235,16980385985),(238,15385147554160794050585),(240,2292184664665230442980263334379552),(241,12550766758),(242,15168299143),(243,567044850418962585529831628948),(244,548888),(245,981902929958609095),(247,15089756444153048276996),(248,113945870567538933316886553),(249,3910993502291873857566),(252,76472675441731484377055377),(254,13577312605487504162893),(255,12483674284),(257,792374714829082662683344633876),(258,96718529974004236085993504),(259,940931148534436962450360606752),(260,13135396887102293966852),(261,1753256),(262,3925099952609621026552091478920976908415139868),(264,74962256325244460224544966),(267,12986944728737325260817),(268,8855513638850856059080),(269,1466420),(271,10551960975468025610271),(274,8301998720050741059670),(275,139104932823228),(276,9297843628468399939605),(277,102762421323924269040902169),(278,140752589643966),(279,240180014953567493365180866580),(280,7084401006900166230069),(282,131402243891334),(285,34154847935023598847336465),(287,1387144422915022873),(291,84627796074365792395984921),(295,4462608014786180301107984052879496),(296,139104932839644),(297,139100905775156),(300,633898145938499794024397373641),(301,940931148534558564588303261728),(303,562996687027806233),(305,139100905906228),(306,1080969476235993256),(307,4464548945789972586516),(308,12617809972),(309,1013428127148605597),(310,74962256325242260932788287),(313,14228062292),(315,123709488103488),(316,13134568224770119606293),(321,1134999475543613501),(322,53173988199028072483942336915738918929),(323,103915527053364),(324,76473782494108525299753117),(325,103363288014900),(326,1080950232232017972),(327,139100905914420),(338,136353804419100),(339,131956026753228),(340,1080987620459790493),(341,14020088505352482988085),(344,4464494902595920592921),(351,1711436585461260333),(353,8855513638850856026253),(354,140754468659407),(355,933482354495174349697369899056),(356,140754468446260),(357,1116996070674464820),(358,139100905914525),(360,124807187562548),(361,1013427027301343385),(363,8855428066060292235474),(364,92918665748532),(365,139104395968564),(366,139104395968575),(367,959364588843016244),(369,564567155770944674382266662964),(370,5111711971772292256281481385705525),(371,1139542661952815261),(377,117660630065216),(378,16913186940),(379,12953575596),(380,968391031362986036),(383,309517654212968340239942066196),(384,963836846482661433),(386,12819202207),(388,12986944724889504325663),(389,4612231007312170688537),(394,96718234826099057001693229),(396,999917878962151625),(399,131956496408733),(400,9445872500154771898583),(401,120410818732189),(402,139103187992767),(403,990910679573217413),(407,124258706833479),(410,140752388317374),(412,16644776003),(414,106390084249001693230407705),(415,12953116724),(416,19647332230746031970844692),(417,1693471115756355649),(421,1139542661952872654),(423,11953940565911115702276),(428,1031444175731146949),(430,37783396267791063818936345),(432,1026932878649892996),(433,117109330845748),(434,92919269851188),(435,28412966823206172338888711),(436,99143944872889204607623236),(442,4464566979983315640376),(443,139098758258740),(444,9224335917139552092294),(446,8052809881137044401676432707887125),(452,16912687228),(453,12101573059248096747537),(457,15053020595190753755202),(459,114852565058370486040698917),(461,76473450434668909953187892),(464,12986944723789791436832),(466,1477232909882040388),(467,14430019716),(469,8264825944947502260245),(470,117658415562838),(474,5608481308422950846488),(475,9298167940976811319452),(476,1261038684137005061),(477,626455393059919477110750642228),(478,76472970796802796344737844),(480,860280448097615924),(481,1153060609606656188),(482,783716505653289012),(483,14352044306644888551455),(487,1657386792527716400),(488,2150158271677700482952799449350159),(490,1657386792527716423),(492,990910679707459794),(494,37783101282021518969634833),(495,7637744768020833730696),(496,7822284264151601283133),(499,139103590539457),(501,17614096554156082378927485722017472516),(508,12752068660),(510,13577312605488041173069),(515,139103322169557),(516,9150589484786903531640),(517,981899631222128785),(518,1080985420899664029),(521,702645114753810485),(526,72845344589573134576918664),(527,139103322169534),(529,29319845686883078707027988),(530,139104060407996),(532,972894630654926900),(533,4462669919647822757706390396108945),(534,4624924244112600568734388862353461),(536,8117535783463834329221),(537,5111761502976050173704969630416949),(540,1013428677307277472),(543,45943645586220256833249297),(545,1376343),(547,17181450415),(548,140752387981484),(551,9298118361792853803060),(553,5030582340612753309935096401281144),(555,436896997912944672),(556,118211795869897),(558,14966915271),(565,74962256262190765631340734),(567,544758907139085328025174319157),(569,12987070831176427577376),(570,1153060609002676381),(571,15385147538217069944852),(573,66499000721093323551645828),(576,1531292599292960835),(580,13577312604388260847633),(581,131955757621360),(590,995397782834733202),(592,1135030266232471759),(598,1531292598890307652),(605,1878069770868924493),(607,2150173130585465956269840052797468),(608,12839492374438441771036),(626,37783101282034713646080029),(631,1013432526067826774),(638,262472003637517751443241058334),(641,995412629462950021),(647,1139531116677685405),(648,34714589253346086510867337332210799097867137384480),(653,299615645240548861401681559577),(658,544964694117654548),(660,29231292883013629463020623470289966920219263909897),(683,1013428677844287695),(685,972894631259168916),(687,117657945710616),(689,136353804714048),(691,9298113844446847803421),(701,3579051200252807127069),(707,9150598490336890331256),(710,20605326109423714648438051064108302364),(714,4464404833902378024992),(717,14647097636781151133702),(721,279807395833728110513388732462),(722,309519165997544756919495245870),(724,122406174444903459155132420),(725,1711436584655921197),(726,1139548160047956161),(731,1139547059529613432),(732,9445872489157440684189),(733,1135039063399366828),(734,1080994217999302828),(744,132506252222621),(748,16912449560),(752,954848891298914397),(753,29319919442341872734969864),(754,963857191877648518),(755,96718677692073663508422681),(756,11363757335096391540756),(758,1657386791655301168),(763,62870636581019528467644549),(768,10330559518035558006809),(774,1117015317564457080),(778,1711436585126076507),(784,5829873724570430832665),(785,1878047778421514265),(791,4612194980717128228937),(804,16980123837),(812,2398346974699089764372),(815,36573585004460896854409247),(816,117658214146076),(820,1751936540138848260),(822,1751958533056086060),(823,1787965337157812228),(824,10330428911995687510041),(825,1823994134176776196),(827,229254349103172),(828,1878034033720860692),(829,187475121897532),(830,3514653),(831,3547445),(838,3449113),(840,3514649),(841,3547417),(842,262470492037476332793191841836),(843,3547421),(844,3383583),(845,3547423),(846,3252517),(847,16980238529),(848,1535760462040702996),(851,1783483730447679532),(853,1819512527466643500),(854,1842030525603495980),(856,18610672720312785016853349397329739785),(860,37782326446708430479990809),(862,8892344075504718160017),(863,77380144799411771899830473),(865,1153060607929057437),(866,16980385951),(870,3547457),(871,3252549),(873,3252551),(875,3318087),(876,3318109),(879,1481746407194722384),(880,24181209923202908223119368),(881,3514697),(882,14942340130748496445506),(883,96718234826099057001496593),(884,14610298737421724516418),(885,186922681524277),(886,4612122919274464018492),(888,122060220833993),(889,139103322153117),(891,34156213124710336557350944),(894,16980385999),(895,139104395894989),(898,139104194666711),(901,8855464062965433344030),(903,8117540287063193264261),(907,3514721),(910,3416421),(915,702645111263600673),(917,381133865048005235161358487826345784188946),(918,3481969),(919,4464621025926817800248),(922,18777495616069006712212121279420448798),(923,479138343962291102634094280808997119688736),(931,684627416702812184),(932,229256563884092),(938,1008926177124515936),(940,1017922379920539814),(946,12986944720490987782175),(948,756683909819277361),(976,14647043593583743614985),(987,4464548965584470474784),(994,711649014467035166),(995,1139534414205222942),(1000,12986944727638283509791),(1001,8449599695888791535749),(1006,2213861519563484799001),(1009,96716463925153882997776413),(1010,74962293115141568198664312),(1012,382842805724381204),(1015,37783101241484723672686624),(1027,74962256325242260932788414),(1032,1531345376119529545),(1033,1117012568181407864),(1040,123151745007640),(1045,136349710581880),(1057,140754468700333),(1059,139104395911375),(1061,14161526950),(1063,633901773527669425848832401556),(1064,1603420021110743107),(1067,1564844),(1068,111225787599526599590420497),(1073,1116972980930379896),(1075,42540427933789595742189732397735125202),(1079,8855464086055177527368),(1081,14610298723676822274079),(1101,544966343385096212),(1102,16980361409),(1111,139104395968732),(1112,1139536064949289024),(1116,140754267390145),(1120,5132068674705623946038599567777845),(1121,8194885795656482901275589967519776),(1123,4612194980716792684617),(1124,66498779238544706290983045),(1128,15384967399179978973213),(1129,3416445),(1131,139103322210519),(1132,266422980858390115386966706379073445390980647907229724),(1133,123314344747336099095494722),(1135,1130524467246309524),(1136,9150485859658302169097),(1137,140754468831452),(1138,66498779337617298539855896),(1140,11363757330148387692569),(1142,139104932954332),(1143,12987016787980898795549),(1144,17614238573113873849913672600012554271),(1145,5132068672287477158941551637012628),(1147,12986944727637813633041),(1150,240188780329896536974230421536),(1151,3416405),(1152,1013428677844287623),(1154,472918787079029052231194509337),(1155,10201137176),(1156,3449173),(1160,10330613570577136558097),(1161,7969952819276588228756),(1162,968384434159108228),(1165,4612194985665198948412),(1167,1878056575655550996),(1168,990910679572783251),(1169,130856783429798),(1170,3416373),(1171,9445872508949925167261),(1176,7969952819276588228755),(1177,139103322226863),(1179,9335178530960543432861),(1180,34156213174251582665654304),(1182,7895909108658213396501),(1183,9335052421375286984858),(1184,139103322153148),(1185,5192923328738667914020240177209492),(1186,9445872513899338244253),(1191,37782326334113491791937556),(1192,14020088508101866258492),(1196,711652310518341665),(1197,131951194325124),(1198,3449161),(1199,29319919473868721810046984),(1203,37783101264017566357487648),(1205,137454927200415),(1208,972894631594926228),(1209,106115557081245),(1213,139104395698333),(1214,118761685926095),(1215,84627500890423567606513681),(1219,12987016787981905764384),(1222,16845750444),(1223,37782916652445147639250976),(1224,37782916652441848634540064),(1227,1531279404817883209),(1230,37783101282028116576018457),(1233,4612122914324849532953),(1235,1080994217999245484),(1241,8264843959344669401113),(1246,563009333559468052),(1249,11363487114170745462804),(1251,1116998264529788953),(1252,141303955292272),(1254,1531279404348022804),(1258,140754468446365),(1259,2695449),(1263,864776896871931929),(1264,139102986444957),(1269,1139528917520589001),(1271,19647332217230833632878612),(1274,1711436585125814325),(1276,2213861519563484766228),(1280,1139528917520195737),(1281,1927573629621936148),(1282,62870046267194771252543621),(1283,4868332964281059952614886513688712),(1284,5192923331761425220963724154306720),(1285,186926976696405),(1286,4612122919271846371357),(1288,309519165702428384634585186336),(1290,96718677547953527026221088),(1291,19647258430254538794672148),(1292,96718677547953526690521113),(1293,1711436585461653564),(1295,563009333827764284),(1296,562996687027806228),(1298,68725181423645),(1302,1878069771674361916),(1303,132506050896044),(1305,12101573059248230899720),(1307,117658348617861),(1313,136353871331448),(1314,137454054727873),(1315,7969952794534355206277),(1320,123314603042287727034376258),(1326,16174817457),(1327,7969898751339095335045),(1331,12953469094),(1338,1153058956312453295),(1340,4868293345967529398097962876371080),(1343,9298185943824139460677),(1346,309519165702428384634584989728),(1348,137453853196399),(1351,140754468847788),(1357,137454927200428),(1358,119687825583426245512011807),(1359,11946786982),(1361,2535581005434108737882547497992209),(1363,140753663410348),(1364,140754267390015),(1365,125355601207437),(1368,5132068674704774976970396268994613),(1369,106389641527147772022104089),(1371,12101573072442572177416),(1372,8301994206003068993669),(1378,12986944727639021322271),(1380,1531277205727518788),(1381,12986944727088862855199),(1382,10330559518034148663315),(1383,1080994217999442092),(1386,10330469446041399926804),(1387,972895731106570441),(1390,12987016787981905797152),(1391,137453853073567),(1392,118210385412126),(1395,106115489988768),(1401,1117010915759259768),(1402,136354475016279),(1405,2515281262251981731506388558430236),(1409,138552894587004),(1411,96718234826097957221539872),(1413,1004420927289032734),(1420,107607384908446781919535136),(1422,544966343385096200),(1424,990910129817288852),(1426,108312969494662),(1427,96718677547955176494858271),(1428,12101501001654058819601),(1429,123159664599136),(1430,76171551124774360572231870),(1434,4464404832802597896224),(1435,1603372184301772868),(1436,4464404833901908041753),(1439,15089733919008555704326),(1440,106397573627092320303743008),(1441,139104395952316),(1445,4219251282054889266484086431613062),(1446,137454054547615),(1448,19647332235249630188871700),(1449,9335169515514481582200),(1459,1004420928631373854),(1460,1004420927825969182),(1464,13577366650332836921392),(1466,12987070831177568526368),(1468,1878069770600489028),(1471,13577312605486161862673),(1473,7969930299079227113607),(1476,53198639737299335484866695),(1477,1585320401457225760),(1478,12986944721041146249247),(1480,120411020517574),(1483,16980582616),(1484,119859250970779),(1486,12987016787982040137801),(1488,12986944728737324933137),(1495,140754200223945),(1497,1139534415213011077),(1501,96717644530288698296041501),(1506,12101519022649973981192),(1515,15089945617330784911409),(1517,15089914069593136472110),(1522,1589824000480419869),(1526,977398225181523992),(1527,206716306726965),(1528,981897982155882520),(1532,10330428911995620401177),(1533,792726454291046533),(1540,7121298999746992775313),(1543,25692072022796618007052313),(1545,13577312605487772540976),(1547,61151627840759837748313713554005360657),(1551,131957302001805),(1552,12987016787981436035104),(1554,1130524467044843668),(1556,13355860100),(1562,9445872508950931800237),(1563,20737630264),(1570,14905446628856040955950),(1571,990909029500002437),(1574,972865490711109768),(1577,140752388079727),(1579,96717644530288698027540505),(1584,15384967399180247408665),(1588,53199193144132843315757192),(1590,1711436585125765173),(1591,93091309955436014677196853),(1594,140754468716764),(1595,1657386792661942317),(1598,17614096554156082120668585983861948447),(1603,139103322226845),(1606,309519165702374330993159118865),(1607,136350113235064),(1609,15975173132596656939016),(1612,12819341489),(1615,1139542110183596189),(1619,1117016417612955768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b411182a10b45 0x315c59a85df0bba 0x1cfc39687430d9a 0x18143a087170a56) (w 0xc40a94223831a 0x226c0898695014e 0x4843df84f70772 0x102c21a893f0a1e)) (q (w 0x8f43b482410a56 0x88c349869b0e2e 0x12bc3a18741101a 0x181425284b1094e) (w 0x2014010880b0f6e 0xbc40187f70072 0x1fd40c685711012 0x1ff413588010056))) (q (q (w 0xfbc0798781002a 0x1d740ab80788063 0x145c28687bf0816 0x1fd40c685710062) (w 0x1e0413588010056 0x6a402e403181e6 0xa7c14681ff03a6 0x2b2c1c9869517b6)) (q (w 0x20c03e823d0f7e 0x165462b875d0102 0xbac14283ed040a 0x1fdc402846b0b9a) (w 0x30843a186cd0062 0xe430287410e2e 0x543fe80211016 0x20040c685711012)))) (q (q (q (w 0x1e0401587f504d6 0x34c1b583c901e6 0xe430287430cfe 0x543fe80211016) (w 0x34a041c0f30f02 0x34e30287430cfe 0xac2090c6930c01 0x63400a87fd0072)) (q (w 0x7ec1328b4a82a7 0xc02a83990266 0x6440ea85bd000a 0x74c1de814b042a) (w 0x1d7460f889b014a 0xb9c0698c170c56 0x1c5c0c686090106 0x181439f872d0e82))) (q (q (w 0x54c00a87fd0072 0xc4010880b005e 0xac3fa826b1002 0x3cc3c085711012) (w 0x44430a87348063 0x234c2cf833d16ea 0x1d0438b8c210e72 0x74a02ac18d0c0a)) (q (w 0x226c052843d166e 0x149c173862b0b3a 0x34c01884ed0a26 0x54c02a880d0c12) (w 0x1ce43a0871d0e2e 0x634010880b0c0a 0xac3fa826b1002 0x200c3fb8039100a))))) (q (q (q (q (w 0x115400a87fd005e 0x15c440480f30f02 0x1561ff858c8063 0x1ff412988110c55) (w 0xbc40187fb002a 0x85c024408391fe 0x43748683074a 0x247c05b80ad0b36)) (q (w 0x1262d088ff1592 0x1c1420f8c9f0c59 0x122056c4db0c8a 0xce1ff83810066) (w 0x2adc01980bb0381 0x182404180ad1002 0x20142ce859f101a 0x1d0c33f81bf0fee))) (q (q (w 0x1d0438b86e30e72 0xe400a87fd0c0a 0xbc40180310ff6 0x1c742a5802b0fea) (w 0x6fc01c86050e72 0xbc4018031002a 0x249c0cb403380f2 0x211c321897b1686)) (q (w 0x2032024c0331012 0x181439c804916f2 0x6fc01c80211016 0x1ff4018802f1006) (w 0xc840a04049802a 0x1e63c081a108da 0x181440684bb0e71 0x842e3880b0e0a)))) (q (q (q (w 0x200c00a87fd0072 0x20040198809005e 0xf2c5e240838092 0x11b408f40bb870e) (w 0x82405587810342 0x640df871d0fee 0x273405280491002 0x1ce447f802f1006)) (q (w 0x543fe80390c0a 0x202c02080310ff6 0x2ec09840ab8042 0xe6c40684ad0156) (w 0x1fdc40281bd0032 0x20040198809037e 0x1b8c38e80830092 0x200c4e680a50e82))) (q (q (w 0x181439c88ff005e 0x1ff401c80211016 0x153c01887fb002a 0xbc4018015037e) (w 0x202c30287390e3a 0x20e01880390042 0x11b4282864f0a79 0x19dc3c084a50342)) (q (w 0x6fc3fe82b918c2 0x20240178803002a 0x1ce402488010066 0xe4010880b0c0a) (w 0x1e2055c0830062 0x2ac406865b0c46 0x202c30287390106 0x6fc3fe80390042)))))) (q (q (q (q (q (w 0x20240178803002a 0xc402488010066 0xb6a018c20b0146 0x12f433b40338a0a) (w 0x1fd44688033101a 0x1ffc01887a30056 0xbc40181bf0886 0x543fe86050e72)) (q (w 0x15c4010880b0072 0xce05889cc8057 0x200c01c83750ff5 0x8440584b3005e) (w 0xc43d180150ffa 0xae01588010ae2 0x1c5c3fd80ed0131 0x1ce43a083ff11fe))) (q (q (w 0x12cc0c386050f6e 0x1e8c00a87fd0072 0x202c22187ff0062 0x12601588090042) (w 0x200c406828312a1 0xac4048031005e 0x110c18c87fe80f3 0x2d400785388107)) (q (w 0x1e4322809d0106 0x200423488090a0a 0x234c22187ff0092 0x202c01c86050e72) (w 0x18a041c02b0042 0x11a42828645013a 0x1ff425e880d00c7 0x129401887a3002a)))) (q (q (q (w 0xac02488010106 0x1e2041c4430ffe 0x543fe880d097a 0x3a03cc0310f46) (w 0x8cc63a828f01ce 0x1c1420f8645013a 0x234c03c88090a0a 0x2344019878108da)) (q (w 0x202c302873911fe 0x20c3fd802b0042 0xbc40180310f46 0x200401c80150ffa) (w 0x5622187ff0092 0x28a007c4c7001d 0xae1248015802a 0x74a017c5ff0449))) (q (q (w 0x16cc15340318396 0x189c56786288093 0x7606b801c80f3 0x227c45e818d1429) (w 0x1e72041c83b0f32 0xec3a340999442 0x17fc180810101f2 0x2763c282970436)) (q (w 0xab433d8997120d 0x12f41da81ce8147 0x86c18081010146 0x1d1c04e82970396) (w 0xc0407c80390202 0x9345fd40a38f0a 0x1e7414782d903b2 0x40407c87470146))))) (q (q (q (q (w 0xa5c01c85ff0602 0x2763c9809d0f0a 0x157c08080f90e8d 0xe414b80a386c6) (w 0x15fc04e878d0f0a 0xeec149409d8072 0xec00f828f03b2 0xc0404c821b00ba)) (q (w 0xa5c01c83b50bfe 0x2943c6809d0f0a 0x26416c805c8133 0xe42ff83010202) (w 0x28c3c28297013a 0xe63c28039052e 0x263a04cc3f90029 0x28b204ec2bd02da))) (q (q (w 0x40414640a38572 0x1ce405180150782 0x167c04e877b0ba6 0xe4187877d0f26) (w 0x1e3c17582fd0f0a 0xbf401c86050bfe 0x2ae2b68014813b 0x73400a409d813a)) (q (w 0x1cdc3b288f08163 0x2ee0ef8014816b 0x1e64069c5730029 0x4c0f7409d813a) (w 0xb1a009c3870702 0x12c413940e7931a 0x1ef2076c021117e 0x52088c5e10ace)))) (q (q (q (w 0x167449c405b80b6 0x1d0c3668510823f 0x1d0438b873911a6 0x4ce0e580148263) (w 0x52018c0310029 0x13400a4141835e 0x54e2c18014809b 0x520abc1ed0029)) (q (w 0x33c018419783b6 0x33e2fa81b68063 0xbdc0ff8a750659 0x1ec40b5876c8353) (w 0x520b5c1850f9a 0x219c31241198232 0x222c0108af4830b 0x27ac06e81ea836f))) (q (q (w 0xf206ec371085e 0x7dc0cd806d0142 0x1f2c2ff87d6807b 0x26618780988337) (w 0x18d431882a90a79 0xb44108848d03ca 0x32c0d78c290af2 0xa1c16f80d5051a)) (q (w 0x46c2b983c110ae 0x59c10d801507f2 0x74a0d7c02d0042 0x46c14380a11556) (w 0x26c1b2802d0436 0x1df204dc167035e 0x1dea050c17f02da 0xa920d7c0a10c42))))))) (q (q (q (q (q (q (w 0x66c04d802102da 0x29e204dc0990042 0x193c171828b0a6a 0x86c08d8449050e) (w 0xf40348365005a 0x1d1c1da87570337 0x59c189817302ee 0x28408080f90a0a)) (q (w 0x26404d80f3035e 0x4ec06a819a8143 0x6bc050877d0f8a 0x3cc28280f90202) (w 0x59c18980990136 0x1f340b987908137 0x3cc07f80a192b2 0x26c04c80a08277))) (q (q (w 0x2cb4183849c8133 0x128455581bb0286 0xb7c1e280cf05c6 0x32c08d8365050e) (w 0x26407580e506ee 0x840b383130436 0x26604d813b005a 0x32e0c3817b0f3d)) (q (w 0x32c410816d0f61 0x26404d810501d6 0x1c9c4d987908197 0x26c04c80cb019f) (w 0x1f5c0b9879a8133 0x32e16c80148137 0x4ee3dd817f0f35 0xf0a0a1c14104d1)))) (q (q (q (w 0x144c15341778c12 0x29445c6417f8a1a 0x5ec15a8bdb0d2a 0x6be1a486228337) (w 0xeb20ddc50509dd 0xf6c20441bd81fe 0x42e06b810a837f 0x67a0e0c6090b59)) (q (w 0xa5c4e1419f8b26 0x7360108b2c8397 0xd720eac0210421 0x41421f41d98536) (w 0x77e010880683b7 0x93a0f2c2b90cf1 0x63411741998332 0x7be12a801483db))) (q (q (w 0x520fbc2570029 0x97400a41c98392 0x8262c28014840b 0x52105c5790029) (w 0x92c00a421184c2 0x17e02f8014842b 0x52030c0610029 0x14c00a405780ae)) (q (w 0x56025801480a7 0x256a025c4a91589 0x84431421781a6 0x234c09581308447) (w 0x1c5c29683cd0e72 0x30dc0e5412b8e82 0xf42098c0af0532 0x2b2c4f7852b043e))))) (q (q (q (q (w 0x190c23a415982b2 0x5641fa8c7c8397 0x2b2c34486990a56 0x5d408786930e36) (w 0x2d4c218888682b3 0x2ec533421f872a 0x1ddc4708a32844b 0xd4049422f90ee)) (q (w 0x15c55c4035812e 0x313407782168127 0x8cc01b82168467 0x6600c81c48493) (w 0x2fc20e2c1c902ad 0x20c2125c4c509a2 0xc520d8c2970362 0xb340a5424d856a))) (q (q (w 0x93e05482808297 0x11ea129c5030e1d 0x11641298b91099a 0x3bc072821684ab) (w 0x976523823284af 0x85c0f780570389 0x17e42fd8271028a 0x98611280ef0176)) (q (w 0x17e43ac820b06f1 0x2ec0fa81fb0bea 0xbf4130822501de 0x1b400a8b8884c3) (w 0x5dc3aa426583ee 0x1924162889d0a1a 0x133c63a41779656 0x12447142698a1a)))) (q (q (q (w 0xf9c0e0834b0a1a 0xd2c22d81848093 0x10bc304869f113a 0x3410b40498092) (w 0x131c003c0070016 0x75c417400b89ae 0x2e0058c74801b 0x2320c2c505058a)) (q (w 0x250a046c00300a6 0x2a9a070c12d01c2 0x7bc0ff412d986a 0x18f419886110b9e) (w 0x39412441c18c76 0x24e23c81ad0126 0x10e412480d1054d 0x42423c81ad01ca))) (q (q (w 0x57c11682a68213 0x24297855a82bf 0x29140f781030666 0x9bc0ff8b4d0c76) (w 0x111c18f85f504e2 0xbf40af8109044a 0x13402b82168013 0x42609981ce809b)) (q (w 0xe20afc2990561 0x70c43841ad8532 0x50e13181428387 0xb240a180b100f1) (w 0xa6c01c40798c12 0x2c65eb83928073 0x4ac29341498292 0x1c5c42285e107c2)))))) (q (q (q (q (q (w 0xfc43e8422d8e82 0x321c4a281ba8493 0xa9a0ddc6090c8a 0xd404a806f00fa) (w 0x106c20782a6806b 0x204003407d806a 0x7bc01580e68103 0x552073c32b0472)) (q (w 0x1c5c3a186930532 0x263454442638e82 0x8e40f7802b1826 0x494003402b8656) (w 0x1824321884704d2 0x9a62e18c76824b 0xc72135c3f51719 0xbbc176819b0162))) (q (q (w 0x308413586e51186 0x23fc37587430d9a 0x1d0438b8acb0e72 0x1434267812c8337) (w 0x211c0e5897b000e 0x5ec0cd412d8c86 0x72e10e81f28337 0x6840308a5f0465)) (q (w 0x65c14741f38906 0x215c02e82930076 0x74a01dc21b0286 0x112415681411416) (w 0x12c429384ed0256 0x1c5c39c88ff0902 0x26604c821b0e82 0x1812095c25f0f61)))) (q (q (q (w 0x22f204cc0390132 0x96400342338076 0x1afc23484d90992 0x181212cc5050c9e) (w 0x1eb40c38039045a 0x191403c422d905e 0xa4464c815680f3 0x1f640ba879c8503)) (q (w 0xa161028c088507 0x66c145c0ff0ef9 0x6c30280f30f32 0x1e42147c29708aa) (w 0x1e12147c28f01e6 0x57a147c28f01e6 0x273444c415f831a 0x1ce447f815f10da))) (q (q (w 0x2dc14c80ab0c0a 0x18141318ae082bf 0x57c414882d1066 0x115400d828f0532) (w 0x66c07587ca82bf 0x181444788930f1e 0x66e14b81b70bfe 0xa241d283491119)) (q (w 0x13b427e87af0dc6 0x12cc25787410f96 0x98c0a384a5094e 0x224c304851b0c0a) (w 0xbd402c8849111e 0xa5c0c689a301be 0xbcc0cd8b2b020a 0x19140c2405982be))))) (q (q (q (q (w 0x6160d788a882bf 0xa5c0cdc1731135 0x3fc3ec4263816e 0x1542ea426384c6) (w 0x1c2ce849306ea 0x170c3bd85b9015a 0x1bf449988d1060e 0x1e74322841f0e0a)) (q (w 0x17fc00d80f30f26 0x1bac39f872d0a0a 0xa5c302873911fe 0x28b4079879280ab) (w 0x181439c80550572 0x3cc3c58799052e 0x1c04680e080ab 0x16e40d2806d03ee))) (q (q (w 0x6bc3d9876f13aa 0x24cc007830710ae 0x107c38286c50dfa 0x141407986450c12) (w 0x3842f4826281c3 0x25fc33f823f0e72 0x1d0c3498055016e 0x16414b80ab0c0a)) (q (w 0xa5c3028739030a 0x38602c80ab00aa 0x7c443c819b0f8d 0x181402a80b701c2) (w 0x9dc02c82970156 0x3c361405580b2 0x234432286610dfa 0x2ac44680a305ea)))) (q (q (q (w 0x224c14b83430e72 0x1642ff80550ac6 0x156069820b0c06 0x6a202cc0f30359) (w 0x38632386490112 0xa0c3ce82290a49 0x17d413780ff01c2 0x38602a822501e6)) (q (w 0x384451864702ed 0x18bc3c940e180aa 0x26f20bbc78b0f32 0xa6405b82670e16) (w 0x3cc07f80ab02ee 0xab4142417781c2 0x5c433f876d04fe 0x18143e6889b0e86))) (q (q (w 0x1e441d580ff0532 0xbf451280f30f62 0x38602a80e102ee 0x3820b8ca890ba9) (w 0x2240a240e18416 0x894223884b0bf2 0x22632382fd0176 0x5de070805505ea)) (q (w 0x616070826100a9 0x22340ae837510d5 0x82c30180ab0bfe 0x3840c28b2b0962) (w 0x2912070c0d302ee 0xbc0aec2250bea 0x442017c05501c2 0x215c14d851b03a2)))))))) (q (q (q (q (q (q (q (w 0x176441f88a310f2 0x2ec01d805d0526 0x82c01782330436 0x20b4317883480ab) (w 0x4ac41940998132 0x20ec12f87b881c3 0x2740e880e10132 0x404149821710ae)) (q (w 0x86c05d802d01f2 0x184c333802f01e6 0x156105860300aa 0x15204ccb790e71) (w 0x7dc04b405581a6 0x2a7a036c19100da 0xbd410d80bb0286 0x262070c055005e))) (q (q (w 0x21ac44686050692 0x82c05585ff0602 0x15417980e100aa 0x89202ac055036e) (w 0xbc02a80998436 0x1414322800a80ab 0x386017802c8017 0xa4c146803d10ad)) (q (w 0x86c05d810101fe 0xe2c3de8779034a 0x1d0447f86e30066 0x22b401c86050e72) (w 0x21e453f83890bb2 0x82c07088bd107e 0xce017805502be 0x1ee401cc0710e71)))) (q (q (q (w 0x97c30287ab0f66 0x2740e882770536 0x3cc149821710ae 0x86c05d80f90202) (w 0x15401780ab0416 0xbc03c40338066 0xe4302403d80aa 0xb4105888d10d6)) (q (w 0x224c18085ff005e 0x180c2b1803d05ea 0x26406985ff0066 0x1524127402d805e) (w 0xe142ea87a1005f 0xe941e983d70e06 0x125458c8afb0986 0x63428d823f028e))) (q (q (w 0x211444080f30f1a 0x1c743a1867f10fe 0x1d0438b86e30e72 0xa5c302873f0e5a) (w 0x21f4442886907fe 0xb441780ab005a 0x12d405840338416 0x2cd4176849509ee)) (q (w 0xffc32f81470f6e 0x82c434403982f6 0x3fc3e48039007b 0xb444288451102) (w 0xa5c43e80330572 0xb40ad802d105e 0x15607982608067 0xafc2ea82210489))))) (q (q (q (q (w 0xda41a7859f16e2 0x1b9436786d30d66 0xca038c3ff0dd2 0x12a4038409d80aa) (w 0xf44c384731222 0x1b8c38b872d04d6 0x1d0439f869311a6 0x220430287430e72)) (q (w 0x115414c8313108a 0x3fc00887c902ea 0x22240ad888500ba 0x274016878d0112) (w 0x34c019802d10fa 0xb4079815a8067 0xfec1f98392807b 0x8f42ea84930d5a))) (q (q (w 0x16e418d859d054e 0xabc366872d015a 0x8043a1873f0f5a 0x170c3028b390b2a) (w 0x24cc175830710ae 0x107c382886902e6 0x21ec03187c90a0a 0x17fc37e800f0d8a)) (q (w 0x21144408645001a 0x1e3414c88850066 0x62006c02d007a 0x1a7413e827f1436) (w 0x5cc103859510e6 0x1d0c33f86cd0572 0xa64302873911a6 0x3c07f87c8801f)))) (q (q (q (w 0xcc440815d04ee 0x222401e878d110a 0xb40ad802d001a 0x744116400d81a6) (w 0xa4c444885700ba 0x86c05d803b01e6 0x21f4189800d005a 0x2644174019805a)) (q (w 0x66016800d0032 0xc4403f8215046d 0x56a019c5cf032e 0x1eb200cc02d0032) (w 0x1743c681d103b2 0x86c14982eb01e6 0x20bc42b815b0176 0x2ec04c82931112))) (q (q (w 0xb4006821b00f2 0x2d2006c0d30032 0x12d456e401988e6 0xe843b286e4805b) (w 0xf617686ab1596 0x18fa038c2b30c31 0x170c0fe407984d2 0xbac0a8863f014e)) (q (w 0x13b424a86090c26 0x11e02386b080ff 0x5600a805312b5 0x27ac0bf80dd08bd) (w 0x52204cc463085e 0x17204ecb270096 0x16a408740a781ae 0x10c022807f1186)))))) (q (q (q (q (q (w 0x51c4c383ff025e 0x1d0c34986cd0e5e 0x634135873f0e5a 0x1fe30287410e2e) (w 0x19cc12088731185 0xecc05485df0f42 0x3c0988afb021e 0x1b3422a801b04d6)) (q (w 0x1cfc39687430d26 0x261c0a384950e5e 0x11402187410e2e 0x18140c683ff025e) (w 0x2da404e8878815b 0x2e2c0a383f51082 0x2760c684ed0a56 0x230c175807910e5))) (q (q (w 0x226c05487a10ce6 0x1b340978043008a 0x181439f872d0e86 0x22bc265800680f3) (w 0x17206ec6ff108e 0x65c49140cb8196 0xfaa088c97301c3 0x9ac089802d0152)) (q (w 0x1c5c0ba82670096 0x1d0c349809f0e82 0x122016c2990c0a 0x125446c40498c8e) (w 0x256413581470f6e 0x4d402e801d0efa 0x7a422a801b0876 0x1e4c39c871d07fe)))) (q (q (q (w 0x182460b87570156 0x1cb43ce87410e2e 0x1e2c3cc8bef0e7e 0x7600680f30de2) (w 0x27e0da8235140d 0x53c27e8c6f0749 0x1740018053013e 0x8e40ef85c30baa)) (q (w 0x2eec24a8b3505d6 0x23bc0a387b7056e 0x1d5c00e80cf0ef6 0x18240558c170f26) (w 0x6b422a801b0f3a 0x1b343cc83ff03d2 0x1c5c37187430cfe 0x2fbc39f872d0e82))) (q (q (w 0x1e143c886f10f16 0xa2a00ec00d01e6 0x115400d82b90072 0x1e143cc81e9035a) (w 0x71402e409f8f22 0x3e43ab81f7002a 0x18242e68c171536 0x1cb404f879d003a)) (q (w 0x2fbc3a0873f0e2e 0x1e443c587990f0a 0x3cc0d680bb0de2 0x23643e7401d801a) (w 0x10ec03f8ab31682 0x1b8c39c871d001a 0x63430287410e2e 0x7d40fb8b4a819f))))) (q (q (q (q (w 0x23c09e8425134e 0x128c06787670257 0xa9c21384930646 0xd141ad80290046) (w 0x6c37880d71642 0x19fc11f80ab08aa 0x1d0438b8c170e86 0x1824302873f0e5a)) (q (w 0xce400180f3035a 0x10bc00e805d064e 0x33e301800d0696 0xe942ea802f0cd1) (w 0x130c27e85c30e02 0x2c6424a804312d6 0x2acc0a3812f0f3e 0x1ecc3d583ff00fe))) (q (q (w 0x441938339019e 0x180c0c6823f00ba 0x6c378842f0876 0x1d0c33f801d08aa) (w 0x1c5c37187390e3a 0x181439f872d0e82 0x2ac30480f3035a 0x261a008c00d0696)) (q (w 0x124c0ba826b11b2 0x2c841ad82a7020e 0x10bc21d813501ae 0x19c2017c8290696) (w 0x17401787a713be 0x1bc4008882d1162 0x1a4c00e84550036 0x1c5c39c871d0e86)))) (q (q (q (w 0x3cc0d686050e82 0xe0a008c00d0156 0xfec12386e90f42 0x226c03c80a907e6) (w 0x124c19187cd0142 0x2c841a2835b054e 0x8fc3d8805d01ae 0x44436884d1066)) (q (w 0x6c37886090696 0x19fc349801d08aa 0x18143a086e30e86 0x4600680f3035a) (w 0x21e407f80ad0fb1 0x10ec00888a3107e 0x3407981ad0de2 0x4ac2514011803a))) (q (q (w 0xa9c21387750646 0xd6c01480231652 0xc06b8b21068a 0x1824055834b0f72) (w 0x21d445e823f00ba 0x10bc008889f1076 0x1b8c3a1867f0de2 0x6b400e86050e82)) (q (w 0x1f3a008c00d01e6 0x286c428886f0072 0x1bc415c80ab13ea 0x234c38e84550036) (w 0x3cc0d686050e72 0xa630980ff001a 0x20a4416802d0f85 0x115400d86f10052))))))) (q (q (q (q (q (q (w 0xa607f800d003a 0x87459382070031 0x20c3ea818d0bce 0xa442e883b10ea) (w 0x1b3422a801b0de2 0x1c5c39c88d30e86 0x6b400e86050e82 0x184c07f800d01e6)) (q (w 0x20cc00787cc8033 0x6c07f8019113e 0x55a00cc01d08aa 0x315c08982390082) (w 0x8343db4029831a 0xbe30287410e2e 0x2c6401783ff1075 0x22c43e1817517f2))) (q (q (w 0x3421d8029105a 0x1c743a186930d9a 0x18143a087170e72 0x1a4270814a8053) (w 0x226c3b687b1014a 0x20cc0ed823f0142 0x18dc333802910da 0x17c402e8b990392)) (q (w 0xbac183830d10ae 0x159407f80ab0672 0x17341b9897d03be 0x64008839f0792) (w 0x7430287430cfe 0x1bc42178603035a 0x6c00680f30176 0x28443c9401188aa)))) (q (q (q (w 0x1e443c587990f3a 0x6414c8b1c8033 0x6cc0b58ae7055a 0x8c59084a5081a) (w 0x55c0208015003e 0x173c0a281ef0392 0x3fc2fc80ab0b9a 0x89402e80f91246)) (q (w 0x10bc00882fd0092 0x3407980bb0de2 0x3412583268023 0x10bc05e87bc8033) (w 0x34005805d08c2 0x3c51687ce8017 0x2f43dc401d8572 0x19fc11f800b003a))) (q (q (w 0x6c30287430e72 0x6b400c80ab08aa 0x3fc02e815d04ee 0x3cc00884610aae) (w 0x32a005c00d085e 0x40407c821701b6 0x2e006800b0023 0x95448a893103d5)) (q (w 0x6622c846304a6 0xcb200ec0d70fa5 0x194451782fd05aa 0x34c005401f94ba) (w 0x73c0998b028017 0xa6080821b089e 0x226c10b80a50211 0x106080821b01f2))))) (q (q (q (q (w 0x16203cc09f0f15 0x1c00686ff0092 0x16600585130a1a 0x1643ce8055107d) (w 0xb5a02cc2970532 0x10bc37f84dd08b6 0x144c2868007001a 0x34c45e407f8016)) (q (w 0xd645904083828e 0x3cc1418082813f 0x13b402c807f1146 0x16600585170a0a) (w 0x1c00686ff0075 0xa400585130a1a 0x1e2014c00d00b2 0xee005850501e6))) (q (q (w 0x1c7446983970a99 0x167c1ff852b0e22 0x5e4039875680b3 0x51a03cc77d02ce) (w 0x27c3c9807900b2 0x145c276840d018a 0x2c289850d000e 0xa407987990202)) (q (w 0x28343bd4059801a 0x13b4079877d00b2 0x166014800b0a2e 0x1643c880550075) (w 0xa41bd800b0a0a 0x1c5c10380b48077 0xbbc17686cd11a6 0x197c3a187390e82)))) (q (q (q (w 0x217441d82b917de 0x16614c8175028e 0x164585809d0fa9 0x1d0c3a086cd0e2e) (w 0xea428b84ed0c0a 0xdec289850d000e 0x115400d80290c26 0x166005803b0532)) (q (w 0x1c5c5d0842b0ee9 0x103406286050e82 0x145c27681470f72 0x2c289850d000e) (w 0x1ca03cc101001a 0x1e7c3ad840d018a 0x1e40b3818b02ea 0x3418580590202))) (q (q (w 0x144c28680070a2e 0xec14c80290016 0x10340628b2080b3 0x1cc47487b080e7) (w 0x40433f805d06b6 0xa6402c86050e86 0x1c282800d0076 0xa400585130a1a)) (q (w 0x34c006801101a6 0x46008800c8053 0xee01480f3120d 0x17c20b80190719) (w 0x16622d800a8033 0x1c5c29384a507b1 0x13b421786050e82 0x2c01d8299001a)))))) (q (q (q (q (q (w 0xd4400c405980b2 0x2da43cf875b08c6 0x145c0c0818b02ea 0x66289850d000e) (w 0xec00c80590021 0x460058029001a 0x164416829b0081 0x2c014803b0032)) (q (w 0x442e9811d001a 0x3401d801900b2 0x85a008c00b0052 0x3641db89151706) (w 0xd444b8844b0852 0x4423182f913d6 0x10bc01d801900b2 0x14340038505001a))) (q (q (w 0x46014800b0a26 0xa4008820b10d9 0x252005c00b0a0a 0x460c8841d0102) (w 0x66128845b172d 0x1294014c0f30f36 0x8445f403b852a 0x56201dc4b10076)) (q (w 0x12bc25380b109ee 0xd0443081ed0482 0x129400c80b7031a 0x1a3438b81548083) (w 0x1f5a02cc6c90d96 0x1ce00c805f81fe 0x2dc02c82030079 0x1a2c49282ef031a)))) (q (q (q (w 0x18043f486930e36 0x1cc020818d016e 0x181a014c4a50052 0x22ec12889c908b6) (w 0x6c25884a50052 0x10ec076803b08aa 0x6600c88768053 0x63429581210e35)) (q (w 0xd0405881ec8077 0xea01ec0b7031a 0x1cc01e84f707ea 0x15d443084550036) (w 0x15d402f403d8032 0x2f6c50b40418032 0xfd452880598162 0x236a039c18d016e))) (q (q (w 0x1cc01d84f700b2 0xf402082ed05de 0x12bc25380b7031a 0x15d443084550036) (w 0x271c25280290032 0x642ba80f30f36 0x660148313094a 0x6443a85751175)) (q (w 0x183200cc12d0052 0x1294014c8af0dfe 0x2c1a01dc019110e 0x230c17783c717b6) (w 0x17c135871b0d9a 0x22ec38087090db2 0x28043cd818d052a 0x2bec26188871166))))) (q (q (q (q (w 0x218445981350c26 0xe9a01ec0190076 0x12940538b210fa6 0x1c7438b8b188083) (w 0xff202cc6c70d96 0xda40cf86e30e62 0x93436b82af047a 0xffc46183170636)) (q (w 0x17dc0dc4073871e 0x83c0938003010a 0x23cc49f85bd0046 0xa9c16689371642) (w 0x8642e7800301ae 0xbac31f805d0b9a 0x104455805900e6 0x147418984a508aa))) (q (q (w 0x182414a842f1166 0xf41d483af0c1a 0xec04c88bb10ee 0x221c500879b031a) (w 0x67c08f403d8032 0x93415788c1047a 0x1b3430483170636 0x77a020c52b0e36)) (q (w 0x87c30682a70b9a 0xc4c02082eb00ba 0x1e6c14a818d0a3a 0x26443b83ff1402) (w 0x124c24a88bb110e 0xec00c803d0722 0x2a3a01ec56f0077 0x21a41ff89390b86)))) (q (q (q (w 0x5ec5d78641110a 0x16742768b6705c2 0x23b412882270c82 0x6401d803d094a) (w 0xf61df88ec8033 0x38c01e815306c1 0x15d4232842f064e 0x66252803b0032)) (q (w 0x2bc0c382b713f1 0xbb4058403b852a 0x115401d8bec807b 0x3c4111403b8f76) (w 0x10bc22683270182 0xec193844d0826 0x1eec2598887085e 0x660108019094a))) (q (q (w 0x11543cd80cd11c9 0xa541be8b508077 0x1a3438b87650dd2 0xae42f386c90d96) (w 0x244c4094041831a 0x1f9456b825508a6 0xea02cc42f08c6 0x314c0f0403b885e)) (q (w 0x14ac2d280b109da 0x116c085407384d6 0x204a03cc50d1486 0x1e419a805d0862) (w 0x1b3418e80b10792 0xbbc17680730e36 0x2184459804105d6 0x63445d83ff0572))))))))) (q (q (q (q (q (q (q (q (w 0x221c43b803b052a 0x1c3c521403b80be 0x34c333803b08c6 0x12d425488870f76) (w 0x129445f84b10972 0x8400c851d0626 0x103c20d80068033 0x106062844c8077)) (q (w 0x10bc230890101a6 0x6445084a5110e 0x275c1c5405f8042 0x88a039c29502fa) (w 0x6941ef807d00d2 0x1bc0034079802a 0x6942c38079012e 0x77445f406f802a))) (q (q (w 0x1ddc0be868b025a 0xa5412c86bd10ee 0xda203cc5050f36 0x14fc36a84c107de) (w 0x1e840d280010e06 0x2b343bb80450086 0x1a2c36e8073022a 0x21dc45581af0692)) (q (w 0x184c03181bb0c8a 0xa5409a886108aa 0x22ec282879b016e 0x17c07f809b00f2) (w 0x8425280191142 0xa540f281688003 0x22fc3cd80b7008b 0x17c07f809b0002)))) (q (q (q (w 0x1132000c0f30042 0x2414443405f88de 0xa5415b8407083e 0x10bc230805e80c7) (w 0x22fc039c4bd110e 0x12943cd813b00c6 0x43dd80191142 0x31a2000c0f30042)) (q (w 0xa40244019842a 0x84000883d094a 0x12cc4f087ba8053 0xa444384a5107a) (w 0xa601080011142 0x662024c5c303a9 0x64c464806900a6 0x1ddc47085e280f3))) (q (q (w 0x118c387407d90ee 0xf4c36f822e80ff 0x3f403c84fd07ae 0x21844598455029e) (w 0x1cb40b840819176 0x24441a2868f184a 0x23407040838476 0x814464806912e6)) (q (w 0x20c3bb80858346 0x167c06b879b05fa 0x20e3eb801d1156 0x1a4c38e82790219) (w 0x55a046c7330e52 0x2c841948b250046 0x89405d85f51172 0xe06b8003000a))))) (q (q (q (q (w 0x175401585c30221 0x2384001808d05fa 0xdec00e88ab0b3e 0x1e6c04182fd010a) (w 0x309431f40039176 0x24e44af85c3068a 0x2043bb88e10316 0x35c28b830300f2)) (q (w 0x1fc43b88bb07fe 0xffc2768002800b 0x5d445d807f10ee 0x1f2001c79b0fae) (w 0x1abc1ea8245010e 0x8842d5866d0d2a 0x234c3968c6d16e2 0x24e429587110e2a))) (q (q (w 0x143eb81750006 0x21844598001107a 0x167c25484b50f36 0x21dc45d83ff1156) (w 0x12e43dd801d00fe 0xa445f84b1110e 0x17425280211142 0x7c218860c8007)) (q (w 0x12c444384b90f76 0x12944508029117e 0x84000883d0006 0x1eea001c0211486) (w 0x75c45f84a500e6 0x160018001107a 0xc000883d063e 0xc2e88004803b)))) (q (q (q (w 0x8400e8001107a 0x9ec211400181e6 0xffc5088a8504ea 0x4455820b10ee) (w 0x1f5c0ba88bb0156 0x1e6c04488bf01fe 0x1a001c0d31142 0x16422c825509be)) (q (w 0x634211400588c6 0x271c43b88bb07fe 0x1e00088a1107a 0x2c1a00ec0430225) (w 0x1f5c1778873188a 0x19cc33788c301fe 0x1c05980a9003a 0x1c6c3668693031a))) (q (q (w 0x271c43b88bb1566 0x22cc43088a1107a 0x1e6c001820b0002 0x149c27680dc800f) (w 0x1a4c23b871b117e 0x63456a80010d16 0x764e3883d015e 0x149c60784ed05b9)) (q (w 0xadc5f2818d0002 0x7444389a3117e 0x1e6c001883d0f76 0x14b200fc0071142) (w 0x1b2c38d852701ee 0x1a2c348869311a6 0x440298af28047 0x43a008c2110646)))))) (q (q (q (q (q (w 0x4430818d0046 0x1ddc1f780108053 0x4600088f70a5a 0xc74038825b0395) (w 0x1c4436688d30bce 0x40a780110e36 0x22fc15c818d1166 0x12c3954011825a)) (q (w 0x63401184730492 0xbbc02381128057 0x234c2f3831d04b6 0xac38d87110d9a) (w 0xa405480110fae 0x4b445f82b90046 0x271c43088b30002 0x174c450883d031a))) (q (q (w 0x4b445f401190ee 0x20f400888871346 0xc003801f1142 0x1a8422040118f36) (w 0x271c000801d110e 0x76057883d056e 0x1600e80050f75 0x221c4d18125117d)) (q (w 0x743dd883d000a 0x22843cd80070022 0x20f40ae80038006 0x4ec0318002800b) (w 0x1e00287bb0f36 0x1a9c34e8017129d 0x286418b823d0546 0x19f436381370272)))) (q (q (q (w 0x22fc50186790fde 0x22cc0008547000e 0x2bc09d88bb052a 0x143dd82b70f36) (w 0x11845d9842c800f 0x460018887085e 0x400886a10455 0x1e6c0578877052a)) (q (w 0x22ac00287bb056e 0x22fc2cf82fe8023 0xadc00388ab0022 0xa5400087bb015e) (w 0x1e45d879b000a 0x1c00184db11ad 0xa5435c88868023 0x13544808040802f))) (q (q (w 0x22fc00b842f08c2 0xc00080070022 0x82c069879b000a 0x92000c02101e6) (w 0x7bc0ff8c8f0252 0xe17d89730656 0x15740f3802705c9 0x3144ad843306be)) (q (w 0x225403a88be800b 0x173c4b940078002 0x194c0d381c10c7a 0xc2e789228023) (w 0xe0c982fd0176 0x12e427a87bb0fae 0x13b42528001112a 0x246c01f8048802f))))) (q (q (q (q (w 0x2ac22688ab018a 0x22ec11285f90bf6 0xffc25c848f0f76 0x21dc45d80010a3a) (w 0x194c004401d894a 0x7400fc8a10013 0x257a00ec83d000e 0x1ddc47083450316)) (q (w 0x8942fd82850896 0x123c011c2fd10ee 0x22ec28e83ff002e 0x12943cd800110ee) (w 0x5e16087bb055a 0x1eec00b831f1141 0x1c41e801d0582 0x228418f87ba802f))) (q (q (w 0x5c44380ed097a 0x5e0038613107a 0x17340c080bd0f75 0x323c491884b1422) (w 0x22ec05580bb1156 0x1f5c17e879b10ee 0x2254450848f09ea 0x7600484ed0002)) (q (w 0xc49185cd0819 0x13d43eb82fd0176 0x13b400088951142 0x1eec18f82c10f76) (w 0x1bb2001c01d0582 0x21dc00f88bb07fe 0x1034197822e803b 0x89401185f9050a)))) (q (q (q (w 0x21dc1ff82fd0176 0x148c389895d1176 0x22ec450848f07fe 0xab43cd800110ee) (w 0xc7c00e82c10f76 0xc00e82c10f76 0x7605588aa8007 0x22ec0018887118e)) (q (w 0x5c0038877107a 0x3ec06240038416 0x1f5c187863b11be 0x27e2003c4ed09ea) (w 0xd9c22b8393167e 0x12a425c87bb000e 0xa544598861094a 0x268c4438001112a))) (q (q (w 0x63415c88bb02c6 0x22ec43b848f12ce 0x14741898667031a 0x225403a88bf0572) (w 0x82c3cd80030002 0x403a8894800f 0x90c0378776802f 0x167c4c888bb0472)) (q (w 0x3d419180ab1156 0x7e32c80af0f76 0xc4c2a280fb0009 0x228426a8167002e) (w 0xc09d80f5000e 0x323c0358812800b 0x16ec4c68a9b0b9a 0x14019806f03ee))))))) (q (q (q (q (q (q (w 0x3d419187770076 0x1e6c09d818909aa 0x228428580170006 0xa5445d801f000e) (w 0xae400388a10f36 0x160018017117e 0x7e15c82950fb9 0x18743d08c930ea5)) (q (w 0x14a2011c4bf0dd2 0xd1c3a486e10d8e 0x22ac2cf802307f6 0x13ec02280a90156) (w 0x10ec003829509f2 0x2184459809b003e 0xae443b80050fae 0x22ec0018017117e))) (q (q (w 0x7e00088950f36 0x167c4c88a9d131d 0x2a433780ab1156 0x7c4fc83670166) (w 0x218400287d70136 0xa5445d88951166 0x22fc15c80010f36 0x1dc43b8003002e)) (q (w 0x72002c0071142 0x225406f8877017e 0xc3cd88bb0002 0x34c1058005110e) (w 0x1622e87588007 0xc41e800104c1 0x5e27081f8800f 0x9b200ec0eb0005)))) (q (q (q (w 0xc4c5bf86e70b86 0x20ac0e48144803f 0xa4c42581570bf2 0x1bdc11c80bb0b9e) (w 0xffc304863f0b86 0x3a445f402390ee 0x1ddc02d84f50046 0x1b3438a872d003e)) (q (w 0x22ec1ff83090e36 0x61c15b801d0fae 0x1c000889510ee 0x55a011c0030a3a) (w 0x7dc02d81c90176 0x1ddc01188571056 0x1c6c36682b7003e 0xffc18487150e5a))) (q (q (w 0xc00e87d7030e 0x444a800710ee 0x1bda011c8bb0a3a 0x15940ab85c30472) (w 0x11743ac804d0392 0x17e413782711056 0xc05d84f50526 0x61c45d887707fe)) (q (w 0x2254003801d0fae 0x55a012c0230002 0xfa402d80910426 0x5840df82390eee) (w 0x215c19288fd0dce 0x22fc011802505d6 0x2ec05588ab09ca 0xc24443871b0d9a))))) (q (q (q (q (w 0x21dc45d83ff0af6 0x1f5c27a82b7030e 0x444a8007003a 0x122200ec0d30006) (w 0x1c28e801f1562 0x182400085b71176 0x16c064882a803f 0x7ec2fc80048047)) (q (w 0xc9449b829303ea 0x1ddc244801f0b3a 0x1b3439680bb0046 0x5ec184871b0e2a) (w 0x138430480eb0fae 0x147444a80070b6e 0x22ec1ff801d0f76 0x16000800310ee))) (q (q (w 0x28443bb84a50045 0x1cb405588ab10b2 0x1f5c0bd83090e2a 0x1445f82b901d6) (w 0x444a80070006 0xffc00e87bb0a3a 0x1606988771176 0x12003cc471055)) (q (w 0x2ec0f140058416 0x19144a088430462 0xc443809309a6 0x22aa00ec0051142) (w 0x7445f80ab07ba 0x22ec12e81ab0eee 0x1eec15b847910ee 0xc4438093107a)))) (q (q (q (w 0x13200ec0051142 0xc00e801f81ca 0x68400f825c803b 0x22844438479003a) (w 0xa00ec003000a 0x1a00ec01d029a 0x2aa4551400789a6 0x329c252853700a2)) (q (w 0x45c0688c4706ae 0x1ddc00388bf1056 0x20f40b381ab056e 0x13c049825d1156) (w 0x1eec03084831176 0x14450801d03e6 0x98400140078006 0xf3c091401f8002))) (q (q (w 0x90c551806705de 0x167c0b688b310c2 0x23c1f28a048047 0x1ddc210838d0356) (w 0x1941d883450046 0x1cb409c8137088a 0x1d343a786971212 0x22ac2cf82ab0ea6)) (q (w 0x5b441580ef0412 0x7c41e80eb0fae 0x37c05c84bd0582 0x7cc3dd8007110e) (w 0x22ec00e848300c2 0x144508001112a 0x601080d30006 0xe0d5805b04b9)))))) (q (q (q (q (q (w 0x6401a82c3046d 0xc140b281ff042a 0x644132807b0322 0x140628016800b) (w 0x1b6a003c3230066 0xbc1d783690026 0x1f2c44d826b0152 0x13b44908015000e)) (q (w 0x51c25287af0ed6 0x63428d823f182e 0x17fc05d80891062 0x1cbc21d800b0c12) (w 0x1b8c3a1867f07fe 0x1cb40e187410e2e 0xdec14c86050e7e 0x2003c001001a))) (q (q (w 0x1c44b80138bfe 0xdec301800b091e 0x42c0de40078002 0x1ebc27e83230792) (w 0x5e0a780010016 0x1e9c11285fb00bd 0x3ec2fd80408033 0x17fc00b401d844a)) (q (w 0x180c005848f001a 0x1cfc39681c30e5e 0x51c239830b06f6 0x1d0438b89870952) (w 0x1c00082990c0a 0x2c01687ca802f 0x1cfc39681c30e5e 0x41bd82990c0a)))) (q (q (q (w 0x8e16a8758803f 0x1c00b85ff003d 0x167c3d940178002 0x2b7c15689730c3a) (w 0x2ac11285f501ce 0x7e187873911a6 0x3d42e6810b042d 0x77c4ef818f01f6)) (q (w 0x13b4290801f0cce 0x59c309800d0c06 0x31446f401f861e 0x1619181cd000a) (w 0x146408580fb042d 0x743b08015000a 0x129400c80f50646 0xc3c05d801f173a))) (q (q (w 0x180c005848f001a 0x1d0438b83ff06f6 0xc2c30982990c0a 0x62c0c68001000e) (w 0xfc0114005802e 0x9bc13882850206 0xbf411280bb0bf2 0x143e1879f0eb6)) (q (w 0x5c0c681750316 0x400580070616 0x16000800b0916 0x14000800b1655) (w 0x16000800b0abe 0x1e44b81d71061 0x5cc44d86f31279 0x225c003813f0f96))))) (q (q (q (q (w 0x1e000800b0532 0x20c2008c3030021 0x2c14c800903ca 0xa6430287390002) (w 0x14000800d000e 0x462858010802f 0x1b417280690379 0x1dac01d80f5002a)) (q (w 0x2c00888310116 0x13540ca80a50c26 0x24f4000800d0646 0x34003800b002e) (w 0x20c2008c0050002 0x223c006800f0012 0x2c3e580010016 0x1400380110002))) (q (q (w 0x42ff8001001a 0x122c0058000800b 0x157a002c001000a 0x34c00280010016) (w 0x1e00587ca800b 0x2232004c00b1061 0x2c449400f8016 0x5600080d30023)) (q (w 0x82c00bc00b10d5 0x42ff8001000a 0x1ebc0c1876a800b 0x287c1a282d30006) (w 0x167c05182b90d8e 0x2822001c00508f2 0x1824427819d022e 0x174c00188970c8a)))) (q (q (q (w 0x3423c888d0362 0xe00281b70002 0x3400180931061 0x540028001036e) (w 0x17fc05580010016 0x3ac00340038002 0x4140f482b90072 0x40088297000a)) (q (w 0x1f8c01e8b34800f 0x13c458c8afb056e 0x5ec3b2852b0a5a 0x7a400380eb0f96) (w 0xffc002800f020a 0x1b3421d80d30022 0x1c5c39c871d0e86 0x414b86050e82))) (q (q (w 0x4105801701e6 0xc055801b000a 0x22001c0010bfe 0x14000801300aa) (w 0x6000800d0006 0x40b780c7039d 0x1600081c68007 0x74a003c001039d)) (q (w 0x406340098002 0x3e00080da8017 0xa1a008c0010435 0x416540138002) (w 0x5e000833e802b 0x35200cc0010185 0x4099401b8002 0x7e0008140803b)))))))) (q (q (q (q (w 0x50a011c0010061 0x408c40258002 0x6e00d82168003 0x85a013c00d110d) (w 0x1a005c00b001e 0x85a007c00f003a 0x44080800f01f2 0x6600c801a803b)) (q (w 0x2200dc0110235 0x2a00cc0190026 0x140038281006e 0xa4c0068857003e) (w 0x8a003c0110176 0x2e12b80570502 0x1eec105899d10ed 0x40413980190047))) (q (q (w 0x22ec00d88ab003a 0x1e6c0698025117e 0xa4c42b801f0016 0x6605580110176) (w 0x1410b80370501 0x1dda001c0110006 0x82c0fb8877191a 0x242f2803702ae)) (q (w 0x22fc06988bb1156 0xc139879b004a 0x2c1878019146e 0x2ec1498857003e) (w 0x1605580070022 0x9cc00280130045 0x1e6c00c8a370006 0x7c01288bf0016)))) (q (q (w 0x22ec1498857061e 0x22ac00d80d30176 0x840558011000e 0x215c00f8002800b) (w 0x4400780bb0526 0x400a4003804e 0x10ec006883d002e 0x1080050006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h75 h81 h91 h92 h115 h116 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4025 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,Z2029,(R (R u59 (R (R Z3024 u27 27) u51 51) 59) u63 63)⟩,⟨⟨Z335,Z4118,Z335,Z335⟩,(R (R Z1312 u25 25) u58 58),Z2266,Z3341⟩,⟨(R u91 (R u75 Z558 75) 91),(R u127 Z1588 127),(R u127 Z2411 127),Z3742⟩,⟨Z790,(R (R Z1839 u44 44) u52 52),(R u116 Z2687 116),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),Z2055,Z3192⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4138,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u21 Z1449 21),(R u101 Z2317 101),Z3496⟩,⟨Z618,Z1635,Z2439,Z3780⟩,⟨Z816,(R u101 Z1896 101),Z2765,Z3941⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,Z1197,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 Z3291 127)⟩,⟨Z489,Z1519,Z2353,Z3608⟩,⟨Z713,(R u101 (R u65 Z1703 65) 101),Z2486,Z3863⟩,⟨Z903,(R u101 Z1939 101),Z2804,Z3964⟩⟩,⟨⟨⟨Z187,Z4097,Z187,Z187⟩,Z1227,Z2250,Z3308⟩,⟨Z509,Z1546,Z2374,Z3656⟩,⟨(R u75 Z761 75),Z1761,(R u116 (R u115 Z2627 115) 116),Z3903⟩,⟨(R u91 Z979 91),(R u101 Z1995 101),(R u116 Z2886 116),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),Z2042,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z365,Z4122,Z365,Z365⟩,(R (R Z1337 u92 92) u122 122),Z2270,Z3432⟩,⟨Z582,(R u127 Z1595 127),(R u127 Z2416 127),Z3749⟩,⟨Z794,(R u116 Z1860 116),(R u116 Z2692 116),Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),Z2060,(R Z3207 u122 122)⟩,⟨⟨Z462,Z4144,Z462,Z462⟩,(R u85 Z1481 85),Z2332,Z3522⟩,⟨Z647,Z1652,(R Z2459 u64 64),Z3827⟩,⟨Z820,Z1905,Z2770,Z3948⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4083,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1213,Z2156,(R u127 Z3295 127)⟩,⟨Z496,Z1532,Z2359,Z3616⟩,⟨Z721,Z1726,Z2560,Z3874⟩,⟨Z921,Z1958,(R u127 Z2840 127),Z3970⟩⟩,⟨⟨⟨Z284,Z4103,Z284,Z284⟩,(R u121 (R u91 Z1265 91) 121),Z2254,Z3317⟩,⟨(R u75 Z543 75),Z1551,Z2379,Z3665⟩,⟨Z778,(R Z1791 u51 51),(R u116 (R u115 Z2675 115) 116),Z3907⟩,⟨(R u116 Z1019 116),(R u101 Z1999 101),(R u116 Z2897 116),Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u85 Z1107 85),Z2047,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,(R u91 (R u75 Z1384 75) 91),Z2275,Z3437⟩,⟨(R (R Z589 u11 11) u44 44),(R u127 Z1599 127),(R u127 Z2424 127),Z3759⟩,⟨Z805,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37),Z3931⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4069,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R u127 Z3246 127)⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,Z1504,Z2341,Z3546⟩,⟨(R Z666 u69 69),Z1656,Z2472,Z3831⟩,⟨Z824,(R u37 Z1912 37),Z2794,Z3952⟩⟩,⟨⟨⟨Z178,Z4087,Z178,Z178⟩,Z1217,(R Z2168 u122 122),(R u127 Z3299 127)⟩,⟨Z500,Z1538,Z2366,Z3632⟩,⟨Z734,Z1749,(R (R Z2567 u52 52) u58 58),Z3878⟩,⟨Z927,(R u37 Z1962 37),(R u127 Z2852 127),Z3975⟩⟩,⟨⟨⟨Z291,Z4108,Z291,Z291⟩,(R u121 (R u91 Z1277 91) 121),Z2258,Z3322⟩,⟨(R u75 Z547 75),(R (R Z1579 u27 27) u63 63),Z2386,Z3689⟩,⟨Z782,Z1800,(R u116 (R u115 Z2679 115) 116),Z3912⟩,⟨(R u21 Z1052 21),Z2016,(R u121 Z2939 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),Z2051,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4133,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1410,(R u101 Z2304 101),Z3460⟩,⟨(R u75 Z593 75),(R Z1630 u64 64),(R u127 Z2428 127),Z3763⟩,⟨Z811,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3936⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4074,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1182,(R u121 Z2109 121),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z478,Z4159,Z478,Z478⟩,Z1513,Z2345,Z3566⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),Z2482,Z3859⟩,⟨Z828,(R u101 Z1934 101),Z2799,Z3957⟩⟩,⟨⟨⟨Z182,Z4093,Z182,Z182⟩,Z1222,Z2201,Z3303⟩,⟨Z504,Z1542,Z2370,Z3649⟩,⟨(R Z749 u11 11),Z1755,(R u116 Z2583 116),Z3896⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),(R Z2882 u52 52),Z3979⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4112,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1302,Z2262,Z3331⟩,⟨(R u91 (R u75 Z554 75) 91),(R u91 Z1584 91),Z2395,Z3712⟩,⟨Z786,Z1813,(R u116 (R u115 Z2683 115) 116),Z3916⟩,⟨(R u85 Z1064 85),Z2022,(R u121 Z2943 121),(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),Z2030,Z3052⟩,⟨⟨Z336,Z4119,Z336,Z336⟩,(R Z1314 u58 58),Z2267,Z3352⟩,⟨(R u75 Z560 75),(R u127 Z1589 127),Z2413,Z3745⟩,⟨Z791,(R (R Z1842 u44 44) u52 52),(R u116 Z2688 116),Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),Z2056,Z3200⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4139,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u21 Z1461 21),Z2325,Z3517⟩,⟨Z621,Z1646,(R (R Z2456 u44 44) u64 64),Z3782⟩,⟨Z817,(R u101 Z1898 101),Z2766,(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z150,Z4080,Z150,Z150⟩,Z1202,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u127 Z3292 127)⟩,⟨Z491,Z1527,Z2354,Z3610⟩,⟨Z718,(R u101 (R u65 Z1704 65) 101),Z2487,Z3864⟩,⟨(R Z904 u20 20),(R u101 Z1940 101),Z2806,Z3966⟩⟩,⟨⟨⟨Z191,Z4098,Z191,Z191⟩,Z1228,Z2251,Z3309⟩,⟨(R u75 Z539 75),Z1547,Z2375,Z3658⟩,⟨(R u75 Z763 75),Z1765,(R u116 (R u115 Z2630 115) 116),Z3904⟩,⟨(R u115 (R u91 Z980 91) 115),(R u101 Z1996 101),Z2888,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4031 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),Z2044,(R u121 Z3137 121)⟩,⟨⟨Z379,Z4124,Z379,Z379⟩,(R (R Z1338 u92 92) u122 122),Z2271,Z3433⟩,⟨(R Z586 u11 11),(R u91 Z1596 91),(R u127 Z2418 127),Z3752⟩,⟨Z795,(R u116 Z1861 116),(R u116 Z2693 116),Z3928⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),Z2062,(R Z3209 u122 122)⟩,⟨⟨Z463,Z4145,Z463,Z463⟩,Z1496,Z2333,Z3524⟩,⟨Z648,(R Z1653 u92 92),(R (R Z2460 u44 44) u64 64),Z3828⟩,⟨Z821,(R u37 Z1907 37),Z2771,Z3949⟩⟩,⟨⟨⟨Z173,Z4084,Z173,Z173⟩,Z1214,(R Z2164 u122 122),(R u127 Z3296 127)⟩,⟨Z497,Z1533,Z2361,Z3618⟩,⟨Z722,Z1728,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3875⟩,⟨Z923,(R u37 Z1959 37),(R u127 Z2841 127),Z3971⟩⟩,⟨⟨⟨Z286,Z4104,Z286,Z286⟩,(R u121 Z1268 121),Z2255,Z3318⟩,⟨(R u91 (R u75 Z544 75) 91),Z1553,Z2380,Z3666⟩,⟨Z779,Z1796,(R u116 (R u115 Z2676 115) 116),Z3908⟩,⟨(R u116 Z1022 116),(R u101 Z2000 101),Z2901,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),Z2048,Z3158⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2276,Z3439⟩,⟨(R (R Z590 u11 11) u44 44),Z1606,(R u127 Z2425 127),Z3760⟩,⟨Z806,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),Z3932⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R u127 Z3247 127)⟩,⟨⟨Z473,Z4156,Z473,Z473⟩,Z1507,Z2342,Z3550⟩,⟨(R Z670 u69 69),(R Z1657 u92 92),Z2474,Z3832⟩,⟨Z825,(R u37 Z1913 37),Z2796,Z3953⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,Z1218,(R Z2169 u122 122),(R u127 Z3300 127)⟩,⟨Z501,Z1539,Z2367,Z3635⟩,⟨(R Z745 u11 11),Z1751,Z2577,Z3879⟩,⟨Z929,(R u37 Z1969 37),Z2859,Z3976⟩⟩,⟨⟨⟨Z292,Z4109,Z292,Z292⟩,Z1288,Z2259,Z3325⟩,⟨(R u91 (R u75 Z548 75) 91),(R u91 Z1580 91),Z2387,Z3707⟩,⟨Z783,(R u115 Z1808 115),(R u116 (R u115 Z2680 115) 116),Z3913⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2017,(R u121 Z2940 121),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2052,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4135,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1413,(R u101 Z2310 101),Z3467⟩,⟨(R u75 Z595 75),(R Z1631 u64 64),Z2430,Z3764⟩,⟨Z813,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3937⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4075,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,Z2117,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z479,Z4162,Z479,Z479⟩,Z1515,Z2346,Z3569⟩,⟨Z698,(R u37 (R u1 Z1672 1) 37),Z2483,Z3860⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1935 101),Z2801,Z3958⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,Z1223,(R u75 Z2203 75),Z3304⟩,⟨Z505,Z1543,Z2371,Z3651⟩,⟨(R u75 Z751 75),Z1756,Z2586,Z3897⟩,⟨(R u115 Z969 115),(R u101 Z1986 101),(R Z2883 u64 64),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z331,Z4114,Z331,Z331⟩,Z1305,Z2263,Z3333⟩,⟨(R u91 (R u75 Z555 75) 91),(R u91 Z1585 91),Z2400,Z3713⟩,⟨Z787,Z1818,(R u116 Z2684 116),Z3918⟩,⟨(R u85 Z1066 85),Z2023,(R u121 Z2944 121),(R Z4022 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),Z2031,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4120,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1331,Z2268,Z3390⟩,⟨Z565,(R u91 Z1591 91),(R u127 Z2414 127),Z3746⟩,⟨Z792,(R (R Z1843 u44 44) u52 52),(R u116 Z2689 116),Z3925⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4047,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1156 85),Z2057,(R Z3205 u122 122)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u85 Z1475 85),Z2329,Z3519⟩,⟨Z622,Z1647,(R Z2457 u44 44),Z3823⟩,⟨Z818,(R u101 Z1901 101),Z2767,Z3944⟩⟩,⟨⟨⟨Z156,Z4081,Z156,Z156⟩,(R Z1203 u20 20),(R (R Z2142 u41 41) u58 58),(R u127 Z3293 127)⟩,⟨Z492,Z1529,Z2356,Z3613⟩,⟨Z719,Z1712,(R u121 (R u115 Z2516 115) 121),Z3866⟩,⟨(R Z906 u20 20),(R u101 Z1941 101),(R (R Z2832 u51 51) u63 63),Z3968⟩⟩,⟨⟨⟨Z247,Z4099,Z247,Z247⟩,Z1230,Z2252,Z3310⟩,⟨(R u91 (R u75 Z541 75) 91),Z1548,Z2376,Z3661⟩,⟨Z774,Z1770,(R (R u115 Z2646 115) u123 123),Z3905⟩,⟨(R u115 (R u91 Z982 91) 115),(R u101 Z1997 101),Z2889,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4032 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),Z2045,(R u121 Z3138 121)⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,(R Z1339 u122 122),Z2273,Z3434⟩,⟨(R (R Z587 u11 11) u44 44),(R u127 (R u91 Z1597 91) 127),(R u127 Z2420 127),Z3756⟩,⟨Z796,Z1866,(R u116 Z2699 116),Z3929⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2063,(R Z3210 u122 122)⟩,⟨⟨Z469,Z4146,Z469,Z469⟩,Z1500,Z2335,Z3525⟩,⟨Z651,(R Z1654 u92 92),(R (R Z2461 u44 44) u64 64),Z3829⟩,⟨Z822,(R u37 Z1908 37),Z2790,Z3950⟩⟩,⟨⟨⟨Z175,Z4085,Z175,Z175⟩,Z1215,(R Z2166 u122 122),(R u127 Z3297 127)⟩,⟨Z498,Z1536,Z2362,Z3619⟩,⟨Z723,Z1732,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3876⟩,⟨Z924,(R u37 Z1960 37),(R u127 (R u115 Z2849 115) 127),Z3972⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,(R u121 Z1271 121),Z2256,Z3319⟩,⟨(R u75 Z545 75),Z1556,Z2382,Z3668⟩,⟨Z780,Z1798,(R u116 (R u115 Z2677 115) 116),Z3909⟩,⟨(R Z1036 u92 92),Z2009,(R u116 Z2903 116),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),Z2049,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,Z1406,(R u37 Z2278 37),Z3456⟩,⟨(R Z591 u44 44),(R Z1628 u64 64),Z2426,Z3761⟩,⟨Z807,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3934⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4071,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u127 Z3257 127)⟩,⟨⟨Z474,Z4157,Z474,Z474⟩,Z1511,Z2343,Z3551⟩,⟨Z671,(R Z1658 u92 92),Z2475,Z3854⟩,⟨Z826,(R u101 Z1932 101),Z2797,Z3955⟩⟩,⟨⟨⟨Z180,Z4091,Z180,Z180⟩,Z1219,Z2170,Z3301⟩,⟨Z502,Z1540,Z2368,Z3644⟩,⟨(R Z746 u11 11),Z1752,(R u116 Z2579 116),Z3881⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),(R (R Z2880 u52 52) u64 64),Z3977⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4110,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1299,Z2260,Z3327⟩,⟨(R u91 (R u75 Z550 75) 91),Z1582,Z2389,Z3708⟩,⟨Z784,(R u115 Z1810 115),(R u116 (R u115 Z2681 115) 116),Z3914⟩,⟨(R u85 Z1060 85),Z2019,(R u121 Z2941 121),(R Z4019 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4042,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),Z2053,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1418 u20 20) u27 27),(R u101 Z2311 101),Z3491⟩,⟨(R u75 Z598 75),(R Z1632 u64 64),Z2435,Z3776⟩,⟨Z814,(R u101 Z1894 101),Z2753,Z3938⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4076,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1191,Z2135,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z486,Z4163,Z486,Z486⟩,Z1516,Z2348,Z3570⟩,⟨Z700,(R u101 (R u65 Z1692 65) 101),Z2484,Z3861⟩,⟨Z883,(R u101 Z1936 101),Z2802,Z3959⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,Z1225,(R u75 Z2214 75),Z3305⟩,⟨Z506,Z1544,Z2372,Z3653⟩,⟨Z753,Z1757,(R Z2592 u122 122),(R Z3900 u20 20)⟩,⟨(R u91 Z970 91),(R u101 Z1987 101),(R (R Z2884 u52 52) u64 64),Z3983⟩⟩,⟨⟨⟨Z333,Z4115,Z333,Z333⟩,(R (R Z1310 u25 25) u58 58),Z2264,Z3337⟩,⟨(R u75 Z556 75),(R u127 (R u91 Z1586 91) 127),(R Z2408 u63 63),Z3715⟩,⟨Z788,Z1822,(R u116 Z2685 116),Z3919⟩,⟨(R u85 Z1068 85),Z2025,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4023 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4029 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),Z2034,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,(R (R Z1336 u92 92) u122 122),Z2269,Z3399⟩,⟨Z579,(R u127 (R u91 Z1592 91) 127),Z2415,Z3747⟩,⟨Z793,(R (R Z1844 u44 44) u52 52),(R u116 Z2690 116),Z3926⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),Z2058,(R Z3206 u122 122)⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,(R u85 Z1478 85),Z2330,Z3521⟩,⟨Z645,Z1648,(R (R Z2458 u44 44) u64 64),Z3825⟩,⟨Z819,(R u101 (R Z1904 u69 69) 101),Z2768,Z3946⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,(R Z1205 u20 20),(R (R Z2143 u44 44) u58 58),(R u127 Z3294 127)⟩,⟨Z495,Z1530,Z2358,Z3615⟩,⟨Z720,Z1724,Z2541,Z3868⟩,⟨Z920,Z1957,(R u127 (R u115 Z2837 115) 127),Z3969⟩⟩,⟨⟨⟨Z261,Z4100,Z261,Z261⟩,Z1231,Z2253,Z3316⟩,⟨(R u75 Z542 75),Z1550,Z2377,Z3663⟩,⟨Z777,Z1774,(R u116 (R u115 Z2674 115) 116),Z3906⟩,⟨Z1016,(R u101 Z1998 101),(R u116 Z2896 116),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4035,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1106 85),Z2046,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z401,Z4127,Z401,Z401⟩,(R (R Z1340 u92 92) u122 122),Z2274,Z3436⟩,⟨(R (R Z588 u11 11) u44 44),(R u127 (R u91 Z1598 91) 127),Z2421,Z3758⟩,⟨Z797,(R u37 Z1873 37),Z2700,Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R u127 Z3240 127)⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,Z1501,Z2340,Z3545⟩,⟨(R Z665 u69 69),(R Z1655 u92 92),Z2468,Z3830⟩,⟨Z823,(R u37 Z1910 37),Z2793,Z3951⟩⟩,⟨⟨⟨Z176,Z4086,Z176,Z176⟩,Z1216,(R Z2167 u122 122),(R u127 Z3298 127)⟩,⟨Z499,Z1537,Z2365,Z3620⟩,⟨Z724,Z1737,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3877⟩,⟨Z926,(R u37 Z1961 37),(R u127 (R u115 Z2850 115) 127),Z3973⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,(R u121 (R u91 Z1274 91) 121),Z2257,Z3321⟩,⟨(R u91 (R u75 Z546 75) 91),Z1561,Z2383,Z3670⟩,⟨Z781,(R u115 Z1799 115),(R u116 (R u115 Z2678 115) 116),Z3910⟩,⟨(R u21 Z1048 21),Z2011,Z2909,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4039,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),Z2050,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,Z1407,(R u37 Z2285 37),Z3458⟩,⟨(R u75 Z592 75),(R Z1629 u64 64),(R u127 Z2427 127),Z3762⟩,⟨Z808,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3935⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4073,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1180,(R u121 Z2106 121),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z475,Z4158,Z475,Z475⟩,Z1512,Z2344,Z3564⟩,⟨Z694,Z1659,Z2477,Z3856⟩,⟨Z827,(R u101 Z1933 101),Z2798,Z3956⟩⟩,⟨⟨⟨Z181,Z4092,Z181,Z181⟩,Z1220,(R (R (R Z2192 u11 11) u41 41) u44 44),Z3302⟩,⟨Z503,Z1541,Z2369,Z3645⟩,⟨(R Z747 u11 11),Z1753,(R u116 Z2580 116),Z3895⟩,⟨(R Z934 u81 81),(R u37 Z1972 37),(R (R Z2881 u52 52) u64 64),Z3978⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4111,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1300,Z2261,Z3328⟩,⟨(R u75 Z551 75),(R u127 Z1583 127),Z2391,Z3710⟩,⟨Z785,(R u115 Z1811 115),(R u116 (R u115 Z2682 115) 116),Z3915⟩,⟨(R u85 Z1062 85),Z2020,(R u121 Z2942 121),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1132 21),Z2054,Z3187⟩,⟨⟨(R u65 Z441 65),Z4137,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1447,(R u101 Z2316 101),Z3495⟩,⟨(R Z617 u92 92),Z1634,Z2437,Z3778⟩,⟨Z815,(R u101 Z1895 101),Z2764,Z3940⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4077,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1196,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z488,Z4165,Z488,Z488⟩,Z1518,Z2351,Z3587⟩,⟨Z710,(R u101 (R u65 Z1698 65) 101),Z2485,Z3862⟩,⟨Z901,(R u101 Z1937 101),Z2803,(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z186,Z4096,Z186,Z186⟩,Z1226,(R Z2217 u123 123),Z3306⟩,⟨Z507,Z1545,Z2373,Z3654⟩,⟨(R u75 Z757 75),Z1758,(R u116 (R u115 Z2626 115) 116),Z3901⟩,⟨(R u115 (R u91 Z971 91) 115),(R u101 Z1988 101),(R (R Z2885 u52 52) u64 64),Z3987⟩⟩,⟨⟨⟨Z334,Z4116,Z334,Z334⟩,(R (R Z1311 u25 25) u58 58),Z2265,Z3339⟩,⟨(R u91 (R u75 Z557 75) 91),Z1587,Z2409,Z3716⟩,⟨Z789,Z1825,(R u116 Z2686 116),Z3920⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2028,(R u59 (R u57 Z3002 57) 59),(R Z4024 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
