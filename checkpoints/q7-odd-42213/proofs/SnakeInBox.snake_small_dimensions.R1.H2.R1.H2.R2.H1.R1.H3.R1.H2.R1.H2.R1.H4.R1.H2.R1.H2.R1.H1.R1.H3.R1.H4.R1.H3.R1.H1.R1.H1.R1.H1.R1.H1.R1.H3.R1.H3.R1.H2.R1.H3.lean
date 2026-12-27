import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2752316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350717116456) (lf 57349) (lf 57349)) (lf 7449600047) (lf 1744981) (lf 2056315)) (node (lf 13892968591) (lf 34638307581975) (lf 1567320846287716428) (lf 3187075)) (node (lf 1794203) (lf 8523341879) (lf 9076870067985174806694) (lf 3424567)) (node (lf 127005338443943) (lf 181425459019852) (lf 62129856946257) (lf 3375461))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 7583703087) (lf 990909030104334484) (lf 68726792364093)) (node (lf 14161191059) (lf 9076626847213796245654) (lf 14967070935) (lf 3490067)) (node (lf 12819062927) (lf 499761) (lf 62129722662957) (lf 3342661)) (node (lf 1333088032240467976) (lf 14832738501) (lf 9445818464107210014896) (lf 3342701))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 3959857203) (lf 118211661586583) (lf 1153060608667254972)) (node (lf 117110136283283) (lf 8254906427) (lf 1603340847750594628) (lf 3227941)) (node (lf 55528894341157) (lf 125908377182341) (lf 139104127590573) (lf 3342667)) (node (lf 385069) (lf 100949364644900102929432590) (lf 2056419) (lf 3539315))) (node (node (node (lf 11342520455) (lf 139654889193596) (lf 11342520455) (lf 11342520455)) (lf 1387141674136125476) (lf 8255168603) (lf 140203773386943)) (node (lf 14429642899) (lf 4094074925) (lf 61029808136231) (lf 3244331)) (node (lf 1026915284316102788) (lf 127008023044231) (lf 13503584177088541343790) (lf 3539287)) (node (lf 11879686285) (lf 16174948559) (lf 16577650871) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 1474612) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 1531270608053633044) (lf 8523833435)) (node (lf 114361021612172) (lf 1396149973036613654) (lf 14832853205) (lf 3260675)) (node (lf 12684845205) (lf 11732696719070832541742) (lf 136905372803303) (lf 3359035)) (node (lf 100617059360903) (lf 14631420108) (lf 1657386792662171728) (lf 3506533))) (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 7583703081) (lf 52232641470487) (lf 14020088513050138345532)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 17114587351) (lf 3326231)) (node (lf 104463940632718) (lf 6778626117) (lf 68726792429645) (lf 3342663)) (node (lf 101716705222823) (lf 15906480269) (lf 9445818463007429755056) (lf 3285391))) (node (node (node (lf 11208417415) (lf 2031736) (lf 11208417415) (lf 11208417415)) (lf 11289668611578937106450) (lf 9076770979996205891734) (lf 1720444884832075870)) (node (lf 117110136283269) (lf 12685107355) (lf 1603340847750348836) (lf 3211559)) (node (lf 10773348927599370608644) (lf 1630279) (lf 1135039063399170220) (lf 3293521)) (node (lf 1532077) (lf 14027448463) (lf 1859763) (lf 3424633))) (node (node (lf 11610988677) (lf 103916265447603) (lf 16846135515) (lf 9445881521099197104318)) (node (lf 14429905047) (lf 12685107381) (lf 1612349146650951718) (lf 3457327)) (node (lf 30239321546759) (lf 126458200121478) (lf 132507192058031) (lf 3277149)) (node (lf 15906218149) (lf 5839167571) (lf 3080313) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 117112149942421) (lf 16980599003)) (node (lf 1543675923) (lf 105015777091751) (lf 16980353237) (lf 3350935)) (node (lf 120956615032972) (lf 12819292335) (lf 132506789388457) (lf 3375425)) (node (lf 819750800968704134) (lf 7315529805) (lf 132507192107241) (lf 3424615))) (node (node (node (lf 1105927) (lf 136353669906516) (lf 1105927) (lf 1105927)) (lf 16174686383) (lf 1540278906820018198) (lf 139105067180253)) (node (lf 46732801122323) (lf 136351858475188) (lf 6913040483) (lf 3490073)) (node (lf 122058542596238) (lf 6778560517) (lf 13429788191944442740780) (lf 3457353)) (node (lf 128105521225897) (lf 6376005711) (lf 811091) (lf 3441009))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 14564376788) (lf 141304358985967)) (node (lf 5838659603) (lf 16845889723) (lf 130307497435301) (lf 3375401)) (node (lf 99517145063557) (lf 5839052807) (lf 62129856897103) (lf 3473749)) (node (lf 3288703013) (lf 16040845519) (lf 16712130791) (lf 3539321))) (node (node (lf 13758734477) (lf 101716973625493) (lf 14698569883) (lf 141304359002353)) (node (lf 1543675913) (lf 139100905971885) (lf 131407143526567) (lf 3375413)) (node (lf 56628003266567) (lf 180325276237892) (lf 140203773452495) (lf 3244383)) (node (lf 1433647) (lf 5839151123) (lf 141303956185273) (lf 3506559)))) (node (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 121510330671253) (lf 16846119099)) (node (lf 82814444134824463330082835) (lf 100617327796375) (lf 69825364418639) (lf 3514795)) (node (lf 120958896734348) (lf 1144019321196298414) (lf 1117024664621465768) (lf 3547567)) (node (lf 26940786663461) (lf 14027432133) (lf 141303419347153) (lf 3178861))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 16174686377) (lf 122610110881991) (lf 1153060609606910172)) (node (lf 46732801122309) (lf 4094124083) (lf 1876069) (lf 3293467)) (node (lf 55528357437477) (lf 11953940565911115702276) (lf 139104396091597) (lf 3195211)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 2056439) (lf 3539313))) (node (node (node (lf 2751537157) (lf 136355548954736) (lf 2751537157) (lf 2751537157)) (lf 1482805) (lf 6376104027) (lf 141304358887647)) (node (lf 47832446984211) (lf 1548349) (lf 1062975421309026468) (lf 3506473)) (node (lf 125906229502117) (lf 12027736550504854511622) (lf 62129856700463) (lf 3408215)) (node (lf 7315234853) (lf 1712209) (lf 17114783959) (lf 3375485))) (node (node (lf 13892706439) (lf 846776247694688404) (lf 68725718605909) (lf 141304291885296)) (node (lf 155037179535378) (lf 1564735) (lf 9076870068535266394278) (lf 3506485)) (node (lf 10847144912192706764806) (lf 180325276221448) (lf 1080995317645164718) (lf 3342687)) (node (lf 4228243495) (lf 14698602707) (lf 1153058410315186360) (lf 116559507521576))))) (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 91277957943850287122137102) (lf 51132995510293) (lf 8523849851)) (node (lf 96766553849992) (lf 1396149973036711974) (lf 12839492372788973043788) (lf 3195139)) (node (lf 12550627475) (lf 8523341871) (lf 132506789404901) (lf 3473719)) (node (lf 100616656707719) (lf 1695949) (lf 62129856946225) (lf 3391845))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (lf 3288703017) (lf 990910679573102740) (lf 1711436586065690716)) (node (lf 12013723795) (lf 9076653869361651826838) (lf 17114587355) (lf 3522835)) (node (lf 14966841499) (lf 175926021685296) (lf 68727060930637) (lf 3211591)) (node (lf 1333091880732508168) (lf 15906480325) (lf 8892402629997261095088) (lf 3162479))) (node (node (node (lf 13355786375) (lf 1867876) (lf 13355786375) (lf 13355786375)) (lf 3557187603) (lf 9076798002144061571270) (lf 2089087)) (node (lf 12147925125) (lf 94905178124558541550665754) (lf 1603340847750594596) (lf 3309861)) (node (lf 55528894275589) (lf 116561924366468) (lf 130307497500845) (lf 3359055)) (node (lf 483373) (lf 14027448519) (lf 2056403) (lf 3252619))) (node (node (lf 11342520453) (lf 1387141674136125460) (lf 6376087579) (lf 9445881521099734106334)) (node (lf 118209782145171) (lf 8389107765) (lf 1612349146651181126) (lf 3260715)) (node (lf 1368103) (lf 126458200178887) (lf 13503584176538181550126) (lf 3178845)) (node (lf 15906250925) (lf 16174948557) (lf 2039929) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 1531274456545656852) (lf 8523833403)) (node (lf 114361021612168) (lf 11437260579116744491030) (lf 16980353243) (lf 3293443)) (node (lf 14832328845) (lf 12819325111) (lf 132506789404841) (lf 3391803)) (node (lf 127005875364007) (lf 1679437) (lf 1657386792662171696) (lf 3539301))) (node (node (node (lf 13221666949) (lf 1736788) (lf 13221666949) (lf 13221666949)) (lf 11216124826914795126824) (lf 52232641372183) (lf 1711436585126035516)) (node (lf 1220629) (lf 136901614297257) (lf 17114587343) (lf 3375385)) (node (lf 122056126677134) (lf 5167947781) (lf 68726792429613) (lf 3375433)) (node (lf 101716168335497) (lf 8707854109071898083468) (lf 1007715) (lf 3342703))) (node (node (node (lf 13355901063) (lf 2064508) (lf 13355901063) (lf 13355901063)) (lf 12282405043) (lf 9076798002144061472918) (lf 1720444884832075838)) (node (lf 954862087049461892) (lf 16845873339) (lf 130307766132933) (lf 3227943)) (node (lf 99517413531813) (lf 5839118407) (lf 1135037413527748780) (lf 3375445)) (node (lf 1532079) (lf 14966972615) (lf 1728691) (lf 3449251))) (node (node (lf 13758472325) (lf 101716973740181) (lf 14967070931) (lf 9445881518900173848766)) (node (lf 118209782145159) (lf 139100906021045) (lf 131407277777095) (lf 3522863)) (node (lf 56628540153895) (lf 5436399685) (lf 140203907735759) (lf 3293533)) (node (lf 15906349229) (lf 6107603027) (lf 3080313) (lf 3408255)))) (node (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (lf 12819226767) (lf 121510599237829) (lf 16980598971)) (node (lf 3422724115) (lf 105015777091735) (lf 16980353229) (lf 3416479)) (node (lf 120958896783508) (lf 140200551833775) (lf 136904835899561) (lf 3408193)) (node (lf 1035923583082487942) (lf 6241755205) (lf 141303419363565) (lf 3457383))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (lf 11879686313) (lf 1540282755446259734) (lf 139105067180221)) (node (lf 3556941829) (lf 136351858475176) (lf 194620404039779) (lf 3522841)) (node (lf 999903581216882830) (lf 55531042086981) (lf 139104396091621) (lf 3490121)) (node (lf 128105521160329) (lf 7449747535) (lf 811059) (lf 3457393))) (node (node (node (lf 2751537159) (lf 139653278580836) (lf 2751537159) (lf 2751537159)) (lf 12282388627) (lf 16644776150) (lf 141304358985951)) (node (lf 3691175943) (lf 12550824091) (lf 1062977070778040516) (lf 3408169)) (node (lf 125906229469349) (lf 6912794631) (lf 62129856897071) (lf 3490133)) (node (lf 4094042157) (lf 14966972559) (lf 16712130775) (lf 3187075))) (node (node (lf 11610988677) (lf 846777897163571364) (lf 16846119067) (lf 141304358969585)) (node (lf 188425) (lf 16980091061) (lf 127008828350631) (lf 3391797)) (node (lf 56628540137479) (lf 1477224662940811272) (lf 140203773452463) (lf 3277151)) (node (lf 3288719399) (lf 14430150867) (lf 141303956054201) (lf 3539327)))) (node (node (node (node (lf 4630683653) (lf 1490998) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 990910679573217476) (lf 1144052860663316666)) (node (lf 10134659219) (lf 7010591510958326464662) (lf 1576312102422495310) (lf 3547567)) (node (lf 10403111055) (lf 4228358193) (lf 1941613) (lf 3178821)) (node (lf 26940786663433) (lf 14832771277) (lf 141303419347121) (lf 3195245))) (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 1080961229026328744) (lf 122610110881943) (lf 1153060609606910140)) (node (lf 10182981059645083369476) (lf 4094124059) (lf 59930162520133) (lf 3326235)) (node (lf 29139809902597) (lf 125908377247941) (lf 139104396091565) (lf 3244363)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 2023651) (lf 3359091))) (node (node (node (lf 73733) (lf 138554572243056) (lf 73733) (lf 73733)) (lf 33538661834789) (lf 6241869907) (lf 141304358887615)) (node (lf 47832446984199) (lf 4094124085) (lf 1062977070777794724) (lf 3522857)) (node (lf 125905692565637) (lf 127008023109831) (lf 69826438291535) (lf 3424599)) (node (lf 7315365933) (lf 7583965263) (lf 17114783927) (lf 3391869))) (node (node (lf 1433743) (lf 846777897163456660) (lf 68725718556749) (lf 141304291852528)) (node (lf 155037179789339) (lf 4228341815) (lf 8781695141208057757862) (lf 3522869)) (node (lf 10847144912193109417990) (lf 647245) (lf 1144046262788145326) (lf 3514795)) (node (lf 3154436111) (lf 14430134419) (lf 1153058410315055288) (lf 117659019165736))))) (node (node (node (node (node (lf 155655) (lf 139649252048936) (lf 155655) (lf 155655)) (lf 11879702695) (lf 1531274456545771588) (lf 8389615707)) (node (lf 114358739894408) (lf 1396149973036711958) (lf 1567320846287667276) (lf 3227907)) (node (lf 14698111123) (lf 69823216705591) (lf 136904835916005) (lf 3506487)) (node (lf 127005875314855) (lf 1794253) (lf 62129856716849) (lf 3424613))) (node (node (node (lf 11074117765) (lf 138550679928886) (lf 11074117765) (lf 11074117765)) (lf 62125695672361) (lf 1761367) (lf 1711436586065690684)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 140202699579599) (lf 3277077)) (node (lf 12819030159) (lf 1613893) (lf 68727060930605) (lf 3227975)) (node (lf 1333091880732491784) (lf 13758931085) (lf 9445818464107209818288) (lf 3211631))) (node (node (node (lf 11208351879) (lf 1884262) (lf 11208351879) (lf 11208351879)) (lf 3959873587) (lf 8191327264458147414166) (lf 69827243663455)) (node (lf 14295408773) (lf 12819341499) (lf 13134568224772871192612) (lf 3326245)) (node (lf 10773132750418941878276) (lf 125358017388676) (lf 139104127393965) (lf 3178833)) (node (lf 163831125229612) (lf 14966989007) (lf 2056371) (lf 3375481))) (node (node (lf 92368171745412) (lf 1387137825643986964) (lf 14967087323) (lf 9445881521099734106302)) (node (lf 12282159239) (lf 8389107757) (lf 1612349146651181094) (lf 3309867)) (node (lf 30239724216359) (lf 117661570228358) (lf 140203907735783) (lf 3195229)) (node (lf 12684992677) (lf 131955422773452) (lf 3080313) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 119311307530437) (lf 13946306041455445753914)) (node (lf 114361021595784) (lf 101717107957927) (lf 139103053717709) (lf 3318163)) (node (lf 14832607387) (lf 140200551866551) (lf 136904835915945) (lf 3277119)) (node (lf 127005338427527) (lf 5436448837) (lf 1657386792661942320) (lf 3359079))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 11879702697) (lf 1540282755446358086) (lf 141304224768237)) (node (lf 3556941843) (lf 136901614280873) (lf 1144036915530088654) (lf 3408153)) (node (lf 122058542629014) (lf 6778691653) (lf 13429734148748914294828) (lf 3408201)) (node (lf 101716705222821) (lf 1695823) (lf 1007699) (lf 3375473))) (node (node (node (lf 13356032135) (lf 2080894) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 9076798001593970114710) (lf 1720444884831944766)) (node (lf 1237015) (lf 12819325107) (lf 130307766132901) (lf 3309863)) (node (lf 95119098552453) (lf 6912860231) (lf 1957999) (lf 3391829)) (node (lf 12483674284) (lf 16040714439) (lf 1126035161941164210) (lf 3473785))) (node (node (lf 1417357) (lf 103916265447589) (lf 16846151899) (lf 9408965512754617893054)) (node (lf 963870385950048390) (lf 16980091067) (lf 131407277777063) (lf 3211569)) (node (lf 56627600613383) (lf 4765294601) (lf 140203907735727) (lf 3342685)) (node (lf 15906218125) (lf 5704933395) (lf 3080313) (lf 3441023)))) (node (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 121510599237781) (lf 17114816731)) (node (lf 1812127763) (lf 101717107859607) (lf 1826911) (lf 3449251)) (node (lf 120958896783500) (lf 17114325175) (lf 136905372803241) (lf 3473729)) (node (lf 1035927981531652230) (lf 7315497029) (lf 132507192107217) (lf 3506535))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (lf 132503030833321) (lf 122610110882003) (lf 141304224653533)) (node (lf 5704425477) (lf 136351858458792) (lf 15504023779) (lf 3162395)) (node (lf 1351717) (lf 46734412128261) (lf 132507057823949) (lf 3539273)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 679987) (lf 3482023))) (node (node (node (lf 73735) (lf 138553901154406) (lf 73735) (lf 73735)) (lf 12550824083) (lf 16644776148) (lf 141304358985919)) (node (lf 5838659591) (lf 16845856923) (lf 1062977070778040484) (lf 3424553)) (node (lf 125905424130181) (lf 56630687948871) (lf 69826572574799) (lf 3539285)) (node (lf 7315267629) (lf 16040714383) (lf 16712130743) (lf 3219847))) (node (node (lf 13758734477) (lf 846777897163571348) (lf 9224371956933029675162) (lf 141304224751857)) (node (lf 172041) (lf 16980091053) (lf 131407143297191) (lf 3424565)) (node (lf 10846928735012546469894) (lf 180324605132808) (lf 131407143362735) (lf 3293535)) (node (lf 4228259887) (lf 14698586323) (lf 136904835801273) (lf 98967321215016)))) (node (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 990910679573217428) (lf 2072701)) (node (lf 10403094675) (lf 9076653869361651925158) (lf 1576329145188302926) (lf 3383707)) (node (lf 12819062935) (lf 516157) (lf 68727060930661) (lf 3227973)) (node (lf 26940786647049) (lf 15906513101) (lf 141303419314385) (lf 3244397))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 119311441649815) (lf 1153060609606779068)) (node (lf 12147925139) (lf 4228341811) (lf 55531981545509) (lf 3178789)) (node (lf 55528894308389) (lf 117111747289221) (lf 132507057627309) (lf 3260747)) (node (lf 8560118009301034123400) (lf 6375989263) (lf 2023635) (lf 3391859))) (node (node (node (lf 2751537157) (lf 139654083887216) (lf 2751537157) (lf 2751537157)) (lf 29140480991253) (lf 8255152219) (lf 140204578824415)) (node (lf 10256777044238822162438) (lf 8389107771) (lf 1892455) (lf 3162411)) (node (lf 125906229436549) (lf 118211393151111) (lf 69826438291503) (lf 3473751)) (node (lf 11879686309) (lf 7583965261) (lf 16577781975) (lf 3416479))) (node (node (lf 1695887) (lf 1499191) (lf 1567303803656110156) (lf 141304157634800)) (node (lf 1269907) (lf 8523341883) (lf 9076843046387410583718) (lf 3359031)) (node (lf 100617059377319) (lf 745549) (lf 1144045712428351662) (lf 3309923)) (node (lf 7449468967) (lf 14698569875) (lf 1121531562716496056) (lf 1376296))))) (node (node (node (node (node (lf 141838207991812) (lf 100067638165556) (lf 141838207991812) (lf 141838207991812)) (lf 12819243183) (lf 1531274456545771540) (lf 8389615675)) (node (lf 936845489046913160) (lf 1396146124410372118) (lf 139103053766869) (lf 3252619)) (node (lf 12550627475) (lf 69823216672815) (lf 128108608659625) (lf 3522871)) (node (lf 127004935774343) (lf 1794255) (lf 62129722499121) (lf 3457381))) (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (lf 7583703085) (lf 52232641470535) (lf 1711436586065559612)) (node (lf 14161240211) (lf 101717107974313) (lf 14967038159) (lf 3293463)) (node (lf 14966841487) (lf 5704884293) (lf 62129722466349) (lf 3260743)) (node (lf 101716168335525) (lf 15906611405) (lf 9445818464106941382832) (lf 3244399))) (node (node (node (lf 13355835527) (lf 1966192) (lf 13355835527) (lf 13355835527)) (lf 3691405331) (lf 9076798002144061571222) (lf 69826438225983)) (node (lf 14295670933) (lf 12685107379) (lf 1603336999258325028) (lf 3162407)) (node (lf 10773348923201055662084) (lf 125358554259588) (lf 1080994217999302828) (lf 3211601)) (node (lf 1433773) (lf 16040730831) (lf 1859795) (lf 3408249))) (node (node (lf 1155205) (lf 1387141674136010772) (lf 14832853203) (lf 9445881521099733975230)) (node (lf 14429642887) (lf 68723570810925) (lf 1612345298024710182) (lf 3326251)) (node (lf 56628003282983) (lf 126457663250566) (lf 132507192058063) (lf 3244381)) (node (lf 11611185293) (lf 1728595) (lf 3080313) (lf 3359103)))) (node (node (node (node (lf 9798992004) (lf 131953475846196) (lf 9798992004) (lf 9798992004)) (lf 11745419407) (lf 121510330785989) (lf 17114833147)) (node (lf 1204243) (lf 101717107957911) (lf 14832804045) (lf 3326211)) (node (lf 103364428988556) (lf 17114325179) (lf 136905372803301) (lf 3350935)) (node (lf 127005875298439) (lf 6241787981) (lf 1657386792527724592) (lf 3408231))) (node (node (node (lf 7231862348606289805445) (lf 131955623329876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849705) (lf 1540282755446358038) (lf 141304224768221)) (node (lf 5704425491) (lf 101717040857256) (lf 1859683) (lf 3473689)) (node (lf 122058542629006) (lf 5704818693) (lf 13429788193594314162220) (lf 3424585)) (node (lf 101716168319113) (lf 5436465223) (lf 1007667) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148170899) (lf 136903762043093) (lf 1720444884026638398)) (node (lf 3691175955) (lf 12819325083) (lf 128108474179749) (lf 3326247)) (node (lf 125905692598437) (lf 6912925767) (lf 69826572574823) (lf 3424597)) (node (lf 1417261) (lf 13893165199) (lf 17114800375) (lf 3506553))) (node (node (lf 1679501) (lf 103916265447573) (lf 14967070875) (lf 141304359002361)) (node (lf 188437) (lf 12685058221) (lf 128108608413863) (lf 3309875)) (node (lf 56628540203047) (lf 5436383241) (lf 132507191861423) (lf 3211615)) (node (lf 8707709976289488437388) (lf 6107619411) (lf 141303956185305) (lf 3473791)))) (node (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 119311307415701) (lf 17114816699)) (node (lf 5570224147) (lf 135802102669463) (lf 69825364451415) (lf 3482023)) (node (lf 990895282450497676) (lf 17114325167) (lf 1080992019110461608) (lf 3522881)) (node (lf 1384489) (lf 7315628109) (lf 141303419347177) (lf 3539303))) (node (node (node (lf 4764803079) (lf 1753174) (lf 4764803079) (lf 4764803079)) (lf 16174686381) (lf 119311441748119) (lf 141304224653501)) (node (lf 5704687637) (lf 4228358203) (lf 15436906723) (lf 3195163)) (node (lf 29140078370853) (lf 55531042021381) (lf 132507057823917) (lf 3162443)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 1666398938913718322) (lf 3506545))) (node (node (node (lf 2751537159) (lf 139653412798566) (lf 2751537159) (lf 2751537159)) (lf 837769598330101906) (lf 1794139) (lf 141304358953199)) (node (lf 5838921751) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3457321)) (node (lf 99517413499013) (lf 56630687883271) (lf 69826572574767) (lf 3359063)) (node (lf 4094009381) (lf 8781650092566125265038) (lf 17114783975) (lf 3277179))) (node (node (lf 1171591) (lf 828761849185206420) (lf 1810525) (lf 141304291885304)) (node (lf 153933104447496) (lf 1135011022429913260) (lf 9076870068535266394310) (lf 3473717)) (node (lf 10847144907794660253702) (lf 180325276237832) (lf 140203773255855) (lf 3318163)) (node (lf 7449485359) (lf 14295916691) (lf 1153058410315186392) (lf 100066832859176)))) (node (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 62125695688745) (lf 972894631594852500) (lf 68727732019261)) (node (lf 12013707411) (lf 9076653869361651925142) (lf 140202699612375) (lf 3358995)) (node (lf 14966546583) (lf 516145) (lf 62129722662989) (lf 3293509)) (node (lf 1333091880732508196) (lf 14027432077) (lf 9445818464107210014928) (lf 3309933))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 3691421747) (lf 122609976631495) (lf 1139548160517701820)) (node (lf 14295408787) (lf 4228341787) (lf 59930162274341) (lf 3195173)) (node (lf 55528088969221) (lf 125907840311429) (lf 139104127590605) (lf 3293515)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 2023603) (lf 3506547))) (node (node (node (lf 335881) (lf 139654620758136) (lf 335881) (lf 335881)) (lf 33538661720085) (lf 6376087635) (lf 140204578824383)) (node (lf 12282159251) (lf 68723570860085) (lf 56631493189671) (lf 3195179)) (node (lf 810742502202318980) (lf 127007486173319) (lf 13503521126143398363182) (lf 3490135)) (node (lf 12685025453) (lf 1513271052884099148) (lf 16577781943) (lf 3441021))) (node (node (lf 11745222791) (lf 34638307680295) (lf 1567320846287716436) (lf 3162371)) (node (lf 1532059) (lf 4228309039) (lf 9076870068535266164902) (lf 3408183)) (node (lf 96218610196615) (lf 745551) (lf 1974385) (lf 3342691)) (node (lf 4228243471) (lf 981902380739747986) (lf 1153058409375531192) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8a431c34f0859 0x9ea14dc29b0b7e 0xa8e061815705de 0x9ea432c24b053d) (w 0x1932433c0c302a2 0xfa421748698c06 0x7940f3810e90d7 0x188c2d6840490db)) (q (w 0x21c62d6864c90df 0x1ebc439c7dd0f05 0x21de05b826290eb 0x12942214879847e) (w 0x1fa43ab487b8bb2 0x10cc43fc72b10fb 0xa1a440c34f06ea 0x1e4c38284e70b66))) (q (q (w 0x1d743af86970d32 0x1a5e1a7816b0866 0x1f6a441c7e90df9 0xe8408b48858fba) (w 0x5941414117874a 0x1b840a381c5060e 0x1a1434086870d7a 0x13e2443c0070cfe)) (q (w 0x192a444c5bf0b92 0x52c2a3488b8a9e 0x10441d1827902a6 0x170c331488d8b96) (w 0x21f4355488f8b7a 0x19342d782849123 0x1a643f687051127 0x22563ad875f0d2a)))) (q (q (q (w 0x3a44bc5b5085d 0x10740158899817e 0x170c20e489b8836 0xa1244fc639113b) (w 0x183c31c48a1847e 0x22961f484069147 0x1f9a453c5d9088d 0x22ae3ec88a98fd2)) (q (w 0x22b607e80bd021d 0x111622285bd0895 0x1eba225c29704e9 0x162431188af910a) (w 0x22ce33788a29163 0x138a45ac5b90c71 0x1fa43e248b78962 0x1d2a45cc5e90fce))) (q (q (w 0x1c4a45dc7570fd2 0x1f5439c48bd8fba 0x2306307863c917f 0x1eee34e87bb0b6d) (w 0x1bd2461c66f0bed 0x1ed43ae48c58f96 0x220c37848c78f26 0x232e18a829a9193)) (q (w 0xa7a466c5b1098d 0x1d32467c5db062a 0x1a7437848d18fba 0x22f645e86f291a7) (w 0x192246ac7cb0e9d 0x236621688d78b5a 0x233a46dc60f0c75 0xc0432648dd8496))))) (q (q (q (q (w 0x23860c3804e91bf 0x1ada471c7e90e21 0x23963b786b78faa 0xa0a473c14b0399) (w 0x9920fdc1ff03f6 0x1fa43d641ff847e 0x1902475c78d11d3 0x1a3435348ed8a66)) (q (w 0x1a9e43a858e8d1b 0xe0437287770e7d 0x15b40e648ef838a 0x23ce2ea85fa91e3) (w 0x30447ac24f04e9 0x23e6060800e91ef 0xefe1dc83bf11b1 0x1b9e0e286910dcd))) (q (q (w 0x236637987dd0f8d 0x23f60ff88fb8bd2 0x131a47fc5db053d 0xbcc31e49018b66) (w 0x241630981cc9207 0xe22483c4910839 0x242e2448909891e 0x732354c6910d51)) (q (w 0x1f74379490d83ba 0x124c29c8640921f 0x1d4c3bd86f89223 0x102448ac2651227) (w 0x1e1c3da8750922f 0x246e26384091233 0x24760c285df09fd 0xa6a48fc2f304e9)))) (q (q (q (w 0xc340e6492182fa 0x238e47187e6861b 0x248e13c85cb0841 0x17e2492c77b0ea5) (w 0x17e2493c5cf0cde 0x146c3204929855a 0x24b646887c69257 0x1e32497c5e90812)) (q (w 0x172c15049318fd2 0x8f415049338b7a 0x24de2da8408926b 0x1f9a372c6e50389) (w 0x24e62c688e991d2 0x23a4325493b8c9e 0x24fe0c381bc927b 0x4161fe810508e9))) (q (q (w 0xa821fec871085d 0x92c48f49418bc2 0x231646287de923f 0x242c44d494384c6) (w 0x25163e587de9137 0x23e24a3c8c50c4d 0x19c04148f98192 0xa0c44187d89293)) (q (w 0x252e30183010c4e 0x1b4a4a6c3010505 0x2546379894f8fba 0x4f41148261033e) (w 0x25561d1854892a7 0xf2c237c46f0959 0x10724abc1310252 0x1732317c5cd0c5e)))))) (q (q (q (q (q (w 0x1a6c3f249598c32 0xe0445f87a492b7 0x67a4afc55f12bb 0xfcc44d4961826a) (w 0xdc244dc04d06ca 0x1f2c3ad4963864a 0x10b44b2c7ed0eb7 0x25a63e5872e92cf)) (q (w 0x256e383895b0c49 0x1c024b5c60f0cc5 0xa0c380c7ed0f96 0x1f0c342496d8c9a) (w 0x25c600386e112df 0x134c26b81e90a91 0x25d617881cc92e7 0x25d236ac7cb0da9))) (q (q (w 0x25bc39d497585d6 0x25ca4b7c381000e 0x8fc13049778682 0x25ee2d584c292f3) (w 0x1cb24bec24b04ed 0x6fa4bfc74d0fba 0x122c23a498180c6 0x14fc26a49838202)) (q (w 0x261e2d98282930b 0x7324c4c23f0505 0x131a176c2ed05ea 0xb3c18c498b827a) (w 0x1a3a167c1310256 0x93c05443198d22 0x78c2cd89548d1f 0x54c26a81bf09ae)))) (q (q (q (w 0x18542e64691855a 0x15240e4867904ae 0x25cc1fc83430016 0x13024aac6910712) (w 0x1e0c202898d8b62 0x7323c1c6930e9a 0x9dc13a830b03ca 0x3a4c7c24b10ca)) (q (w 0x9442e64991817a 0x265643e87d89327 0x1c144cbc77b0ebd 0x23d605e88f49333) (w 0x247a4cdc867001e 0x4f40cf499d817a 0x268612881cc933f 0x188a4d1c0c3123d))) (q (q (w 0xc044c449a58c06 0x26a62d88408934f 0x17da4d5c6110b99 0xb8c43c49ad88a2) (w 0x26c61718262935f 0xe224d9c3e90859 0x169c2d083c30a7a 0x26de21c8662936b)) (q (w 0x26e633584390bed 0xd924ddc44f0bed 0x6a40c849bd8796 0x26f433549bf840a) (w 0x270630b81cc937b 0xa1a4e1c2290345 0x8fc21989c59332 0x149431249c781ae))))) (q (q (q (q (w 0x1cca4e5c2e31393 0x273e36c89cd8ef6 0x1aca4e8c5830c49 0x128422346b38d36) (w 0x275602f837693a7 0x10124ebc32d0815 0x23543ef49d9865a 0xc94311840b11ab)) (q (w 0x276e26a84d70a36 0x1d4c31385ad080d 0x1be434a86990fbe 0x1a1400346998dea) (w 0x1d3c20346858d0e 0x98c3ef85b50d2a 0x1d32343c6990c4e 0xb8c3434695929e))) (q (q (w 0x169c1ce854a8e9f 0x3fc096494f8b42 0x277e16c862693bb 0xdd24acc3f912b1) (w 0xcb440549e180be 0x1d3e05b874e93c7 0xa7a4f2c3950c45 0x27a60c589e79342)) (q (w 0x102a4f5c02d068d 0x92c13949ed8156 0x94416885cc93df 0x27c60c581cd13d2) (w 0x1c1a36dc69b0db5 0x93c00747078d36 0x27d613a886713e7 0x192a4fbc1810399)))) (q (q (q (w 0x3fc08a49f985f2 0x27f605b81fe93f7 0x1bea4ffc0f1050d 0x25c40e2469b8d36) (w 0x280628d862292e3 0x25f2501c15913dd 0x1a641314a058552 0xb8c05b86998b5e)) (q (w 0x9542e6474f8e9e 0x3c0e683fb0c2e 0x712503c155029e 0x16ac26046e18dc2) (w 0x1cee39d83809413 0x282e17782e90399 0x189a4fac2ad13ea 0x1d343ed84050b5a))) (q (q (w 0x1ed43d94a0d8d26 0x183c4db85f68f67 0x283e0808474936f 0x1352508c6150946) (w 0x69c1c481cd0a86 0x198c0c886150c2e 0x26e421c820d0522 0x284e02685f70bf2)) (q (w 0xe8c1a1802312a9 0x1ab24aac4d509ae 0x1cb250ac6f30fba 0x8a44cf4a1790e6) (w 0x286e49b82649433 0x1b4a50ec9cd06e1 0xa413a4a1f90e6 0x288e01080649443))))))) (q (q (q (q (q (q (w 0x992512c1e504e9 0x1ed43984a27816e 0x1022514c6af0e63 0x16bc46f4a2b92fe) (w 0x1a7437e87e7129a 0x28b615489ee8d3b 0x2192517c0ff05ad 0x150426a4a318552)) (q (w 0x28d619284089467 0x253451bc5af0c99 0x28ee46886ac9473 0x19fe340867f000d) (w 0x2642340c2ad1335 0x282c51682750052 0x17f24cdc24b0552 0x21f43784a3d88a2))) (q (q (w 0x29063da86d6947f 0x27ea521c8910861 0x1bc13381cd05b2 0x134c4b9813503d2) (w 0x27142184a4589ae 0x292606b823f148f 0x19b2525c0cd0865 0x1a6c5134a4d862a)) (q (w 0x277e4ef8274949f 0x266a528c2ad1479 0x27d40c8499b8316 0x294e307866493eb) (w 0x192252ac2f90511 0x28541324a578b5e 0x296e11f828694b3 0x297605584770839)))) (q (q (q (w 0x23e40c2818113e9 0x16d414349f5809a 0xd0426b4a5f8862 0x298e2da843094c3) (w 0x299637e875714bd 0x282c3404a6781ae 0x1f6c31146818302 0xb8c3124a698d26)) (q (w 0x29b609e81a094d7 0xd92537c0fd0225 0x1b40444a71809a 0x29d62d7862694e7) (w 0x1a4c37987db04c6 0x1ad63e986b48d27 0x29c4379c44f1135 0x226e11b80888fb7))) (q (q (w 0x186a53bc3410845 0x27c414f81c90caa 0x29b232ac5c50b86 0x94c2e649f180be) (w 0x3f40544a7987ee 0xfdc1298a7b817e 0x29fe187866c94fb 0x98a540c9bb06c9)) (q (w 0xe7c1f24a838b5e 0x1b42542c08b0106 0x1bf637e8a878fd2 0x44a544c6750b4d) (w 0x2740954a8b8202 0x2a3628e8622813b 0xb4e16a82d30b99 0xb561c088bf0edd))))) (q (q (q (q (w 0x29fa164c2c905ed 0x33421842f78c2e 0xa2c4cc8430917f 0x18943da87e09333) (w 0x254c50c85af0dae 0x266a36bc51d05c6 0x23a42c5499b809a 0x180c46f4a7f8c92)) (q (w 0x26e64dc89bc951f 0x26f60268191041a 0x146c28e84d51085 0x29943f487d90c4a) (w 0x20dc40480d705c6 0x212c1a48a919036 0x183c4e089b5108e 0x2a4e0b186010c2a))) (q (q (w 0x2022464c8c904c5 0x125440d8837138e 0xd240b18a930cc6 0x604494804d137e) (w 0x13cc27a89bd034e 0x18924e3c5d109de 0x2dc1718a939286 0x212c421851d047e)) (q (w 0x211c40d88091056 0x18544e08a13136a 0x26ec25486630c02 0x6044e3835b136e) (w 0x17444df89bd1252 0x13d427984ef009a 0x26d414889b8936b 0x13d4277804d0ba2)))) (q (q (q (w 0x26d627785d10bf2 0x17e24dbc5d10bed 0x9c04249b98552 0x26d442649bd8046) (w 0x18942d68408936b 0x284e1d184d4938f 0x273e0d189cf06e9 0x108a54ac05f065a)) (q (w 0x25cc4214a97864a 0x13bc4cd88090dae 0xe0c337884b09e6 0x1dec3998375064a) (w 0x1fa4533881b0db2 0x8a402f81a30da2 0xd6c41b8673108e 0x26d442681630692))) (q (q (w 0x17cc45383649337 0x19b42e186150caa 0x13d4279804d0ba2 0x266c4da884d0cde) (w 0x229e4cd8a708cab 0x10fc2fe828d0b99 0x195432988a70872 0x33427984ef0ba2)) (q (w 0x213418a89b5109a 0x2dc3ed882a887f 0x195618a884c8ca7 0x98c52285b51469) (w 0x1dec3ee86f90e9a 0x3da3a6c6b10d5a 0x11dc3a68a4580be 0x194c3ed882b0e9e)))))) (q (q (q (q (q (w 0x58c17186d71086 0x19bc42584f309de 0x26d44268673108e 0x10fe21f818b1336) (w 0x28c42fe843d06c9 0x195421f88090552 0x266c277804d0ba2 0x10e421e8130887f)) (q (w 0x1bc43f48a67106e 0x194c15782630bfa 0x174412c82e3047e 0x206c4cd84ef0692) (w 0x10fc0c8820d041e 0x26d4426866f1096 0x1956026819702c6 0x134c51183a9010d))) (q (q (w 0xc941ec86d789ae 0x1dec399837506ee 0x68c1c488430db2 0x20ac02f8615152a) (w 0x174421c844f0cda 0x13bc1b281970692 0x266c11484f509e6 0x644106820f040a)) (q (w 0x58c3398847087e 0x26d4426804d032e 0x1b5e36b89728e9b 0x23e43edc3f3083d) (w 0x1b5c421832d1056 0xdd41bb832507b2 0x68c36c877b0e66 0xd243a688a700be)))) (q (q (q (w 0x81411484f309de 0x19bc21f8191041e 0x65c0b18673108e 0x213432a8809009a) (w 0x4d4548443f936a 0x8fc52482610b5a 0x1fa4378880905c6 0x206c41b80d714ca)) (q (w 0x19544fa8a508cab 0x13bc1a485d102c6 0x212c339884709e6 0x10fc3fe81850cde) (w 0x1a0232ac9b5109a 0x1a0621f87fd009a 0x1b5e28e832d138d 0x1b5c4218a0712a9))) (q (q (w 0x212c33988471056 0x1d4c02686f30cde 0x1be43e5877b0fbe 0x8fc32982630dea) (w 0x1744340880905c6 0x19bc42584f309de 0x1ff40c2881b0302 0x213432a835b087e)) (q (w 0x1fa43c0443f936a 0x37c08381328ca7 0x16cc26141078616 0x1e14340c2650cab) (w 0x1f7c38c87cb0df6 0xe742d046d78fca 0x113c2fe46f38b4e 0x1bee1ad84508deb))))) (q (q (q (q (w 0x162a399c05f0345 0x16c4271474d927a 0x172426c47538862 0x24f6040812e914f) (w 0x92c4f780290895 0x255603d808a8897 0x19224cdc54f0c91 0x1f2c3f649399272)) (q (w 0x141425a84fc936b 0x1b408c49c78ba2 0x281e2b981cc93eb 0x1e12524c97f06f1) (w 0x29963128a51928a 0x28861258a211459 0x178407183fb0891 0xcb4466840894cf))) (q (q (w 0x21ac45d840694e3 0x2a5619284d89523 0x2a6627488c70861 0x2a6e025804d0541) (w 0x15ea54ec13504f5 0x285c1ba4a9f879a 0x156c2ae88ee942f 0x2a8e2d884e69543)) (q (w 0x2a962c588eb09c5 0x13e2553c87f06e9 0x1f2c3d84aa9896a 0x2ab63d6858c9557) (w 0xd3c45288bb0861 0x21d42c548bb87d2 0x1dec3ca84e6955f 0x138a3afc75f0b66)))) (q (q (q (w 0x1d7c4cc4ab18b56 0x1f2c3c2475f8862 0x246648c84c08f0b 0x1e423f3c8d30fcd) (w 0x180c49c48d3936a 0x1e4e3da87929273 0x18923c6ca870f19 0x294431449998a3a)) (q (w 0x13bc15046298992 0x1ed43c349b58892 0x174428285fc8f0f 0x1cbe555872e950f) (w 0x13f2559c07b0431 0x2ade0b18ab58692 0x1f2255cc18b0539 0x17943138945928a))) (q (q (w 0x10c255ec6031577 0x21f43e24aa39546 0xd3c2f28433157f 0x179455f842e9583) (w 0x21a2562c3e91587 0x2ac54e4ac79172 0x2b2607f8112953b 0x24b62f2892d080d)) (q (w 0x1d5a565c5330c75 0xcb421884c70ca6 0x2432329c4b1069e 0x10c27e4757840e) (w 0x2b3624a8130921b 0x22be31188af0b1d 0x9da567c5c904e5 0xc640034ad18b92)))))))) (q (q (q (q (q (q (q (w 0x22be30188ae8633 0x12d428185dd09f9 0x2b560c782a095a7 0x1d7e1f4834f0ebd) (w 0x4c256bc34f09d1 0xc4c1864ad980f6 0x2b6e0ae8276861b 0x199456ec2110539)) (q (w 0x2b7e2ed860f0626 0x92c432820d0541 0x2b8e25884e495c3 0x2192572c5df1571) (w 0x289413b4ae78bbe 0x1f2655587c8944b 0xa6a555ca2b06e9 0x162a574c16305f2))) (q (q (w 0x15343364aeb8a9e 0x1c5e38c871695db 0x4c2577c2f90539 0xc4414d820f841e) (w 0x2bce25884e695e3 0x77411d4af5869e 0x263e570898e95ef 0x2a6257cc6030c4d)) (q (w 0x25d257dc54f069e 0x20a57ec24b15be 0xa7257fc041008a 0x234c3274b018092) (w 0x1e463e587909607 0x13da3e5c20b1381 0xfa45484b05896a 0x2c1e301864a9523)))) (q (q (q (w 0x2702584c3490891 0x2c2e33586670ada 0x18e4586c5c109b1 0x7341878666961f) (w 0x16e43354b119382 0x79c0b046698cd2 0x1754518466b804a 0x26ee2e989ba9463)) (q (w 0x1bd24dcc5d51371 0xaa451046f58ba6 0xa5e14b844a9443 0xefa225c5df13d1) (w 0x1a2c00343bf8932 0x1a0e34180068d17 0x262003c689000d 0x1a8404c46898d3e))) (q (q (w 0x26635180988d3f 0x712350c6dd0389 0x1b8c0e246a38dbe 0x1b763748202838b) (w 0x922101c6eb0405 0x1c2416142498dde 0xb0e38582c28dbf 0xe02371c7370701)) (q (w 0x1cf41c046e98e72 0x1bbe39f83808dd7 0xf021c0c7410701 0x1dfc25943c18e86) (w 0x12ce3be84b28e13 0x16da385c7bd0b6d 0x1efc2db47378f82 0x18363eb860c8b6f))))) (q (q (q (q (w 0x1b7a344c7e90d11 0x1fa41e046df8fd2 0xb0e3ee82c28783 0x1b72385c7dd0e15) (w 0x1dec35846dd8f6a 0x1a7e3bd869e8d63 0x80a04cc7190131 0x1f4c36342038e32)) (q (w 0x1c663e987a28d8f 0x1b8a350c7d30d41 0x1f5435f46e38fa6 0x1ce63ea87648d7f) (w 0x1a0a39ec7d50f35 0x1f5435146838faa 0x1ba63ea86e88d47 0x1b2a360c7c30d81))) (q (q (w 0x1f0c38e46cb8f86 0x1c963e187248e3b 0x1a393c7a90e4d 0x1ea40e240078f52) (w 0x1bae3d486ea838b 0x1c7a35cc7770d71 0x1ddc3a4471f8eee 0x1d063bb876a8e7f)) (q (w 0x1a2a3a1c7770ee9 0x1ddc377468b8eee 0x1b1638786c48ddf 0x1b3a35dc70f0d75) (w 0x112c14d46cf8e1e 0x1a4628986908897 0x1a02387c5b304c9 0x146c26c4681827a)))) (q (q (q (w 0x107c23b85c70c56 0x4f426447498846 0x4f448082608ecb 0x90c12089708ed7) (w 0x99c131813b0eeb 0x289401081608eef 0x21cc3b5477b84ee 0x1954130476b921e)) (q (w 0x1f7c34d87850efb 0x4f428e86250fca 0x1e6e2ef84fc8eff 0x1c1c14247a3830a) (w 0x18f23dac7f30f53 0x1efe2a387bd83d6 0x98a3e0c3a30b86 0x8fc3e1c5e711b2))) (q (q (w 0x1f561a7880c8fa7 0x10cc1f883510d09 0xcb442947d7885e 0x1fa60a882768fbb) (w 0x1efc31c49e98496 0x2c4e20d83a30f7f 0x1f2a58ac89510d5 0x1e1c26147cb83be)) (q (w 0x9842d58b178dee 0x2c6628e813d0efe 0x108258dc4910c81 0x16bc58c4b1d864a) (w 0x2bfc150477f8efe 0x237a58cc5e101d6 0x8f41424b1f8c16 0x81c10980829643)))))) (q (q (q (q (q (w 0x1764254896a8427 0x2c9601482729647 0x188a593c66b0231 0x21cc44284c30b56) (w 0xfb41f5896e9653 0x9ec09a84c69657 0x102c20280ab0b62 0x2cbe0f48546965b)) (q (w 0x21cc5964b318926 0x24dc1314b3391a2 0x241249bc90f11a2 0x2416320863d03c6) (w 0x17ea343c6990d0d 0x25c234cc5d3089e 0x199a59ac16702da 0x15342c54b378c1e))) (q (q (w 0x2cee06786849673 0x3e259ec16b09c9 0x171431f4095812a 0x1bc13c8547167f) (w 0x2d0608c866b00da 0x2b8a5a1c5c30891 0x9345174b4582d6 0x153424a8662968f)) (q (w 0x2d2e12289709693 0x184425083f91305 0xfec07080a89307 0x2d3605e80fd049e) (w 0x2ac0778b2104f1 0x1bbc3cf85309643 0x2d461238284969f 0x29043e64b53819e)))) (q (q (q (w 0x2cda5abc5ed16ab 0x2cda5acc5d90952 0x11dc4954b5b8bb2 0x2d7e2da828496bb) (w 0x18f25b0c13504f1 0x1c3524b638c26 0xe8c01683448d4b 0x2d9e0b584e696cb)) (q (w 0x12445b4c0c70839 0x2db61d3863c96d7 0x138a5b7c0c90839 0xa0a5b8c4b10a9e) (w 0x3342234b738b5e 0x17c196837896eb 0x2de60b4828696ef 0x1dc5bdc06d0105))) (q (q (w 0x2cee0698b3a96fb 0x1302449c8a91125 0x180c4cc4b7f8a3a 0xe9401383449703) (w 0x2e0e06381190842 0x1b0a5c2c6070c4d 0x17643364b878d16 0x7d40fb864a9713)) (q (w 0x9e412582b29717 0x3bc2054b8d84f6 0x1b8c3cc852e971f 0x7cc5b98b8a9723) (w 0x1b8c3a24b9383ea 0x2e560ea852e8e8b 0x25aa559c3111565 0xc5459b4b978ce2))))) (q (q (q (q (w 0x2e6e3388b5a9733 0x139a5cec21112e9 0xccc3c14b9f8b66 0xb745c24ba18a52) (w 0xe3450486229747 0x1a9405d4ba58a52 0x1a9601d84e68177 0x2e9e0fb81f315c5)) (q (w 0x130c5d4c7870f99 0x138a5d5c4b10bd6 0x2ebe1da8bad8776 0x199a352c0390d49) (w 0x183c18a85d90952 0x2ece17c82829763 0x120a5dac4b10981 0x1bac3428769015e))) (q (q (w 0x171431e44838e76 0x182c3264bb784f2 0xe5c2604bb985fa 0x2ef625886a49777) (w 0x18e25dfc3f30841 0x28243124bc18a36 0x2f16016800e9787 0xa925e3c6210991)) (q (w 0x640d04bc98316 0x2bc04b84069797 0x19b42b2867c812f 0x1640d24bcd8cce) (w 0x27343e74bcf827e 0x2d5e5ab81a497a3 0x2f4e1f980c70841 0x1932593cb271719)))) (q (q (q (w 0x3a41524bd585f2 0x2f6624a844497af 0x2f6e1c683910f05 0x192a5ecc34917b1) (w 0x1e4c3e64bdd8c16 0x14ec46d4bdf8bd6 0x2225f1c2f117c3 0x129c1f0812b0216)) (q (w 0x2f9607380770712 0x2f9e03e83e10111 0xf5a4fcc54d13f1 0x1f41f0856706b6) (w 0x19c44604be9894e 0x1bbc3cf852c97d7 0x2fb63d5855e8f3f 0x2fbe036853b03dd))) (q (q (w 0x1b925f8c2e512e1 0x2e325f9c21d0446 0x13e25fac0c705e6 0x2f8a5fbc5690316) (w 0x1c341844bf98ce2 0x2ff62e0866c97f7 0x6825ffc3f30899 0x300636d82a502c6)) (q (w 0x18fa601c3eb0809 0x220c4494c058c26 0x301e3c681a29127 0x682604c33106e9) (w 0x12c40b584c7143e 0x302e0b581a0943f 0x139a528ca510981 0x5ac2588b45076e))))))) (q (q (q (q (q (q (w 0x303e1a48444981b 0x8440e64c11819a 0x170430984fd09ee 0x304e320863d0a76) (w 0xd1260ac0670111 0x305e20e841f0742 0x21260cc00b0182 0x2c4260dc07d07c2)) (q (w 0x2f8c5ad896b042a 0x27bc510816097c7 0x15a427f4c1d8552 0x30861fd844c983f) (w 0x18a2611c32506e9 0x18a609c82e50a56 0xe22612c8cd0809 0x107420f8c278742))) (q (q (w 0x30ae38387969853 0x282c585c3171615 0x1cc44f04c2d85de 0x22a451c4c2f8ea2) (w 0xfcc227841c9473 0x30ce33989ba9863 0x193a61ac7f30c9d 0x244261bc8a90a9a)) (q (w 0x233a61cc67505e6 0x19bc46d4c3b81d2 0x30fe0648a04987b 0x18f428d84770f05) (w 0x19b2620c60f187a 0x171413b4c43879a 0x311e3918358988b 0x312606683490899)))) (q (q (q (w 0x43a625c8730981 0xa12626c2790cd6 0x224a627c7111106 0x8440c848938602) (w 0x9d2628c4fd09ee 0x22a43254b25964a 0x315610a857898a7 0x30f262bcb5b12d6)) (q (w 0x30c13c4c5996da 0x3176234861a98b7 0x192262fc3fb001d 0x1bc08c4c618c06) (w 0x14e424688a298c7 0x8c403d808898cb 0x31a618b866498cf 0x2bf460e4c6b8ada))) (q (q (w 0xc4455c4c1d8552 0x31b650582749573 0x1dc0414c6f818e 0x18ec0f48a2c98e3) (w 0x19bc3078afd183a 0x172c13c4c1d8552 0x19cc2fb4c738cd6 0x119c2e64c758b9e)) (q (w 0x31e61e3857a98ef 0x9e263dc72906b1 0x14a42604c7d818e 0xe8c1a24c7f8652) (w 0xdc402a83589903 0x24942024c8386f2 0x5bc1414c858f12 0x5cc1434c8785fe))))) (q (q (q (q (w 0x1b843458b3b1913 0xebc2714c8b8dca 0x1e942b04c8d8766 0x324609a8276991f) (w 0x110a649c17d0539 0x16b455d4c95893e 0x326621f84f8992f 0x326e2e7864309ee)) (q (w 0x13ac64ec3cd06cd 0x328605283fe993f 0x22c2651c0cd0535 0x29fa458c54f0c06) (w 0x1d3253fc54f0c06 0x24b23a6c51d0c06 0x176c5294ca587d2 0x32a624a842c994f))) (q (q (w 0x1efa655c5330c71 0x177c56a44cb8996 0x32b61e1836495ab 0xdd264fcc9f0cc5) (w 0x1044864caf865a 0x32c629a84da921b 0xb8c28e8a510c55 0x32ce28d84c094a3)) (q (w 0x13410884f50325 0x32de33a85fa996b 0x112422383cb06cd 0x32ee2e983fb1973) (w 0x32f62a8834d09c5 0x58265fc54f0c9d 0x232660c277144a 0x150431f4cc380da)))) (q (q (q (w 0x331e1fa8420998b 0x332629b815909a9 0x17e2665c5d10bf1 0x333e2e88ccd8a12) (w 0x1352668c7c50bc9 0x143c2fc4cd3896a 0x134a66bc67319ab 0x20a66cc505096a)) (q (w 0x64466dc07b040a 0x2b7610a8adc99bb 0x271a66fc3f30891 0x2c045184ce1831e) (w 0x3352580c24b0baa 0x2bf431e4ce38cea 0x1692672c60f0cde 0x1240c94ce787b2))) (q (q (w 0x33ae0b1829a99d3 0x17e2676c21b0b15 0x1922677c5d10a0a 0x35418c4cf18aaa) (w 0xe043eb8cf381a2 0xefc1e04cf58e76 0x21f42aa834b077f 0x231c27143c19152)) (q (w 0x338a67cc43319ef 0x2dfa45ac533116a 0x231c2734b7f8962 0x339e2a68ce699c7) (w 0x106a67dc8e90b11 0x173c59b4cfd864a 0x12c4196891a99ff 0x21f449887529a03)))))) (q (q (q (q (q (w 0x340e10281928ea7 0x192a682c72b06ed 0x24642044d0791a6 0x280e1778a029a13) (w 0x2b6a57dc3e915f5 0x3ac66f4d0b8186 0x343e07282a09a1b 0x130a4c6c98d0811)) (q (w 0x30c4c84d118962 0x47e08f81109323 0x180c689c8b90c95 0x2d4c0b78b4a9a2b) (w 0x101a5a5c289050a 0x10c222fc45908be 0x2afc2f44d1781ae 0x2ea65d485e4957f))) (q (q (w 0x34662a682f9160d 0x1f12497c0b7125d 0x34762f48d1b9106 0x12d42e64d1f850a) (w 0x348e11f82629a43 0x1072692c2e30efd 0x1012693c41b0056 0x93c5e24d2991a2)) (q (w 0x34ae210827b04ea 0x98a4e8c9d10c95 0x15b43344d2d9226 0x229e45382789a5f) (w 0x34c62f48c4b0f8d 0x198a55fcabf0861 0xdd2699c5d70aca 0x1f1a5e8c5e917a2)))) (q (q (q (w 0x1122694c5e91a52 0x7a40af4d358bba 0x34e626884209a6f 0x34ee2b584ab0cd1) (w 0x1d8269ec4910c7d 0x183c63547a98f52 0x34fe3a5840898d7 0x11226a0c69b0f15)) (q (w 0x111a6a1c4470796 0x1d626a2c5d3089e 0x1bc41314c4b9896 0x19bc67f4d478f76) (w 0x10741d0841e99ff 0x1bdc3c384c69a93 0x266c46984e29a97 0x1e544e689e09a9b))) (q (q (w 0x16de4cb85b69a9f 0x35462e885090bed 0x26da6a9c3010c95 0x17c6034d558a0a) (w 0x110c0258446980f 0x39c1ae84449aaf 0xfcc2278d569ab3 0x187c2604d5b8ba6)) (q (w 0x3576073844c8c3f 0x11226afc53309a9 0x21d42c44d618092 0x150c0af48758982) (w 0xdd443f8d169ac7 0xa126b2c05f10ff 0x35a611f8d678602 0x13526b5c5c11935))))) (q (q (q (q (w 0x31543334d6d84da 0x1c1c4a64c558cc6 0x347a6b8c7971adf 0xd742264d1f8b5e) (w 0x35d62e1863c9ae7 0x355a6bbc51b1a79 0x10726bcc5b90b86 0x81c2d24d7b87ee)) (q (w 0x35fe0f685489afb 0x10226c0c4b509ad 0xc041914d2d9a5a 0x361638586fe9b07) (w 0x27226c3c06f0229 0x35c6b449c985ca 0x362e0f585489b13 0x17f26c6c3f91aad))) (q (q (w 0x8a42c64d8f8a1a 0x364e171862a9b23 0x9ea61ac7071869 0x26141a186370056) (w 0x54c37a84d709aa 0x105c13b4d95855a 0xf8c037808c9b2f 0x28ee51d80f69b33)) (q (w 0x366e30782f31595 0x1764635c67118d5 0x2f8e3388be29b3b 0x274a6cfc13509b5) (w 0xfe422349d387f2 0x135c69b84d29b43 0x368e0c281ba9a6f 0xa926d2c3150549)))) (q (q (q (w 0x7f42b04da78bc2 0x29362ed8a4c9b53 0x2f026d5c66f0bf5 0x1c2a6d6c4c108ee) (w 0x19d42fc4daf84ba 0x36ce33985f89b63 0xa826dac04d06cd 0x14246d84db7830a)) (q (w 0x36ee23b863e9b73 0x57a6dec6cb02f5 0x3bc13141e783ce 0x36962ed8da49b7f) (w 0x25f6153815312f9 0xa1a6e0c41709ad 0xc3c5a34dc3912e 0x2d1e0e689c11416))) (q (q (w 0x317a6e2c2370462 0x1774222844706c2 0xd8403b88e098bf 0x371e105857a91c3) (w 0xbb42b4822f0b41 0x8bc0de4dc98c82 0x177c14e4dcb8302 0x2afe1f48abe9b9b)) (q (w 0xd926e7c5d709ed 0x374627c84fb0bba 0x374e1cb84590701 0x13fa4c9c5df1325) (w 0x23ba6eac5650bae 0x57a6ebc305060e 0x134c0f28dd9805a 0x17046eec4d51bb7))))))))) (q (q (q (q (q (q (q (q (w 0x19d429988ed0c72 0x139c0fe81749bbf 0x12d43d14de189c6 0x34c628e8d309bc7) (w 0xf74311839306e1 0xbb46024de58a46 0x2e418c4c05839a 0x3043474de78162)) (q (w 0x26c04e4de987ee 0x329e1868ca6813b 0x18e40f582c50399 0x1c1c3aa4deb8c7a) (w 0x1dd63ba82629bdb 0x32562ec83f91929 0x6e26f7c2e70c4d 0x37c6031814d0466))) (q (q (w 0xcfc6f9c54309b1 0x18544e0838902b6 0x378e2838de29beb 0x1b0406d8b79028d) (w 0x37de37286e10d16 0x37e610b83d50af1 0x21f4143803d0861 0x36c3e887c50e0e)) (q (w 0x37f619684c69bf7 0x10ca329c3e90ca5 0x37fe1a78af5118e 0x2af2700c78d09c9) (w 0x1fa2701c42108ee 0x177c55c47e98192 0x19b424a8ac29573 0x2aa60c58aa89587)))) (q (q (q (w 0x9da702c8d7085d 0x346c1434e078b96 0x5741a14d1b8bd6 0x382e0ac8a329c13) (w 0x294a706c1970565 0x2382707c5650bae 0xe541b848e180c2 0x2c0e58184e49c23)) (q (w 0x1cca709c0090689 0x12543344e159482 0x1c043254e178a9a 0xe8c1a14e198602) (w 0x38762e1844c9c37 0x170c2234e1f8cda 0x388e24a899a9c43 0x1892712c2290e65))) (q (q (w 0x60460f4e278a5a 0x38a61e68364983f 0x38b63d18e2b89f2 0x326a45fc349117d) (w 0xaac2fe4e2f8aca 0xb644954e318baa 0xea40f685469c67 0x38de2098cd89c6b)) (q (w 0x18f254bc0ab152d 0x23ec1304e398922 0x38f6304870a9c77 0x163a554c5df1551) (w 0x28ba71fc397071e 0x19cc6664e4184a2 0x390e1928cd8999b 0x107a717c5091c5d))))) (q (q (q (q (w 0x982722c3250156 0x2d72723ca410dee 0x34744c44b5d85b2 0x392601683429a3b) (w 0x35fa725c8d31335 0xaa45804d7f8752 0x35161f98d449603 0x36aa707c6711c1d)) (q (w 0x175c6664dab8b9e 0x27a615389e8999b 0x3432690c5d11a41 0x19d445a4d0d8bc2) (w 0x366e3388d9a916b 0x372a470c0e711c1 0x142c60f4dcb8a16 0x2e8623d8ba0983f))) (q (q (w 0x316265dc00d1975 0x176462b4c598c1e 0x33961548ce498af 0x26d26fac5c11be9) (w 0x12641e049b58bbe 0x36562898d948783 0x37225e6c5d71799 0x19bc6204dc98a16)) (q (w 0x13ec2dd84fe9883 0x13fe2e78cd689f7 0x316260cc3f71831 0xe3c5ed4c598cde) (w 0x335e2878dde97b7 0xf025d2c38f1749 0x17645f143c187b6 0x377e09e88fc97c7)))) (q (q (q (w 0x34e24c5c4b11315 0x18f43208bb70b86 0x34e606382f30922 0x19042e18b650841) (w 0x31c1798903176e 0x36bc2044b658922 0x27645ae87649b5f 0x1f1c46888730ed6)) (q (w 0x38d408c4b5d8bd6 0x24dc3e34e4d8c82 0x1a944b84e4f8bd6 0x9840fa82b70122) (w 0x2624143819f04ca 0x8fc38386db0d36 0x74c1304e5182d6 0x1b6c34d8e51033e))) (q (q (w 0x992728c16b047e 0x8fc34d8e510026 0x1e2c1b684c69ca3 0x5ac27381a11ca2) (w 0x50c1324e518962 0x395652484049ca7 0x68272bc3e9065a 0x17e272cc16d00a6)) (q (w 0x99a72dc5d50556 0x122c48149139226 0xe8c3204e5d8c22 0x23ce15488f29cbf) (w 0x370e441887d1b85 0xd3c07b88911a2d 0x3922730c0d700be 0x3442184e638742)))))) (q (q (q (q (q (w 0x396a732c34f07e2 0x352c1324e678a2a 0x2e662ed8b989a97 0x7d44c3c98709c9) (w 0x133c1a241f583ee 0xd3c27144cf805a 0x21145a287fc9cd3 0x12c47344e6b9036)) (q (w 0x39be1f38b1c9cdb 0x1732738c0d701ed 0x10ba739c60f0bb6 0xd544b74e7581a2) (w 0x39de435842d01a2 0x39e6374876f0939 0x130273dc34f0861 0x16c41948e7d8a3e))) (q (q (w 0x17641fc844c9cff 0x36412382869d03 0x11ec4f284049d07 0x2fc2742c88511a2) (w 0x101c20286270036 0x158a5f8c88511a2 0x7440a44e8783fa 0x3a2e35e81489d13)) (q (w 0x85c2b78363009d 0x3a3e2b984fa9d1b 0x195e32b86510b99 0x2662748c5730cd9) (w 0x153410c4e9392f6 0x175c50385009d2b 0x3a5e337896a940f 0x101c205832f1655)))) (q (q (q (w 0x163274cc6210a46 0x33c274dc1f303fa 0x21cc3404cf18b5a 0x3a7e17286269d3b) (w 0xc8a49ec3171279 0x313e180823f189e 0x130c1ca852111dd 0x125c3244ea1898e)) (q (w 0x347c3254ea38c12 0xcd619a84089d4b 0x3a9e24b849911dd 0x28762f48a1d0f9d) (w 0x3aa63f287170645 0x108243bc24110ed 0x19d42fb4eab8b8e 0x1e0c3e34ead8ba6))) (q (q (w 0x144c71847838bd2 0x3ac62e98cb69d5f 0x5da759c6751ccd 0x5d275ac68b0d9a) (w 0xa8275bc68b0d9a 0x141c27c4eb99112 0x168a75dc4b5030a 0x2e1c0a34ebd8afa)) (q (w 0x17e42e78826970f 0x1b2c0ba4ebf9cb6 0x173c74b4ec18dc2 0x3b1624c864e9d87) (w 0x3b1e2e785d110ad 0x24c414385b309c9 0x1f443e287071d93 0x397e1d08e5e9d97))))) (q (q (q (q (w 0x6da766c13d04c9 0x18e2767c1bd0042 0x7ac08c4ed18b8a 0x27dc27d4ed383da) (w 0x285e50b84c09dab 0x3b5e371876308f9 0x9841318019170d 0x19241d885889db3)) (q (w 0x1ecc3e288a90aaa 0xd2c2164edb8f9a 0x2fea76fc4991dbb 0xa9c4f74bfb838a) (w 0x61c1b084fc9dc3 0x7dc2af4ee38bba 0xa7c0be89a09dcb 0x268615585d50536))) (q (q (w 0x25ba773c30d0cd9 0x177c6db4ee9864e 0x32de2ea8cb69b6f 0xa123f4c2a70fd1) (w 0x1352775c23f01ae 0x58c2804eed9c92 0x3aee2ef8eba9ddf 0x13e2778c04306c9)) (q (w 0x4f40d24ef38a06 0x13e402684f69deb 0x35761b08d5c9def 0x68a77cc5bf1649) (w 0x26225aac5eb16aa 0x180c4454efb82d6 0x3bfe09a8a949dfb 0x3da780c0b701ed)))) (q (q (q (w 0x3c163e88f038d66 0x23ba607cc0f09d1 0x301c2744f078a4a 0x3c262d98e68980f) (w 0xa7a785c16b0345 0x218a674c29d19d2 0x295c1314f0d918e 0x3c3e1a7837094af)) (q (w 0x4f411f8e470349 0x3c462eb86649c8f 0x370a789c34909f5 0x17c5aa4f1581ae) (w 0x3c6628e858a9e2f 0x3c6e26a8dd909a5 0x64278ec0d9085d 0x35c55f4f1f8092))) (q (q (w 0x1f143838a389e43 0x3c8e2f48a398fa2 0x35c792cb5f1a2d 0x1f1443e87d10e0e) (w 0x3ca649984469e4f 0x3cae44585ab1cd1 0x222a796c25f0815 0x92c14e4f2f8606)) (q (w 0x3cce00c81449e63 0x3cd60eb81db0985 0x3cde16d82e10dcd 0x21f4454887110c5) (w 0x22f645e83229e73 0x3cee12082431669 0x1c1c0b58b9f1299 0x2e7e3e289310fa2))))))) (q (q (q (q (q (q (w 0x262a79ec2e511dd 0x36c5514f3f865a 0x1b043704aa386ae 0x181423c86229e83) (w 0x3d161f489d89e87 0x3d1e07489330899 0x6927a4c5bf04e5 0x21f473d4f4b80be)) (q (w 0x328a7a6c5ed0f8a 0x1346b04ca385f2 0x3d3e37387aa9ac3 0x1d7a7a8c55311dd) (w 0x1e34571475f81ae 0xdac2c64f53933e 0x3d5e30186249eab 0x2dc19683e91a11))) (q (q (w 0xa140488ed89eb3 0x5cc11f8efb04c6 0xb8c4d389c91332 0x1fcc34d87070c06) (w 0xc0477e87eb110a 0x3d6e34586cc9db3 0x4d41334f5d9bc2 0x5ac06b8afa9ebf)) (q (w 0x162c18d888a95f7 0x22143d687ef1332 0x14743c789310f26 0x24da7b0c6030a9e) (w 0x147c4774f63816e 0x225c3da4f658a42 0xc0406b8a8f112a 0x225646a89d88f6b)))) (q (q (q (w 0x259c4cd48d58c46 0x3da639789d49ecf 0x163a7b5cf6116e1 0x1e447344f6d87ba) (w 0x266c7b387ed0b62 0x9827b3c34f0a9e 0x3aa44cc4f6f827a 0x3bf447183229ee3)) (q (w 0x3dce023836691c7 0x3baa7bac32d0811 0x2cec3704f7785f2 0x3dee16c82629ef3) (w 0xa0a7bec24104c1 0xcb449b4f7f848a 0x1b0c0a24f81816e 0x3e0e23c8c02828b))) (q (q (w 0x125c2164f85865a 0x1e627c3c34f07de 0x1a2c5f94f898d42 0x4e411181a49f17) (w 0x1d163a283de9f1b 0x3e3e7c289e1075e 0xfdc12980df14f5 0x3e4605780f694f7)) (q (w 0xcdc2634f9381a2 0xd5c5794f95827e 0x2dc7274f9782da 0x3e6617e8bdc9c9f) (w 0x33c61d78cf10859 0x68a7cdc05f06f1 0x5a43424f9d83f2 0x8a42c74f9f8dc2))))) (q (q (q (q (w 0x3e8e11483229f43 0x188a7d2c34f1a2d 0x18927d3c60508b2 0x1b827d4c60705be) (w 0xa9c4324fab8aae 0x3ebe0e988ee9f5b 0x266a7d8c04b06c9 0x89c1914fb38c06)) (q (w 0x12027dbc2e51f6b 0x297a375c6eb0ed2 0x35c3b4c037006a 0xafe15f80fa9f73) (w 0x16227ddc6a30d91 0x22142918623071e 0x3ef63e687b30f8e 0x5da7dfc54f1a29))) (q (q (w 0x19f43344fbb9f76 0xc0c17e86e49f83 0x3f16558888a9f87 0xfa47424fc78a9e) (w 0x3f2e1db83809f93 0xa2253bc0c514ed 0x16ac2724fcd82c6 0x3f462a7899b1f9f)) (q (w 0x3f4e19181991311 0x1392551c1731545 0x23327eac1f90402 0x2e434248cd865a) (w 0x14c06a80f69faf 0x3f6e01e81a29fb3 0x3f761dd83b10b19 0x3f7e43583b50861)))) (q (q (q (w 0x33cc18c83570861 0x300e22c8c029fc3 0xd5c0d18033157d 0x17ac3e886db02da) (w 0x3f967e18ec49fc7 0x92415e82b90645 0x10146e984c09fcf 0xed4230873b0666)) (q (w 0xfa4077886b0862 0x21f43e3887311a2 0x3f9c3dd85eb0f8a 0xfa47f0868b0d0a) (w 0x1f1443e87d10e2e 0x3f8c05780b50bd6 0x2eec2024fe38962 0xedc2b04fe78666))) (q (q (w 0x2eac0cc8ae315e6 0x2e9c3d087ab172a 0xe0424b8bb8974f 0x664571855b0dca) (w 0x1e845d38b951756 0x8741118fe10d16 0x3bc7ef4b959f2e 0x1b945d184790e76)) (q (w 0x21f41f4868b0d0a 0x1eea5d3c0af016a 0xd545d64fdf88ba 0xedc6304bad9cee) (w 0x3fae24c842d1fd3 0xfa43428bad0e75 0x12025d6c93110fa 0x33cc22f8fed8eda)))))) (q (q (q (q (q (w 0x1f1443e8431085a 0xfa420384090726 0x12027f7c7c711a2 0xfa47ba4ff186fe) (w 0x3fce2f587c711a2 0x88c10e8ba71729 0x3e5c7f38fe30452 0x234412c83e90962)) (q (w 0x21f43e3888510e6 0x17ac3e288a91262 0x2e567f980af016a 0xc6421880531fb5) (w 0x16ac3254ba799e6 0x1eac1c08ee51fce 0x22a43e3887311a2 0x3f9c3744fdb8f8a))) (q (q (w 0x157c16187a50b66 0x1b9c07c8bdd0c16 0x21cc4688fdb0d76 0x3f6e3e288a90f8e) (w 0x11e47f1c6051575 0x3f6e7ed8e789fcf 0x120a7fac0ef1589 0x27641a88bdb08b2)) (q (w 0x1f1c46883e916ee 0xed405a87cf139a 0xfa407784310907 0x3fd42f587c510fa) (w 0x3e141c04ff79fe6 0x1b6c1f48ba71ff3 0x1f1443e88d10fa2 0x1f1c5d080af016a)))) (q (q (q (w 0x3f9c7ed4ffb8bd6 0x88c10e831f0642 0x10c41da8ffb0452 0xfa47fb8ba101de) (w 0x17ac3e2887d0f8e 0x3fcc5ca8ff5015e 0x3f6e18c8ff8972b 0x1ff27fac52b0c49)) (q (w 0xccc2024b95972a 0x3fe64688f749fef 0x2ddc2418bdb1fb5 0x1f3c4e687c711a2) (w 0x120e05780b5076a 0x14c144831f0345 0x1c1c7f9848302d2 0xfa468b87d10db6))) (q (q (w 0x1f1443e80d710d6 0x120e5ca87fd0bd6 0x6840d281f302f5 0x1d8c1da86e2972b) (w 0xe4c22f84811fde 0x23441f484070812 0x14c07b4fef8f8e 0x6827fdccf30632)) (q (w 0x3540298431007a 0x3ff63b1848080a7 0x1eec0a481c30491 0x1b24361845d172a) (w 0x1c2402f834b19ea 0x35c67986830d16 0x21f421680d501a2 0x18043244fff8726))))) (q (q (q (q (w 0x369442650018c7e 0x366c41350038496 0x2086801881d1042 0x366e1a7832f1ffd) (w 0x23bc3cc86071c4d 0x3692713c4790dc6 0x218641288610496 0x1022801c6070c49)) (q (w 0x1b6c12c84071b36 0x10b43e388d10fa2 0x17ac3e2887d07d2 0x7040bd4d9b958a) (w 0x2e5474481490346 0x1b24361834f200b 0x2d407886830d16 0x1b6c24182591b36))) (q (q (w 0x35406880d70fa2 0x21f41f4842d158a 0x3ffa6cdc5eb0f8a 0x3ffe43e842d069e) (w 0x33cc4ea83b10701 0x126437150078856 0x12043b182291042 0x389c7fe50098c3a)) (q (w 0x25436f4e278dc6 0x14b43cc86b50d42 0x21842d985ab0c4a 0x389c1dd849909c6) (w 0xc841148223063e 0x10ac06689312012 0x35c44281f302c6 0x1b6c00e81a50342)))) (q (q (q (w 0x117c1c99007002e 0x1f143e789cd0812 0xfa420387d10906 0x366c2f587c711a2) (w 0x400c41088608d6b 0x8a4111852d0d46 0x1cf437484990642 0x221435a8b950d92)) (q (w 0x7cc0b180d7019a 0x1b6c00e81a50342 0x101c1c99007002e 0x117c3e886b31fb2) (w 0x120c3e789cd1b36 0x1f1c46883e90812 0x1f443598a450bd6 0x1cf607786b58bd6))) (q (q (w 0x2e9c18c8e8900a5 0xe3c7cd48218d8a 0x2d405788210702 0x96424187d10db6) (w 0x21f439e8431076a 0x366c22c83e90f8a 0x1f3c4e686b50806 0x1b0c8024ba78bd6)) (q (w 0xd44341868b0d92 0xe027fec05f069e 0x3ff42185005864e 0x1f1443e80b5015e) (w 0xfa42f587d10db6 0xed424b90049ffb 0x17ac3e2887d0862 0x32440d2500587d2)))))))) (q (q (q (q (q (q (q (w 0x1eec11e824517e6 0xd3c1a887090d16 0x401424e846100be 0x178c7fe827d0566) (w 0x366c21883b50156 0x2bc39e88210ef2 0x1f1443e86b5016a 0x96424187d10db6)) (q (w 0x1f1c4688ba7080a 0x68a241c3e90bd6 0x3da35ac1a11d12 0x1ff239ec43106da) (w 0x1cf420444838906 0x1384144473d87d2 0xc625d3cea51043 0xc8a648c38106a2))) (q (q (w 0x1b945f9873303f2 0x11743dd824104b6 0x3fec3b687170902 0x4dc34584b30d66) (w 0x1a0c364834f172a 0x10b406a80d106da 0x3ffc06b839310fa 0x1f1c4688409080e)) (q (w 0x17ac3e287d10db6 0x33d21b6c3e9158a 0x3fcc1a5836d08f2 0xe4c3e2887d085a) (w 0x23441f484070812 0x20221b6c5eb0f8e 0x1f4434d832104ce 0x5c00e81a50bd6)))) (q (q (q (w 0x1b6c1f4840906da 0x17ac3e388d10fa2 0xdb62418ac501de 0x117c43e90070e79) (w 0xfa420384090726 0x1f1c46887d10d66 0x17ac3e789cd0f8a 0x1a2c1244d9b86da)) (q (w 0x3a2605b88088493 0x12643018fc90701 0x120c7444ff3892e 0x12647134d9b9b36) (w 0x88c1148321102a 0x221440382b51196 0xe4c1b68e7108be 0x3dc0668337080e))) (q (q (w 0x6940f981630d66 0x2d4204801d0342 0x1b6c3e388d107d2 0x178c24185eb0fa2) (w 0x99a1b6cd9b00b2 0x740d2836d0642 0x366c05a80590812 0x1f4434d86db07d2)) (q (w 0xdb62f587c711a2 0x120e170814104cd 0x1934327845d1f95 0x1ff222ec68b1f86) (w 0x2dc7ba4d9b86da 0x3fd27e5c3e91c4f 0xc5c5294ff585ca 0x400a7fdc5d70ae6))))) (q (q (q (q (w 0xd2c4b74ffd85ba 0xc6422e4fff865e 0x36f66de86e088bb 0x40167e88ae9197d) (w 0xa7a803c18f09f9 0x2f562dc860117aa 0x6925e5c0131795 0xde2804c0130032)) (q (w 0x1b245ca500b8e8a 0xebc1db8588a01b 0x4dc1708266a01f 0xedc3048380a023) (w 0x692809c64f0c9a 0xedc375501583aa 0x405e326864f0c12 0x4f411f8137110d))) (q (q (w 0x406603b804e910f 0x406e30582b70c99 0x140c2b284b51b9d 0x1d8c1a586e2a03b) (w 0x12ca80fc3930902 0x176c15250218dde 0x89410f86e0a047 0x14c61cb8530a04b)) (q (w 0x409e23d84790e75 0x3fc27bec2df1ef9 0x16bc3114ff186f6 0x40ae3388846a053) (w 0x23b416c8f5f161d 0xd447ff4b0f8a66 0x38fc3754f5f864e 0x79e01281e69c7f)))) (q (q (q (w 0x38fe7ee84591c7d 0x1a7a12dc25b0f75 0x1594779469f81b2 0xdd2779c5d7096a) (w 0x13a27ffc35100ae 0x1c7c361502d82d6 0x40c628184d2a05f 0x57a06cc0d916a1)) (q (w 0x7640cf4b518a82 0x40d61d88370a067 0x1eea818c4b52061 0x7640a45037848a) (w 0x40de3039036a073 0x1b9281dc0e50535 0x65c1b6503d85fe 0x40fe46889d886db))) (q (q (w 0x41061f485e50f8e 0x410e0fe81f91a29 0x3d12822cdd71cf1 0x151a7a2c7c711a2) (w 0x2fac31f83a91da6 0x2fae30782f30232 0x8c4823c5691565 0x170433150498316)) (q (w 0x24b605b892ca097 0x40d26fdc23f1bf5 0x37ec6f35035876a 0x53c29b84d4a09b) (w 0x1ecc2c5504f8a22 0x414e1ca8588a0a3 0x732697c3171a5d 0x23c43365055862e)))))) (q (q (q (q (q (w 0x4132478c5c5049a 0x1a946f0504d87d2 0x4166033802ea0af 0x209282dc4bf028d) (w 0x347a82ec8071b26 0x417e7e4862b063a 0x417a830c0370861 0x23442028395110a)) (q (w 0x16bc130505f87d2 0x41961538d9aa0c7 0x12ec26f86e70e11 0x364741870b05fe) (w 0x35c82f40938126 0x10c407883768977 0x21f473c83b50762 0x17943e789cd0f8a))) (q (q (w 0x229a82fcca507d2 0xb647a2881d02a6 0x417c7d38fe70a36 0xc944428ca50156) (w 0x17943e388d1080a 0x345a453cd9b07d2 0x17943e2887d076a 0x3d542964f4587d2)) (q (w 0x2fc43ce81fd1fb6 0xc84144803d0d0a 0x35c2188093063a 0x11847d38fe71d3e) (w 0x229c049cf451cf2 0x1f1443e87d10e0e 0x101400d87cd0f66 0x2e8c65283e911a2)))) (q (q (q (w 0xc9c2f287c7110a 0x17943e388d1080a 0x141c6c048a787d2 0x54c1a7885517e3) (w 0x1014192904110a2 0x200c68b87c711a2 0x21f4453882506da 0x229e1f485e50f8a)) (q (w 0x136c2718507103d 0x39e440e83b50776 0x16ac1308135097e 0x146c3138fe70b5e) (w 0x1fdc403905d05c6 0x22143e8869b06da 0x101419287c51262 0x229c2f287c711a2))) (q (q (w 0x6c04947f787d2 0xfa44688407080a 0x1c1c3fb88851746 0x1ecc3e2887d0fa2) (w 0x24e2f287c70f9a 0x24c1ca84bb20b9 0x1f1c4688405110a 0x24e1f488a70bca)) (q (w 0xe5616d82e10dc9 0x101c04980b71025 0x229c2f287c711a2 0xccc421409387d2) (w 0x2ac6cd897d20be 0x1f1c4688405194a 0x12ee04983e90bca 0x419425d846113bd))))) (q (q (q (q (w 0x329405580930496 0x12ee2f287c7110a 0x234420284b913c5 0x17943e380b707d2) (w 0x20323fbc4bb194a 0xd242158de31cf6 0x10c2406c80b07d2 0x2dc3fb880d01de)) (q (w 0x1f1443e80931b36 0x12ec65283e90bca 0x1fde83186268977 0x21444be80ab1949) (w 0x12ec40180932082 0x2dc203409386da 0x179440987c711a2 0x24e1f484bb0126))) (q (q (w 0x1f1c4688f5f0809 0x1c2a25dc3e90bd6 0x9e434584b3047a 0x54c1798351069e) (w 0xfa468b84611086 0x24c40d8d170976 0x6c05587c510fa 0x23442028407015e)) (q (w 0x41041f485eb0f8e 0x2ac48f44bb9b36 0x17ac3e388d1080e 0x24c1f484bb20ca) (w 0x36c1a884308127 0x203625884c68977 0x1f1c4688e89080d 0x24e1f480930bd6)))) (q (q (q (w 0x204e08c8e350c7d 0x229e2eb83171d21 0xe224efc54d0cd1 0x14ec48886410916) (w 0x211c186856b05da 0xa724f1c3132056 0x52c186800f0306 0xbcc4ce89a31dc2)) (q (w 0x206a4cec5db0496 0x17ac3e2887d1a2e 0x11641f48e79076a 0x3296425809308f6) (w 0x2d405784bb0d09 0x1dc4468887d0812 0x12743e387c50726 0x3c841da85eb0dd6))) (q (q (w 0x1874049845907d2 0x13223b8cca51036 0x54c5f84ca58a3a 0x61454c884497e3) (w 0xeec14e80cd02c6 0x39e418a88cf076a 0x11641f4847b0bb6 0x1dc4832824b0126)) (q (w 0x212a54cc36d0ffa 0x1dc48328a99133a 0x39e23b8c36d0ffa 0x20224cec45908f6) (w 0x8b404147718ee2 0x44408c811b05da 0x1ec0414a9980ce 0x36415f869e9b03))))))) (q (q (q (q (q (q (w 0x994204801d0d0a 0xfa46fd823f209a 0x1f4434d87070f9e 0xafe35d87c711a2) (w 0x1b434fc0ff0399 0x44e17681190226 0xe4c3bc8de70811 0x379e22c8e79093a)) (q (w 0x3fc43b682bf0ecd 0xfa46fd84591bce 0x51a15fc7c711a2 0x12fc0ec876d8d7a) (w 0x16bc00e86250cfe 0x34472787c304ce 0x22141b680b701aa 0x1f443e38abf0d36))) (q (q (w 0x39e41da85e505c6 0x24c23d877108b2 0x1a840bc8202957f 0xc8418e82e10d8e) (w 0xeec3b1824109c6 0x1c3c13383b5077a 0x4375848104ca 0x10247f78393003a)) (q (w 0x1f1434d88d11262 0x2dc2f587d10f8e 0x11641b683e9157e 0xafa1dec7710126) (w 0xef42f38093157e 0x54c77040938ee2 0xc4418581cc857f 0x1c3e2588de0877b)))) (q (q (q (w 0x10223b8cde310ad 0x37863758abf8726 0x2b12049c0931099 0x1b243874de781ae) (w 0x393e2a688b69c6b 0x1902748c14b1dc1 0x237440d4e9f83ca 0x23760498ac5019a)) (q (w 0x10b446581850fa9 0x2b143e280cd10fa 0xfa446e88070bd6 0x206a3eacd9b0126) (w 0x1f544048807a0ca 0xe223eac0931bce 0x210a46ec4a30956 0xcb4770c8451bc6))) (q (q (w 0x10242168349069e 0x1f1440d88d110fa 0x3a242f58de70f8e 0x1f5412c809307d2) (w 0x9823eac36d0ffa 0xe22790c2e10282 0x40ac6554f458946 0x2e1a7aac60f108e)) (q (w 0x25ba5c3c01d05c2 0xd3c42b496f866e 0x2054832824b1b6e 0x209c1b68805019a) (w 0x21f41f4842d1bce 0x24c56285eb0f8a 0x1dc43ee48158faa 0x2dc2048349069e))))) (q (q (q (q (w 0x234443e842d102a 0x209c2f587c70f8a 0x201404983e91bce 0x36da049c7d506da) (w 0x2b240e647718496 0x7e40bb47d585da 0x2b262e4829c902b 0x285a7edc2f90261)) (q (w 0x7f40bb4fe78a36 0x3ba61978ee882ef 0x37c7f7c0e5001d 0x2bc05a8318a057) (w 0x1dc448f8854a083 0xe3c07a83788ee3 0x3d7c82084050702 0x23441f480af06a2))) (q (q (w 0x17943e789cd0f8e 0x1cf40498499092e 0x1f4435983e90862 0x1f1443e87c711a2) (w 0x3ba4204504d8bca 0x413406880d501de 0x17943e388d107d2 0x41360498499092e)) (q (w 0x192a82ec38f06e1 0xcc1ba505f8aae 0x1f1443e83510862 0x33ca831c7cf139a) (w 0x3f2423c8381016a 0xfa420484050c06 0x2b142f287c711a2 0x1dc440d4fc98126)))) (q (q (q (w 0x33440384090156 0x3f241f487c711a2 0x3b7c2168ac5069e 0x17943e2887d07d2) (w 0x1c2471e47718126 0xcb47af8cf30492 0xd3c3b880d1065e 0x22a45dc8d9b0f8e)) (q (w 0x21f41f4842d0076 0x413456285e50f8a 0x20248268de70126 0x9241f4892e8493) (w 0x1dc60ec82608e13 0x3f0c32585830645 0x180c17186251396 0x192c7728322900f))) (q (q (w 0xef44ee81cc925f 0x379e5c583229b37 0x416a71ec3930dd5 0x189413381d9003a) (w 0x155c2c54ee585c6 0x2e434290269f93 0x416e20484050162 0x100c81386c11dc9)) (q (w 0xedc82d8603110a 0x10b401d88a918c2 0x3b961f488d110fa 0x406c05880b912e1) (w 0x3b9455e84071bde 0x10b4630803b0402 0x2344442887d1152 0x1f443e387c50d36)))))) (q (q (q (q (q (w 0x180c56385e5158a 0x924049836d07d2 0x2fb4751436da09a 0x405c80f830319e6) (w 0x37be1a7832f0726 0xc7c13381d90b1d 0x37bc068845d063a 0xcbc1b58edf202e)) (q (w 0x1a6c1c984030126 0x1f343d988a90fa2 0x1f1443e842d0076 0x413456283e90bca) (w 0x24e384836d0492 0x92404983e91259 0x9260eb81468127 0x324a1b6c26504c6))) (q (q (w 0x9d45128a0b077a 0x3a22ec24b0baa 0x231c57a470981be 0x38ac27e48c79cf6) (w 0x2a7c27c492d8a1a 0x12c46258e7a958b 0x324e28985fc9897 0x3a426f7c0931091)) (q (w 0x38ae18883bd1416 0x117405e80c31fdd 0x38ac518445d9bde 0x11764048def08ba) (w 0x2302715c073021d 0x3bc40de48c18cde 0x2a7c1e681cd046a 0x143444487a3042a)))) (q (q (q (w 0xa8412885c90536 0x14346654e918baa 0x405e0a78a329dcb 0x117415582a71021) (w 0x12ec820445d8126 0x23447f989970812 0x3fce1f486ff0e0a 0x1022826c56909f1)) (q (w 0x338c68b4a3b9476 0x416e19986ea99c7 0x234435889970e79 0x2df2832c6ff0e0a) (w 0xd2c6824b7d80c2 0x144426a50678782 0x15040e650698a66 0x41b61038130a0d7))) (q (q (w 0x2a3244ac8950c4d 0x15cc64d4a099412 0x1f8c504506f8a1a 0x14743a889250f0e) (w 0x22a477e507193b2 0x386c26a50738fb2 0x30f283bc4d720eb 0x131a83ccc590a8e)) (q (w 0x153427c4c85990a 0x8b40db507b8c96 0x312c422507d8302 0xfa406b88470a3a) (w 0x312e40d884b065a 0x17f428a850d1086 0x1174212840108a2 0x7545a5507f9bde))))) (q (q (q (q (w 0xcbc01883010646 0x221420486251322 0x1d6438b870711a2 0x180c06b8e7b0ec2) (w 0x20744288853109e 0x213e05582d907d2 0x21f440d8fa51089 0xfa419684090e96)) (q (w 0x9dc055884f0ba2 0x16fc2e785d11e92 0x213e6f7845d20fe 0xe02428cb8b1f91) (w 0x1bfc1424b4ba082 0xd4402a8aa69e93 0x282c0f88eb50976 0xa24142823d04ea))) (q (q (w 0x3e9606b83e91fe6 0x2eb2781cf030ec1 0x2d43c0847b08f2 0x131c64280d50122) (w 0x207c25886531a02 0x1ed2048c32d07d2 0x2bc05a83011f4a 0x5dc1454bad8156)) (q (w 0xe046eb86cf0c96 0xd2c24b852b0a52 0x12ec68b886b0992 0x1c1c43e88a90f0e) (w 0x1d543a587510b66 0x180c5d684091236 0x24406b86531d8e 0xcb42e8813507d2)))) (q (q (q (w 0x215406b86528123 0x174409a8091104a 0x14542868c4a8123 0x11740cb80910bfa) (w 0x1094228884f1bde 0x17fa048c8430802 0x363a0bbc5150cea 0x1604423428b8ba2)) (q (w 0x1e4c26083711cda 0x1d643ae88730e62 0x2114258834f1a2e 0x206c22881770516) (w 0xfa42128401065a 0x210c0488def08ba 0x13540158e1a8123 0x14407b417789ae))) (q (q (w 0x16fc0bb827688bb 0x54c51e86cf8b76 0x109420080910a26 0x16bc32540919bde) (w 0x1c1c454884f850a 0x28f6181886890ab 0x9d413d824d11cd 0x1a2a5d6ca0b11cf)) (q (w 0x2df2625c00f0062 0x5bc2724b7d8466 0x148c7834c858aa6 0x246648c84049b1f) (w 0x20226d6cdad0809 0xcb483840918122 0x163c1d9858a9baf 0x2441568dee9c37)))))))))) (q (q (q (q (q (q (w 0x3c1e0f88eb48123 0x19b27d2c2ef04f1 0xd445534ff38aee 0xd2c43f4aa78976) (w 0xfa455390410702 0x41c61a18972954f 0x202283fc3270dd5 0x2c2c58840918122)) (q (w 0x420625a90689617 0x2462841c24d0399 0x27dc8264919865a 0x17043099085839a) (w 0x1e4c7848284a10f 0x39ec3b0875d0e0e 0x3a5c17c854d1e13 0x36ba844c5cf19fe))) (q (q (w 0x39ec329875911a2 0x194e258832d07d2 0x1c2c204825d098d 0x26ca12ec8d110e6) (w 0x12641a58a8f12ca 0x26ce1818de692cb 0x99c24181430eea 0x1c4c3f587550d36)) (q (w 0x26726d7cf810812 0x1ecc218886b201e 0x98c37886f710fa 0x21ac8078e789bcf) (w 0x1f8443e87b30862 0x379a845c3e90fb2 0xfa48458a6b0b5e 0x11e423d80b705c6)))) (q (q (q (w 0x162a6f3c0910e9e 0x33cc11083810ab2 0x1ecc0a181410eea 0x1f943f086d70d36) (w 0x8847e4455981aa 0x3f2602a80f68daf 0x36bc356908b81aa 0x180c1f4832d1f02)) (q (w 0x423e0c28e90a11b 0x1d2a848c34f16e1 0x96e204891b04b6 0x19b2849ccf30701) (w 0x39e284ac1311bf2 0x249439e50979fba 0x1bc437c887d0d62 0x24b284cc8790e7b))) (q (q (w 0xef44d0509b830a 0x314e17c8c529343 0x426284ec01d126d 0x222284cc0b701ae) (w 0x6146db829b0cb6 0xb8c846884ca13f 0x14746f3508d8122 0x42343218673108e)) (q (w 0x2b8a846c0cd1bde 0x73c55090a19a0e 0xa7c0b182f9077a 0x351c11e82410542) (w 0x423c30188450962 0x17541718425109a 0xcb46844d478556 0x379c2ac89990b56))))) (q (q (q (q (w 0x190c33988470a3a 0x11ec1f4908d1a8e 0x37bc171874f08f2 0xed44ce45598122) (w 0x3bac4358d170602 0x21e4378888310fa 0x1d3c2ac881b01ae 0x9641f48e891086)) (q (w 0x3a2acc09105c6 0x143484f499d9536 0x15662ac884a9a13 0x38c4212840108a1) (w 0x15666f785590a26 0x3a2413180d70e79 0xb8c12c881b047e 0x15662ac8d478122))) (q (q (w 0xa1a6f3c2050329 0x1564425508d82c6 0xd3c3a98d048ab3 0x11e44774d058a9e) (w 0x12f420450a388f6 0x3e267c4852c897b 0xd3c43185ab19ed 0xc3c4ee4cf79ece)) (q (w 0x429618882a493bb 0x22284dc5d52135 0x39484d4127824e 0x32a61a48ca8a137) (w 0x442853c5131cb5 0xaac77250a98202 0x419418e8eea9dcb 0x11442fd5065a132)))) (q (q (q (w 0x175415584250802 0x212c6a385591bde 0x24b62e8892c8ab3 0x101a469c8d3197d) (w 0x101a6a3c40920fe 0x416e468840920b6 0x10c24b7c33312dd 0x265c2048407203e)) (q (w 0xa1437f870511a2 0x21aa80fc23f07d2 0x96c6d747a98f52 0x25bc12dc5b30b5e) (w 0x147c36b507f8486 0xc6434283810dc2 0xb8416d869b1ca6 0x25bc2048d2d0eaa))) (q (q (w 0x1d6483080f692df 0x3f0a696c0d50d5a 0x2e1c51350618d16 0x424a5c3c0b704c6) (w 0xdc41ba83dd00b6 0x3ba420487510e62 0x424e21580d107d2 0x424a84ccff90d59)) (q (w 0x1d047f2509381aa 0x3f9671e84810aaa 0xfa44358ff90eb1 0x25ba855c091016e) (w 0x25be83f905b0f5e 0x101c19b8cf31fd9 0x3fb605b83e90812 0x33c4762831b0b19)))))) (q (q (q (q (w 0x21f445487b304c6 0x1d543a587510d36 0x25bc2aa837b1fda 0x2dc85580d101aa) (w 0xfa404885590c3a 0x5e4110820299e3 0x39dc3728fc30772 0x1d6c3648483085a)) (q (w 0x1fb4341868b0d36 0x96c32483370fe6 0x155467885af0482 0x65c1f4896f06f6) (w 0x24405b85590c3a 0x42ac06a80d101ae 0x394c830864c82f3 0x1d2c34d88a90906))) (q (q (w 0x34405b8fcb0eaa 0x96a101c60901aa 0x3540bc8203065a 0x24405b83e92156) (w 0x15541708a5682f3 0x10241c98e3d1fca 0x1d644cb88d10fe2 0xfa44358a910e7a)) (q (w 0xbec81e4203816e 0x125c180901e84b7 0xee62a088da86f7 0x1724128904d0399) (w 0x1cf62ef83bd054a 0xc743b0869b10f1 0x35c11f886b0f52 0x153c6d78ee08f53)))) (q (w 0x16241a483210c8a 0x1ecc69684311c7e 0x1d2c3a888d110fa 0x1bac204838f072e) (w 0x125c24c83e91c7a 0x211c42682591d12 0x18746f7866f0cea 0x322c0910ab2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(41,103374078441400680801665031),(72,92914571714612),(73,8120885333),(74,155037179535383),(75,1531274456545288211),(76,130869245464505973024653331),(78,122055791108238),(93,3099287203109908037636),(108,1396163717401862163),(130,1126021967399051411),(131,999901933895573646),(137,139102986289300),(139,923346238124015764),(143,1004423673317326988),(147,1004417078932144268),(162,14905203422929881440260),(187,8560320698774942154901),(188,51081801860675094396461141),(226,220455974060076),(243,98967322140813),(250,108210298300736012535848998),(253,1396146124410445839),(255,1387138925356941332),(257,2576173062949127715520408401125398),(263,999903582626308246),(265,105015105650824),(292,10773348932546904498180),(301,222105577119788),(302,1032478868728189097843257540661),(325,1121523315305283753),(331,9113538349759926034565),(333,855785096552431766),(337,101167217877125),(351,1031427681043259561),(353,126035017979635242799349786),(356,1135011022027194523),(359,9371945888628964769934),(361,1108009767241474203),(362,192970331111500),(374,16980091054),(379,1148553160883421371),(390,140200551833772),(396,224851335888900),(410,12544168821175965876229),(438,762659319474213650280250245124),(445,2576173057508703250301952710590484),(448,224306412503116),(458,222105442885678),(476,9445881522747860287661),(478,12819292332),(479,68629144009654251201440942259461283910),(480,1860056472676393039),(510,115465033918152339079282710),(543,1121523314164293758),(546,999917878962077846),(549,8523251547150365327510),(558,153940821983252),(559,1531276106215890964),(567,1144036915261587611),(577,1387164214124453908),(601,222108194734179),(605,1540278906819895303),(606,102762421355449467036540948),(613,5192923331761425261500518847054021),(615,128106796458149),(637,1071984270166769830),(639,1148554810352246968),(664,13429788191944442880044),(684,138549807210581),(731,1544801748974714930),(774,14757962780698666025018),(783,107599010185718710017753149),(788,37783433323425291303231529),(791,5213205740155634508889185093828756),(802,636356494784360220594451161110),(809,36876037982436770821087254),(810,1603340847750209572),(811,9482775003198496850098),(820,1153061708313116862),(821,125355601207437),(831,213856219611140),(832,107605761626495690282967060),(833,216055242866692),(834,218254266122244),(835,4612100396326377136148),(836,124824616366432827151122451),(837,222652312633348),(838,3318039),(839,7748447747163028619411),(840,636377351706831180215142916232),(841,15385147558008749203476),(842,2793769),(843,3800452665381587591190),(844,1153058408234655928),(845,3547445),(846,1860056471401062438),(847,11678351515),(848,213858904293420),(849,216057927548972),(850,1612345298024325127),(851,1607847196626649136),(852,3350807),(856,3514649),(857,3547417),(858,732948758531360015135107252228),(859,3219739),(860,3318043),(861,3350811),(863,3219749),(864,3252517),(866,3350821),(867,3186983),(869,3252519),(871,74659729681894428019957924),(874,3449129),(875,1657394489444892719),(877,3547433),(878,128452426897000134244352014),(879,124826092160020613624643610),(880,217707194990636),(881,213861052039244),(882,222105241501740),(883,224854020571180),(884,216060075294796),(885,558497487125069900),(887,222657145061452),(889,9445818464106941358256),(890,1121523864994226360),(893,1040450825162973383),(894,2548009),(896,3137847),(899,3547447),(900,100615448477828),(901,1878068121400131634),(903,886453927976558133305177079814),(907,3547457),(908,3187055),(910,3252549),(911,3318085),(914,3252551),(915,3285319),(919,3023177),(920,3481929),(921,162730942472230),(923,1945622115810689074),(924,3219805),(925,217709342736460),(926,72846340961463739788607638),(927,3318097),(928,3318109),(929,3318111),(930,504452641725202508),(932,7707882691215480920226931841933372),(934,38388006967750141495722032),(935,68725651447861),(937,15237506057473788264470),(939,105015844151461),(941,3449175),(943,3800421139085154246694),(946,13134568224770857803817),(948,103374594950219899986845703),(949,15385039458423552778281),(950,14315123785353289572356),(952,11363685274753373192237),(954,762589200042650530362150666244),(955,762589200042650530363560067078),(957,68915560935102388437680265),(958,107605761626495690752827428),(959,4612194980714644938793),(961,4464598510128979419204),(962,3449189),(963,3481957),(966,2941225),(968,3449191),(969,3481959),(973,8560329705973257527462),(975,33853944789827131569438764),(977,8560329705973257527465),(980,423386199433338933),(985,3481969),(986,572025878461734967),(989,1860053722890649650),(990,9445872513899875238061),(991,77380587633869427754893516),(992,633901773527709959895014596805),(993,544968543817842708),(996,3088753),(997,1148555909729329329),(1001,544968543952085012),(1002,1139531663682142356),(1003,14648255077280829849604),(1005,972895731307806868),(1006,1144039658134085701),(1011,3137845),(1012,7859137233649826865285),(1019,114859316620739711664037924),(1027,1000371018179327176932072497205),(1030,1603338098971279396),(1033,76473782543651419735949460),(1034,10847144917140509089798),(1040,93695846661227923003334678),(1063,115463853326540416083222550),(1064,115465993148859566883962927),(1066,130881457555906122228359190),(1072,76169005104756330836492342),(1073,1540287703718486098),(1074,9076653869361651949718),(1075,846777897163497605),(1076,1720444885033271358),(1077,1540282755446382614),(1078,95118830026900),(1079,114860497212369227316109380),(1080,1720444882952806462),(1081,3416421),(1082,34156213174253781957345348),(1083,1387155418501308469),(1084,1387155418501275701),(1085,9408812373322977894598),(1086,3383639),(1087,3210102802482377187336),(1088,3800452665382459850760),(1089,3383607),(1090,3416445),(1091,51510160846302823079829717666335080452),(1092,1071984270166614182),(1093,14093884496544566927422),(1094,594282855571058041966338416809),(1095,1153061708313116883),(1096,2810137),(1097,1860056471401062422),(1098,37783433323425292444385340),(1099,1540282755446104086),(1100,117107988676740),(1101,1085481871016575116),(1102,1130524467246309524),(1103,77380587570808037050065044),(1104,1396149973036736534),(1105,1153061709319864540),(1106,1531274456680013844),(1107,1148555359436914863),(1108,3383679),(1109,3137917),(1110,103366240919692),(1111,38388006967749041380261936),(1112,38388006967749042118557776),(1113,1148557009912430812),(1114,9335174030110769250488),(1115,1612349146651205702),(1116,3137657),(1117,3800443658184345960468),(1118,169878707732528),(1119,1540340484101824594),(1120,1148557009912299708),(1121,9408979025203304399064),(1122,3121461),(1123,3800484190580791099414),(1124,1400652473018236948),(1125,1148519072331514006),(1126,1603336998386032676),(1127,1148519072331612310),(1128,3416405),(1129,13245334264205454065726),(1130,37783433354955438108090450),(1131,1720444884026638419),(1132,3088693),(1133,1153061709319864508),(1134,17114587340),(1135,1720444884831944759),(1136,127008022798471),(1137,38388006967746290587762736),(1138,2875675),(1139,6936804533563708219540),(1140,3137905),(1141,3023207),(1142,9445872508951536042172),(1143,3320765255823988736044),(1144,631423777865780787003830722732),(1145,1153058408301519029),(1146,103366442524819),(1147,959370087072440467),(1148,117110136283270),(1149,2531449),(1150,544965795038658580),(1151,9408695262688423854230),(1152,1603336997244919844),(1153,1153060609606779061),(1154,9445872497403912134830),(1155,1139529467276443796),(1156,121510666346702),(1157,14832804046),(1158,9076843046387410083975),(1159,3416373),(1160,1153060609002676412),(1161,1535760461839237140),(1162,1535756613347213332),(1163,25692699239112873404039188),(1164,3984951637365872042066),(1165,30528992889958886600376340),(1166,8781695141206178586793),(1167,1139511873076895892),(1168,7010591510958125162646),(1169,66498779274588898083504276),(1170,3514709),(1171,1148557009912398008),(1172,9445854497302006636713),(1173,1153060607593250925),(1174,75264155684703894810968198),(1175,63478060952964682481458105457817665596),(1176,3383655),(1177,950360688727212182),(1178,9076626847212990808115),(1179,15384967400829514850324),(1180,38388006967750141026107440),(1181,38387564232372776082063408),(1182,1148539964663128218),(1183,70126220762169645747732615),(1184,7932928714643804045462),(1185,1715904446934171668),(1186,3121529),(1187,1391681012522254396),(1188,96766553817221),(1189,38388006873147058443141158),(1190,1396185707164614694),(1191,633901471333153050184327233708),(1192,2531625),(1193,34155880916661281571020838),(1194,114361021882504),(1195,9371909869178868383886),(1196,9076816018191838306482),(1197,1400688211777126460),(1198,201766424133708),(1199,33854018585810625662386222),(1200,1333156202632519718),(1201,180333128056902),(1202,4686035992510108131383),(1203,1724930340168548422),(1204,3449161),(1205,9445881522749001547998),(1206,38387896201690914952200230),(1208,2140029502323630850052),(1209,76171182117838041390874820),(1210,139100905971886),(1211,623994323909329235074650570885),(1212,1387141674270367780),(1213,1603349094557589540),(1214,1031424932129874068),(1215,2793801),(1216,8560118009301034107013),(1217,16980336855),(1218,9335097462319832735908),(1219,108210298332287599078989862),(1220,1396149973036736550),(1221,13134545706772720951337),(1222,107606942218116409841975316),(1223,9076626847213997441172),(1224,12147925126),(1225,9224412492627606724791),(1226,3121495),(1227,3514711),(1228,14020088513050473963580),(1229,14093884496544566927454),(1230,74356280539203979342659716),(1231,10920927384338698674214),(1232,1121496924073304214),(1233,1139511873076895877),(1234,1711437685778645084),(1235,1396185707164639270),(1236,1531278304836354068),(1237,9335160511064878760114),(1238,9445854497302006907092),(1239,1387177410411552821),(1240,1387177408264028180),(1241,14094753694022032130095),(1242,4726373431238916359465472586301590),(1243,1153058409375654104),(1244,1153058409375260853),(1245,1153058409375523029),(1246,114362430898309),(1247,833265998501306502),(1248,140204578291884),(1249,1333127614860410888),(1250,1544764912113598486),(1251,1121523316177813670),(1252,1711436586065731629),(1253,14020088513050473570349),(1254,3514697),(1255,2582850441485029261320),(1256,7748821341412801999240958117904433),(1257,1108005919353659542),(1258,180325276237865),(1259,1531279404817883156),(1260,1531279404817883218),(1261,4706086072895540145821421006397460),(1262,140202632241302),(1263,1153061707239112815),(1264,180324605132841),(1265,9408979019702054871152),(1266,14020088513049064480837),(1267,74355948497810652302508182),(1268,824258248953725061),(1269,125358554259621),(1270,1531305793096949828),(1271,846777897297813668),(1272,1333121018595975206),(1273,99517815898244),(1274,120958896939156),(1275,1040433780048076967),(1276,1720506462113882234),(1277,120958897053836),(1278,1387155418165714980),(1279,11437229051169768382473),(1280,1711498158918287452),(1281,1031425482020004013),(1282,1121496924677243028),(1283,77077544414117043620905126),(1284,940942028867029695485570678852),(1285,12685058222),(1286,15385147558010427047996),(1287,1126021967399051474),(1288,140202498285778),(1289,8560320698774472663204),(1290,2531609),(1291,3984951637364395507720),(1292,10920981453922841731110),(1293,102770058244436240212721684),(1294,66525822763076),(1295,31133566403654604560826376),(1296,1121499673590669445),(1297,92370050818182),(1298,828761849185280148),(1299,1387155418031472676),(1300,2695449),(1301,1481731012152557588),(1302,1121499673590669476),(1303,1126004373065261234),(1304,1121500773102297238),(1305,9335097462319832473764),(1306,1531332180906229780),(1307,1720444882952634419),(1308,13909417040410885677094),(1309,3136315825084940058632),(1310,1720444885033271343),(1311,2810165),(1312,3481897),(1313,1265559329550417942),(1314,153934379532308),(1315,26297162157928486757777430),(1316,187472101801992),(1317,1540314091997552710),(1318,1148555359906676919),(1319,1950105371452784676),(1320,37783101282035264676986933),(1321,9445881522749001547966),(1322,1396220891536605206),(1324,1265540635704983572),(1325,1396146124611698710),(1326,972894631594008597),(1327,103374594950228148538884118),(1328,8560320698775009263749),(1329,1540278906014556182),(1330,1607853794636169276),(1331,972895730301067411),(1332,1878069772278399068),(1333,1711436586065690677),(1334,10920927384338228887560),(1335,120958896734355),(1336,13135613059885548470292),(1337,114361021866126),(1338,1711436584052031539),(1339,1031445275444158597),(1340,9224480046622218576019),(1341,14295687315),(1342,117110270509203),(1343,38388006967749042118574128),(1344,633900564823228747904940826758),(1345,1387176309222187028),(1346,1080977172078903432),(1347,1121523316177961144),(1348,76473745654672370307825840),(1349,120960977436820),(1350,14020088513050473963612),(1351,1720444885033271351),(1353,37783433354932895502188564),(1354,1062975421308764229),(1355,990910679572062229),(1356,76472675419209087589613701),(1357,9076694401758298259591),(1358,846777897162416149),(1359,1144046262788087982),(1360,38387490413869084560539692),(1361,13209409044479287418887),(1362,34156213174254881468891184),(1363,222855504344233871155782656008),(1364,8781695141208258961583),(1365,3136315826187538694152),(1366,1855545176266244144),(1367,1607847196761096240),(1368,1612356293946564678),(1369,1071957328440713382),(1370,9076843046387410321479),(1371,9076843046387409543207),(1372,1040432681274720431),(1373,563017031751532604),(1374,572025880273715260),(1375,12544204851622588293140),(1376,544992186069606422),(1377,5172633493308538060473234124062742),(1378,5152341178370962201361576002699430),(1379,572025880273731646),(1380,9076820505846466666662),(1381,9445872513900143747260),(1382,104463672131679),(1383,1022420481855627428),(1384,1022418282630906004),(1385,8892371100950437871782),(1386,8523224525002509566087),(1387,1612349146651090982),(1388,122058542801046),(1389,8449437547608159715461),(1390,9076874545743393079471),(1391,77380661434325732129390767),(1392,9076626847213997645974),(1393,1612349146651205670),(1394,8523251547150365376687),(1395,8523251547150365401238),(1396,828762946816958503),(1397,13577375657532561612848),(1398,9408965512753543889007),(1399,9076626847213796245567),(1400,999900284628361366),(1401,1612345298226036774),(1402,1612345298226176038),(1403,1080961229026295973),(1404,1711437685778513980),(1405,38387564200843730735259689),(1406,77380661434328480975610037),(1407,96768231571591),(1408,1121500773102297223),(1409,38387453520385336395939878),(1410,9076870068535266418886),(1411,1720444885033402430),(1412,9076770979996205498439),(1413,9445881518900375175340),(1414,1130533264211607716),(1415,6247616059698279057990599152410644),(1416,9445881518899099713708),(1417,42540427933789595742189732397735125202),(1418,38386863152510234679238678),(1419,1391671665264181284),(1420,64986552030362043411431559),(1421,1153060608667197628),(1422,990909030103941189),(1423,1720444882952609847),(1424,93698687811147172499873813),(1425,1153061709319880919),(1426,846777897163571333),(1427,74961813522299904649920660),(1428,15385147566807594008612),(1429,3136320334185749331972),(1430,7221379674953011468425913254453316),(1431,1080994217999302821),(1432,9335133495515032559781),(1433,1032498819066746063026261762116),(1434,31131979875570177766735876),(1435,9445881522749001416894),(1436,1657456062096048176),(1437,218256749289476),(1438,13208364209366475661353),(1439,1139540462862303411),(1440,626470203840285489745257365652),(1441,9261373529272213880982),(1442,13208364209366676987945),(1443,140199880671404),(1444,9445881521099733065823),(1445,3320796782122099712006),(1446,14429888659),(1447,37480722248671019093557292),(1448,76473302878739515617616004),(1449,170428463505427),(1450,544961945942671368),(1451,544961945942654984),(1452,1153061709319692478),(1453,9445881522747390746814),(1454,5192923292768438699446070017433641),(1455,1396161518378606614),(1456,846776247694557221),(1457,1153060607593251003),(1458,1153060608130326709),(1459,13208332681418425950249),(1460,990910679573217461),(1461,1139529467276443829),(1462,9445872513899875115196),(1463,8117540287063797440645),(1464,13208440776058035019846),(1465,1396183508611162150),(1466,9076798002144061571095),(1467,1477236208819634217),(1468,11437229051169969717255),(1469,96768634241160),(1470,11611218055),(1471,13134644792563942072388),(1472,14020097521898996146236),(1473,8412706206641659805877),(1474,1711436584052031547),(1475,6247229771624791122842045827399686),(1476,9408965508355497582782),(1477,1720444884831576111),(1478,9150431836806961201300),(1479,1531274456545656855),(1480,37480832969667857997201452),(1481,14094708658021262041135),(1482,732949363068065805943653335046),(1483,9408979023553701462238),(1484,1153061709319749815),(1485,9408979020803647135934),(1486,1139542110049312935),(1487,13909417045359224873001),(1488,1878069770868924493),(1489,208915598639163),(1490,14021128846212858519629),(1491,7748648029807154386458399899836438),(1492,2924665),(1493,544994935452770340),(1494,828761848916811924),(1495,1612345298024915023),(1496,1153061709319692471),(1497,1396220891536703526),(1498,1603340847884836932),(1499,77380587498732848476881044),(1500,210015244501051),(1501,13134536697925876686916),(1502,1612345298225651719),(1503,990910129817288852),(1504,1153060609606778989),(1505,114861087508179586625601596),(1506,108312969494662),(1507,107599010086635118155767844),(1508,74357461157846294518423702),(1509,1333088032240345093),(1510,77078319285482021289967806),(1511,1333121018260430853),(1512,66525151657992),(1513,990910129817288885),(1514,945862056898437423727169757278),(1515,9076766462650871070886),(1516,972895727079120967),(1517,1878056575655616589),(1518,1720444884026376251),(1519,2941049),(1520,9445881522748665594029),(1521,9408979020803647135925),(1522,72845935074564917356265607),(1523,132505044123788),(1524,132506655056079),(1525,9408979013656687059092),(1526,15053047628335000698926),(1527,9335137972173134995620),(1528,1040457421158785193),(1529,222105241526313),(1530,9335169511114757439652),(1531,74357830281905344559374511),(1532,1148557009375109293),(1533,4648863265240792809516),(1534,9408947493957323702462),(1535,9076798001594171441302),(1536,8782892482311230442413473466187784),(1537,1531276106215891012),(1538,1139540462862188716),(1539,4058747605463849050150),(1540,1477236207812411397),(1541,10920936392636995239944),(1542,13208332683068297371689),(1543,886432171481282684980134993958),(1544,999917878961037335),(1545,5192923330552536312854939442921660),(1546,114361021612165),(1547,8412688192243149996164),(1548,1026939476591943827),(1549,132505043828872),(1550,77078356174455570743861416),(1551,9076883578782177681577),(1552,9076798001593164415123),(1553,180333127974920),(1554,107606942186586264648056868),(1555,121510666289349),(1556,8043753310768959438996),(1557,2941239),(1558,77380661402831873436524725),(1559,187471430713385),(1560,1121517267924459668),(1561,9408961006405808742613),(1562,1400689310483333182),(1563,1860118046267129918),(1564,1139547611097309365),(1565,1148536114828992690),(1566,1148557009912430780),(1567,9187437916045448609925),(1568,1032519071120181582840877195332),(1569,77078245480477032680317118),(1570,1130504673687797908),(1571,14462706768234515324934),(1572,9076798001593969074199),(1573,1824038122292396036),(1574,68915708509054978114142356),(1575,4685743240939995267094),(1576,609136625549358428175966994566),(1577,1860091657988292718),(1578,633902378359595187678180262094),(1579,633902378470248625024578281678),(1580,1148557009912176828),(1581,846776247694688389),(1582,1144052860663341242),(1583,8523395679932774531204),(1584,1720444885033402462),(1585,120960037912724),(1586,9445881522748665798861),(1587,132505111224460),(1588,9445881521099734106287),(1589,1148557009711145135),(1590,828761849185288340),(1591,959367887847833774),(1592,96766419599495),(1593,68916557090809215412502669),(1594,1148554810352271576),(1595,9224480046622755741874),(1596,1144046262788169902),(1597,15053002578593220976646),(1598,959370086871089316),(1599,1603350193599430733),(1600,130307430326404),(1601,99143944944950097314693188),(1602,13208377720165357772847),(1603,1396172513025081391),(1604,11437445226701466550279),(1605,6287802010311564371225781291073540),(1606,1612345298024800335),(1607,14462814868921438027822),(1608,27204041026120539034501124),(1609,9187586560124268249257),(1610,1148538315999994054),(1611,563016480049487932),(1612,616568497283720817802066059390),(1613,9408961004756541432034),(1614,131407076188294),(1615,633902378359595183829352505478),(1616,981902380739747991),(1617,828762947890700311),(1618,13134644792563807584292),(1619,9445881522748464226476),(1620,1540353681462583378),(1621,9445872513900143747292),(1622,117661771554950),(1623,1477236208819552264),(1624,8892375604549394137252),(1625,1603411766250586180),(1626,131404995559591),(1627,9335174030109896540343),(1628,74357424381469331744276614),(1629,9187514495383337353363),(1630,1612350795918622799),(1631,14093884491596093440062),(1632,68915560935102388437680260),(1633,114361021866120),(1634,9335178527112722612397),(1635,990912328840544404),(1636,8892375604550803300525),(1637,1153058409375654072),(1638,1148554810352263352),(1639,1153058409979633848),(1640,3375225),(1641,1062977070912282788),(1642,9445854497302611009720),(1643,76473745654667421699965096),(1644,1121526065091354820),(1645,96218475757704),(1646,6715371539386292306054),(1647,9076770979996407218326),(1648,9187519006128649724039),(1649,31133455808773400576843814),(1650,9408979025201559167157),(1651,9445818463003670863953),(1652,609136019573626447386241253544),(1653,855785096552300583),(1654,1657421977235603564),(1655,1153058409308528824),(1657,224855966539780),(1658,103366625970308452287348740),(1659,38387564232377724824117330),(1660,33249260510085932839911446),(1661,1724940787072729168),(1662,990910679573217349),(1663,1148557009912316094),(1664,3800484189481279455252),(1665,1035925232349929606),(1666,38387564200843730399445000),(1667,1616862093402554430),(1668,636378258401204875296668721302),(1669,1031425481885761669),(1670,7969961830873688367239),(1671,9076626847213796245639),(1672,1603340847884836900),(1673,572024231006421054),(1674,572025880273862718),(1675,1540278906820018231),(1676,1720506462113882237),(1677,544965794837348374),(1678,544969643463712806),(1679,554009278781251606),(1680,9224493560170953719986),(1681,1387141674270367764),(1682,563012082606710825),(1683,990910679573217413),(1684,544986138151632964),(1685,544758000333941088814342766726),(1687,1153061708514443439),(1688,4612231016111485501508),(1689,9445881521099398504670),(1690,8523368657784919343254),(1691,70126147164355531113824388),(1692,1153060608197435573),(1693,1153061708514320574),(1694,1139548160517644476),(1695,1855529781224308756),(1696,2924853),(1697,9076770979996205965462),(1698,1121518367436087446),(1699,102763269865144461029916692),(1700,972894631594926228),(1701,30528992813381748808515604),(1702,314473646385444449263001780294),(1703,197367035363369),(1704,1153058409979633880),(1705,1720444884832075831),(1706,1153058409308528856),(1707,9076798002144061571207),(1708,999917878962151559),(1709,1121518367436087431),(1710,9076838537839242788999),(1711,9335137996365948010660),(1712,9076770979996205637767),(1713,71637304344289428509073540),(1714,3210102802482377187369),(1715,1396185707164614678),(1716,1396185707164639254),(1717,9408970018003512787175),(1718,71335183677961894706487477),(1719,1950128461331185702),(1720,1616862088905768998),(1721,74357129229057803783684231),(1722,1153060607593439420),(1723,1139548158973935725),(1724,1130525566757953671),(1725,990910679572709523),(1726,77380144857966262831538351),(1727,138554573168781),(1728,96768768442504),(1729,1441221703773904944),(1730,1400686560898859058),(1731,120960037912730),(1732,1396185709312139317),(1733,1135039063399170237),(1734,9076798003793396162695),(1735,37783101318059662709833774),(1736,1657386792661942313),(1737,1711436585126035509),(1738,636377653938286083874718392489),(1739,65592084914379326806704292),(1740,132504909906056),(1741,999899734268543126),(1742,1148557009375387823),(1743,1062977070777794597),(1744,9076798003793396162710),(1745,70126220762173494038659208),(1746,1148518522240155798),(1747,7932955736241568268438),(1748,13503584177088541343783),(1749,1148557009912266936),(1750,59157542465595771808195836590479261764),(1752,9335174032860353724600),(1753,9408961009155191931064),(1754,126457663250599),(1755,8523224525002509721750),(1756,9335174032860353716408),(1757,1139548160517439581),(1758,30829748465705265861550086),(1759,1387141674136125463),(1760,70126147164367078200475797),(1761,15237433991081509568534),(1762,140203907260593),(1763,1144046262788145329),(1764,77380587593334832286630057),(1765,8892371076208741654664),(1766,8523251547150365376678),(1767,9408911461862038323398),(1768,71939646596776409689276550),(1769,1837528577726980174),(1770,9408924972660920205478),(1771,4612194980716792684626),(1772,887308094182588581),(1773,584377824689863841435209760933),(1774,71335183677961894706446504),(1775,4464566959640202780692),(1776,841836706845966408847008055316),(1777,1040457421293019305),(1778,114860054490519156277485638),(1779,1035927981732978822),(1780,959366236768223379),(1781,9445872513898734149806),(1782,2793783),(1783,16643711061),(1784,1044930232648515717),(1785,8449626711987856973988),(1786,9408970007006248550533),(1787,421966752096624259329823143097241952206852),(1788,131957436235919),(1789,13909236889828251312135),(1790,1603336999258464292),(1791,3800484194429417340950),(1792,1337629569381580838),(1793,527425932572892044605072023612),(1794,115465033918161135642271766),(1795,950360688592978068),(1796,8449563661043385147557),(1797,9335097462319832539309),(1798,136351858475049),(1799,1148557009375518910),(1800,1477240606530576454),(1801,125358017388679),(1802,233649442463782),(1803,1153061705090981983),(1804,1400689311288770615),(1805,1657386792527716400),(1806,9261373532570748764310),(1807,631423777755100336306609701014),(1808,9261373532570816012438),(1809,14094316844858177626215),(1810,162735304548390),(1811,1531279404348096565),(1812,131406002446470),(1813,846771848037433477),(1814,4990047236500344315675665480597638),(1815,1148554810352263394),(1816,1121523865061089449),(1817,1153060607592603709),(1818,970653193461077826065112825862),(1819,75264340174670879870623957),(1820,1153060609606721724),(1821,544968543817842724),(1823,13577362146732807004208),(1824,1126004373065261239),(1825,1121526065091354693),(1826,972894631593811989),(1827,30527590802285351592599560),(1828,116561924366501),(1829,13245334269153927553118),(1830,77380587588826833874288788),(1831,1612420065151197254),(1832,886454532439467932373360123940),(1833,11363649242107861958661),(1834,3394583760616229994504),(1835,3726656681889508229128),(1836,1333122117302255623),(1837,1153058409375260841),(1838,140754468692149),(1839,1153060606586691772),(1840,3800421137435416928276),(1841,121510263562405),(1842,188023401275411),(1843,1153058409979240617),(1844,1612349146651181143),(1845,13208904684757167489125),(1846,1612349146651205719),(1847,990909025942659141),(1848,1261055728110698504),(1849,9408979012556504359090),(1850,1540282755446358035),(1852,567505785891438668),(1853,1540287703248683030),(1854,13134590742771008118852),(1855,1603343596529541197),(1856,9408839397120100843670),(1857,1396163716931960851),(1858,15385147574503101579341),(1859,13503584176538181550119),(1860,12080291861),(1861,14315123789751604518916),(1862,4888652519339961606468618897391751),(1863,9408884439712303276198),(1864,5152348603290450525030832210755734),(1865,940942028867029695485570416676),(1866,7010555477762455486575),(1867,9408979025203304448222),(1868,6896328784407565466380986459783174),(1869,1657386790648406055),(1870,126041880375618785197236244),(1871,9445872506202152607909),(1872,7220817623877866079342033702862884),(1873,1720444884026613847),(1874,115457101791187840623108118),(1875,38386900045993434027507756),(1876,209461126332464),(1877,1022438075987951764),(1878,9335174030110970544343),(1879,1121522215793647785),(1880,9335174030109896794296),(1881,1139547611097129129),(1882,30829305680793252013326340),(1883,16322195845417701916852228),(1884,609138438975003848568770707606),(1885,1071983720276615337),(1886,5152328797761643523430703074508974),(1887,77380439978821254500040758),(1888,17531416839961858464342022),(1889,1148557009912447198),(1891,136905774579814),(1892,124833028351988749761298454),(1893,13909340484164552802326),(1894,11363649242107862130708),(1895,8560118009301034123397),(1896,1153060608667254963),(1897,130306893258900),(1898,71939646596761015184359593),(1899,418884249006489676),(1900,4686036006804967055413),(1901,13909417055807471452239),(1902,1540282755446358095),(1903,1540300897388216399),(1905,8560329705974398263431),(1906,1153058409308151977),(1907,77078245480485829779841196),(1908,3320796782121629925382),(1909,1396163717401862197),(1910,71335183677961896250147013),(1911,9076870067985174806567),(1912,117661570228361),(1913,1148550411634647206),(1914,10920927384338698674184),(1915,9076870068535266394247),(1916,1112492474403037317),(1917,11437445230550093045801),(1918,14093884498193834369086),(1919,1062975421307985957),(1920,1261054628464869384),(1921,188567720722440),(1922,207259418394632),(1923,52894267924096489921495044),(1924,33249260460539738191224854),(1925,10920936392637465042952),(1926,1616848897383784530),(1927,1477237308465479748),(1928,9445881521099197178046),(1929,1071984270166507591),(1930,1860038328989442086),(1931,66523675041830),(1932,13577366650333441073200),(1933,71335183677961894102401192),(1934,12617996332616565317651),(1935,819750800968704151),(1936,1387164214124494893),(1937,4686017981958345646118),(1938,103374594950228149008785430),(1939,1697904892972613687),(1940,609133602681357522099328303254),(1941,945894393560868001294238539838),(1942,102762089250996398223433765),(1943,14093884496544566927407),(1944,9076653869361651949734),(1945,10773132750418941878293),(1946,1603336999258267693),(1947,224854221955118),(1948,15237582618667923464254),(1949,31131795439656287464644612),(1950,37782252628212985899728942),(1951,13134545706773861802025),(1952,161082346160172),(1953,1711436585126027349),(1954,140202699505868),(1955,74357129229051205170684070),(1956,1873531533537984534),(1957,162730942472228),(1958,544992185599803414),(1959,201764276387884),(1960,279808000370424894123485380652),(1961,33249260523574189116170278),(1962,1148557008570122352),(1963,1711437685778645052),(1964,3984951637365536497717),(1965,162179173105668),(1966,7261357683376656168054850616082436),(1967,3320805793169309999122),(1968,13245334270803194994789),(1969,1878047778421571637),(1970,34156176249234388490338350),(1971,4686022496006085263447),(1972,202865264607273),(1973,4686036006804967432262),(1974,1657386792527700016),(1975,11363649245956354228265),(1976,37783433377473434231472176),(1977,126457663250575),(1978,1531279404348096532),(1979,1396220893684228149),(1980,2140070035821533782020),(1981,1387212592636117012),(1982,1387177408666705956),(1983,1396149973305188390),(1984,1878056575655444533),(1985,1531292598890307652),(1986,1531292599561445461),(1987,1540300898462031959),(1988,33853944789819433645621292),(1989,2140043011473245519876),(1990,1333121018059104264),(1991,56498842760727785817230286494986960937),(1992,1261054626384470024),(1993,1261055730123956232),(1994,13134536697925339521029),(1995,13208332683068834127879),(1996,210015244632123),(1997,180325276221481),(1998,10920756244804012417032),(1999,143617668984422448746939432964),(2000,1657386792527724585),(2001,1441214007326769193),(2002,815249400700108948),(2003,1711436585126060123),(2004,1711436585125765173),(2005,14610393325660497461292),(2006,9076653868811761819798),(2007,27203708975711765798461486),(2008,117661570228375),(2009,14093884498193834369118),(2010,1441214007326769197),(2011,1441220607819104301),(2012,12618969110134265028615),(2013,30829748429675369062522886),(2014,13909408048608216727629),(2015,4686036011203685048382),(2016,77078319276470424458477758),(2017,222109872152620),(2018,945894393560868001294238400574),(2019,115465624213973144219205694),(2020,153933104447495),(2022,1396207697866973206),(2023,1612356293946564646),(2024,115465624213973144219402278),(2025,792375319181330021054232731685),(2026,1612345298024652847),(2027,14647097629632178044934),(2028,1261055727171174407),(2029,122055858176063),(2030,1657386791655301168),(2031,15237452008780970213426),(2032,123625283092460846325055492),(2033,563016480049553468),(2035,8744211608381459824648),(2036,14093884498192559104071),(2037,115465033918169381509677135),(2039,100615448576132),(2040,191323345494095),(2041,77078245480477032680243375),(2042,1711436586065633325),(2043,12544240884268099321933),(2044,1878056575655624724),(2045,1153061709319823535),(2046,208915598770235),(2047,1477228511097069575),(2048,945862663279975253389777682526),(2049,1711436585125773371),(2050,7748766889280406320438368174661726),(2051,74357498236005667501957255),(2052,1333091880732368901),(2053,99136049684438955783127048),(2054,970634455073768626038872539142),(2055,1657386792527716423),(2056,1387137825308483604),(2057,123324527485173324740878398),(2058,10920963408737201324040),(2059,9335097462319832473769),(2060,891803995751907463),(2061,1720444882952626235),(2062,1148550411634647238),(2064,3763586205431351590988),(2065,9408695262138332397718),(2066,1783487578738401321),(2067,1783494178157273166),(2068,1711436585126035507),(2069,12282159236),(2070,13208364209364596613161),(2071,2662693),(2072,1085497268072390852),(2073,10920963410386737242150),(2074,180326282944580),(2075,15237573608719084118071),(2076,10773389486384832880644),(2077,855785096552431751),(2079,1878056576125411410),(2080,224855832305670),(2081,572025880273346599),(2082,28715308981103267223625772),(2083,8892371075659052998822),(2084,132506654793903),(2085,9445881518900173889758),(2086,74357830281905344559308966),(2087,1085493419445690537),(2088,1914091971422289968),(2089,13577312605486631723077),(2090,140200551858348),(2091,886453927976544622506294968343),(2092,882795696851320965),(2094,1477231810236170308),(2095,14093884496544566591535),(2097,1697904893777969159),(2098,3210116305033915187220),(2099,4685981949314244141064),(2100,9335137994716478775460),(2101,1139541013222080686),(2102,999896435800588430),(2103,9408961000907847622825),(2104,623994323909329235074583462020),(2105,14056991010046415265854),(2106,70126147164364328347664516),(2107,8560320698774942154884),(2108,77078356174462170833584300),(2109,7748489605220487460358430080843838),(2110,8560329682881969725604),(2112,9335137995816191729828),(2113,99517816225964),(2114,609139345669368582630597296297),(2115,626473529050466816413817733289),(2116,5172640921854877449823637079515158),(2117,153937466523655),(2118,1396207697397170198),(2119,628948804112603823856302760086),(2120,13208440776058035019863),(2121,279803164187517582739880730644),(2122,631424986976148929156377723030),(2123,111225824493011449615581232),(2124,1265567026333237268),(2125,75264155684703895750516887),(2126,126033652911562739270451205),(2127,636378257774015576790543966358),(2128,38387896273771052065603622),(2129,37782363340203724858834988),(2130,9076622340865188479126),(2131,1153058409173934249),(2132,120960977109132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752316,get4 s2752316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c228828b1089 0x1d2c43e8431084a 0xfa42008645080e 0x24412c8e890556) (w 0x125c24c90931bde 0x211c42682591d12 0x15646f7866f0cea 0x35c1bd46458122)) (q (w 0x244322881b016e 0x1564337884d0c3a 0x3aec422437b9bde 0x1fc4751899b0a9a) (w 0x80c4358609132e 0x58c58142039086 0x12bc14f82a105f2 0x53c2a78a330b92))) (q (q (w 0x33484789a1108a 0x5e442185130406 0x24421282ab0baa 0x213433a88470c3a) (w 0xdec6f785590cde 0x5e43d4881a82f3 0x35a20bcc09106f6 0xbb460942038e0e)) (q (w 0xf74375437b983e 0x1ea62a78cf68c8b 0x22ec3ac88d11bc1 0x163a45dc3e91cf6) (w 0x3b94422496f8642 0x23444398dac9343 0x39ec32987590c02 0x194e258832d07d2)))) (q (q (q (w 0x21cc12e86011b59 0x268440d425d91a2 0x1e3c36690569343 0x97406880d50d16) (w 0xcb425886530286 0xd3c05b83e91a02 0x210c853881a84bb 0x2440cb89a104ba)) (q (w 0x5e60bc85591bde 0x419212ec2ed0c79 0x2440bc80d7016e 0x15664988e5082f3) (w 0x10ba329c13b110d 0xcb448b46cd938a 0x33bc4214887827a 0x245420349a1908a))) (q (q (w 0x58c1a48a46922b 0x271a4e2c4f909ee 0x401252bc21712ae 0x24c4454842f019a) (w 0x1b6c2ac4a9190fa 0x4f4261878b0f02 0xf4459b45598962 0x3142609c60f0cca)) (q (w 0x8444e34cef9c52 0x246a678c57b06ca 0x221e4438cf78b66 0x271a680cf0310d5) (w 0x221a696c34902c6 0xa6a443c13d065a 0x38cc3404dad8422 0xee4588468184ce))))) (q (q (q (q (w 0xee659b831712ea 0x366a517ca2f0399 0x62c52b4b3787a2 0x295c59b857a94af) (w 0x285407b4a57877a 0x2cde03f81cc942b 0xa124abc21712ad 0x2d4426b4daf8dfa)) (q (w 0x12427e4b5189a6 0x38ce2b984f89bc3 0x394271ec1532101 0x4f43818a410f26) (w 0x24c44548fd09ca3 0x3aee1058aa89cef 0x177c152818b145d 0x7344ab84fc945f))) (q (q (w 0x255e128828d1112 0x177c78d862d145e 0x151c31f4a2f896a 0x27f412488789d8b) (w 0x7344fb8e328493 0x14e42d44e338bae 0x3b96245863c9dc3 0x1904781c53b0399)) (q (w 0x18f42e0861317ee 0x14ec0ef85a09f97 0x255611889549fa3 0x99275cc5df1d71) (w 0x39040e64fe5946e 0xc047288efa9c83 0xbd42b68ca69fdb 0x1e1c688501f85da)))) (q (q (q (w 0x16462c88ca6a07b 0x33ae0cf83bd19d5 0x16e42dd8ddd1595 0x377628786750a66) (w 0x321c74182fb1bed 0x4dc09d87071df6 0xfa420389150eaa 0x57a48ac16b047e)) (q (w 0x17544d6505b8012 0x164629d8590a0c3 0x237a187c30f20a9 0x2dc44350559152) (w 0x2fdc0e6506587d2 0x210a83fc5c10c26 0x3922832c80920ca 0x170426984d51cbe))) (q (q (w 0x143c29986751596 0x143c21290609c93 0x17e415784010cea 0x4c26eecddd0a1e) (w 0x37748325061877a 0x377642487fd0cea 0xbb2669c50319a5 0x2f22832c63d1ff6)) (q (w 0x2c5c1304bc9877a 0x294a58bc2d90a36 0x2abc68850818af2 0x214104823a955f) (w 0xef42254209811a 0xef42e489568477 0x1a5420449578476 0xe5234ac337179e)))))) (q (q (q (q (q (w 0x184c835508f8d16 0x424e46e8b98a0d7 0x18fc2a083bd1c81 0x14fc24986389c83) (w 0x18e42e08f1aa14f 0x41462a79050a157 0x162c856c391169d 0x16cc6b750af9b22)) (q (w 0x33ba581cb030fe6 0x11446aa4d6f8012 0xfa44438842a163 0x3b967728388a167) (w 0x15c430790a705da 0x141425a8c9b0ae6 0x42ce42680b72166 0xbb431e906b0c81))) (q (q (w 0x15c0b681a2a0d7 0x7c416c8777216b 0x229423b906b0c7a 0x1b6c34d88d12022) (w 0x206a452c7610eb2 0x30f448a8541061a 0x8546f582ed08ee 0x10b424a8e9719fe)) (q (w 0x210c422834f114a 0xfa444385cf0c1e 0x4202452c8470452 0x2dc45249159826) (w 0x22963fe90b3109a 0x210c21284012161 0x1ecc80890ae9d2f 0x8a43aa87510d36)))) (q (q (q (w 0x1ea424c84971a8e 0x211c74b88450a9e 0xfa444388a50c3a 0x7342a28640914b) (w 0x62c8524e9785da 0x15d40728cf0a103 0x62c1888aa9054a 0x2d42678c5050ba2)) (q (w 0x42be00490a58686 0x271c858c1630e65 0x2aac3aa83490db6 0x28ca859c05f0812) (w 0x3ba274fc5411d3e 0x22ec55580d501a2 0xd3c30e83e900be 0x22ee3d48499092e))) (q (q (w 0x3ea452c0b71149 0x22943fe40fb88c6 0x2aae337884c914b 0x18d401280290231) (w 0x336426b8b510c6e 0x141411490b3064a 0xfa44438843096a 0x9445d8844804b)) (q (w 0x2ab2012caab07d2 0x221e1ed83c10aaa 0x229442380b70049 0x22961928b50804b) (w 0x377440480250ff9 0xf747e19012804b 0x3e4c345842b19e6 0x28ec5bb89e11f1a))))) (q (q (q (q (w 0x8a41f4805f0d2a 0x22a4398832d1ffe 0x1d2c3a886b30db6 0x15cc55446958eaa) (w 0x28ee2a88f509177 0x2f22555c13704c1 0x12d474f906b12ae 0x9442449578bbe)) (q (w 0x2d462ef9080955b 0x29e053847107fd 0x22a44878a3704c5 0x11c619187110e26) (w 0x9444c980a705ad 0x2f2602b81a285af 0x8fc18088bd04c5 0x3d462a68a4c9bbb))) (q (q (w 0x127c7404f93892a 0x1fa612587e89d03 0x2fda49ec4ab1279 0x12a45f14bf78bbe) (w 0x3b9e2ed8ee697c7 0x3ca27a3c5e11e8d 0xaac6844f298bc2 0x404e338901e9a13)) (q (w 0x23c22c8c5970b21 0x15a474645978b7e 0x7d60b781f491e3 0x419a5eac5c517a9) (w 0x142c1bd4e8d87b6 0x407e17988f486f7 0x134469580091901 0x171431f85cb0842)))) (q (q (q (w 0x31c13d849104ea 0x34e45b24d2b85e6 0x23c610888f096cb 0x2d7269cc2ed1c81) (w 0x17446dc4b5d865a 0x3c0c78d0e9b73 0x407c4d1824b0ba2 0xe22687c0250552)) (q (w 0x316431e824d18ee 0x183c2e88975039a 0x17c7384c778cde 0x10243aa86b31c83) (w 0x209c1f487dd20cf 0x3924712885c8fbb 0x271c27b8163173a 0x21f45208d170692))) (q (q (w 0x174472086ab0d5e 0x209c3ee84b50a0a 0x1ab23eec3e90802 0xfa47208843207e) (w 0x183c48184771036 0x15cc63b48278cde 0x12d47058c9b0ae2 0x1ff43ee88270a0a)) (q (w 0x33a23eec0251a1e 0xaa43378adf062a 0x2134413c24b0baa 0xee256fc7dd004a) (w 0x39844224b9d892a 0x2b7c3fe881b07d2 0x5641de47dd8fba 0x40ac1de8a3095bf))))))) (q (q (q (q (q (q (w 0x280e15489a31406 0x2c0e2a78b03197d 0x114440d82a9196d 0x3dd263bc4250802) (w 0xfa442388430d2a 0x1a5663b881b1406 0x36468b8f5f0811 0x125c468888310fa)) (q (w 0x390468086ad0d56 0x17c34a830101ae 0x14c774469587d2 0x1c1c36d887d01b2) (w 0x14e1f487b90f5a 0x21f406c84bb1dd1 0xdbc0d286d11106 0x146c09a80531f42))) (q (q (w 0xfa419284d309ae 0x42b42c640538452 0x1f7434a87fc86df 0x184c7814695804a) (w 0x1f76176863d0c82 0x170430990170399 0x5e434a4a039a72 0x1a5681e86f682f3)) (q (w 0x31de2dc85c50549 0x37ba65bc5c10c7d 0xf347d8417982f2 0xef456c8d9a99d3) (w 0x343e61584e69a03 0x158a5b6cb6d11b5 0x40409645639e9e 0x382e4878fe49b37)))) (q (q (q (w 0x382a712c13b04c9 0x382e36986d11152 0x291a730c60911dd 0x338e06b8ce30b66) (w 0x3c0e05582a9123d 0x210c422816b118d 0x100433a8e491aa2 0xf7472b48c787d2)) (q (w 0x2d041968477154e 0xbcc02f80ab1086 0x101272bc7fd108e 0x273446887b71c7e) (w 0x2a9c1ee8f9b0e5a 0x395c28284b500a6 0x2bec7468497108a 0x231c4238b150452))) (q (q (w 0x17c179830101ae 0x3c0c3fe884d1036 0x1874212802508a2 0x960bc83e90802) (w 0x2122029c2f31681 0x31ac5a34025804a 0x26b2463cbf90b9e 0x19bc2e784010a1e)) (q (w 0x19bc2e78b9c935b 0x19bc2e783b8954f 0x240c59888da8773 0x3fca46dc2f30c1e) (w 0x9e257dc4ab062e 0x370c11e86d112c2 0x15c473546cd8d9a 0x1c0c76187930a9a))))) (q (q (q (q (w 0x8f417c82850956 0x31641c482791826 0x35c1798e5d11b6 0x210c33785cf0156) (w 0x5e44638c1d1036 0x231e0128aad1092 0x19bc41385051371 0x14142b88c9a904f)) (q (w 0x2a9c36648db896a 0xe2446d884502d6 0x35c1798e5d214e 0x19bc30780ab07d2) (w 0x26b442382291036 0x2ab44638827084a 0x9442487fd02f2 0x1b363808288804b))) (q (q (w 0x222a167d06d059d 0x30d464348279f9e 0x3542463c3010aba 0x24401249618cea) (w 0x230a012c179016e 0x88437340918b9e 0x25d44734179844e 0x26b629c8dc89187)) (q (w 0x18ea553c57506c9 0x1594186853b1fa2 0x2ab630786711c1e 0xd0a541c31d1505) (w 0x24c0124b158732 0x16ec2e4829e804b 0x12d46ed8cd29663 0x25d45b181cc9683)))) (q (q (q (w 0x372c7788ed496c7 0x18f25cec1cb0ad2 0x3346b44c1d8b82 0x124482487dc986b) (w 0x372e012882b1b87 0x376e6e586751091 0x4f448788730d01 0x208c1578db88d03)) (q (w 0x50c3ba48239bb6 0x10ba241c48304ce 0x243c74e4ddb81aa 0xe5482f884c9caf) (w 0xc7426383310d16 0x3f642d785b30486 0x22a4358826504ce 0x1b4436c890f10e6))) (q (q (w 0x4f402f81a50da6 0x12443404e6b8452 0x19bc02f81a50da6 0x39ac424882b027a) (w 0x9442188470452 0x208e41187fd1012 0x3fec84982ed18b1 0x19bc8324e6b8cde)) (q (w 0x38dc2284e9d8c1e 0x3b564b0853319ae 0x33c2611c3491845 0x332c8358957051e) (w 0x28cc52b428f8a0a 0x3340b1813509f2 0x1b4c07b8733034a 0x14142e884b50d5a)))))) (q (q (q (q (q (w 0x15047214a5780be 0x12542158d0106ea 0x273407b80cd1c16 0x17c0d286d90d62) (w 0x40ac517844a99e3 0x28cc5308a2f877a 0xb6418e8cf1026a 0x213428284b5084a)) (q (w 0x298431b8a2e99e3 0x99c09a84d51466 0xa3c52b890f19e2 0x141425a881b0922) (w 0x109401282291056 0x3b54423881b1cd6 0x1ff44248823084a 0xfdc48346379012))) (q (q (w 0xa42114823817e 0x28ce1a08a61145f 0x1ef630787bd1145 0x63c00784531a4d) (w 0xa7c14d85cb04a6 0x295e2f182b50bbe 0x8ec176853b0c7d 0x382e0c581cc99e3)) (q (w 0x210a721c6711099 0x12440e3868120d6 0xad441587c70476 0x16744864e6b8bc6) (w 0x3c04180890b82 0x3140908cf1046e 0xc5408c81150cf6 0x29f403682f5038e)))) (q (q (q (w 0xad411d849114ae 0x417a090c5df0bc6 0x4ec5ca423b8606 0x39ac090882a8b3b) (w 0x33401285e9084a 0x462090c8090c6e 0x291252bc067018a 0x17a43e886b30242)) (q (w 0x48640d87fd0c6e 0x3a31bc07d0261 0x22a53eca7d14ae 0xf1603e8131078a) (w 0x33c629f833b09b1 0x6141558d091d21 0x121c24683889cd7 0x81e10381cc9de3))) (q (q (w 0xa748158df10779 0x249c748909b0b92 0x1094424850d0556 0x206c09081850bbe) (w 0x1e8c5a88a9e924f 0x18f460e85c509f2 0x38b2748c1850bbe 0x1622716c1850bbe)) (q (w 0x31454c4f0387ba 0x3d7e012882a9e9f 0x153418e864b1099 0x18f460e860109f2) (w 0x22a40c285df0922 0x183c71c4fb18f8a 0x17a47af8fb11fa3 0x1e8c45f8e909f63))))) (q (q (q (q (w 0x124431e8c1d0c1e 0x3d7c7d882630b6a 0x1f443e2887d0d36 0x18c81548bf8bd2) (w 0xbb41168b510372 0x98c133823d026a 0x1f4434d88bf05b2 0x372c40481850bd2)) (q (w 0x31dc4fc84f8917f 0x14ec31f85c10c02 0x2a624fcc5df0e7a 0x40ac07b80c500a2) (w 0x22a424889f9019a 0x1acc0c28f5f0f8a 0x307672185e90fa2 0x30741768239208d))) (q (q (w 0x78c69e4c1d830a 0x99471981350372 0x61411e85c904a2 0x372e0c28da50c1e) (w 0x372c53e85c91219 0x12440c285df1b4a 0x3140318a9894fb 0x29f62488a7d2056)) (q (w 0x229c74785b51951 0x29f416c82ed04c6 0x1f1434d887d1056 0x61401285e90fa2) (w 0x5545304a7d8c1e 0x29f44044a99896a 0x22fc2f18c1d0cf6 0x368a45fc121124e)))) (q (q (q (w 0x3c14983bd029a 0xd1253ec0e501be 0x170c20d8d271d2e 0xa945a8830b1bd6) (w 0x2c4c7684c1d8bbe 0x19ec60e85c50b96 0x18fa60ec5e30922 0x124420d8d271902)) (q (w 0x8f42e5826305b2 0x307660e860f1b4a 0x14400784911e9d 0x33407280df01ee) (w 0x20ac4048185183a 0x178c012842508a6 0x17943e8869b0d66 0x32061ca8482983b))) (q (q (w 0xc0c654c31d0905 0x372e18e82629b47 0x484283850b1839 0x3c0a090c927117e) (w 0x22fe75183810a3e 0x50c72983311201 0xfbc73f873a9203 0x206a493c42f0fae)) (q (w 0x90413141218242 0x17a410187d0983b 0x3c4c793420381ae 0x22a475285e90a9a) (w 0x35c4418fcd01ae 0xa1418e8d229d23 0x17a43e887070d36 0x3a5e40480d7047e)))))))) (q (q (q (q (q (q (q (w 0x482668ce9119a1 0xadc7dd4e979d2e 0x348c0fc8fb903ae 0x21f477582871ce2) (w 0x1f1438386b30d36 0x8fc47e85e90fa2 0x361c2a34f0381ae 0x8b40e68c0501fe)) (q (w 0x2fc5374d878466 0x1aac4418d6894df 0x12d456289c69e27 0x17440dc822d1b0e) (w 0x61c0dc82390a1a 0x4d452b8a6f001e 0x1434131826505b2 0x1bfc424890f0922))) (q (q (w 0x144321823f1ad2 0x9441580d701ee 0x48474b80d71e26 0x361e2488e9c958b) (w 0x94424882b109a 0x3162562ce97158a 0x304c25183891ef6 0x3a76426866f19fe)) (q (w 0x3a72562cac51011 0x220c7758d6905f2 0x35c35686ab121e 0x17443fe8e41047e) (w 0x3a5c56281211092 0xdd400488a48243 0x13e41a483cd06ca 0x210c25a8505138e)))) (q (q (q (w 0x48440448a58ba2 0xb841138ddc8243 0x976248825c958b 0x16e42e0860120f5) (w 0x108c3e0889e9d2f 0x114c3e0c491120e 0x3946564e9d884a 0x8bc2b4873d0b4e)) (q (w 0x3f2c1bd87dd05ea 0x12440c285df0a16 0x2a648158956995b 0x12446568e9d0a0e) (w 0x190c05584251036 0x4f43be49578242 0x32b619d83888efb 0x24ca74ec18b0fb9))) (q (q (w 0x1f0453b81632056 0x12442298733120e 0x1ff405588470452 0x17a43e886db1b86) (w 0x255c15a881b1092 0x944158121084a 0x24ce229841c8f83 0xde41bb83291921)) (q (w 0x3246737837492af 0x22240728aa709f9 0x62c55c8af10b92 0x190c33d4aa78bbe) (w 0x3944fc47c18f82 0x171c8268e2d05da 0x12442ef8453120e 0x20ac21281850a16))))) (q (q (q (q (w 0x4f45ca49f9804a 0x1a0c69c86c91086 0x172c1f390631572 0x108c48383250b86) (w 0x1374212845300be 0x1b6c012882b0922 0x27e415a87fd0fa2 0x21242f487c51152)) (q (w 0x2cc05587c11036 0x40323e0c121015a 0x1c6c19c49f98d06 0x38b61c683749b87) (w 0x283a3e0c7c11011 0x39be248861107ea 0x1312101c2031091 0x202c7b2801b0032))) (q (q (w 0x141c2d982451d6a 0xa2406c905f092e 0x3a441e08351050a 0x1c1c43988a91126) (w 0x1f443e387c51e4e 0xc0468f84dd0bca 0x2ea262c19701ae 0xa2406c900902d2)) (q (w 0x8a43e887070db6 0x203c26287f50bd2 0x36618080d7004a 0x1316180850b19a1) (w 0x17c3d28f8d0d45 0x9140b2880b0abe 0xa2475284990a06 0x22a44498e91050a)))) (q (q (q (w 0x1f443e287070db6 0x15fc26287f50bd2 0x80c408830101b2 0x1f0406b812109ba) (w 0x4f409b8df681b3 0x37340118a7c8407 0x39449685c91d56 0x39ac15581852056)) (q (w 0x1434212881b1cb6 0x14347358e5a898b 0x48405584c48abf 0x2454044c581b2) (w 0x2a2475583c3068a 0x8bc82685390a66 0x20ac24884c48f83 0x298c13044c5804a))) (q (q (w 0x7c418c839506a2 0xf7408983810dde 0x2734493849712ae 0x1b4c36c890f10e6) (w 0x4f402f8e8d034a 0x1fd611485051086 0x9842d982411d41 0x694369890f10e6)) (q (w 0x44c09e82d903e2 0x8a414788431c9a 0x10c2147c84700be 0x241c1f385c7156a) (w 0x44c0c58aa70be6 0x12442e88425051e 0x125424b84990156 0x211c24887f50c86)))))) (q (q (q (q (q (w 0xa3e05580b3015a 0x58c421831d12a5 0xd2427b84fb096a 0x381421988710a9a) (w 0x1fd41478897085e 0x124405680b30ba2 0x22a443e80ab108e 0x58c09e88a4851f)) (q (w 0x1fd63fe8733034a 0x1fd2405c0ef0241 0xa3c368872b01ea 0x211c3fe82291016) (w 0x36409084251036 0xc947f3428f898a 0x12bc75586390692 0x15a45fb907f09f6))) (q (q (w 0x1f744218e9d038e 0x1ff476a805f0922 0x36e433a8509055e 0x17440558425051e) (w 0x3d7c262812101b2 0x210c1a489c6851f 0x23ba262c95706ee 0x13141ee858517ba)) (q (w 0x131624c8497044e 0xe5452b8a6f1895 0x3d4262458585b2 0x7c40c08585189e) (w 0x2b405980ab0226 0xff438187310922 0x1c144cb87070fe6 0xff606b83011ad2)))) (q (q (q (w 0x1c0c52087310fe9 0x1ff402f8d690452 0xa3c1fe80d7084a 0xff6423812101b2) (w 0x37241bd81810f81 0x1f742b485090ba2 0x36e415786750922 0x48406c80ab07fa)) (q (w 0x3667af828f04fa 0x2022147c32513c1 0x3fec08940d981b2 0x2b0a1bdc491109a) (w 0x241c08983e70ae6 0x2124229860f062a 0x177c212837b0cf6 0x48406c80ab0922))) (q (q (w 0xdee09080ef1036 0x3242101c23f0405 0x80c75a8dfb06a2 0x2ac07a831d04c2) (w 0x273434d80ad0166 0x8fc06b82870f9e 0x1c1c77582ff05f6 0x124442485e50fa2)) (q (w 0x20ac1bd812109ba 0x3fec12e4121804a 0x4141c4437b8c1e 0x390c1bd884c820b) (w 0x2442090c0d90242 0x484415437ba026 0x3644264121804a 0x15c42558ec287fb))))) (q (q (q (q (w 0x4846c383fc898b 0x1f0662c8ee487fb 0x183c7fd84c505da 0xff441a84c58cde) (w 0x36609080d9004a 0x8c04241219012 0x1fd64de834487fb 0x202e24b83ef085d)) (q (w 0x163c2c685271f55 0x203e39d902507ba 0x2622408c3f11e39 0x13a449c30702ca) (w 0x13e1af850107aa 0xe2244bc0770109 0x2de2452c399078e 0x19547b740db81b6))) (q (q (w 0x210c28d877c8cab 0x2c72483ccab0c72 0x1a043b589278156 0x1dac54b8266925b) (w 0x26f63738bec92a7 0x2a52531c95104cd 0x22f47b74a958a36 0x2a5e11f8f6e917b)) (q (w 0x346a0e2c1c50c19 0x2eaa306c23f02d6 0x140c5a04aa7827a 0x172c14e4ab58a66) (w 0x35c3064b1d8b7a 0x4a423781309683 0x17aa1e2c07b078a 0xfd42e6446f9d96)))) (q (q (q (w 0x183c18b8dea96f3 0x3b4458b863c97db 0x2c5e1528c77047a 0x312e57a878d14d9) (w 0x22d4648c41309a5 0x16c46874cd18a66 0x13f2523ca47050e 0x16d48444d0fa11a)) (q (w 0x5ac34b8a47092a 0x16d45234697869e 0x2a9c4224a4799c6 0x202442487fd1086) (w 0x24b42e18906954f 0x1f1c43987d10d36 0x1d961928764920f 0x19042e1851b0842))) (q (q (w 0x2ac48382d90c7a 0x241e3e388730d02 0x99a3bad08b0ee9 0x2ac5874ce39a82) (w 0x31948494b0f8842 0x21145f68e0e9a37 0x146c68d881b0ab2 0x2c3a2acc8091146)) (q (w 0x1f3c34d89cd051e 0xa3e1a785eb0fa2 0x131a587c16b15e9 0x24ca5f6c13f0662) (w 0x2ac3ee8c6b0b7a 0x18f416c88490f86 0x206c404823f0c1e 0x24ce2128b651a36))))))) (q (q (q (q (q (q (w 0x99c0a089010ee9 0x346e3838f768eeb 0x291a1b4c36907ad 0x385c3a943d781ae) (w 0x347e0b583d6948f 0x361e0b5834f07ad 0x1562464c8c91dd5 0x156673387fd19ca)) (q (w 0x2754736821b19cd 0x1b4c396878f034a 0x17c16c8633125a 0x339e2e1834f027a) (w 0x391c4048ffb16c5 0x17c06b8697108a 0x316416c87bd1086 0x1a5e42387fd0452))) (q (q (w 0x1b4c48788730ca9 0x202402f813d034a 0x8a434b881b19ca 0x146c42388430ffa) (w 0x195662c82d91146 0x35b234bca591c81 0x22d44768cd70b82 0x22d628785331956)) (q (w 0x241a52cc0b31201 0x210c2f487fd0922 0x2d8e5b28808920f 0xd3c4f04907920e) (w 0x339611881cc99af 0x21126b6c32519ad 0x1ff412c8ab5051e 0x2d8c4838cab0b86)))) (q (q (q (w 0x40ac152428f8922 0xbe4180881b1b93 0xa3c24888ec9bef 0x2ac133428f920e) (w 0x266c2d68a9091db 0x3d9c2d687a8920f 0x2a460b58e768f53 0x206a237c16b08dd)) (q (w 0x3c4465388451682 0xc8c2c582f90a9a 0x1f443e687170f66 0x146c5b288090bce) (w 0x183c16c88a30f7a 0xa3c423884d0452 0x42aa451c4910ffa 0x1374575851b0a32))) (q (q (w 0x4844224b418bc6 0x1df42e18bc09bf7 0x21123bec873125a 0x1df442181211682) (w 0x1f1c3e6869b0f66 0xbd440485e70fa2 0x8a445182d916ca 0x12443fe828f108e)) (q (w 0x1df47e8884c8efb 0x11be2a7846e9147 0x228c28d8aeb1bf5 0x9643fe88470452) (w 0xa3c2f387cd0f66 0x12445b286411012 0x31c5f5428f8efa 0x31cc08c477d8922))))) (q (q (q (q (w 0xd5445b48a39706 0x31c029492d8aa2 0x2bb42c540538922 0x31c1798b269683) (w 0x19fc38d4b278922 0xf9c67e83749783 0xf12639c863069e 0x58c52a4cfd8462)) (q (w 0x37ee2a78ea294ab 0x2bd437481fd191d 0x10ac6874c8f9cda 0x2b418c442b8692) (w 0x22342114d0f8166 0x114c063849116d6 0x16c421384e29c0b 0x383e1538d2a884f))) (q (q (w 0x2aca483c8a9120d 0xc944914e1782fa 0x146c5d584c1026a 0x1f12491c4b10c7e) (w 0xe642694907920e 0x17325d5c3e5073a 0x38cc175824d111a 0x1682446c60f0bae)) (q (w 0xe343a24e478afa 0x125c1ba83771c9b 0x12446394e678932 0xd3c229805f1cce) (w 0x21f42bf85e3084a 0x179c3e789cd0f8a 0x21143fe828f1c86 0x2f7e5ef902c9ccf)))) (q (q (q (w 0x3cec7b782d91a79 0x12c428d852117da 0x21144218aa71432 0x80a50cc8090ffa) (w 0x67c17f82fb00ba 0x5ac77d8f0b1d06 0xc5456484d6954f 0x6940b18325026a)) (q (w 0x17c3998cd7056a 0x2864553881b0bb6 0x183c3fe82291012 0x1b6c383828f0cf6) (w 0x1f1c43987d10d36 0x211c2f687cf139a 0x399c2f18519108a 0x218c24a8a4c9433))) (q (q (w 0x15341258e7307ce 0x210c5878e6d1036 0x12de3078845096e 0x4d4211863509b5) (w 0x335c22981a5064a 0x286425b805f018e 0x1b6c43e8931139a 0x17b43e887c50f9e)) (q (w 0x1ff442382290cf6 0x14642128845051e 0x1c8225bc5e31cce 0x16cc7ea4a1999e6) (w 0x28461fa8a10954f 0x183c69c8afb1e89 0x3941524ac98bb6 0x39b43238ac0961f)))))) (q (q (q (q (q (w 0xdc41c88b909ccf 0x415c7334b91976a 0x2baa735c4b1069e 0x12444994e8d83a2) (w 0x24ce2f18e43109a 0x35c1808ba71e4d 0x1f1445487d10e0e 0x31cc02d8682974f)) (q (w 0x39ac3238bbd0d92 0x114c7328e6d1cce 0x273443e85e3084a 0x1f144988ba70f9e) (w 0x31ce24881970bda 0x39ec5de8f5b20ad 0x12c40088d2707ce 0x73c1de4e67869e))) (q (q (w 0x172c19282a51722 0x2e4620e84230b7a 0x2ac3ba89010b09 0x58c733902b1722) (w 0x2bd42ae855b092e 0xd3c7328e6d1e72 0x1acc2f1842508a6 0x1f1c43987d10d36)) (q (w 0x27343e2893110fa 0x17b45d3881b0f9e 0x31cc2bf81970c3a 0x206c70788090922) (w 0x17b44218933174e 0x1dd602d8c088b0b 0x1a2a2c2c585096d 0x98c12d80ad0166)))) (q (q (q (w 0x2a8c11f831d1e42 0xfc40688ac29267 0x22dc1ab8eb69587 0xaf43854af595c6) (w 0x1cec18483ef0582 0x1e00386850e1a 0xaf606a83570865 0x2b0c1c4838b000d)) (q (w 0xbe432c84ab0946 0x1e426881b0bb6 0x2bd2160c3f11ce9 0x213400383099ea2) (w 0x1e40d84b11faa 0x1c386c0b31951 0x24b43e382bd0582 0x24c449984b11faa))) (q (q (w 0x1f4434d87c510fa 0x2b46e540078bda 0x1c3457a4ac38486 0x3f5445b83571586) (w 0x1254003470d8962 0x1c342a68a530cda 0x1a6c499881b0bb6 0x1f14498887d0fa2)) (q (w 0xbe4426860f0bda 0xbcc0638922800f 0x1c386c8090922 0x17b43e38873032e) (w 0x1c32003c84d0c1e 0x21cc3e887071dd6 0xbb2386c5ed0f8e 0x2ac10d88131c2e))))) (q (q (q (q (w 0x15341ca8c810646 0x65c1608af50d16 0x21f43e8869b0e2e 0x206c2f687c51262) (w 0xd3c7328f5c9027 0xc26184881a9247 0x98c15d84630389 0x2b404c8f210e16)) (q (w 0xc241f880d10486 0x65c30e8813092a 0x24c43e8869b0f8e 0x183c25885ed0f8a) (w 0x1f4434d8a59109a 0x2662f687c710e6 0x415e8f9315e9 0x21f40cb8099000a))) (q (q (w 0x183c2f687c51262 0x162a04cc81b109a 0x8842a982ed1aee 0x1ecc248809903e2) (w 0x183c38685ed0f9a 0x202204cc847109a 0x1c3440d80991c1e 0x211c426860f000e)) (q (w 0x1e4218585096e 0x1f144989091108d 0x161400388430bda 0x26648385e4800f) (w 0x89c374852715d5 0xe40ba8ec10d92 0xd3c1e0875309d2 0x22a42a78ea31262)))) (q (q (q (w 0x17943e4830305fa 0x24c44548f2a82eb 0xf744b141c58a9e 0xfbc1dd8e790836) (w 0x2b04229875307ce 0x178c212834f1cf6 0x2e9c4268f5510fa 0x1f3c4e687c501ae)) (q (w 0x2b3215dc4910bda 0x16c44318077062a 0x21f43a98e69019a 0x261215ec34f1262) (w 0x2b242e481b1035a 0x232c52690230432 0xc5469c902b00fe 0x3c0c182bd0a9a))) (q (q (w 0x1094229882314ee 0x206c2f687c50bc6 0x6c6248860f0576 0x39a40d784af20d1) (w 0x248410c854d11e2 0x280c117831100fe 0xaf60c184250a22 0xaf442381750389)) (q (w 0x208c53b800f2056 0x65c2f1842508a6 0x213440d84911262 0x17b43e282bb0362) (w 0x6c6707881a82eb 0x21f43a986470865 0x35c2f687c51e4e 0xcac02d83748577))))))))) (q (q (q (q (q (q (q (q (w 0x8841b786d6857b 0xaf434141c18382 0xeec24e8e790ede 0x345c3a9843307de) (w 0xd3c49880d71546 0x1a15ec87d1cca 0x1e42284b702ea 0x1c2f18b270241)) (q (w 0xc26090800682eb 0x390c3078e050c7d 0x12442f18425109a 0x5d41848b6505e6) (w 0x19ec2858e908657 0x206c19586430602 0x1f141848e0f16ca 0x5d400385e30bce))) (q (q (w 0xcae1808e9082eb 0x12de31f8b2f04f1 0x2c3a293c2291e95 0x177c7984553831e) (w 0x9e22c2c185054e 0xacc695464789a2 0x108a159c5e304fa 0xbcc5fa8d3d09a2)) (q (w 0x92c31785c30922 0x114c159881b0bbe 0x5d425a85e3084a 0x31c184828f000e) (w 0xcac0d8428f8612 0x17b43e2888d109a 0x38f40a98bf109aa 0xa3c28390170612)))) (q (q (q (w 0x1e0038175096a 0x5d60ae834109b1 0x1ff20d8c0071091 0x248a147c8451b0e) (w 0x1efa159c87d1262 0x206c24885590caa 0x1c30788431092 0x165431c4309851e)) (q (w 0x295c10c8c1519ce 0x2c5c815807b0462 0x4f425887dd0622 0x58c00388490baa) (w 0x156602f84911896 0x8a4848878d0349 0x17c2ac8595908e 0x1ff4426881b027a))) (q (q (w 0xa3c18488451086 0x19d42ca884c851f 0x212409e805f0cde 0xa3c42288430ffa) (w 0xa12147c809000e 0xc262da84271856 0x347c40d82a91a55 0xa3c1a781b10ffa)) (q (w 0x964090428f908a 0xa3c5b28120884f 0x4820d8c1b10cea 0x14e0d8828f00a6) (w 0x172c69e83a3096d 0x17cc5b584230b86 0x12440638d2b05e6 0xa3e1e685788363))))) (q (q (q (q (w 0x31dc226821109ea 0x176c33386690b86 0xaac6848ebe896f 0x142463a45598a1a) (w 0x352c2da891a8af3 0xa6a2cac13d065a 0x25142f3462f9b6a 0x1c360648ada8cab)) (q (w 0x13340f485910a8d 0x2bf45168c3d18b2 0x125432744cd9372 0x151e14d8f2905f2) (w 0x11322c8c5671609 0xf9c226478d86ce 0x1f261148aa48f7f 0x29aa409c1651f3d))) (q (q (w 0x16c4216488d8a36 0xd92478cc8d0762 0xa842b3843d1536 0xa1a483c4f909fa) (w 0x2b405988131676 0x5bc850491b847e 0x1340c84921860e 0x2ed2491c4f909ee)) (q (w 0x13415249339752 0x29b40f981a4928b 0x2ed24b1c13d00be 0xcb45da49b990e6) (w 0x12d470585009407 0x2a8e2e3844294b3 0x2842552c5b91685 0xd6c6e74a118912)))) (q (q (q (w 0x38c0074ac38ae2 0xf5a566c0eb1593 0x372257ac17306ae 0xb747534afd8496) (w 0x183c33d4b0585ca 0x6e2587c6410c7e 0x2c5e0aa84d70046 0x174425a850509ed)) (q (w 0x40740268ef2964f 0x2aae1738aaa965f 0x29825a1c50b210d 0x3cf25c8c15d15a2) (w 0x2e9e4428a0d1746 0xfec12980e30151 0x22e645c8b929753 0x2ed62df85cb0885))) (q (q (w 0x2fd618086031ee1 0x17e2639c50509ad 0x85475c4ca98cf2 0x112e0e3818b0896) (w 0x339e30386051b1d 0x238a684c2e30645 0x2d2421948e38452 0xef25a4c87d0ea6)) (q (w 0x136a68fcecf046a 0x98c09a85af111a 0x3af2446c2e304ce 0x23226bbc3830732) (w 0x1c41548c9847e 0xb8c71d4dc9804a 0x16542d88f749b97 0x34de2878d369b9f)))))) (q (q (q (q (q (w 0x24526a0cd411bf9 0x334a48ac5cf0cde 0x11642164e058a66 0xe4c82e442d87de) (w 0x383e1cb8ed69c17 0x3e1416ac2d50935 0x38ee1808ea49c2f 0x18aa71ec22917e9)) (q (w 0xc9425f842308ee 0x32341a683709c87 0x399e29f84d8991b 0x2b2e30786711595) (w 0x17641e783d51c3d 0x2c47eb4e6b8262 0x3a461f684069ceb 0x19a42e1856b0f19))) (q (q (w 0xd9a74ec5d90cce 0x328c3a94ea18786 0x328e454854f1dfa 0x373a75bc30517b9) (w 0x148c4374dcf816e 0x28fc68b4327864e 0x1f7c3c28a02947f 0xe941cc808c9d7b)) (q (w 0x3a46d24ebf8686 0x3b56201862a9d97 0x180c18089d11b05 0xfbc24b8dda93a3) (w 0x2dc056847d0d16 0x13026edc7410166 0x3a4680492b9256 0x19045a882ec9dcb)))) (q (q (q (w 0x11e43134f139da2 0x3ca633789ba9e3b 0xc9a795c36b0981 0x2d4345432788f6) (w 0x8442bd4f31815e 0x107a79cc4fd09ee 0x17c7804f3d889e 0x3d3e036810e9e8b)) (q (w 0x3d461f490991c81 0x3d563e185af1575 0x1f3c4e682bd0f89 0x3d762d684309eb7) (w 0xd6c2e684730711 0x140c6c54f5f896a 0x5740ba8b8d09ae 0x25f625a897d0682))) (q (q (w 0x3d9e6f483f705a5 0x63c57ec3bd15f9 0x3dc62ef815d001e 0x31825bcc61516f1) (w 0x24627bbcfdd0aaa 0x246631185ad0b56 0x21e27bdc0ad0d05 0x107a51fc3e9147e)) (q (w 0x9ec267cd49099e 0x1fde44287f69f27 0x243c4428a751edd 0x1fde48787f694eb) (w 0x170c1d184cb0bed 0x1074211889f0b7a 0x23444398c248997 0x16c02a82b2913f))))) (q (q (q (q (w 0x24fe030893e8567 0x296a612c35b0b21 0x8fc34b4f9f82d6 0x28be0168a2e8d2f) (w 0x12242478c1b0711 0x2341e480829837 0x3eae29a84d28793 0x8a40cf4fb18a1e)) (q (w 0x34261148d089f73 0x9847e5c5af1331 0x1e2c3c3869b0fc2 0x3cf27e6c51d1a22) (w 0x39c0074fd187e6 0xa479e4fd581c2 0x32b279ec3f3005a 0x317c22484650796))) (q (q (w 0x110a232c5dd07e6 0x3f5e2ee84f707a2 0x3f961e683d10889 0x322a605c05f1815) (w 0x3f9e450828703f2 0x352a6f0cde118a1 0x12d43cd4ff38962 0x403611f8dca9ff7)) (q (w 0x3d2a809c2231e95 0x46281ec7d10db6 0xce2164c1110592 0x4f47f9503f871a) (w 0xb642d8892a9fe7 0x23444398f630812 0x19161ed86449257 0x2232639c4b518e5)))) (q (q (q (w 0x1f443e3869b110a 0x411e2508cac9ec7 0x187a824c4890839 0x30420e461f8b56) (w 0x744133505787ee 0x3264593505d83a6 0x212a64cc4b51d8e 0x2adc2194ec79b56)) (q (w 0x2ade06b887d1e2a 0x2d12831c36518a1 0x16c446a4d079a0e 0x2a343ef87850982) (w 0xb9485150658c06 0x1d345fa855505ba 0x341a834c3010452 0x1e5c383816b16e6))) (q (q (w 0x5ac5814b73968a 0x2f9c2be4b038602 0x3b861f18ee09a0f 0x10f42258a9f1d71) (w 0x41b6070800e8897 0x261a7eacfd518bd 0x139a83dc7070f22 0x3e826a7c4b11a9e)) (q (w 0xd4c1ba472f8e5e 0x1e1479588b6a0ff 0x12c43ec87df1262 0x420602d83789e57) (w 0x204a053c0a705a5 0x41ec3f65087848a 0x26fa83dc64b0fe6 0x26fe27b84f9009a))))))) (q (q (q (q (q (q (w 0x2d5a844c0ff021d 0x11b42e6508b826a 0x423604d809f088e 0x11a423280a30b99) (w 0xfcc846841d083e 0x3092051c4b50bba 0x14d481844658bba 0x32546c68366984b)) (q (w 0x3a42f0844c992b 0x16c02a86849b1b 0x113c1f98442a11b 0x22a47e250998ba6) (w 0x32227e2c54f1262 0xa642264c898d4a 0xd2427142998b96 0x42861f385b10886))) (q (q (w 0x15ac25285d9172d 0xcbc00c8408972f 0x140c23250ab8292 0x12d42838ee288cb) (w 0x2d459584049dc7 0x34d61b08d34a15b 0x178412980e30541 0x26e64dc87aea167)) (q (w 0x356c6a2809b001d 0x42e60738d34a16f 0x42a2507c489141d 0x1b45f350a98912) (w 0x142c6f8873ca177 0x1dc0444df1830a 0x42fe1a08bbea17b 0x25aa632c67118c9)))) (q (q (q (w 0x183c3338deb042a 0x349c85b8c309bd7 0x37aa860c3f3089e 0x39c6b950c38ce2) (w 0x21cc4428bc29ae7 0x431e10a857aa18b 0x26e62a789b90b15 0x405e25a8507202d)) (q (w 0x9e01383a50685 0x2344196851d1319 0xf6c477498d90e6 0x1ccc7cd858b03fa) (w 0xe5c37750c98452 0x189431384991f86 0x1f947518c610c96 0x180c378869b1152))) (q (q (w 0x3dee0598f7aa197 0x81a478c3af11e1 0x3bba103c2c503be 0x8a46c881a30a9a) (w 0xd941e58c42a19b 0xcf403583aa9887 0x433e2d88d4a80d7 0x11fe242837d08fd)) (q (w 0x92c13a82950d1d 0x434610a82a4890b 0x434e2ef818b1552 0x3425a8e290f35) (w 0xa4413a4e2987f6 0x41da148c24b058a 0x12d416b8ae704da 0xfec1fb85c30016))))) (q (q (q (q (w 0x38a427c40a5814a 0x177c05080a50522 0x38c1b240a5896a 0x1e6c27c82a5079a) (w 0x2942e682d1001a 0xa462ef84b50496 0x2b9c162c27102ed 0xa4424280c10136)) (q (w 0x173416982cb05a2 0x92c25a85df014a 0x9e40608176814b 0x7340ac84d503d6) (w 0x29412584b50316 0x135429b90c68523 0x17340e682710cbe 0x28486982a50542))) (q (q (w 0xf34052824b0136 0x12d414884f90f36 0x7ac13c42918bbe 0x434a16bc15909aa) (w 0xa4416b81cd01be 0x29612584b5014a 0xa460ae817715b5 0x2124242c0931055)) (q (w 0x5dc16b4ae7906e 0x38a612584b502b2 0x2a6c573c2a915cd 0x12d42ef818f0f36) (w 0x41de052800f0496 0x12d483b8ae70521 0x3eac1c442918496 0xb442e683f5195a)))) (q (q (q (w 0x13d41b2804b054a 0x2fdc66481cd0496 0x159c2ef8291096a 0x3eae0ae800e95cf) (w 0x29840075077831e 0x41de0c7907721ab 0x12d40528ae709fa 0x4352573c5df0522)) (q (w 0x13e286ac00f02ba 0xa4405284b520ee 0x104426b50778bbe 0xc342e6815905ae) (w 0x434c1528a9f0cbe 0x43540c7879b0096 0xa44052824b096a 0x41dc57390770bbe))) (q (q (w 0x12d405290d48523 0x2f4602f8bd095cf 0x401e2ef8361200d 0xe2417585670a91) (w 0x2f1419f827909aa 0x41de25a800f0056 0x256483b8fab09ad 0x13dc0c58e29039a)) (q (w 0x29412585df09fa 0x12d4148900715ce 0x41343198548a0ef 0xfe40e685cd0316) (w 0xcfc13c838912b2 0x57426b84d502ee 0x92c2ef8e29001e 0x12d48038ae7014a)))))) (q (q (q (q (q (w 0x296148907706b6 0xfec7af80bd1751 0x177c1258361001e 0x14fc186861a8523) (w 0x18ce1c282d10a86 0x18cc573cadf09b1 0xa425d4c6110712 0x56426c4291870a)) (q (w 0x186c31983131382 0xc945d482910712 0x369c2e682d117a2 0x177c00780e307f6) (w 0x13bc1a4824b096a 0x141c3ff835b06c2 0x294281850510b2 0x17341fc83888523))) (q (q (w 0xc4c1868df50a86 0x2f4419284d917ae 0xd2412584b50bbe 0x21640ae835b09de) (w 0x141c28187ff0a0a 0xb6462d4ba9814a 0x221426c851b1eae 0x17a45e887c7064a)) (q (w 0x12d442d8ba910ba 0x21640ae83490496 0x141c28187ff0a0a 0xfe44d547ff814a) (w 0xe2419f8e6690b7 0x5743ff885b10bb 0x92c25a85df0522 0x57442e429186b6)))) (q (q (q (w 0x1934601873a8fff 0xf6c5e88805211a 0x1f1c468837506e2 0x1f3c4e687c51152) (w 0xb64456485d8bda 0xdd439a87170646 0x2174400822900be 0x2b9c0478325004e)) (q (w 0xe2c29f82f90c02 0xe246d385cd1ce6 0x1ffc00780e307f6 0x92c25a85df10b6) (w 0x13bc1a485070a0a 0xa441ad8361014a 0x20060ac8fa4811f 0x1734081861b061a))) (q (q (w 0xfec05e868f1b4e 0x92c25a85df01c6 0xbbc1de8bd68207 0x3c0ae80c304f2) (w 0x13bc12585df0206 0x23c1c28361014a 0x1a3e6c584d88207 0x57456d8b250056)) (q (w 0x12d42ef90b3133a 0x29427785030496 0xa4c22a84468057 0xfe42e6846d17ae) (w 0x92c25a85df0712 0xd6c05284ef0a0a 0xae04781030056 0x9e2047c0c3001d))))) (q (q (q (q (w 0x40bc81f41039322 0x275400e81d70292 0x1b6c4e683231e96 0x17b43e887cf0e2e) (w 0x369c17c822917a2 0x2176125825901c6 0x1ffc0eb8f571065 0x1b1474384570292)) (q (w 0x1c6c39087190dc6 0x162c81f83dd07b6 0x146c3998f4b13aa 0x1b6c44289cd0f66) (w 0x1f1c3e787cd09b2 0x2f442f683250fa2 0x12d426e84b90452 0x3c0ae801104b2))) (q (q (w 0xac3fc883110ba 0x12e41b0835b0522 0x13bc1a485070a0a 0xfbc218402b814a) (w 0x1c6c39086e319e6 0x7481f83dd07b6 0x21f44e68f4b13aa 0x1f443e287cf0db6)) (q (w 0xd241148bd10bda 0x12e43fc88311052 0xac05285070a0a 0xc3448f861a8293) (w 0xa46168824b144a 0x1734148809b011d 0xa841b283871942 0x92c25a8dcd1536)))) (q (q (q (w 0xac2ef80a509de 0x136401383fc811f 0x30c13c82f31b16 0xf3c1c1800f02ba) (w 0x26e02583650786 0xa4613682f30d1d 0x24c2f6903d0ff5 0x12d406f809a87fb)) (q (w 0xac05285030496 0x2f414882788137 0x341b283830686 0x7b404144318016) (w 0x2942778afd03c6 0x3c02380430bbe 0xac04784310186 0x29428184b50496))) (q (q (w 0x1fec5e8883c808f 0x946d2861a83db 0xffc2e682d103da 0x13641928343070a) (w 0xa941a480c3008e 0x52404784310136 0x141c2ef84ef0056 0x92c05285030a0a)) (q (w 0xbbc1de4047896a 0x26c152804704f2 0x92c2ef80a509de 0x92c04d82a515be) (w 0x11e2ef80a509de 0x20bc41d809310b1 0x1414281802b008e 0x12c384402b814a)))))))) (q (q (q (q (q (q (w 0x5740ac83bd054a 0xd0414840478496 0xd941c180df001e 0xc4414e82a50096) (w 0x177c015824b096a 0x282c052850309de 0x92c0238c7c811f 0xac2ef80a509de)) (q (w 0xe9c1c4408f811e 0x26e85f817508d2 0xcec319804709b1 0x38c6f48da71ebe) (w 0x23e42e6809b001e 0x23c1b0835b07e6 0x12d42ef84ef0056 0x186a015c0a50496))) (q (q (w 0xcec210848d0952 0xe22023c47307e6 0x11342398047094e 0xac0718de91ece) (w 0x12d412583f30b9a 0xe9c6c540478bbe 0x5740ba82790c62 0x1974863408fa17e)) (q (w 0x11342808da707a2 0x26e2ef80eb031e 0x11a047c0c9011d 0x26c047800f0182) (w 0x12d42ef83f30b9a 0xac05285030496 0x5641788278808f 0x29640c590d0811f)))) (q (q (q (w 0xac12585df039a 0x92c7b388010137 0x37c25a85df0182 0x7b630b8a068293) (w 0xa4630d83870af5 0x3fba178c24b1001 0x26c30d838512fa 0x12d412585cd0292)) (q (w 0x10c605285050bbe 0xa9422bc15d1fdd 0x10c416582d104f2 0x17340a4802b03da) (w 0x7b62ef84b50496 0x29641658fab04f1 0xbc40f684ed031e 0x17340a4802b014a))) (q (q (w 0x7b62ef84b50496 0x32b41c4848d0841 0x23c52c81cd0aea 0xac0f686110c26) (w 0x177c25a824b0b9a 0x123c2298422811f 0x33c41c441ed9b16 0x32b413684d903da)) (q (w 0x115c13c41ed87ea 0x73456e857503da 0x12d42ef8a590136 0x29428185050496) (w 0x23c0a480470056 0x3dc41748278811f 0x7b604781490496 0x20ea165c5df0aa5))))) (q (q (q (q (w 0x37ca178c7fb1386 0xc34165443182b2 0x10c40f644578af6 0x115a0f6c4b50676) (w 0x26a22bc24b0396 0x63c280845701ca 0x177c0f680c9001e 0x52401580a50a06)) (q (w 0x12d419d84310706 0x115e18690c683db 0x11a61c48b79218d 0x11ce4268d151095) (w 0x704365817b05e1 0x1fec41d880f00be 0x192c3048473000e 0x1ecc4268d151f32))) (q (q (w 0x1f143e686db1152 0x15c442485ed0fa2 0x9f417c8469075a 0x141c12584dd0972) (w 0x153401881ed0a06 0x12d42ef818f0a02 0x29428280470056 0xe22023c24b0596)) (q (w 0x23a0bdc57116f2 0x25f413c854105d6 0x3c064815d02ea 0x92c25a81ed008e) (w 0x11e0a480a50a0a 0x211a047c0eb15a9 0x299a0a4c0a50a06 0x854505417588aa)))) (q (q (q (w 0x58c13c8501054a 0x5d41fe8733026a 0x1b6c114824b0bbe 0x12d406f85e50fa2) (w 0xac05285070a0a 0xff20e0c149008e 0x2b6c09a800f01d6 0x8220f6c24b04ee)) (q (w 0x1364013802305de 0xb2c007815d04f2 0x36442c583d90a36 0xa5414985010a9a) (w 0x92c25a85df03da 0x1ecc11480470056 0x52428185e50f9a 0x7b60e080a50a0e))) (q (q (w 0x13c28084570549 0x67c007805102c6 0x4d40ae8159034a 0x140c12584b50bbe) (w 0x26a027c02b014a 0x9e4104c2e905de 0x7040f6804f05e3 0x92c2f287d10db6)) (q (w 0x5d2027c1490452 0x11c01580a50a0a 0x13b433e86648383 0x26c18686171b4e) (w 0x140c282824b0bbe 0x3464152409b814a 0x26c0c788050a02 0x9e40ae8159001e)))))) (q (q (q (q (q (w 0x92c25a85df0412 0x1fec0e088030056 0x3a405280930a0e 0x1fec2f287c51152) (w 0x2942838093009e 0x82c10b8c14809f 0x9e40728a0b001e 0x58c09a83d90a02)) (q (w 0x1ecc3998f4b219a 0x17943e887cd0db6 0x92c25a85df00be 0x11c3fc82290056) (w 0x70606f80a50a0e 0x1b6c7a5813505e1 0x8a40e085e50fa2 0x11c125804f0ff2))) (q (q (w 0x13e05285070292 0x153417c8d151069 0x58c28082a51b4a 0x17943e886db0e66) (w 0x70611485df1066 0x21845a7845f0c9d 0x162c19181d91d32 0x1404152854d05f2)) (q (w 0xe40b183db07ba 0x3dc3998f4b219a 0x92c2ef827d00be 0x1b6c35987170452) (w 0x22a43e388d10fa2 0x17b43e687b30f8a 0x70612581c10156 0x173421883e71469)))) (q (q (q (w 0x26c2b8865f0712 0xbe468a88051d02 0x63c28082a50a9a 0x1fec3e388d11322) (w 0x1fe440180930bca 0x12d42ef84b90382 0x524023802b0496 0x13c05580a50a0e)) (q (w 0x24c07487fa8137 0x33452241498ff2 0x7062f687d10d66 0x52402f8f050bc9) (w 0x13c055809b019a 0x212402380a50a0e 0x2122027c0a50a0a 0x2d8204dc0a50a0a))) (q (q (w 0x20ec1148f4b05e6 0x70441580ab004a 0x17b43e886db0496 0x1fe401287fa8293) (w 0x141c28180e90292 0x26c0278047014a 0x20ac01288368137 0xac02381750293)) (q (w 0x5d602780a50a0a 0x63c28090c70549 0x52442d87ff001e 0x140c01580470136) (w 0x12d4125804f014a 0x40a0e0c1750bbe 0x63c4ba800f02ba 0x11547f285010316))))) (q (q (q (q (w 0x11c04d81490382 0x13c05285050056 0x5d42ef84b50496 0x140433082a48207) (w 0x12943ff800f031e 0x11c04d814910b6 0x12d4125804f0056 0x40e08181750bbe)) (q (w 0x40c0bac4550889 0x11c027809b0292 0xae05285050056 0x11e3fe8d91108d) (w 0x31ca027ccad09a5 0x12d4656804f1ac6 0xe9466c409b8a0a 0xcb43c140a58752))) (q (q (w 0xeec22c895e8207 0x193432581f70b06 0x22a43e887170646 0x180c53583970f8a) (w 0x1f1c44282e315f2 0x7b612887568383 0x21f43e887070ed1 0xe1425642098f8a)) (q (w 0x398c70242a58706 0x2572178c5332062 0x2af4312892f072e 0x180c31384590c06) (w 0x1f1c44287d10e2e 0xeec2f387c51152 0x32621d4cd15158e 0x27cc13a43fd8a0a)))) (q (q (q (w 0x12ea22bc27b02ba 0x36a445b44698b6a 0x2054143447395e6 0xfac20444ad850a) (w 0x1c8c39486e92082 0x13b6856840a89b3 0xb52277c0f506ed 0x18922a9cfdd07ba)) (q (w 0x756172832303aa 0x382c4d283911c21 0x1f3c4e687c7110a 0x244c20446318bca) (w 0x197607f812e8c67 0xff232fc5071531 0x3245c843fd89ba 0x1a3e3388be08cc3))) (q (w 0x2f5a2c8c5030b21 0xfd450747198bc2 0x133633784cc8e53 0x2d0a3b4c4ab1cd5) (w 0xd6c7eb47838b72 0x1fee1d18d768ff3 0x2e72400c32d113d 0x803838e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,139102516093015),(18,16979255381),(19,14228693133),(21,127008962437301),(35,1657456615542866000),(39,71335183677961896652873934),(41,1139536064345866327),(53,8707854111820878553221),(71,8523364137141049639047),(72,1148557009912398040),(73,8120885333),(74,155037179535383),(75,1531274456545288211),(76,455617247499285302854078414935),(77,41376907172466382389112919395623305348),(78,122055791108238),(81,571997517233665424539738333316),(82,1121523316177870989),(83,9076816015442857910427),(93,3099287203109908037636),(108,1139537711398051893),(109,11437373169107428777991),(125,155037515333659),(129,544994935318478933),(130,9224371956932157210771),(131,999901933895573646),(137,139102986289300),(139,923346238124015764),(143,1004423673317326988),(144,139103724535895),(147,1004417078932144268),(162,14905203422929881440260),(164,16980295892),(186,9150584977888942538902),(187,8560320698774942154901),(188,224857711657009),(189,631423777792034362898995839154),(216,77682819084269485421142197),(224,13909417057456000319541),(226,15237582624166085582910),(234,14020966716627682312237),(243,98967322140813),(246,860288146155643045),(250,13209264929289064030255),(253,1396146124410445839),(255,1387138925356941332),(257,51509349549918677013035279974718914564),(259,12819341489),(260,13909236874982629384199),(263,999903582626308246),(265,105015105650824),(285,1720444884832100399),(292,762659319474357768217977749508),(301,222105577119788),(302,1153060609606721710),(325,1121523315305283753),(327,1080995317645107374),(328,76776087835077566113726638),(331,9113538349759926034565),(332,74357129229051205103542439),(333,855785096552431766),(337,101167217877125),(338,139652943757517),(345,124825391345890242318368777),(349,4686017986907825815607),(350,15238487854838012633143),(351,1031427681043259561),(352,188022797295635),(353,126035017979635242799349786),(354,70126147164364327542497429),(356,9298149904035225960588),(357,1040435979809603719),(359,9371945888629166096526),(361,1108009767241474203),(362,427891448395448396),(363,70126147164347284642439316),(374,16980091054),(376,9335137995816192155860),(379,1148553160883421371),(388,272377941987911969985345806358),(390,140200551833772),(391,17114325164),(396,224851335888900),(403,14021056788619625930829),(405,124830151204862004552196151),(410,12544168821175965876229),(436,589328980125787105439928926342),(438,762659319474213650280250245124),(439,61147003104704681321083656176239247404),(445,9445881522748665733303),(448,224306412503116),(458,222105442885678),(468,38388007003780038093422652),(476,9408979025202163466421),(478,12819292332),(479,68629144009654251201440942259461283910),(480,1860056472676393039),(482,76774685607773198250852488),(484,113811265781896),(491,463918595073040422),(510,1121527164602982526),(531,139103723774005),(533,51512574883901990418802218112551149618),(534,1540282205959020614),(536,8449626711987857039533),(543,1121523314164293758),(546,999917878962077846),(549,42207857218949957066952125215829057702),(555,8449455563656137965702),(558,153940821983252),(559,1531276106215890964),(562,1085494519158989007),(564,1540278905007923207),(567,38387859393793700441432086),(568,38386863039906499495591956),(569,906280312266837836901995102278),(575,191323345494100),(577,93091014622874453569339398),(578,14228070487),(598,767611684168060962188527058950),(601,222108194734179),(603,633902377990552206066352316566),(605,1540278906819895303),(606,102762421355449467036540948),(610,140204713124071),(613,633901773859764859622353707156),(614,9408979025199143248053),(615,8597155632980245651604),(620,102770759220716540277587974),(630,102762089251001896788328454),(631,180325276237845),(637,1071984270166769830),(639,1148554810352246968),(659,162735304548388),(664,13429788191944442880044),(675,7748415323678461416582051009650798),(681,111225344796597990827106352),(684,631424684191034964569100369974),(687,9187518997881305768086),(689,38085258954455229361668140),(700,1148554810352263384),(706,1040435979809628329),(712,9076883578784258318534),(714,3726683702385613021204),(715,77077913330979720920457388),(718,6004321182253595136336352428212229),(731,1544801748974714930),(774,4464575966839457521686),(783,13134644798061365723197),(788,37783433323425291303231529),(791,69520835582720337681768598),(792,572025880273592390),(793,25692699239116721896062996),(795,122059683774614),(802,558508482442772561),(803,71637304308265030409142420),(809,6287861431433450082987026082316294),(810,3121273),(811,9482775003198496850098),(814,122058542899342),(815,1040457422299537541),(816,8560320691626237665413),(820,1153061708313116862),(821,125355601207437),(831,213856219611140),(832,1032519373351505834276999733268),(833,216055242866692),(834,218254266122244),(835,4612100396326377136148),(836,124824616366432827151122451),(837,222652312633348),(838,3318039),(839,1148557009375166637),(840,636377351706831180215142916232),(841,15385147558008749203476),(842,1391671665398423588),(843,3209981195944777252884),(844,1153058408234655928),(845,3547445),(846,1860056471401062438),(847,11678351515),(848,213858904293420),(849,216057927548972),(850,1612345298024325127),(851,1607847196626649136),(852,3350807),(856,3514649),(857,3547417),(858,732948758531360015135107252228),(859,3219739),(860,3318043),(861,3350811),(863,3219749),(864,3252517),(866,3350821),(867,3186983),(869,3252519),(870,1724912745834659862),(871,74659729681894428019957924),(874,3449129),(875,1657394489444892719),(877,3547433),(878,128452426897000134244352014),(879,124826092160020613624643610),(880,217707194990636),(881,213861052039244),(882,222105241501740),(883,224854020571180),(884,216060075294796),(885,558497487125069900),(887,222657145061452),(889,9445818464106941358256),(890,1121523864994226360),(893,1040450825162973383),(894,2548009),(896,3137847),(899,3547447),(900,100615448477828),(901,1878068121400131634),(902,8449568153646822473861),(903,886453927976558133305177079814),(907,3547457),(908,968378385771675814),(910,3252549),(911,3318085),(914,3252551),(915,3285319),(916,137453853434069),(919,1481746407060275241),(920,3481929),(921,162730942472230),(923,1945622115810689074),(924,3219805),(925,217709342736460),(926,72846340961463739788607638),(927,3318097),(928,3318109),(929,3318111),(930,504452641725202508),(932,7707882691215480920226931841933372),(934,38388006967750141495722032),(935,68725651447861),(937,15237506057473788264470),(939,105015844151461),(941,3449175),(943,3800421139085154246694),(946,13134969048988199067689),(948,1148536116372553878),(949,15385039458423552778281),(950,14315123785353289572356),(952,11363685274753373192237),(954,180326685523973),(955,762589200042650530363560067078),(957,68915560935102388437680265),(958,1148557008502956213),(959,4612194980714644938793),(961,9335183037310157815977),(962,3449189),(963,3481957),(966,609136020754357694537386868870),(968,3449191),(969,3481959),(973,8560329705973257527462),(975,33853944789827131569438764),(977,8560329705973257527465),(980,572019281996005463),(985,3481969),(986,572025878461734967),(989,1860053722890649650),(990,1153061709319733421),(991,9076798001593164415059),(992,77380661434362020442521788),(993,544968543817842708),(996,34156213174254881468891177),(997,1148555909729329329),(1001,544968543952085012),(1002,1139531663682142356),(1003,14648255077280829849604),(1005,972895731307806868),(1006,1153060609002799278),(1011,3137845),(1012,959367338091946117),(1018,1026935077941584014),(1019,15385147558008749203492),(1020,70126220951342823417462991),(1021,628946386297930151885222052014),(1023,76473007717344430653874309),(1024,1878056576125411364),(1025,596757225156450586629628092585),(1027,1000371018179327176932072497205),(1029,1540300897656692758),(1030,1603338098971279396),(1031,980559736975407674567556546601),(1032,1540282755446136851),(1033,17531453724441157293981700),(1040,93695846661227923003334678),(1041,139102718173331),(1043,945894393560868001294238335014),(1063,115463853326540416083222550),(1064,115465993148859566883962927),(1066,130881457555906122228359190),(1069,9335160511064878801074),(1073,1540287703718486098),(1074,9076653869361651949718),(1075,846777897163497605),(1076,1720444885033271358),(1077,1540282755446382614),(1078,95118830026900),(1079,114860497212369227316109380),(1080,1720444882952806462),(1081,3416421),(1082,34156213174253781957345348),(1083,1387155418501308469),(1084,1387155418501275701),(1085,9408812373322977894598),(1086,3383639),(1087,3210102802482377187336),(1088,3800452665382459850760),(1089,3383607),(1090,3416445),(1091,572019280922140720),(1092,1071984270166614182),(1093,14093884496544566927422),(1094,940927525705320017646215143444),(1095,1153061708313116883),(1096,2810137),(1097,11437553313092724973609),(1098,37783433323425292444385340),(1099,114358605643911),(1100,117107988676740),(1101,1085481871016575116),(1102,1130524467246309524),(1104,1396149973036736534),(1105,68916889244796382031970452),(1106,131406270963909),(1107,1148555359436914863),(1108,3383679),(1109,3137917),(1110,103366240919692),(1111,38388006967749041380261936),(1112,38388006967749042118557776),(1113,1148557009912430812),(1114,77380587629366377950445736),(1115,1612349146651205702),(1116,11437553349376742924335),(1117,9408884439714383716527),(1118,30527664611779644701933609),(1119,8276169015705756950008345565782094),(1120,1148557009912299708),(1121,9334881263145949929620),(1122,3121461),(1123,4685936917164583174191),(1124,3210012724991399206932),(1125,1148519072331514006),(1126,1603336998386032676),(1127,1148519072331612310),(1128,3416405),(1129,13245334264205454065726),(1130,37783433354955438108090450),(1131,1720444884026638419),(1132,3088693),(1133,1148554809681158351),(1134,17114587340),(1135,1720444884831944759),(1136,127008022798471),(1137,38388006967746290587762729),(1138,2875675),(1139,6936804533563708219540),(1140,3137905),(1141,3023207),(1142,1387190602873348132),(1143,3320765255823988736044),(1144,13209409044479287631951),(1145,1153058408301519029),(1146,103366442524819),(1147,959370087072440467),(1149,2531449),(1150,544965795038658580),(1151,9408695262688423854230),(1152,13135468944695324999685),(1153,1153060609606779061),(1154,9445872497403912134830),(1155,40878649505574645177769134382422311078),(1156,121510666346702),(1157,14832804046),(1158,9076843046387410083975),(1159,3416373),(1160,1153060609002676412),(1162,77078356174462170967818414),(1163,25692699239112873404039188),(1164,14020088505353087189077),(1165,983018085083682111700768989205),(1166,8781695141206178586793),(1168,38387896273771052065546287),(1169,609138438975003871658447847592),(1170,3514709),(1171,990909030103293973),(1172,9445854497302006636713),(1173,8458398706495535794414775813185556),(1174,13208377720165559361615),(1176,3383655),(1177,544994935452770372),(1178,9076626847212990808115),(1179,15384967400829514850324),(1180,38388006967750141026107440),(1181,38387564232372776082063408),(1182,140201625510042),(1183,8560329682882036834439),(1184,7932928714643804045462),(1185,1715904446934171668),(1186,74356280566225577106915463),(1187,1391681012522254396),(1188,96766553817221),(1189,38388006873147058443141158),(1190,1396185707164614694),(1191,633901471333153050184327233708),(1192,2531625),(1193,69292256807205571728195901653097193508),(1194,132505111224456),(1195,6652880441089724580999062288924676),(1196,9076816018191838306482),(1197,1400688211777126460),(1199,33854018585810625662386222),(1200,1139547611097522392),(1201,1333121018596024361),(1202,4686035992510108131383),(1203,1724930340168548422),(1204,3449161),(1205,9445881522749001547998),(1206,38387896201690914952200230),(1207,1657386792527724605),(1208,2140029502323630850052),(1209,76171182117838041390874820),(1210,139100905971886),(1211,623994323909329235074650570885),(1212,1387141674270367780),(1213,1603349094557589540),(1215,2793801),(1216,8560118009301034107013),(1217,16980336855),(1218,9335097462319832735908),(1219,108210298332287599078989862),(1220,1396149973036736550),(1221,13134545706772720951337),(1222,15385147569556373020692),(1223,9076626847213997441172),(1224,12147925126),(1225,9224412492627606724791),(1226,3121495),(1227,3514711),(1228,14020088513050473963580),(1229,14093884496544566927454),(1230,74356280539203979342659716),(1231,10920927384338698674214),(1232,1153058406153371748),(1233,1139511873076895877),(1234,1711437685778645084),(1235,1396185707164639270),(1236,1531278304836354068),(1238,77380587593332082769240233),(1239,1387177410411552821),(1240,1387177408264028180),(1241,14094753694022032130095),(1242,4726373431238916359465472586301590),(1243,1153058409375654104),(1244,38387564223370526038982704),(1245,1153058409375523029),(1246,33854018585804027250196524),(1247,609138438975003871658649239729),(1248,140204578291884),(1250,40878588658345834222172338505426288662),(1251,1121523316177813670),(1252,1711436586065731629),(1253,14020088513050473570349),(1254,3514697),(1255,2582850441485029261320),(1256,945901049773382152848377610295),(1257,1108005919353659542),(1258,180325276237865),(1259,1531279404817883156),(1260,1531279404817883218),(1261,4706086072895540145821421006397460),(1262,140202632241302),(1263,1153061707239112815),(1264,180324605132841),(1265,9408979019702054871152),(1266,14020088513049064480837),(1267,74355948497810652302508182),(1268,824258248953725061),(1269,125358554259621),(1270,1531305793096949828),(1271,846777897297813668),(1272,1333121018595975206),(1274,120958896939156),(1275,1040433780048076967),(1276,6003845798770920023015486570676228),(1277,120958897053836),(1278,1387155418165714980),(1279,11437229051169768382473),(1280,1711498158918287452),(1281,1603340847884836949),(1282,1121496924677243028),(1283,77077544414117043620905126),(1284,940942028867029695485570678852),(1285,12685058222),(1286,15385147558010427047996),(1288,17114554581),(1289,8560320698774472663204),(1290,169876023050248),(1291,3984951637364395507720),(1292,178676478173188),(1293,102770058244436240212721684),(1294,66525822763076),(1295,31133566403654604560826376),(1296,1121499673590669445),(1297,92370050818182),(1298,828761849185280148),(1299,1387155418031472676),(1300,2695449),(1301,1481731012152557588),(1302,1121499673590669476),(1303,990910679572848773),(1304,1121500773102297238),(1305,70126147164368727669645445),(1307,1720444882952634419),(1308,13909417040410885677094),(1309,34156250045217882449068076),(1310,1720444885033271343),(1311,3210116313280722427957),(1312,3481897),(1313,1265559329550417942),(1315,8377269068684285226894576910385174),(1316,187472101801992),(1317,1540314091997552710),(1318,1148555359906676919),(1319,1950105371452784676),(1320,37783101282035264676986933),(1321,9445881522749001547966),(1322,1396220899052937238),(1323,120960574783621),(1325,1396146124611698710),(1326,972894631594008597),(1327,103374594950228148538884118),(1328,8560320698775009263749),(1329,1337602078234935316),(1330,1607853794636169276),(1332,1878069772278399068),(1333,1711436586065690677),(1334,10920927384338228887560),(1335,120960574783635),(1336,13135613059885548470292),(1337,114361021866126),(1338,126035128835757662777286697),(1339,1031445275444158597),(1340,9224480046622218576019),(1341,14295687315),(1342,70126220793698691430146184),(1343,38388006967749042118574128),(1344,633900564823228747904940826758),(1345,1387176309423513620),(1346,1080977172078903432),(1347,1121523316177961144),(1348,76473745654672370307825840),(1349,120960977436820),(1350,14020088513050473963612),(1351,1720444885033271351),(1352,124826276857168573564903465),(1353,37783433354932895502188564),(1354,1031448570488528965),(1355,11363649245956488470569),(1358,846777897162416149),(1359,1144046262788087982),(1360,38387490413869084560539692),(1361,9076820523440800456902),(1362,1130522268155822230),(1363,1612345295675744303),(1364,8781695141208258961583),(1365,11363757328498919055401),(1366,9408979020804318355639),(1367,34156213174254881670037540),(1368,1612356293946564678),(1369,1071957328440713382),(1370,76473450461726243993059496),(1371,1022612829947960112727198457911),(1372,1040432681274720431),(1373,563017031751532604),(1374,572025880273715260),(1375,12544204851622588293140),(1376,544992186069606422),(1377,9408884439714182652111),(1378,4685981931720245878804),(1379,572025880273731646),(1380,968374535333134468),(1381,1148557009375502524),(1382,118209782145156),(1383,1022420481855627428),(1384,1022418282630906004),(1385,8892371100950437871782),(1386,8523224525002509566087),(1387,1612349146651090982),(1388,122058542801046),(1389,8449437547608159715461),(1392,9076626847213997645974),(1393,1612349146651205670),(1394,8523251547150365376687),(1396,828762946816958503),(1397,13577375657532561612848),(1398,9408965512753543889007),(1399,9076626847213796245567),(1400,999900284628361366),(1402,56630687752199),(1403,1080961229026295973),(1404,1711437685778513980),(1405,1148555360443424943),(1407,96768231571591),(1408,1121500773102297223),(1409,4685981958111276490793),(1410,38388006886672702141603886),(1411,1720444885033402430),(1412,9076770979996205498439),(1413,9445881518900375175340),(1414,1130533264211607716),(1415,9335169525961855828156),(1416,9445881518899099713708),(1417,42540427933789595742189732397735125202),(1418,116562259910788),(1419,70126147164344535259332741),(1420,64986552030362043411431559),(1421,1153060608667197628),(1422,950363987329343654),(1423,1720444882952609847),(1424,93698687811147172499873813),(1425,1153061709319880919),(1427,1121527164602982598),(1428,15385147566807594008612),(1429,3136320334185749331972),(1430,7221379674953011468425913254453316),(1431,1148550411634647175),(1432,1022421581367271574),(1433,1032498819066746063026261762116),(1434,31131979875570177766735876),(1435,102266125279367),(1436,1657456062096048176),(1437,218256749289476),(1438,13208364209366475661353),(1439,1139540462862303411),(1440,7464558159130790783854954010214448),(1442,13208364209366676987945),(1443,140199880671404),(1444,8377269068686499480202566817071126),(1445,3320796782122099712006),(1446,14429888659),(1447,37480722248671019093557292),(1448,1040432131183337622),(1449,170428463505427),(1450,544961945942671368),(1451,544961945942654984),(1452,1153061709319692478),(1453,9445881522747390746814),(1454,633901769136772302178475221033),(1455,1396161518378606614),(1457,140754468642868),(1458,140754468642997),(1459,13208332681418425950249),(1460,990910679573217461),(1461,1139529467276443829),(1462,9445881522749269713084),(1463,8117540287063797440645),(1464,13208440776058035019846),(1465,38387453520386983515840553),(1466,9076798002144061571095),(1467,1477236208819634217),(1469,96768634241160),(1470,11611218055),(1471,13134644792563942072388),(1472,14020097521898996146236),(1473,8412706206641659805877),(1474,1711436584052031547),(1475,6247229771624791122842045827399686),(1476,9408965508355497582782),(1477,1720444884831576111),(1478,9150431836806961201300),(1479,1531274456545656855),(1481,14094708658021262041135),(1482,732949363068065805943653335046),(1483,1148557009375387855),(1484,1153061709319749815),(1485,9408979020803647135934),(1487,13909417045359224873001),(1488,1878069770868924493),(1489,208915598639163),(1490,14021128846212858519629),(1491,8458074317541182559773321685663790),(1493,8855482116403384426702),(1494,828761848916811924),(1495,1612345298024915023),(1496,1153061709319692471),(1497,1396220891536703526),(1498,999917878962077875),(1499,77380587498732848476881044),(1500,210015244501051),(1501,13134536697925876686916),(1502,1612345298225651719),(1503,990910129817288852),(1504,178671847522308),(1505,114861087508179586625601596),(1506,108312969494662),(1507,107599010086635118155767844),(1508,1333091880732508167),(1509,1333088032240345093),(1510,77078319285482021289967806),(1511,1333121018260430853),(1512,66525151658025),(1513,990910129817288885),(1514,115461676867485035196833886),(1516,972895727079120967),(1517,1878056575655616589),(1518,1720444884026376251),(1519,4464607518426269147177),(1521,1148557009375387829),(1522,72845935074564917356265607),(1523,132505044123788),(1524,132506655056079),(1525,9408979013656687059092),(1526,1603336999258103813),(1527,9335137972173134995620),(1528,1040457421158785193),(1529,222105241526313),(1530,38388006967745190941876272),(1531,8892375605650314944687),(1532,1148557009375109293),(1533,4648863265240792809516),(1534,9408947493957323702462),(1535,9076798001594171441302),(1536,8782892482311230442413473466187784),(1537,1531276106215891012),(1538,1139540462862188716),(1539,4058747605463849050150),(1540,1477236207812411397),(1541,1333122118241820708),(1542,13208332683068297371689),(1543,886432171481282684980134993958),(1544,999917878961037335),(1545,9445881522749001294014),(1546,114361021612165),(1547,8412688192243149996164),(1548,1026939476591943827),(1549,1085489020526493832),(1550,1387141674538803220),(1551,9076883578782177681577),(1552,9076798001593164415123),(1553,180333263233032),(1554,1085494519158907076),(1555,121510666289349),(1556,8043753310768959438996),(1557,2941239),(1558,77380661402831873436524725),(1559,187471430713385),(1560,1121517267924459668),(1561,9408961006405808742613),(1562,1396198906136027189),(1563,1860118046267129918),(1564,1139547611097309365),(1565,1148536114828992690),(1566,1148557009912430780),(1567,9187437916045448609925),(1568,1032519071120181582840877195332),(1569,77078245480472634096861318),(1570,1130504673687797908),(1571,14462706768234515324934),(1572,9076798001593969074199),(1573,31133566489221897969254408),(1574,68915708509054978114142356),(1575,4685743240939995267094),(1576,609136625549358428175966994566),(1577,1860091657988292718),(1578,633902378359595187678180262094),(1579,633902378470248625024578281678),(1580,1148557009912176828),(1582,1144052860663341242),(1583,8523395679932774531204),(1584,1720444885033402462),(1585,120960037912724),(1586,1148557009375371469),(1587,132505111224460),(1588,9445881521099734106287),(1589,1148557009711145135),(1590,828761849185288340),(1591,959367887847833774),(1592,96766419599495),(1593,1121523316177797284),(1594,1148554810352271576),(1595,1130507972356915350),(1596,1144046262788169902),(1597,15053002578593220976646),(1599,1603350193599430733),(1600,122112871430319654238846982),(1601,99143944944950097314693188),(1602,13208377720165357772847),(1603,1396172513025081391),(1604,108210298300759652438523911),(1605,6287802010311564371225781291073540),(1606,13209345994085242626116),(1607,7261414632850921361004237825884236),(1608,71335183677961896854233301),(1609,9187586560124268249257),(1610,631423777459952433327488295118),(1611,563016480049487932),(1613,9408961004756541432034),(1614,131407076188294),(1615,633902378359595183829352505478),(1617,68625127698899583332016240310006505542),(1618,13134644792563807584292),(1619,9445881522748464226476),(1620,76776087826073665461354680),(1621,9445872513900143747292),(1622,1031444175731146949),(1623,1477236208819552264),(1624,8892375604549394137252),(1625,1603411766250586180),(1626,131404995559591),(1627,1139540463332327612),(1628,74357424381469331744276614),(1629,9187514495383337353363),(1630,1612350795918622799),(1631,14093884491596093440062),(1632,68915560935102388437680260),(1633,114361021866120),(1634,9335178527112722612397),(1635,990912328840544404),(1636,8892375604550803300525),(1637,1153058409375654072),(1638,1148554810352263352),(1639,1153058409979633848),(1640,5132066196709777689115737393373368),(1641,1085497268072390820),(1642,9445854497302611009720),(1643,1477237308465381417),(1644,1121526065091354820),(1645,96218475757704),(1646,6715371539386292306054),(1647,9076770979996407218326),(1648,9187519006128649724039),(1649,1607818055877165076),(1650,132503634845868),(1651,4612240023311276949550),(1652,131406002446487),(1653,732916120596930428262515286052),(1654,1657421977235603564),(1655,4990064567963310287404147288637574),(1657,224855966539780),(1658,103366625970308452287348740),(1659,30528513261094473547677716),(1660,33249260510085932839911446),(1661,1724940787072729168),(1662,76775681840047266204926088),(1663,1148557009912316094),(1664,122058073014422),(1665,1035925232349929606),(1666,38387564200843730399445000),(1667,76775681952659247189049484),(1668,11806479219254102499369),(1669,1031425481885761669),(1670,7969961830873688367239),(1671,224853684822022),(1672,1603340847884836900),(1673,572024231006421054),(1674,572025880273862718),(1675,1540278906820018231),(1677,1950163647850799157),(1678,544969643463712806),(1679,596757223680575940098652422277),(1680,9224493560170953719986),(1681,1387141674270367764),(1682,563012082606710825),(1683,990910679573217413),(1684,544986138151632964),(1685,139102516609205),(1686,1121523316176773159),(1687,1153061708514443439),(1688,4612231016111485501508),(1689,9445881521099398504670),(1690,8523368657784918950023),(1691,616566985794377865346520776836),(1692,9335178527112722571438),(1693,1153061708514320574),(1694,1139548160517644476),(1695,1855529781224308756),(1696,1391667816772050980),(1697,9076770979996205965462),(1698,1121518367436087446),(1699,102763269865144461029916692),(1700,972894631594926228),(1701,30528992813381748808515604),(1702,314473646385444449263001780294),(1703,3800484181234002763814),(1704,1153058409979633880),(1705,1720444884832075831),(1706,1153058409308528856),(1707,9076798002144061571207),(1708,999917878962151559),(1709,1121518367436087431),(1710,9076838537839242788999),(1711,9335137996365948010660),(1712,9076770979996205637767),(1714,3210102802482377187369),(1715,1396185707164614678),(1716,1396185707164639254),(1717,9408970018003512787175),(1718,1477288986585784361),(1719,4990064567963310287404147288637573),(1720,1616862088905768998),(1721,9076798001593970188423),(1722,1153060607593439420),(1724,1130525566757953671),(1725,990910679572709523),(1726,77380144857966262831538351),(1727,138554573168781),(1728,96768768442504),(1729,1441221703773904944),(1730,1400686560898859058),(1731,56630687752233),(1732,1396185709312139317),(1733,1135039063399170237),(1734,999917328870719671),(1735,37783101318059662709833774),(1736,1657386792661942313),(1737,1711436585126035509),(1738,636377653938286083874718392489),(1739,65592084914379326806704292),(1740,132504909906056),(1741,122060489080982),(1742,1148557009375387823),(1743,1062977070777794597),(1744,9076798003793396162710),(1745,93091974038219369216114694),(1746,1148518522240155798),(1747,7932955736241568268438),(1749,1148557009912266936),(1750,8818399452329718177942),(1751,1337603177880895510),(1752,9335174032860353724600),(1753,9408961009155191931064),(1754,126457663250599),(1755,8523224525002509721750),(1756,1139547611097522360),(1757,1139548160517439581),(1758,30829748465705265861550086),(1759,1387141674136125463),(1760,70126147164367078200475797),(1761,14315123807345938309124),(1762,140203907260593),(1763,1144046262788145329),(1764,16979533911),(1765,563016477431971876),(1766,8523251547150365376678),(1767,1531279404347858985),(1768,71939646596776409689276550),(1769,1837528577726980174),(1770,9408924972660920205478),(1771,4612194980716792684626),(1772,887308094182588581),(1773,1002834799664626950784156082197),(1774,4685743240939995267092),(1775,4464566959640202780692),(1776,609136625549358428175966994583),(1777,1040457421293019305),(1778,114860054490519156277485638),(1779,1035927981732978822),(1781,9445881522749001416924),(1782,2793783),(1783,16643711061),(1784,8892371075658583031941),(1787,9076599816267095859263),(1788,131957436235919),(1789,14093884491596093415511),(1790,1603336999258464292),(1791,3800484194429417340950),(1792,1337629569381580838),(1793,527425932572892044605072023612),(1794,1139543212379906212),(1795,950360688592978068),(1796,8449563661043385147557),(1797,180326148710470),(1798,136351858475049),(1799,490943492714561614),(1801,125358017388679),(1802,233649442463782),(1803,841837009372591736231748550732),(1804,1400689311288770615),(1805,1657386792527716400),(1806,9261373532570748764310),(1807,631423777755100336306609701014),(1808,9261373532570816012438),(1809,14094316844858177626215),(1810,11363433067675876753413),(1811,1531279404348096565),(1813,846771848037433477),(1814,1477225213166403592),(1815,1148554810352263394),(1816,1121523865061089449),(1817,77077581330138582339649705),(1818,970653193461077826065112825862),(1819,75264340174670879870623957),(1820,1153060609606721724),(1821,14093884495994609393686),(1822,38388006967745190941876265),(1823,13577362146732807004208),(1824,1261055728110870548),(1825,7707850503865366739109016880250917),(1826,972894631593811989),(1827,5192925804921273141655914981753006),(1828,9335174030110769184956),(1829,13245334269153927553118),(1830,504452641725202501),(1831,1612420065151197254),(1832,11474338740137988890665),(1833,11363649242107861958661),(1834,3394583760616229994504),(1835,15385071001762416369684),(1836,1333122117302255623),(1837,1153058409375260841),(1838,140754468692149),(1839,1153060606586691772),(1840,38387933023129165116063788),(1842,188023401275411),(1844,1612349146651181143),(1846,1612349146651205719),(1847,139103120875733),(1848,1261055728110698504),(1850,1787975784867209222),(1851,15237582624166085640230),(1852,567505785891438668),(1853,1540287703248683030),(1854,13134590742771008118852),(1855,1603343596529541197),(1856,1148538315932745878),(1857,1396163716931960851),(1858,15385147574503101579341),(1860,12080291861),(1861,14315123789751604518916),(1862,111225861386506744732426277),(1863,9408884439712303276198),(1864,1531274456545263635),(1865,940942028867029695485570416676),(1866,7010555477762455486575),(1867,115461677083684206663426110),(1869,1657386790648406055),(1870,5192928280801130306443336580513926),(1871,77380587552798587014054061),(1872,126457864577158),(1873,1720444884026613847),(1874,115457101791187840623108118),(1875,38386900045993434027507756),(1876,209461126332464),(1877,1022438075987951764),(1878,9335174030110970544343),(1879,1121522215793647785),(1880,9335174030109896794296),(1881,1139547611097129129),(1882,30829305680793252013326340),(1883,1720444884026351671),(1884,71939646596753318401589398),(1885,8560329707621518287023),(1886,1715930838569099349),(1887,954871434710155396),(1888,17531416839961858464342022),(1889,1148557009912447198),(1890,626473226597592430477972045996),(1891,1148554808674156668),(1892,124833028351988749761298454),(1893,1148536114761842854),(1894,11363649242107862130708),(1895,8560118009301034123397),(1896,1153060608667254963),(1897,130306893258900),(1898,114852565035843692616187925),(1899,418884249006489676),(1900,4686036006804967055413),(1901,13909417055807471452239),(1902,1540282755446358095),(1903,1540300897388216399),(1904,9445872508951737245872),(1905,1040457422433755271),(1906,122060220588204),(1907,9408965508355497320620),(1908,3320796782121629925382),(1909,1396163717401862197),(1910,71335183677961896250147013),(1911,9076870067985174806567),(1912,139103053717710),(1913,1148550411634647206),(1914,10920927384338698674184),(1915,9076870068535266394247),(1916,1112492474403037317),(1917,11437445230550093045801),(1918,14093884498193834369086),(1919,1062975421307985957),(1920,1261054628464869384),(1921,36573769570976976991485972),(1923,52894267924096489921495044),(1924,33249260460539738191224854),(1925,10920936392637465042952),(1926,1616848897383784530),(1927,1477237308465479748),(1928,9445881521099197178046),(1929,77380587570814084632207510),(1930,1860038328989442086),(1931,66523675041830),(1932,13577366650333441073200),(1933,71335183677961894102401192),(1934,14020088513048997437500),(1935,819750800968704151),(1936,1387164214124494893),(1937,4686017981958345646118),(1938,103374594950228149008785430),(1939,1697904892972613687),(1940,9408979025202364735701),(1941,14056914439506230026321),(1942,102762089250996398223433765),(1943,14093884496544566927407),(1944,222656809050118),(1945,10773132750418941878293),(1946,1603336999258267693),(1947,224854221955118),(1948,628947897750361596845895565510),(1949,31131795439656287464644612),(1950,1121514519010779269),(1951,13134545706773861802025),(1952,161082346160172),(1953,1711436585126027349),(1954,1261054628465025046),(1955,8191322751510926254246),(1956,1873531533537984534),(1957,162730942472228),(1958,544992185599803414),(1959,103365704106132),(1960,3726634162789846163476),(1961,33249260523574189116170278),(1962,4612231004563861577748),(1963,1711437685778645052),(1964,3984951637365536497717),(1965,1697926335664152631),(1966,1540298698364862486),(1968,13245334270803194994789),(1969,113949818819361076144414740),(1970,34156176249234388490338350),(1972,202865264607273),(1973,4686036006804967432262),(1974,1657386792527700016),(1975,11363649245956354228265),(1977,126457663250575),(1978,1531279404348096532),(1979,115465993148861216151167024),(1980,2140070035821533782020),(1981,216057591799814),(1982,1387177408666705956),(1983,1396149973305188390),(1984,1878056575655444533),(1985,1531292598890307652),(1986,1531292599561445461),(1987,1540300898462031959),(1988,33853944789819433645621292),(1989,2140043011473245519876),(1990,1333121018059104264),(1991,56498842760727785817230286494986960937),(1992,1261054626384470024),(1993,576945348160505232766885339284),(1994,13134536697925339521029),(1995,13208332683068834127879),(1996,210015244632123),(1997,180325276221481),(1998,10920756244804012417032),(1999,11437445226701668032534),(2000,1657386792527724585),(2001,1441214007326769193),(2003,1711436585126060123),(2004,1711436585125765173),(2006,9076653868811761819798),(2007,27203708975711765798461486),(2008,9187564042126802657476),(2009,14093884498193834369118),(2010,1441214007326769197),(2011,1441220607819104301),(2012,1333127614860410916),(2013,30829748429675369062522886),(2014,13909408048608216727629),(2015,4686036011203685048382),(2016,77078319276470424458477758),(2017,222109872152620),(2018,15237582624166085443646),(2019,115465624213973144219205694),(2020,153933104447495),(2021,14020088508101865996339),(2022,37783101291044111051563044),(2023,1612356293946564646),(2024,1121514519011033236),(2025,792375319181330021054232731685),(2026,1040453574210543748),(2028,1261055727171174407),(2029,122055858176063),(2030,1657386791655301168),(2031,15237452008780970213426),(2032,123625283092460846325055492),(2033,563016480049553468),(2034,1076479072627450006),(2035,51509674068472335439780079177509781508),(2036,14093884498192559104071),(2037,115465033918169381509677135),(2038,4685936921012873895977),(2039,100615448576132),(2040,191323345494095),(2041,31133566403653505653219348),(2042,1711436586065633325),(2043,12544240884268099321933),(2044,1878056575655624724),(2045,8560329707622524969126),(2046,208915598770235),(2047,1477228511097069575),(2048,945862663279975253389777682526),(2049,1711436585125773371),(2050,7748766889280406320438368174661726),(2051,8560329705974398378119),(2052,1333091880732368901),(2053,99136049684438955783127048),(2054,563016477566214180),(2055,1657386792527716423),(2056,1387137825308483604),(2057,162730741145636),(2058,10920963408737201324040),(2059,1139537714687090857),(2060,891803995751907463),(2061,1720444882952626235),(2062,1148550411634647238),(2063,139100570427539),(2064,3763586205431351590988),(2065,9408695262138332397718),(2066,1783487578738401321),(2067,1783494178157273166),(2068,1711436585126035507),(2069,12282159236),(2070,13208364209364596613161),(2072,1085497268072390852),(2073,10920963410386737242150),(2074,180326282944580),(2075,15237573608719084118071),(2076,10773389486384832880644),(2077,855785096552431751),(2079,11953940565911451246596),(2080,224855832305670),(2081,572025880273346599),(2082,28715308981103267223625772),(2083,8449613206687674122437),(2084,986407079945846932),(2085,9445881518900173889758),(2086,74357830281905344559308966),(2087,1085493419445690537),(2088,15680304481935450497072),(2089,13577312605486631723077),(2090,1860056473280430135),(2091,990910679572979859),(2092,882795696851320965),(2093,810742502202318983),(2094,1387137825576951828),(2095,14093884496544566591535),(2096,999899734134145166),(2097,4990047236500344315688310736748678),(2098,314474553079800151935713714244),(2099,26297272892443271704682516),(2100,2576175538829464554207687490256937),(2101,1153060608197492910),(2102,118207634522244),(2103,9408961000907847622825),(2104,623994323909329235074583462020),(2105,14056991010046415265854),(2106,70126147164364328347664516),(2108,77078356174462170833584300),(2109,38387896273771049448300582),(2110,8560329682881969725604),(2111,1477237307189821447),(2112,180325276221445),(2113,99517816225964),(2114,609139345669368582630597296297),(2115,16624611785777595736539140),(2116,103366643581068),(2117,743160462191173640),(2118,26642366473),(2119,2250741493062791380996),(2120,13208440776058035019863),(2121,1153061709319602359),(2122,631424986976148929156377723030),(2123,111225824493011449615581232),(2124,1121518367436087494),(2125,75264155684703895750516887),(2126,126033652911562739270451205),(2127,636378257774015576790543966358),(2128,886439425257565840973453123667),(2129,37782363340203724858834988),(2130,5132024103121443089840328007811204),(2131,1153060609606852813),(2132,120410818642060),(2133,841887481988622120654861598757),(2135,5132024103121443089840328007811207),(2136,162738928484393),(2137,968375087236694163),(2138,1333122117772058631),(2139,9187478466036428349572),(2140,1040450275608510599),(2141,132505044123821),(2142,114361021595783),(2143,8449599695888791535749),(2144,1121518367771648213),(2145,9408979023553701331164),(2146,15385147566807593812028),(2147,1144046262788145343),(2148,500950148459321649542967305498762288660521),(2149,93394205601235258371964972),(2151,30528439411059537521967124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241a402c0c71145 0x17c15948158bbe 0x20a605b892a8567 0x364c3fb851b1b3d) (w 0xb8c44283250806 0xb240f28118905f 0x3b4c16441e583ce 0x814491483b9afe)) (q (w 0x13e241ec5a309f2 0x21662eb866914aa 0x41d2385d0210e15 0x217625a8bf102a6) (w 0x1d8c6c7847d1349 0x116431348618dc6 0x14f41d5489f8c0a 0x38c3c648a380ea))) (q (q (w 0x2a323c6c5e1001a 0xadc14248f98c06 0x361c42242b98572 0x31cc489c837120f) (w 0x5741a080c91fa2 0xe241af8590923f 0x16462e884b51f62 0x35ea495c30120f5)) (q (w 0x2c5441e492f817e 0x12d42ee815d02a6 0x20f6281903119a6 0x3bac21783b52089) (w 0x35c441887d1a2e 0x25f62b98b4692bb 0x3da4d5c2ad0515 0x204a4e1c059016a)))) (q (q (q (w 0x9142d7827f03aa 0x1c416427f848e 0x178440f49f3804a 0x283e22f82d4903f) (w 0x3fa251ac2d91221 0x9fc1444a45876a 0x318213fc301050a 0x7321d8c3b30762)) (q (w 0xece2e48251209e 0x13a252ac2ed1a79 0xdd2274c1f90402 0x41fa52cc377207e) (w 0x323439d8b2b211a 0x3c22533c3eb07da 0x213a184c3010612 0x1e5c3c987070fde))) (q (q (w 0x1cbc5bb484f8602 0x13e42a68d528e5f 0x1b4c4398dfc951b 0x9144098f8d0272) (w 0x4e614282890b66 0x8a45e78f8d1025 0x2a6e2a78b729533 0xa2226cc4d906b1)) (q (w 0xa1a37ec7330dfa 0x22447a24add9ca2 0x335a448c3e91cf6 0x3ba2515c3e91456) (w 0x293a56fc4970932 0x373c2ca87550b66 0x29c22cac0b7027a 0x2b52527c8d110e6))))) (q (q (q (q (w 0x2f0452c4a7181ca 0x2bce1b28f3895cf 0x3f4a57eccf7122d 0x314258ac7070e2e) (w 0x2c962e385bd0a0a 0x3d0240ac1851029 0x282a5a1c36d05c2 0x248384b619572)) (q (w 0x12d479c8c510706 0x1854251866696e7 0x2e4609d831896f3 0xb225cec2a90bf9) (w 0x336426a8027029e 0x82241dc4b51076 0xfb477440338066 0x826205840707d6))) (q (q (w 0x2f4a4a0c24b1281 0xe5c5954ba98922 0x280c196840b1eea 0x1ba43f18f429783) (w 0xd647ba8723124a 0xf6c01c84e11656 0x3dc5e789e107ba 0x1ebc2c787330b16)) (q (w 0x8a435686d30e5a 0x17c196898d0a3a 0x11e423d874486b3 0xc9c80190c88e47) (w 0x1ebc4e6832d0a3a 0x3e143c387e110e6 0x1cca5ebc789124a 0x19125f0cbf31026)))) (q (q (q (w 0x410463d4c5b87d6 0x2f863458be098f7 0x1ba48468e2d06ed 0x15862b087a50f4e) (w 0xb7417e8ea92005 0xb7485184048f4b 0x13043c48bd7124a 0x7f42808b2b095e)) (q (w 0x58c1a4803d0a9a 0x1ccc7c689e11e32 0x1b4c39687af179e 0x1e2602f82290a3a) (w 0x14741ee86a718fd 0x14a423d88d48d4f 0x12bc77781a08f4f 0x3c9246acbed027e))) (q (q (w 0x108a5ebc88310fa 0x308c6394c7d867a 0x3d2c0b18135138e 0x17c4b486d50346) (w 0x32661a48f389847 0x3392650c7f31aa5 0x8dc85d4ce5846e 0x327e2f88c9e99e3)) (q (w 0x33de1f990b7182d 0x276248ccebd1231 0x11141f38349185e 0x143c63a4c2f888e) (w 0x358e2a68c609a33 0x9f42ac843d1bc5 0x14b47a145598c86 0x226a6bbc7a10702)))))) (q (q (q (q (q (w 0x3e3c5bb489b80da 0x302602e8c089af7 0x302402e834911a9 0x7344e0899280bb) (w 0x113427a866c91ab 0x3026307867c89eb 0x42526cfc02703dd 0x35da6d4c3150952)) (q (w 0x31242734d778dce 0x16d41f385b1050e 0x37a617f86a09b9f 0x5e00b801d16ad) (w 0xa223dfc3490f7d 0xc040b58b9f1822 0x3f22608c7d10e0e 0x25bc3124df381a6))) (q (q (w 0x3dca4b7c3dd0a46 0xe4c4f24df5879e 0x203e342880e93cb 0x384625a85031991) (w 0x38a62eb86150ccd 0x182c12283050585 0x11a623480da9c5b 0x37065678dc104f5)) (q (w 0x2a2a47dc8fb10f1 0x4d40f74a8b8912 0xeec2c1879e9ca3 0x21a4325832314d6) (w 0x1a6c45487130fca 0x25e23cfc6f1121e 0xeaa731c69b162a 0x3a733c3e30a72)))) (q (q (q (w 0x91c8434e6b9a6a 0x226606288989ce7 0xff256ec16b15b9 0x25c59a43fd8aca) (w 0x2b7611f8adc812f 0x194c0ff80f10341 0x34c38386db0d36 0x18343e88305019e)) (q (w 0x18360b585eb1a3a 0x15740b781f50db9 0x1b72329c30703f6 0x7ec2ae816f1726) (w 0x1d9421141fb860e 0x3f9a36ec4770c42 0x127c6d04765847e 0x1c1c5af4e878bb2))) (q (q (w 0x4b41e9812896bf 0x3a66851840687a7 0xa6a32ac6551ead 0x99a754c041007e) (w 0xb9c7ab8ebd83b2 0x19407283d29da7 0x2f9c0458c150216 0x20da085c3e100fa)) (q (w 0x27cc41c43d3890a 0x3ba66e4883693e7 0x234445488d7080d 0x235e2f487c70f8a) (w 0x31cc26a833b0a91 0x57c777c505096a 0xd846f08d349e0b 0x95e12b885a9e13))))) (q (q (q (q (w 0x405c3c182f11955 0xbc617888b48f07 0x3c6a792c9bf0b4d 0x15241a184d502ba) (w 0x6341b2838312e6 0x248c27c84f7038e 0x25fc2054f41896a 0x3d7e16d887692ff)) (q (w 0x2fdc15583b31029 0x186a1d9c4b50a0a 0xe9c66c446d88da 0x12d451989770682) (w 0x29e400783a78a0a 0x157a40ac4b50ba2 0x26c1c44f67a136 0x29e4148861511b6))) (q (q (w 0x7240e384b50ba2 0x38a204dc02b1e0a 0xc5446584a30be6 0x38a62a48f1a94f3) (w 0x10d414f85f30ccd 0x270418685cb086e 0x12d42e888bb11aa 0xf1c1f244358a0a)) (q (w 0x3c1645d88d4886f 0x378c7b385590895 0x12d415581851d5e 0x2ad4724444b8a0a) (w 0x34822acc02b1d66 0x401c5e2825307f6 0x3aba55ac505096a 0x128c6cd43b38766)))) (q (q (q (w 0xe0c0048af2978b 0x31cc4b981e902be 0x141425a85d119b2 0x29ac61187de95e7) (w 0x211c42586030452 0x146c404884d0ffa 0x21a6cdc02b19b2 0x3aec55482171756)) (q (w 0x18441fc8993039a 0x79c25a853f0712 0x33640f4815f0042 0xd6c2828c730056) (w 0x172c2208da68c23 0x22ec46a830d087e 0x12d43088d9b0c86 0x336463981e90a0a))) (q (q (w 0x196414a8444887f 0x13f421a8d55150e 0x12d428285d109ee 0x31e41ea8086886b) (w 0x62c57b84351e72 0x8421f84fd09ee 0x31cc0f381e902be 0xac25a85d119b2)) (q (w 0xcfc1c440878a0a 0x8a402f89ce886b 0x58c1a487fd108e 0x12d42e884f909ee) (w 0x10fe04383250a0a 0xb8c1f58645008d 0x234449b84090816 0x184642380b70e5a))))))) (q (q (q (q (q (q (w 0x102420582e318b5 0x1ccc36988d1126e 0xdd41a484fd02c6 0x308c3d886111f36) (w 0x20ac11480b700be 0x174422787fd108e 0x2a7a308c505096a 0x2ad40e38aa50ca2)) (q (w 0x141425a84d51e36 0xe22328cd550056 0x19441d189cf93a6 0x10fc2a686111fca) (w 0x1744043832501d2 0x21e40d802b1012 0x10fe41b81210cf1 0x29aa308c02b1aaa))) (q (q (w 0x98c28d86518b5e 0x4d434d87e309aa 0x10243198755124a 0x18ce17180b707d2) (w 0x18cc4158bc51959 0x236c32d884b106e 0x141425a86110122 0x18466aa802b1012)) (q (w 0x184414a8ce9138d 0x3c145794611950e 0x25cc1d3838507fe 0x57c0058505096a) (w 0x31cc0158cd903d2 0x2a960908836874f 0x20541ff800b20e1 0x38a40e4861b0b9a)))) (q (q (q (w 0xa341b28383070e 0x13e427b8c9b031e 0x2a941d383250c22 0x141425a85d1150e) (w 0x72430d43a78056 0xe1c2068e291a42 0x17445408af30706 0xa342288505096a)) (q (w 0x12e426e86791342 0x63c27b802b074e 0x12d42e8850509f2 0x38a41d18af287ff) (w 0x12d454f81c71e36 0x10342e646118a0a 0x72431982911056 0xe0c4b98e29064a))) (q (q (w 0x13f479c818b051a 0xffc33c89a10c22 0x12d425c85d109ba 0x202442583a70a0a) (w 0x26c007418b8056 0x18cc415833b12ee 0x202428284b5064a 0x162a04dc84b0056)) (q (w 0x336428d8c230f62 0x8a42a68ce10136 0xd92146c8470ffa 0x31cc0f4815f0012) (w 0x7a646d802b19b2 0x11440258a791959 0xa3465a81e90136 0x62c64d88db074e))))) (q (q (q (q (w 0x206c0438505096a 0x21c5528087106e 0x1562043c81b0056 0x14cc4b088b51922) (w 0x26e28284b50cea 0x62e25a81e509a9 0xb4c0c780a9001d 0x2fdc0e6873d04a2)) (q (w 0x2a429b818a8153 0x104c20683412056 0x26c25a85d1082e 0xb22054c02b0a0a) (w 0x79c01480211836 0x33646398d370a6e 0x26c25a802b0152 0x1a6c74482668153))) (q (q (w 0xb8c3018a6b0fca 0x4d4404884d1056 0xac66c8c730a36 0x26c42584b51c5e) (w 0x119c690418b8152 0x18cc41b41e58c32 0x2a425a882b0a0a 0x26c425818b064a)) (q (w 0xb220f3c02b1012 0x7a626a81770a6e 0xb40ee8a231d7d 0x401c01381e91bb2) (w 0x20ac3a7847703ce 0x202428280a90316 0x26c42584b50056 0x2b342368c5e8153)))) (q (q (q (w 0x134c26a802d156a 0x38bc28281c90a6e 0x25641c4418b896a 0x3c6c0e6853504a2) (w 0xac2e884650316 0x26c25a850517ee 0x11ac680418b8152 0x29a0f3c6191326)) (q (w 0x41c099800f1466 0x79c1c483cb079e 0x13e427b82cb052a 0xef429a859304a2) (w 0x12d45fb8f1b039a 0x432c47641078056 0x13e41fa854d083a 0x63c670835f0712))) (q (q (w 0x20ac19d892f001e 0xc9409a802d0c66 0x73c29b84d309aa 0x355454385d1020e) (w 0x38bc426818b106e 0x26c42582e3096a 0x2a401588090a0a 0x8f420785cc820f)) (q (w 0x4d431982611056 0x317426984d5064a 0x1f9434d81c90a6e 0xb8c426847715f2) (w 0x42c1c441e79096 0x14d42cd825103ca 0x79c78d81cd077a 0x35540c58837020e)))))) (q (q (q (q (q (w 0x38bc5fb809b0152 0x141425a85d1010e 0x21e40d802b1012 0x206c04383b30895) (w 0x1e8c21e8f66810f 0x196c14e809b8b92 0x61415585d1213e 0x2a62868e5b1c62)) (q (w 0x174414e809b0535 0x143471881850556 0xf440c28f468137 0x26c10a8a9f218e) (w 0x3b12083c2ab0152 0x230c139841503ba 0x81c2288679087e 0xe0c7188e5b0556))) (q (q (w 0x1e8c2e485c1218e 0x2a404d8215153e 0x41e083850d010e 0x3b3c0de803f0e11) (w 0x17246db8185020e 0x26c10a8a9f0f46 0xfe155850d0152 0x267400f8a25087d)) (q (w 0x396c06f8a7d077a 0xaac718809b087a 0x222418a85d10a1a 0x26c01f891d1d72) (w 0xfe28682ab030a 0x3a054c1811d1d 0x3a06fca5714de 0xab480f82f310ce)))) (q (q (q (w 0xfe01f881a820f 0x2ca472b80ab0db9 0x10da085c13d10e6 0x964157418b873e) (w 0x796692880883bb 0x24943c387e31785 0xb9437341e78ea2 0x85609a8a0483d3)) (q (w 0x21cc4c68ca50156 0x16b45494251865a 0x3dd2146c2e30b6a 0x79e28e832d03ce) (w 0x79a148c65104c5 0x147417180b7051a 0x92c1548a7083cf 0x4f4487895286bf))) (q (q (w 0xe7c23b8a74873f 0xe9e1898ae4873f 0x349c1d9cacd1cd5 0x26d21e5c4911046) (w 0xece56683b304a6 0xf2a1e7c4911861 0x30fa1e5c3f3089e 0xbf445e43ff9e7a)) (q (w 0x3a206c24105b6 0x92c66080c106be 0x21cc4428e9286bf 0x31bc41544138a3a) (w 0x92c7a586d304a2 0x282c4f744158452 0xe9c4218415026a 0x10521d3c7fd0496))))) (q (q (q (q (w 0xd7c55c80c9042a 0x1ff4125884308a2 0xe9c30e867911e6 0x94029882a842b) (w 0x20dc10a884b06bf 0x1bd41ff83b2842b 0x26421d3c44f07e6 0x2b3466083b395aa)) (q (w 0xffe10a824b1346 0x9441ed83dd0f11 0x147419685d10e5e 0xe9c41583ff1096) (w 0x8563fe8843042a 0x7963fe884303ca 0x1ff4128c5951085 0xffe10a8809074f))) (q (q (w 0xfc40d81e5108d 0xf2c41b41e5810e 0x20ac0f2884b0242 0x211c40d821507fe) (w 0x20aa0f2c03f010e 0x210c1e582158b2a 0x48441b88090ffa 0x2024692884b0552)) (q (w 0x210c3fe81e50552 0x21c01f881b108e 0x23400f8064807f 0xe24614807107c6) (w 0x274c5f4873d1a6a 0x68410d816301d2 0x17c1cf86d31e96 0xfcc0cb813d0ba2)))) (q (q (q (w 0x113c756884b05c6 0x21c42185951056 0x7e01f85091036 0x9042578f7b1a95) (w 0x2e546de879b0d92 0x13744f08fff0692 0x17c0d0816312c6 0x3444fc4071827a)) (q (w 0x1e6a090c0f71fb2 0x2f9c1b2890b1d56 0x27e4018800f00ce 0xcc409080ab015a) (w 0x58c53d8071064a 0x3d2c0d08f8d0436 0x137435686d30e5a 0x17c41b813d1036))) (q (q (w 0x8dc03e8a7280e3 0x19c03582c90712 0x1cf40f0808a80d7 0x63c03b890d112e) (w 0x146c035800f2056 0x108453583f707ea 0xc942d780ab1d56 0x1dac7b7826708ee)) (q (w 0x1c448788850fee 0x142409e82590ba2 0x20ac029884b05c6 0xfc40d88430b2a) (w 0x65c043801f106e 0xe240558cc680d7 0xf8c1338477064a 0x243c3fb876b07c2)))))))) (q (q (q (q (q (q (q (w 0x212c171807100d6 0x20dc2ca882b00a6 0x65c01f8509003e 0x7e0438843027a) (w 0x23840748df1001d 0x1ae15581852166 0x157c04d8d1f2055 0xaac0c2850900d6)) (q (w 0xfc40d801f0ffa 0xfe815881a803f 0x92c01f8b611441 0x206c00f88090552) (w 0x17441d9898e807f 0x202401f824b0552 0x3c4200fc81b003e 0x38bc2b2803f8b82))) (q (q (w 0x1c6505811880d7 0x21e27d81a90de5 0x253a04dcf7d1f15 0x349a090c1c70462) (w 0xd6c27d41a99216 0xd445a541e18ace 0x17c397887f07b6 0x375c23c847b0a3a)) (q (w 0x796012884b07d2 0x135405381171c11 0x164c0e68a0b09a6 0x12d42e88cc90ad2) (w 0x45e1148f18814f 0x95a1b2c23f1361 0xe0c857400b8016 0x12d454f857b18a2)))) (q (q (q (w 0xece33a82f084af 0x1bf21e5c1812099 0x8c34843ff84b6 0x24a442e8bf11b2a) (w 0x105628284b50ba2 0x9e20f5c1eb0a95 0x426220bc24f0182 0x282221bc35b094e)) (q (w 0x10fe28e8873110a 0x112e1f9844f0835 0x31c5d68ad120dd 0x11ae6b5866c88cf) (w 0x31f2236c1a9182d 0x11aa2a5c3891216 0x11ae2e885710956 0x1d624780750231))) (q (q (w 0x41ba2acc07d16f5 0x31c5d682750b92 0x54c6e0455f855a 0x208c062800e8c23) (w 0x18ce85c8619879e 0x2a32328c4a91fa9 0x252c3ec81631152 0x311a32dc60315f2)) (q (w 0x1c046b446918d06 0x112424a80cd0c9e 0x33fa224c3010886 0x1b2624f885b059a) (w 0x95630982551a41 0x1b761428e730511 0x4312379c57b1245 0x3db2380c51d065a))))) (q (q (q (q (w 0x155479a88ef1eca 0x193c2d586090aae 0x1b7a3cdcb1f0c9a 0xeec4de895f08c6) (w 0x248c0e3894e8dbf 0x2cb440447a3937e 0x236c2ba82568fef 0x141400f827d0ba2)) (q (w 0x20561fa904884af 0x104a411cafb1415 0x221428e90c51c86 0x326c2b8846c90b7) (w 0x3132236c5c90b96 0x420c32b485d8246 0x284c63948bd8ae6 0x17446778c9a9187))) (q (q (w 0x29aa476c01f04fa 0x19bc6f5491d92f6 0x254e2548dea929f 0x25de03d8317025d) (w 0x25dc5a38a0b1e9d 0x2d1a4bdc0bd01fa 0x43e4bb810f00da 0x4ca4c9cbcf1025)) (q (w 0x59458249a381fa 0x26d64e1827e9363 0x1c443ec86ab0e0e 0x35c68b8bd70ec2) (w 0x13da4f7c3e90602 0x108c2e383f5114a 0x359441b48a5883a 0x108c504c3250ffa)))) (q (q (q (w 0x2dbc06483e707e6 0x26ac00f8349001e 0x8340c84a13a0ae 0x28862b886650a02) (w 0x210c4238e3d1095 0x132c510884d0ffa 0xb6428485f10712 0x9e47038c51067a)) (q (w 0x171c1fa8b250846 0x32451785c30b96 0x7c13e85d116de 0x415c0078a131356) (w 0x284e06384228997 0x14142658009068a 0x1ed44d88bf49443 0x35c114884b0dfa))) (q (q (w 0x210c423830106be 0x142400f87fd106e 0x28841c5835f8a0a 0x26c642689ab07e6) (w 0x12402282a50265 0xb442bd85011ac2 0x397c30d81cb05a6 0xd142e68383070a)) (q (w 0x305c20d826b04de 0x142426580091362 0x1162e885fb0a0a 0x281a137c0c7182d) (w 0x201402080ff03be 0x1dc44b81110112 0x108c1a28399074a 0x132c00489ab018e)))))) (q (q (q (q (q (w 0x3302022c0450a0a 0x31c0efcc170b96 0x244d580450be2 0x9ba022c5050996) (w 0x132c00480450b8e 0x243444b40458a0a 0x171c1a283a504df 0x31c60b8423114a)) (q (w 0x1142e884cb0012 0x18b42c98678854b 0x9c432b8d2109aa 0x17f44db841d04d6) (w 0x1642135c4b50ba2 0x191a168c567195a 0x31ca1c2c5cb0822 0x18fa1d2c42304e2))) (q (q (w 0x73433c82eb070a 0x104419d82d702f6 0x172c1fa82d1074a 0x271c0c6826b0b86) (w 0x26dc15284b5164e 0x132c2e880450bfa 0x26ac504801e808b 0x1141f383610692)) (q (w 0x27820bdca130996 0x1ff441b8e411452 0xd841a489ab003e 0x106c19284cb008a) (w 0x1160bd841d0156 0x5ee39982dd1325 0x2dbc0648a2f1c0d 0x1160228808831b)))) (q (q (q (w 0x9ae20784191f25 0x26fc77b8c15001d 0x1f43fa841f0b8e 0xe242b3827d07c2) (w 0x14242fe801f1832 0x317469042a58ba2 0x3c0e5824f07ee 0xe242b38ef71246)) (q (w 0x9f42e887fd123e 0xa9425a8509003e 0xa964d58d510ce6 0x25cc33c88db1959) (w 0xb4625a85051aaa 0x107c016882304f1 0x326c2e085c7182e 0x26dc33c846d0ae2))) (q (q (w 0x208a16bc0c70ba2 0x1744016826b188a 0xe2416b85f103be 0xa9433c89ab05a2) (w 0x12440638489091e 0x172c57d8c6e83bf 0x19e40ef841f0b86 0xe2416b85d10be2)) (q (w 0x122424782a505a2 0x24f20efc491018e 0x17142678279021a 0xb5c2e88afb0b86) (w 0x31c15282d10712 0x9ae2488489091e 0x223c2e284cf04f1 0x9ac50584ab0cc6))))) (q (q (q (q (w 0x77c2b882d70ba2 0x31c15282d10712 0x77e2488489091e 0x8a428e83dd115d) (w 0x211c421884b06be 0x77c42684370ffa 0xa94168838905ae 0x12440638489091e)) (q (w 0x20244d5804508ee 0x210c6eb884a808b 0x25320efc82b108e 0xfb437f86d31532) (w 0x7c0ef843f0b6a 0x14743d2805f065a 0x212c41585051086 0x41a20efc8470452))) (q (q (w 0xc043a681df0aae 0x211c421884b0452 0x14144d5882b0ffa 0x38fc80d41df803e) (w 0x3e8c5a987331532 0x1bfc36987af0fd6 0xc04114805f0e26 0x3e8c71f879a84d7)) (q (w 0x273438b88a90f6e 0xc0411487350e56 0x5a42d9896c854b 0x31ec260860908b2) (w 0x2ddc4f085810c8a 0x21cc180832d054a 0x1baa168c55504d6 0xb4420483eb1cfe)))) (q (q (q (w 0x21cc468832d0aaa 0x1c1c09c42d184d6 0x1fcc05a80af01de 0x18241f5864b1eea) (w 0x2dda09cc30100be 0x9ac43982a50c8a 0x9ac46882d10272 0x20ac3fe88471086)) (q (w 0x14144d584dd0273 0x77c30e801f084a 0x23445c7828483bf 0x1cd439685b50e0e) (w 0x17c1968b771caa 0x5a437e426b8602 0xa9620584ed01de 0x1b7424a80cd185d))) (q (q (w 0x3e8c7c68bcf0f36 0x1b6c45487870f66 0x1d2c3a887170e0e 0x8a402f832d0eaa) (w 0xf741ed82a50602 0xcb4114830104d6 0x9ae3fe882b108e 0x210c02285d103be)) (q (w 0x20244d5801f0a0a 0x5a41ed8c7a83bf 0x3dc3998b7713c2 0x1d4435986db0e62) (w 0x8a402f832d0eaa 0x3b0c28e884a854b 0x110c1a484eb142e 0xa944ec83e70b62))))))) (q (q (q (q (q (q (w 0x13742548c2f019a 0xcb4212801f0ba2 0x14747fe42d180be 0x2bc54c8beb1096) (w 0x221407b87330156 0x1cd439686b30db6 0x8a402f8505003e 0x170c4538a0a85af)) (q (w 0x19c06184430232 0x27841a486510952 0x11dc19685d105ae 0xb46282884305a2) (w 0x172c4538c9f18d9 0x30c22284470b86 0x33432884a90012 0x20ac42382d10ba2))) (q (q (w 0x1140ef884d0ffa 0x7920efc8091356 0x210c0f2cf51065a 0x20dc3fe882b108e) (w 0x20244d5801f03be 0x3d0a0efc505008a 0x1f8c1c08f4b2072 0x1d5449283dd0db6)) (q (w 0x1b0c81384051caa 0x2bc8208f310d0a 0xd44833805f016a 0xfa402f887f0696) (w 0xb4628e9064815f 0x1cb41ed900f06e1 0x35bc83842d78f5e 0x25f21afc4b51e82)))) (q (q (q (w 0x12d47a0835f0862 0x202405783251086 0x212c0f2822904fa 0x26dc33c801f0ba2) (w 0x26ac02281df0ffa 0x20dc022882b1012 0x2be0228149108e 0x31ca0f2cde10889)) (q (w 0x3a1c62f815d086a 0x8c046435f91b6 0x3c6bf81e3070b 0x56412784d518e6) (w 0xd8422088bd0cae 0x2eac32c81e506be 0x26ac2e888db1936 0x12d44db801f04fa))) (q (q (w 0xffa0f1c9b70cf2 0x1c040b4861f1392 0x1e248208873110a 0xf741ed83810dde) (w 0xd64114872f1f0a 0x211c196851d054a 0x1374421882b0ffa 0x1094077835886bf)) (q (w 0x20ac423835f0ffa 0x17440f1884b1086 0x77c00f89ab008a 0x78e05784251012) (w 0x210c26e813904d5 0x26ac02285d1084a 0x202430e80af003e 0x77c0f18091109a))))) (q (q (q (q (w 0xd6c2a68b2684d7 0xe2c1ee83891b22 0xd6c3ff800e874b 0x12d42e88b271dee) (w 0xf6c30482d487eb 0x1534023864b0c9e 0x2d344c183a507ea 0x8a461187b10fda)) (q (w 0x9ac0578425108e 0x7c18088091356 0x77c0f18091109a 0x2be40489ab0ffa) (w 0x1e9c1a884971695 0xfa44f787b512ca 0x210c41587fd1ea2 0x77e42588370c06))) (q (q (w 0xb520f1caa303c9 0x3e146a981e58776 0x1cac4688ba11152 0x78c1a489e10e5a) (w 0x180c212827d092a 0x25a46bd41e3865a 0x1fac3f688d11742 0xcb40f18a8f04d7)) (q (w 0x1744425882b0ffa 0x1140ef8843003e 0x26ac28489610afe 0x2bc6a88673109a) (w 0xe120efc01f1012 0x31cc2cc859b004e 0x12d47ea815d09aa 0x78e6a88509092a)))) (q (q (q (w 0x334c138826d0231 0x14d40528c250742 0x26d406689d30712 0x1c5c38386b3110a) (w 0x1ff454787f30fd6 0x17f44b0884b1056 0x7c4d585d10a12 0x11946a88673109a)) (q (w 0xb1405341e383c6 0x1ff44f78349164e 0x78c42588371056 0x17f442681df096a) (w 0x14244b08d510ce6 0x17444d58045015e 0x345a022c809003e 0x1c1c3ad82891a5a))) (q (q (w 0xc046a987f30fda 0x1fca053c01f01ae 0xc046a980a716be 0x230a053c01f01ae) (w 0x112057c505096a 0x180c05341df88a2 0x10e4106820e814f 0x2c9c27c8923087a)) (q (w 0x7c13e85d103c7 0x202420a8505096a 0x25f45b9420f808a 0x1b644e683750692) (w 0xc9409a81591e96 0x162c28d8cd909aa 0x211c1148c230f62 0x202400f827d0ba2)))))) (q (q (q (q (q (w 0x1ff402f8505096a 0x282c4fd426d8a9a 0xe240528c250742 0x15a40e6824d12b2) (w 0x83c1368e1108ca 0x202420a84b50ba2 0x22cc64c8374814b 0x1b641c183a1139a)) (q (w 0x4d40ae81a50686 0x174466c84d5064a 0x17c28284b51012 0x162c2a681e282bb) (w 0x308c3d8815d0a36 0x2941d988470452 0x14140ef84150ffa 0x7c13e85d1096a))) (q (q (w 0x102a052c0451012 0x4d418081391642 0x23446208f4b109a 0x1cd439687070db6) (w 0x1874196842509ba 0x1ff417988470452 0x294421882b003e 0x2f3c34841399012)) (q (w 0xa9436d80cf01a6 0x21320aec2290eaa 0x1bf436983011882 0x136406981690346) (w 0x2ddc1d783dd02ba 0x8a4179813913c2 0x202426e87fd00be 0x7c415832d084a)))) (q (q (q (w 0x4e60528843108e 0x202409c88e1020d 0x39745f48388820f 0x202408386751872) (w 0x3fd402e8be0820f 0x1cac3c08247048a 0x1a744b687d90da2 0x3c7c018844d092a)) (q (w 0x13cc27881210322 0xc04301827d02c6 0xcb413541398b8e 0x19c3bd8cdc82bb) (w 0x17cc073800f0186 0x17242e38139089a 0x9f42e884fb09ee 0x2d342848045003e))) (q (q (w 0x2e8470b41399012 0xd241ba872d11a2 0x12542a683bb0272 0x10943018a8f1aa6) (w 0x1ff40ae805f065a 0x7c421884b0afe 0x1594254904a8273 0x4e442686731c5e)) (q (w 0x5444c041398ba2 0x2d3411c893f001e 0x20242848139055a 0x2eb40a8907c8273) (w 0x2d344708991001e 0x576404850d055a 0x1a1459590271bad 0x34c05a83dd07b6))))) (q (q (q (q (w 0xd7c1ac872f019e 0x211c28e815d0ffa 0x210c083884b0272 0x7c2e884251056) (w 0x2a72052c1df014a 0x1c044c68ca505b2 0x2132083c32d10e6 0x7c17c830100d6)) (q (w 0x21342a68ca08273 0xa1471787a30e0e 0x17442d985ab095e 0x4e4284801f04fa) (w 0x77e25789c482bb 0x78e2b884a512d5 0x34cc0638a0b10b9 0x1ac2e085c90242))) (q (q (w 0x190c1fe8e2f0aca 0x83e05285091012 0x3fc1c48ce517cd 0x9e4626848f0cd6) (w 0x1ca40908a0b100a 0x31c2e085c9096a 0x13dc1f08a808243 0x17440908f251dee)) (q (w 0x2024667850904fa 0x9fa090c0a5003e 0x1c1c439888517da 0x5743f987eb0e2e) (w 0x15340538d531086 0x180c3da84950242 0x35c667820f109a 0x187400f844f106e)))) (q (q (q (w 0x48602280a50ffa 0x9fc0aec5b317d9 0x1c1c4398885050a 0x210c3f987eb0e2e) (w 0x180c06b80a71aa6 0x26f2053c01f0602 0xa247c6824502ca 0x83e38386db050a)) (q (w 0x576142815d0db9 0x16d412384bb0175 0x77e0ef87368177 0xfc463f874512ad) (w 0x390405d81df0b62 0x1c1452086b100ba 0x1f947fa815d0e06 0x83c39a87610f16))) (q (q (w 0x17c2a680d709ba 0x1941e1895480bb 0x2c9c77b892320c6 0x17442184b5123e) (w 0x126424b80a70a9a 0x213430187b50602 0x17443fe81210ce6 0x20dc200880904fa)) (q (w 0x211c284801f089e 0x365a02ec045014a 0x2fc40a99085058e 0x19625a8e110c22) (w 0x239a05dca0b1011 0xab41e580bb018e 0x174440480a50a12 0xf0c0f585a28243))))))))) (q (q (q (q (q (q (q (q (w 0x8bc2b488030706 0x31c13a80bb183e 0xab403281210b92 0x20242e8861d00ba) (w 0x2944238509089e 0x38dc45a405d808a 0x19d415680530a66 0x211c02e884b1b72)) (q (w 0x29422788371012 0x17cc5b24053808a 0x114052880900bb 0x19605288091a56) (w 0x2662090c2d90abd 0x1d643c38f5d0fc2 0xd2428e84130986 0x41bc0548843095e))) (q (q (w 0x119c5d6813502a6 0x7c227883701ae 0x174449486790242 0x212c029857f0a1a) (w 0x2024052804500ca 0x2a60528809018e 0x381c17788bd1935 0x486665827b15a2)) (q (w 0x23b44868d7f112d 0x12d446d8bab009e 0x3d2c36984131086 0x15fc2e88121026a) (w 0x284406387fd1096 0x3d2c20986d28243 0x282c2b98c6883bf 0x77c09a827b188a)))) (q (q (q (w 0x48428285ef1086 0x202406382290ba2 0x113c05487fd00a6 0x11405280651096) (w 0x19e45fa89a08243 0x7c26e8121109a 0x8a4032884b0afe 0x48602980a90ffa)) (q (w 0x3d2c0efc31d1b5d 0x9ec13a8135047a 0x8a4063812105b2 0x35c40480a90ffa) (w 0x114052844f106e 0x210a054c053003e 0xd240b189c702ba 0x2f5c37e88731106))) (q (q (w 0x3d2c18e86d30da2 0x486114801f01ae 0x15cc1c48075168d 0x1534053884d1422) (w 0x58c27e84f9079a 0x8f42e481df0e66 0xb94090813504f2 0x8a42fa85d105b2)) (q (w 0x2a415687fd018e 0x113c41b80d700a6 0x114032884b003e 0x2e0a053c809014a) (w 0xf341c4848f015e 0x9a444484fd1516 0x31c2e885c90b96 0xfe01f8c9a8243))))) (q (q (q (q (w 0x2fd44268573062e 0x282c1778eef1086 0x4d40b1812104f2 0x15fc00f8f4b0e66) (w 0xab43fe82291096 0x15cc01f4121818e 0x123c03781191416 0x2134508846b0712)) (q (w 0x1c5419182f90602 0x31c05381211482 0x17cc2fa87fd0452 0x14c03280a9055a) (w 0x114404801f014a 0x11619682d0807f 0x4292029c05d1a55 0x36441b400b8016))) (q (q (w 0x336202ec03f04b2 0x19628284b51dda 0x271c0d3905b0321 0x7c13e83cd0aea) (w 0xe22052c03f04b2 0xbc2053c48b0926 0x17422786750f06 0x10e44d1800e8153)) (q (w 0x3ce410b8b17087a 0x7346e88dc7218e 0x405c7718e3313ee 0x2a428284b50ba2) (w 0x2c1c440d980ba 0x71c45986f28017 0x14fc66c8f1b0742 0x9f42e880d90016)))) (q (q (q (w 0x113c01f8259003e 0x2a428284b500ba 0x15ec36483888017 0x174478d89230a7e) (w 0xfc12c801f04fa 0x72c0e48505096a 0x10e4053847481b3 0xfe436482d31e72)) (q (w 0x184c28284b50ba2 0x48602e80a90016 0x55400783fb04a9 0x3b8c0908389015e) (w 0x2a402e800b01b2 0x3666f684088017 0xc9441580b7134e 0xfec007815518e6))) (q (q (w 0x236c426801f07ce 0x95c77189c702c6 0x12d42e886fb09ee 0x96422780a90a0a) (w 0x2a602e800b007e 0xb4c69082cd025d 0xf540e686130152 0x13dc2a0821107a2)) (q (w 0xe0c37d8065138e 0x174425a85050016 0x20aa005c05d089e 0x26b2032c05d089e) (w 0x260c5f483890926 0x9f4157867500ba 0x36e401f8259003e 0xfb47fc86fe8153)))))) (q (q (q (q (q (w 0x1b2c59d8685095a 0x57686789168243 0x23a482f41c98286 0x3dd420585ad1c7e) (w 0xf7439d41cb865a 0x40d474d8b3b0c12 0x1ecc4a68d6920be 0x1d4438388a90e62)) (q (w 0x50c0e587550e96 0x8fc05b832d02ba 0x1ac407b41cb8602 0x4846b480550e0a) (w 0x165405b823f1676 0x23441f58f748243 0xf741ed87eb0e76 0x155c0e5893b0c9e))) (q (q (w 0xc0416d83210dc2 0x8fc05b815d0282 0x34c75a41cb865a 0x25346b48b5303bf) (w 0x3e046ee86ff0442 0x50c18081210396 0x211c2ca832d02ba 0x19405b80a91086)) (q (w 0x7c01f823f09ba 0x2622032c00b0c3a 0x3dd41f6828503be 0x21e437f86f9124a) (w 0x8fc16d82fb1f02 0x1f02054c595016e 0x576307866f05b2 0x2494205847712a5)))) (q (q (q (w 0xcb40ae88790df2 0x78c005801f1086 0x174032884d0cde 0x20ac01f80b70ba2) (w 0xa1a005c05d089e 0x243c4418ecd01de 0x8fc53686d30da2 0x2854766405d80be)) (q (w 0x2a941f9863280cb 0x2c01f82591056 0xa1c19280d882bb 0xf9c0668c7302c6) (w 0x1fe47f280a5138e 0x57405b823f06b6 0xabc80b8505096a 0xfc12c801f04fa))) (q (q (w 0x4152052c00b150e 0x245c37884950b5a 0x440a18e531faa 0x2a1c1d340d9847e) (w 0xfc12c827d055e 0x77e0ae800b003e 0x13e43788495186d 0x5540d389fd1faa)) (q (w 0x2c9a0d3c4b5026a 0x2bc1c4835b014a 0x2a944c185d1034e 0x1314426830104b2) (w 0x143400f803f02ba 0x29600581df0516 0x1fac5c980a90dc1 0x72c7c08ddd0dfe))))) (q (q (q (q (w 0x210c19680d90242 0x2a944238ac5014a 0x96426e84c5109a 0x2c4b0861d003e) (w 0x2e01f815d016e 0x35a2052c4a10711 0x2ada054c6031c32 0x21e437888830856)) (q (w 0x192057c23f147e 0x6a206cc0b300b2 0x4861f9844f086e 0x3c0518909125d) (w 0xfcc32f87f90147 0x3b8c28284b5089e 0x1e1c3f2891c82bb 0xb8c13086f70d36))) (q (q (w 0x6a60908650834f 0x354a032c05f00c9 0x11ec4d98ff50dbe 0x14344dd41cb951e) (w 0x79c692882b0ffa 0x212c01f88470cf2 0x1f9c69141df8016 0x305c24a80ab11be)) (q (w 0x113c1f9812119ee 0x180c01f82e3003e 0x1fac3f281ca83d7 0x1bc434d86870e26) (w 0x20ac05b88791f02 0xc040ef857f03d6 0x8fc26e884d0c06 0xfc1718843003e)))) (q (q (q (w 0x37520e5c00b1096 0x262421c81df82c6 0x19cc2e081391a66 0x211c37f85791c5e) (w 0xe9c0f38f810a1a 0xfc1718843003e 0x6a209cc00b1096 0x72c09c882b089e)) (q (w 0x57478480a28273 0x174422783f30242 0x141425a801f04fa 0x20ec0aa81768147) (w 0x12d4005803f04b2 0xa04399415d8a0a 0x290468482291e8a 0x1c4c37c86b10dee))) (q (q (w 0x6a61718879121e 0x27c0a786571621 0x57400781770142 0x6a43fe8ee31076) (w 0x2dc34384770952 0x211c2b980a31056 0x174446d8e2f1936 0x141425a801f04b2)) (q (w 0x212c01f82e30272 0x1f940ea409f8016 0x243c34d879f0e26 0xb8c43c847b08f2) (w 0x3a050c3010c06 0x1bd449782af1dc6 0x284415844f0242 0x27c426865b08ee))))))) (q (q (q (q (q (q (w 0x96413e85d105c6 0x2c425801f047e 0x141425a84b9007e 0x2314691409f8272) (w 0x27c41b40a38c4a 0x486302895c813f 0x1f5c1f880fb0d11 0x1ae434b813b0406)) (q (w 0x21f437086e51236 0x35c441828702ca 0xd2c76b40fb847e 0x1c6c81b8a5907de) (w 0x2b4345867f0966 0x348c09d86270a46 0x3df430388771f52 0x2aac06d80fb05be))) (q (q (w 0x243c44288830e62 0x8fc35686ab0d5e 0xbec77540db80be 0x1b8c6e141399106) (w 0x10bc25985b682bb 0xd441f7889f0d16 0x1c6c3b18a5908fa 0x161c0d141658c4e)) (q (w 0x19fc1a8816913aa 0x1cac7d4852302ca 0x181c09c87d90da2 0x3d1402f823f05be) (w 0x390405980ad01ae 0xd4452c413981b6 0x68c812871d0d0a 0x3ec40986d10e56)))) (q (q (q (w 0x25447a5416580be 0x6a611281371556 0x2cc7a280ad02c9 0x6a406d81391c82) (w 0x7c26e823f01ae 0x256a06dc03f013e 0x313c6c480a90b06 0x4e630180d705c6)) (q (w 0xb2405f826f001d 0xe246bf8543091e 0x2eac32f8a11009e 0x213446d87fd1056) (w 0x14141718139015e 0x174406d8843096a 0x2c01f8259003e 0x1bc2027c09f0afe))) (q (q (w 0xa3469180a30242 0xcf4031802e815f 0x4445be80fd001e 0x1bc05780ab0592) (w 0x15c41c4838b091e 0x5044268a111936 0x9640d38139026a 0x2c00f803f047e)) (q (w 0xb8c027851d013e 0x79c41540bf807e 0x13c01f80bf01b7 0x346c23540bf8ffa) (w 0x123c6c983890fca 0x27c01f801f08ee 0x249c50b41219422 0x1a9c1a88055015e))))) (q (q (q (q (w 0xc7c17d82ff1f76 0xb8c06b8eeb050e 0x8fc28e81a70282 0xc940558eaa815f) (w 0x1bfc48790c51a46 0x4e44268121015e 0x12bc7ac882b05c6 0x7c26e80bf0b8e)) (q (w 0x13c28e803f013e 0x2bc28687fc815f 0xb7c0568812815f 0x1740d480d900ca) (w 0x8fc02780af0efe 0xfc00f809f01ae 0x212a027c00b1096 0x1dc4312400b8016))) (q (q (w 0x2aac07d405d85ce 0xe5c57c4065847e 0x7dc442895f14d6 0x2a437f84970932) (w 0xb8c6278d890f6a 0x1b82057c60301ae 0x8fc5558d231236 0xfc26e80ae817f)) (q (w 0x2c426804f003e 0x1424423400b813e 0x21c46e40af809e 0x10cc1a48565199a) (w 0xbe47758705132e 0x34cc24a803f00d6 0x35c3398e2f0b82 0x2c057809f003e)))) (q (q (q (w 0x96413e8ccd055e 0x211c005801f007e 0xab4404400b809e 0x3ecc4558b80803f) (w 0x431476a8262807f 0x28ea027c90f110a 0x1ae2c5858f071e 0x21e49b83251119)) (q (w 0x13a04fc4b114a1 0x13e28e88851f96 0x2be1fd80e1088d 0x2aba06cc13513b5) (w 0x3ee11385210282 0x37a2090c16b1f71 0x11dc53b413985f6 0x6a66728c1482cb))) (q (q (w 0x72e3f987971f8d 0x106a0f5cbe31011 0x123c2254203995a 0xcdc0a18d4a841f) (w 0x3bc4656844a842f 0x21ec1e6896a844b 0x3522123c5d9094a 0x12ac31b425588a6)) (q (w 0x16c05980f684af 0x221476b88f884d3 0xc1c430426b8f8e 0x345475b8fbd0932) (w 0x22143018ea318c2 0x17a43e288a90f8e 0x16c425e8a2684db 0x23443e8869b0b66)))))) (q (q (q (q (q (w 0x3a82137c0b70f8e 0x1b453980830086 0x42a41c4427f9bea 0x242c0338bbf067a) (w 0xa2e44f849c8503 0xc043e888550f89 0xa960638808851b 0xab62b68d7d0cc9)) (q (w 0x2022157c4a91615 0x127c64a42c59462 0x93c40442c7870e 0xb363398d3a849f) (w 0x2de2038c0c700e1 0xd3c15d40c7862a 0xb466fa812a8577 0xb4e4f283dd06f1))) (q (q (w 0x2022177c2ef1011 0x52c404415782ae 0x9ce13988088297 0x202213bc2771011) (w 0x219440442a38546 0x9d613a880885e3 0x2022154c2a91011 0x9ec404427984f2)) (q (w 0xd0e456880884f7 0x32a1a8c8671011 0x30c40440cb84b2 0x2f605e88088187) (w 0x2022060c0c11011 0x9c440440c98192 0x5460a8880884e3 0x2022153c2a71011)))) (q (q (q (w 0x934404424b8496 0xba61748808849b 0x2022175c2eb1011 0x564404415382a6) (w 0xad612c82b482b3 0x57a158c2590561 0xbcc404415f84b2 0xd66481880885e7)) (q (w 0x20221afca2d1011 0x28144044383931e 0xa5e14b8808870b 0x20221c3ca251011) (w 0x2b8440443a592ea 0xece56d8808874f 0x20221e5cacf1011 0x2dac40443d195a2))) (q (q (w 0xfc65a6880887ab 0x20221facb331011 0x1dec40443fd9642 0x103e5fc880887ff) (w 0x2022208cbd31011 0x2e0c4044413971a 0x106661c8808882b 0x202220ecc191011)) (q (w 0x2edc404441f985a 0x10c663788088857 0x202221bcb011011 0x371440444399a16) (w 0x119e72e8808887b 0x2022235c7e91011 0x3eb4404446d9df2 0x122612c8e8888eb))))) (q (q (q (q (w 0x2022259c5971011 0x23d440444bb968e 0xafe15f8808897b 0x2022262c6cf1011) (w 0xee440444cb9a56 0x133e80f88088773 0x202226cc5851011 0x201440444eb8efa)) (q (w 0x13c6330880889db 0x2022266c4cd1011 0x6c440444f391e6 0x96612c82c88363) (w 0x2022164c8f71011 0x264440445019992 0x115e22b88088a0b 0x2022284c70d1011))) (q (q (w 0x20f4404402b8056 0x157e4a088088a1b 0x20222b3cc451011 0x27a440445759752) (w 0x15ee5ce88088af3 0x20222c1cdc11011 0x38444044417882e 0x161e4bd88088b0b)) (q (w 0x2022087c10f1011 0x41c404418d831a 0x14e0298808820f 0x20222c8cb691011) (w 0x2c416407180e2 0x79443445979062 0x3dda0f2c6030c96 0x1f343d987c51152)))) (q (q (q (w 0x2e409d88fc8b33 0x2e484e82668b37 0x168e3e8869b0f8e 0x3de22dbc13704cd) (w 0x174611f82871126 0x6822f7c5b109c9 0x101a2fdc54f1c02 0x2cc71245ef8bde)) (q (w 0x262418285d08c23 0xde2182c13b026e 0x54205840918b6 0x3b6c7d3826a8ba3) (w 0x1f1c44286030a3a 0xadc5c58fae84d7 0x195476d858b1f4e 0x1f343d987c7110a))) (q (q (w 0x1f144548c611a2a 0xade30185e71f7a 0x175c3368c090cd1 0x165c01288388c37) (w 0x185c12685cc8b2f 0x23bc199843e8b9b 0x14744428f432146 0x2ec4fa84ba887f)) (q (w 0x93417482788c3f 0x18ce1e884d68c5b 0x7a231bc5d917fd 0x25dc05d41e985ba) (w 0x2f24345410f821e 0x5047e646479026 0x2214148465785ce 0x227c7074659921e)))))))) (q (q (q (q (q (q (w 0x1f1c4428abd0caa 0x16cc5b3465b8bce 0x1c1c32fc9310506 0x198a330c7d10f8a) (w 0x19ae2ec8615093e 0x9da344c0251095 0x5ac33046918b7e 0xbe44ef902c8cc3)) (q (w 0x1a5e3e286611262 0x822353c9250815 0x4dc80a46af869a 0x21cc5e388008d73) (w 0xc0454d46c9865a 0x1b7e1cb852c8d9f 0x1b8e171862714d6 0x22a44458bdd1cc1))) (q (q (w 0x88411383db07ba 0x280c4dc88750f02 0x8862a784b1065a 0x92c17c907314d5) (w 0x2b8c0b182a10536 0x14742a786031ec2 0x16bc6b88fce8de7 0x1e4c7e746fba0f6)) (q (w 0x269c2a7870320f6 0x5ac495470d8602 0x1c6e28e89188e27 0xbb2394c1390ed9) (w 0x18e431d80a715f6 0x81c2d0472f8c1e 0x80468e473794a6 0x4f436f420183fa)))) (q (q (q (w 0x1a6c0e18f7d1f52 0x70e3e388850fa2 0x251236fcb2b1c4d 0x56426d474d8096) (w 0x16ec5fe476d8a6e 0x189c2c08ab08ee3 0xaa4266477b8c56 0x2ec0ab8412899b)) (q (w 0x233c15a82a48efb 0x1dfe2e185c504aa 0x9e218cc0370631 0x1e0e177815782ae) (w 0x1e2621e806717cd 0x8923c5c48f18c5 0x173c4a74225848e 0x15ee2ea857a8f37))) (q (q (w 0xe940e6815906bd 0xc8a3cfc2a9074e 0x76e113858b03b6 0x1e8e47790a31fc5) (w 0x89c18786011681 0x1e960e789c90a4a 0x221417180b7010d 0x3d5c29287a2810f)) (q (w 0x19c06181188f47 0x1e9e1ed85888233 0x1f443e3869b010d 0x286a3dbc5e9010f) (w 0x134c26a8325026a 0x7cc7e747c1816e 0x37d409841f39716 0x262401c88a08faf))))) (q (q (q (q (w 0x1fa64f682788fc7 0x153c2d68e232141 0x1b5c76d843e8feb 0x147430189c91ffa) (w 0x1f343d987c7110a 0x40c322858e887f 0x1f343d98521044e 0xbb434741038bda)) (q (w 0x89e2ec8d9d055e 0x18042d58cb30c7d 0x234479688008c8b 0x2d479881448d1f) (w 0x3cc1f5900a828b 0x20345de81450812 0x299a0a2c4b1191a 0x1fe620480f7002a))) (q (q (w 0xebe1bc83af195d 0x1c943a383df1905 0x1f3c4e690270dd2 0x17b43e388d11f06) (w 0x1c96310840a8dd3 0x1b7a182c30513f9 0x9bc0a1868f1776 0x1f1c43988d1065a)) (q (w 0x191e32386e48287 0x3e044fe8c8d0285 0x273434d87c7065a 0x1f443838c890f9e) (w 0x1f14498823f0962 0xbfc17d86468287 0x1a3e0ce83ae8c8f 0x35c2a783090f51)))) (q (q (q (w 0x1b7e7258b708613 0xa02157c5d9055d 0x3f0c77e4281818a 0x221445486ef1392) (w 0x1f147de84970932 0x180c2f280990f8e 0xc0c75340998a9e 0x3bf47d98fbd1f32)) (q (w 0x27243e288a90a9e 0x1d1e30187c7110a 0xec42ad8499077d 0x369a1d8c8a910fa) (w 0x62607581890622 0x153c49888a9104d 0x13e171804e877f 0x1ff23ffca5d0c4d))) (q (q (w 0x181478e42bf857e 0xdc400983189007 0xc040e0401386f2 0x110481143198bd2) (w 0x11060b1894c86e3 0x201606780d30cfd 0x296c78080350959 0x92435e86c7100a)) (q (w 0x1f4438386b30d36 0x29a43e340358bd2 0x92669485e90b5a 0x12b6468888510dd) (w 0x1b1e40b80931031 0x10d61c484351961 0xd2404c093106d 0x170431d4035847e)))))) (q (q (q (q (w 0x14cc287867509aa 0x205e2288090901b 0x304c5bc90a70711 0x206633785cf0c1e) (w 0x21e419286a70df1 0x33ec32546a789b6 0x10dc38482c49047 0x16942a68d128e13)) (q (w 0x6fe0df87fc8b4b 0x1ff2413ce851aed 0x30ac5b3415382a6 0x10f466184ba905b) (w 0x171413a483b92aa 0x215664987fc907b 0x348a42ecb130c71 0x1ffe48788850ffe))) (q (q (w 0x219609e8a631de9 0x297a0ddc1bb0ff9 0x13dc27c834902c6 0xd240ef44f781ae) (w 0xbe4793828903bf 0x159406b84f70ee2 0x21f43e887070bae 0x292c41b47718f8a)) (q (w 0x21f424a84a91b4a 0x13ec1a485c90f8a 0x2c42485ed0aca 0x3c062825489f7) (w 0x24c41585c714f6 0x12a446e88371092 0x293400584fb031e 0x29212ac5650b82)))) (q (q (q (w 0xeec4de40a5894e 0x13ee2d78a371aa6 0x92c14e817d0175 0x22a40f24867854e) (w 0x21d61ff808290df 0x1dc0c94877840a 0x12a47728131038e 0xf8c33e487f862a)) (q (w 0x84410280890cca 0x123c3bf807100f6 0x15dc229854a80e3 0x47a044ca111566) (w 0x20aa08fc4ab1216 0x3ba4037809300e2 0x21fc4248389106e 0x2f14162825708ea))) (q (w 0x176c12583151b4a 0x10e403d887480e3 0x92c14a8d030326 0x40ac03380c301ca) (w 0x10f41058fc081cb 0xa7415480c30112 0x22618a85db0496 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,139102516093015),(5,2040039),(9,15090913876957219430418),(11,544973491284549637),(15,136901614182452),(18,16979255381),(19,14228693133),(21,127008962437172),(25,1697904891965546503),(26,299612320805193850519906746372),(31,38388006967746293205286972),(34,4686036006804833140821),(35,1657456615542866000),(39,15385147569556373020725),(41,1139547609486762036),(46,114859316620756203868667949),(50,1022631564349912296997626748969),(53,7464206541237490789713134821441580),(56,1148544361098821684),(58,959379433189646484),(67,13909889992593022558261),(68,42374254082574376502951139820304375860),(71,8523364137141049639047),(72,1148557009912398040),(73,8120885333),(74,155037179535383),(75,56494279136854759762662741556716560388),(76,455617247499303321651305570391),(77,6247291658954610911124915417563140),(78,122055791108238),(79,37783101291044113199169589),(80,38388006909193999417270325),(81,37783433354932895636430868),(82,14967038156),(83,16980353230),(84,4686036005152478371862),(87,1108007568621101203),(93,12685000756),(94,10000425012),(95,6288309585977363359158011129348137),(96,117107988783156),(97,10000310324),(99,1153061708849963191),(100,117107988668468),(101,954845044417790005),(108,4706086072894101286256379634688020),(109,954831848063410229),(111,120960574783622),(114,8486326525008387694644),(125,4169459613248996679725),(129,37481165029081631397945389),(130,9224371956932157210771),(131,126037305659656299185086516),(133,8458299659199629918006480336232489),(135,1148539961106137140),(137,139102986289300),(139,13577366650333441073193),(140,120958896611380),(143,9408843897416897953932),(144,10920981455022487576612),(147,1004417078932144268),(156,213859239911468),(161,13909308957869662986293),(162,267919926319208946711880131677806559735177470967873559),(164,16980295892),(165,95119098552372),(168,92919806599220),(169,125905154768936),(171,6936777507566152359988),(172,125905692565556),(174,30226466282644251840389124),(175,774711505958502453),(178,1031443076218921053),(186,9150584977888942538902),(187,8560320698774942154901),(188,224857711657009),(189,6003902758218343486327861125914642),(196,968374537145409671),(197,131957436063885),(198,8117540287062052216884),(211,4612172462716038299684),(212,1085481871888990341),(216,77682819084269485421142068),(221,8560118003803140194344),(223,8560118009300698333224),(224,13909417057456000319541),(225,933516806482952131245741875241),(226,15237582624166085582910),(228,30528513198035832360042501),(229,15938558898967048405054),(234,14020966716627682312237),(237,13578244852260778000429),(238,101717040758837),(239,9408924972660919164967),(240,8892375605649576943782),(241,77380661434359820211380431),(242,115457101809191245627097150),(243,563012082606972981),(244,224858516987950),(245,1148557009375387700),(246,860288146155643045),(249,115465624213971494951591983),(250,13209264929289064030255),(253,1052364497245899770231578312751),(255,1387138925356941332),(256,544996581498593327),(257,69219120722233432773116110),(259,12819341489),(260,12544200348022692020230),(263,1121514519011107012),(265,105015105650824),(266,116555010973737),(267,30528992889942942473682949),(272,38387564223370526039121982),(274,42540468506039163069144051482558636242),(275,1153061709319905495),(285,1720444884832100399),(291,77380661434343326463181007),(292,4612231013362102345796),(293,12282388532),(294,12550823988),(295,12013690932),(296,125350030254121),(298,9408924972660920443063),(299,140201625632918),(300,9298149899635568771125),(301,222105577119788),(302,1153060609606721710),(308,153935184838661),(309,933445177628144472467230589004),(310,314474553374970580060670165047),(311,1697912591500353589),(312,101715899752500),(313,846777896962129972),(314,846777896961998900),(315,828760198978109492),(316,846774597487591476),(317,846777896022474804),(319,126457193300141),(320,118211795861637),(325,114860866151763647184617532),(326,1697926885889466390),(327,1080995317645107374),(328,114859316620748507757060116),(331,9113538349757912621108),(332,74357129229051205103542439),(333,855785096552431766),(337,101166680678452),(338,14295408692),(339,101717107875892),(340,136901614297140),(342,633902378359595188228338614447),(343,1153061708514386092),(344,136351858475061),(345,15237474529527617470473),(346,136351858360373),(347,4686036011203685105772),(348,1396149423549374486),(349,572023680042459191),(350,15238487854838012633143),(351,1031427681042202664),(352,188022797295635),(353,126035017979635242799349786),(354,1121500773102043188),(355,9408947489558740271319),(356,959370087072161844),(357,1040435979809603719),(358,1148554810352066750),(359,9371945888629166096526),(360,1035949973441822870),(361,114860054490519156277485576),(362,427891448395448396),(363,1873559574641500228),(372,12685107252),(373,139100906020916),(374,16980091054),(375,12684992564),(376,9076653869361651695668),(377,16980090932),(379,1148553160883421371),(386,767615916330901927814588866598),(388,572019281995948087),(390,140200551833772),(391,17114325164),(396,4686036011202946457653),(403,14021056788619625930829),(405,124830151204862004552196151),(410,12544168821175965876229),(417,103363959160884),(424,846777896357896244),(428,1153060609606778932),(431,1121499673590530100),(434,1387177408398270484),(436,589328980125787105439928926342),(438,762659319474213650280250245124),(439,61147003104704681321083656176239247404),(440,631414407583770546413858341030),(445,9445881522748665733303),(448,224306412503116),(449,9076626847211917049908),(450,1121496923536261172),(451,828760199582089268),(458,222105442885678),(463,1032507282617142320124358205481),(466,139100905914420),(467,9076626847213594787892),(468,38388007003780038093422652),(471,12101519022650376617992),(472,124826276911211768623784006),(473,8449437545956878884916),(476,9408979025202163466292),(478,12819292332),(479,15237582624166085378086),(480,1860056472676393039),(482,76774685607773198250852488),(484,113811265781896),(485,1022420481855488052),(487,1139547609352544404),(488,1022418281489924148),(489,14363033721),(490,1139529467276443700),(491,463918595073040422),(504,14429610036),(506,1032498819066385770107799896116),(510,93698687734529903271772181),(511,68915560921586090655162420),(518,4685927890723740713001),(519,1148557009375043636),(520,990910129817288756),(521,9150431829659867054132),(522,8412706206641659805748),(523,959370085729984564),(524,1139547611097309236),(526,1026939476591665204),(527,77380661402831873436524596),(531,139103723774005),(533,77380587498732847335899188),(534,1540282205959020614),(536,959367887646474292),(538,72846340952475784269037701),(539,1121500773101920308),(542,140203907227700),(543,13909417057456738836565),(544,1396207702229049394),(546,999917878962077846),(548,4990007617582793537149608980308021),(549,1121517267924459716),(555,8449455563653923258420),(558,153940821983252),(559,1531276106215890964),(562,1085494519158989007),(563,140754468692020),(564,12618969110134265290759),(565,959367337286344756),(566,1112492474402644020),(567,38387859393793700441432086),(568,38386863039906499495591956),(569,906280312266837836901995102278),(575,191323345494100),(577,93091014622874453569339398),(578,14228070487),(580,5704687637),(598,15385147566806989971524),(601,77077913330979720786182196),(603,633902377990552206066352316566),(605,140199410892852),(606,103366442246196),(610,74659729681894428019818548),(613,139102516609076),(614,1148557009911996468),(615,139100570148916),(620,1040435979809529908),(628,1612345296145604655),(629,1148557008502956084),(630,8412706206640183246900),(631,180325276237845),(632,8560320691626237272116),(633,1153058408301518900),(634,42374213577181429352227435052864430230),(635,6937351681630947822201299698114615),(637,63473212942078795389283487209023193132),(639,1148554810352246968),(640,8892375604550803234868),(642,10000318516),(644,8449568153646620778548),(646,4888650045273899197649841059971124),(659,162735304548388),(664,13429788191944442880044),(675,7748415323678461416582051009650798),(677,8043753310768690528389),(681,111225344796597990827106352),(684,113811266052232),(687,7932928714642998607924),(688,6652942344741666346644805528174610),(689,38085258954455229361668140),(691,1130504672546816052),(698,1139528917520515124),(700,824251650474549300),(701,1121523865061089332),(705,574473397238435683150463270964),(706,1085494519158644788),(707,140202631913524),(712,990910679573217332),(714,55531041890345),(715,9335088446873300566118),(716,13909417057456738656304),(717,4464494902046164852741),(718,6004321182253595136336352428212229),(721,1697903792789823493),(722,5192893616968061177324143782076478),(731,11363464594522804396052),(742,9408947487359112798260),(744,6896831391388208908659916242321413),(759,886467830881747137868582928404),(765,314470925933361357588751745032),(774,4686017986905678192681),(776,1387137825644027909),(780,9335174016365934321798),(781,77078171666487937781711038),(783,1148538862936686644),(788,37783433323425291303231529),(790,102815344263220),(791,69520835582720337681768598),(792,572025880273592390),(793,70126147029240944149037108),(795,9408839394920943370390),(802,107603732989098573951705156),(803,732879545867962098231955046404),(808,1148544913069760644),(809,1052357243690982082456530075695),(810,572025880273846332),(811,4612194981816908029997),(812,15385147566804842225684),(813,38388007003770691036758076),(814,122058542899342),(815,1022632168001088806074351689766),(816,13909308940825689251881),(820,1153061708313116862),(821,1153061708313092311),(831,213856219611140),(832,1032519373351505834276999733268),(833,216055242866692),(834,218254266122244),(835,4612100396326377136148),(836,8322211925),(837,222652312633348),(838,3318039),(839,812119194284457044008356880421),(840,1112490274037334068),(841,15385147558008749203476),(842,1391671665398423588),(843,933484170282471396879815335977),(844,1153058408234655928),(845,3547445),(846,1860056471401062438),(847,11678351515),(848,213858904293420),(849,216057927548972),(850,1612345298024325127),(851,39216931961709172784092778260454613012),(852,3350807),(855,102762495110900563744817158),(856,3514649),(857,3547417),(858,732948758531360015135107252228),(859,3219739),(860,10920963413135516311560),(861,3350811),(863,3219749),(864,3252517),(866,3350821),(867,963886880704634934),(868,15385147562958229315620),(869,3252519),(870,1724912745834659862),(871,4685981958111746252841),(874,3449129),(875,1657394489444892719),(877,3547433),(878,93694038664121072536961028),(879,38387896287281850947977286),(880,217707194990636),(881,940944446718709459339522252844),(882,222105241501740),(883,224854020571180),(884,20771641883030752206050391568054583364),(885,558497487125069900),(887,222657145061452),(889,4989928379746658786849464039301221),(890,1121523864994226360),(893,4685968447310246895654),(894,2287643989510520619030),(896,15385147569556373020732),(899,3547447),(900,1121500773101895732),(901,8458066892923630353929916713107506),(902,4685981958108659228710),(903,886453927976558133305177079814),(905,4686022494356817502249),(907,3547457),(908,968378385771675814),(909,4612194981816908349525),(910,3252549),(911,3318085),(913,4612190472718649008206),(914,102763306844201000429395988),(915,3285319),(916,30225470027841188217004036),(919,1153061709319946476),(920,3481929),(921,162730942472230),(923,5192928284428498146678623201722557),(924,3219805),(925,217709342736460),(926,72846340961463739788607638),(927,3318097),(928,3318109),(929,3318111),(930,504452641725202508),(931,13909417057456738852951),(932,7707882691215480920226931841933372),(934,9076694405056833142919),(935,68725651447861),(937,15237506057473788264470),(939,105015844151461),(941,3449175),(943,3800421139085154246694),(946,6287802010311564384735479185162244),(948,1148536116372553878),(949,15385039458423552778281),(950,8892375604548789968948),(952,933483867534552765533872906295),(954,180326685523973),(955,762589200042650530363560067078),(957,7708202052238864384415947920293948),(958,74959821062259764200775732),(961,801735851360952372),(962,3449189),(963,3481957),(964,1148550410023247924),(965,117111747215508),(966,69521425950599287018021011),(968,3449191),(969,3481959),(973,1148557009912316124),(975,626472924587502940611713089588),(977,517250301749860366105068318181662843682862),(978,940945660441241039961792061485),(979,1657386792662171727),(980,572019281996005463),(985,3481969),(986,572025878461734967),(987,8560320643243497398325),(989,1860053722890649650),(990,1153061709319733421),(991,9076798001589942640711),(992,841892322710077077191563845685),(993,544968543817842708),(996,34156213174254881468891177),(997,1148555909729329329),(1001,544968543952085012),(1002,1139531663682142356),(1003,1035949973442117782),(1005,972895731307806868),(1006,1153060609002799278),(1009,1396149973036736519),(1011,3137845),(1012,841856052795360005665344487476),(1018,7748766908019974302307960992096339),(1019,7221379674953011108132994792587316),(1020,3992296229060021175561046928702657148374663188),(1021,628946386297930151885222052014),(1023,8458299659202765941071749430304821),(1024,1878056576125411364),(1025,1711436583985127484),(1026,213858702778372),(1027,1000371018179327176932072497205),(1028,14362288213),(1029,1540300897656692758),(1030,9335174030110768988324),(1031,61147063951927446503109544175716057092),(1032,1540282755446136851),(1033,17531453724441157293981700),(1034,120411020501140),(1035,9408979025202364727508),(1036,1148557009912373438),(1039,1112515566226948150),(1040,93695846661227923003334678),(1041,38387896287285699708321854),(1043,4650222623863016916914412688895564434901418028),(1044,1032519373351505834279147438133),(1046,11474338738489728098345),(1047,1032512118910716580204273639445),(1053,1148550410090381364),(1054,1130506872912248884),(1063,1616862092596797462),(1064,115465993148859566883962927),(1066,9187586560124268249128),(1068,51512777764945384584791770691508035606),(1069,1032507282617245916113484423228),(1070,5192923331761425220960975106777298),(1072,63140905975322333021616137185668841518),(1073,1540287703718486098),(1074,30527590793275403088855048),(1075,9076653872110430920756),(1076,1720444885033271358),(1077,1540282755446382614),(1078,95118830026900),(1079,124826276911204621731070014),(1080,1720444882952806462),(1081,3416421),(1083,37886730283996724974178216680279343156),(1084,1387155418501275701),(1085,9408812373322977894598),(1086,3383639),(1088,3800452665382459850760),(1089,3383607),(1090,3416445),(1091,572019280922140720),(1092,1071984270166614182),(1093,14093884496544566927422),(1096,3800421139084550152214),(1097,11437553313092724973609),(1098,37783433323425292444385340),(1099,114358605643911),(1100,14295408774),(1101,132505111208078),(1102,1130524467246309524),(1103,1711436584253612092),(1104,1396149973036736534),(1105,8892321549808993599661),(1107,1148555359436914863),(1108,3383679),(1112,38388006967749042118557776),(1113,1148557009912430812),(1115,1612349146651205702),(1116,11437553349376742924335),(1117,9408884439714383716527),(1119,8276169015705756950008345565782094),(1120,1148557009912299708),(1123,4685936917164583174191),(1124,3210012724991399206932),(1125,1148519072331514006),(1126,1603336998386032676),(1127,1148519072331612310),(1128,3416405),(1129,13245334264205454065726),(1130,77077544414123640489361580),(1131,38387859380277956240384020),(1132,3088693),(1134,17114587340),(1135,1720444884831944759),(1137,38388006967746290587762729),(1138,2875675),(1140,3137905),(1141,3023207),(1143,3320765255823988736044),(1144,13209409044479287631951),(1148,14020097521898996146268),(1149,544982288182992949),(1150,544965795038658580),(1151,9408695262688423854230),(1152,13135468944695324999685),(1154,9445872497403912134830),(1155,126449676116009),(1157,14832804046),(1159,3416373),(1160,1153060609002676412),(1161,126458198941737),(1162,77078356174462170967818414),(1168,38387896273771052065546287),(1170,3514709),(1174,13208377720165559361615),(1176,3383655),(1177,544994935452770372),(1178,9076626847212990808115),(1179,15384967400829514850324),(1180,38388006967750141026107440),(1185,1715904446934171668),(1187,1391681012522254396),(1188,96766553817221),(1189,38388006873147058443141158),(1190,1396185707164614694),(1194,132505111224456),(1196,9076816018191838306482),(1201,1333121018596024361),(1203,1724930340168548422),(1204,3449161),(1206,38387896201690914952200230),(1207,14021182889409796513869),(1208,2140029502323630850052),(1211,140202632143002),(1212,1387141674270367780),(1215,1481734860644581396),(1217,16980336855),(1218,9335097462319832735908),(1219,108210298332287599078989862),(1220,1396149973036736550),(1221,13134545706772720951337),(1222,15385147569556373020692),(1226,3121495),(1227,3514711),(1228,14020088513050473963580),(1229,14093884496544566927454),(1230,74356280539203979342659716),(1231,10920927384338698674214),(1234,1711437685778645084),(1235,1396185707164639270),(1236,1531278304836354068),(1239,1387177410411552821),(1241,14094753694022032130095),(1244,38387564223370526038982704),(1245,1153058409375523029),(1246,33854018585804027250196524),(1248,140204578291884),(1249,1261054627659563013),(1252,1711436586065731629),(1253,14020088513050473570349),(1254,3514697),(1255,9076770979995937505430),(1256,945901049773382152848377610295),(1257,1108005919353659542),(1258,180325276237865),(1259,1531279404817883156),(1260,1531279404817883218),(1262,140202632241302),(1265,9408979019702054871152),(1266,1711436586065436741),(1267,74355948497810652302508182),(1269,125358554259621),(1272,1333121018595975206),(1273,1139537163924217958),(1276,6003845798770920023015486570676228),(1278,1387155418165714980),(1279,11437229051169768382473),(1280,1711498158918287452),(1281,1603340847884836949),(1286,15385147558010427047996),(1287,102762199935973787097989140),(1288,17114554581),(1292,178676478173188),(1294,66525822763076),(1295,31133566403654604560826376),(1301,3800421139085556785172),(1306,1153060609002676285),(1308,13909417040410885677094),(1310,1720444885033271343),(1311,3210116313280722427957),(1312,3481897),(1313,1265559329550417942),(1314,1720444885033148487),(1315,8377269068684285226894576910385174),(1316,187472101801992),(1318,1148555359906676919),(1319,1878056575655247892),(1320,37783101282035264676986933),(1321,9445881522749001547966),(1322,1139548160517644462),(1324,99143871148965503038455812),(1325,1396146124611698710),(1328,8560320698775009263749),(1330,1607853794636169276),(1333,1711436586065690677),(1337,114361021866126),(1338,126035128835757662777286697),(1341,14295687315),(1343,38388006967749042118574128),(1345,1387176309423513620),(1346,1080977172078903432),(1348,76473745654672370307825840),(1349,120410818969748),(1351,1720444885033271351),(1352,124826276857168573564903465),(1354,1031448570488528965),(1355,11363649245956488470569),(1360,38387490413869084560539692),(1363,1612345295675744303),(1365,11363757328498919055401),(1366,9408979020804318355639),(1369,1071957328440713382),(1373,563017031751532604),(1374,572025880273715260),(1375,12544204851622588293140),(1376,544992186069606422),(1377,9408884439714182652111),(1378,4685981931720245878804),(1379,572025880273731646),(1380,968374535333134468),(1381,1148557009375502524),(1382,118209782145156),(1385,8892371100950437871782),(1387,1612349146651090982),(1388,122058542801046),(1390,3800484172986658922518),(1391,38386900045998382567800838),(1393,1612349146651205670),(1395,812118892016068092316455321604),(1396,828762946816958503),(1397,13577375657532561612848),(1398,9408965512753543889007),(1399,9076626847213796245567),(1400,999900284628361366),(1402,56630687752199),(1404,1711437685778513980),(1405,1148555360443424943),(1406,30528513261094473681895444),(1407,96768231571591),(1409,4685981958111276490793),(1410,38388006886672702141603886),(1411,1720444885033402430),(1412,9076770979996205498439),(1414,1130533264211607716),(1415,9335169525961855828156),(1416,9445881518899099713708),(1418,130868507639794965915443237),(1420,64986552030362043411431559),(1421,1153060608667197628),(1422,950363987329343654),(1425,1153061709319880919),(1431,1148550411634647175),(1432,1022421581367271574),(1434,31131979875570177766735876),(1435,102266125279367),(1436,1657456062096048176),(1437,218256749289476),(1438,13208364209366475661353),(1439,1139540462862303411),(1441,51177306229725842446619849292681216004),(1442,13208364209366676987945),(1444,8377269068686499480202566817071126),(1447,37480722248671019093557292),(1448,1040432131183337622),(1449,170428463505427),(1450,544961945942671368),(1451,544961945942654984),(1452,1153061709319692478),(1453,9445881522747390746814),(1454,633901769136772302178475221033),(1457,140754468642868),(1459,13208332681418425950249),(1462,9445881522749269713084),(1464,13208440776058035019846),(1466,9076798002144061571095),(1467,1477236208819634217),(1471,13134644792563942072388),(1472,14020097521898996146236),(1474,1711436584052031547),(1475,6247229771624791122842045827399686),(1476,9408965508355497582782),(1477,1720444884831576111),(1480,15089675365617135403014),(1483,1148557009375387855),(1484,1153061709319749815),(1485,9408979020803647135934),(1487,13909417045359224873001),(1488,1878069770868924493),(1489,208915598639163),(1490,14021128846212858519629),(1491,8458074317541182559773321685663790),(1495,1612345298024915023),(1496,1153061709319692471),(1497,1396220891536703526),(1498,999917878962077875),(1500,210015244501051),(1502,1612345298225651719),(1503,990910129817288852),(1504,7221379649260275209740594062606340),(1506,140202430939286),(1509,1333088032240345093),(1510,77078319285482021289967806),(1511,1333121018260430853),(1512,66525151658025),(1514,115461676867485035196833886),(1515,15237402456538739040278),(1516,972895727079120967),(1517,1878056575655616589),(1519,4464607518426269147177),(1522,72845935074564917356265607),(1523,132505044123788),(1526,1603336999258103813),(1527,9335137972173134995620),(1529,222105241526313),(1533,4648863265240792809516),(1536,8782892482311230442413473466187784),(1537,1531276106215891012),(1538,1139540462862188716),(1539,4058747605463849050150),(1541,1333122118241820708),(1542,13208332683068297371689),(1543,886432171481282684980134993958),(1544,933473892974127122781447839785),(1546,114361021612165),(1547,8412688192243149996164),(1550,1387141674538803220),(1552,9076798001593164415123),(1555,121510666289349),(1556,8043753310768959438996),(1560,1121517267924459668),(1561,9408961006405808742613),(1562,1396198906136027189),(1565,1148536114828992690),(1566,1148557009912430780),(1569,77078245480472634096861318),(1572,9076798001593969074199),(1573,31133566489221897969254408),(1575,4685743240939995267094),(1577,1860091657988292718),(1578,633902378359595187678180262094),(1579,633902378470248625024578281678),(1580,1148557009912176828),(1584,1720444885033402462),(1586,1148557009375371469),(1587,132505111224460),(1589,1148557009711145135),(1592,96766419599495),(1594,1148554810352271576),(1595,1130507972356915350),(1599,1603350193599430733),(1600,122112871430319654238846982),(1601,99143944944950097314693188),(1602,13208377720165357772847),(1603,1396172513025081391),(1604,108210298300759652438523911),(1605,6287802010311564371225781291073540),(1606,13209345994085242626116),(1607,7261414632850921361004237825884236),(1611,563016480049487932),(1614,131407076188294),(1617,68625127698899583332016240310006505542),(1619,9445881522748464226476),(1620,76776087826073665461354680),(1621,9445872513900143747292),(1622,1031444175731146949),(1627,1139540463332327612),(1628,74357424381469331744276614),(1629,9187514495383337353363),(1630,1612350795918622799),(1631,14093884491596093440062),(1634,9335178527112722612397),(1640,5132066196709777689115737393373368),(1642,9445854497302611009720),(1643,1477237308465381417),(1645,96218475757704),(1647,9076770979996407218326),(1649,1607818055877165076),(1650,16174760113),(1651,4612240023311276949550),(1653,732916120596930428262515286052),(1654,1657421977235603564),(1656,16174932141),(1657,224855966539780),(1658,103366625970308452287348740),(1660,33249260510085932839911446),(1662,76775681840047266204926088),(1663,1148557009912316094),(1664,122058073014422),(1666,38387564200843730399445000),(1667,76775681952659247189049484),(1668,11806479219254102499369),(1670,7969961830873688367239),(1671,224853684822022),(1672,1603340847884836900),(1674,572025880273862718),(1675,1540278906820018231),(1676,1148554810352247000),(1681,1387141674270367764),(1682,563012082606710825),(1683,990910679573217413),(1687,1153061708514443439),(1688,4612231016111485501508),(1689,9445881521099398504670),(1692,9335178527112722571438),(1694,1139548160517644476),(1695,1855529781224308756),(1696,1391667816772050980),(1697,9076770979996205965462),(1698,1121518367436087446),(1699,102763269865144461029916692),(1701,30528992813381748808515604),(1702,314473646385444449263001780294),(1703,3800484181234002763814),(1705,1720444884832075831),(1707,9076798002144061571207),(1708,999917878962151559),(1709,1121518367436087431),(1710,9076838537839242788999),(1711,9335137996365948010660),(1713,1720506457818898526),(1715,1396185707164614678),(1716,1396185707164639254),(1718,1477288986585784361),(1721,9076798001593970188423),(1722,1153060607593439420),(1724,1130525566757953671),(1728,96768768442504),(1729,1441221703773904944),(1730,1400686560898859058),(1731,56630687752233),(1732,1396185709312139317),(1733,1135039063399170237),(1734,999917328870719671),(1735,37783101318059662709833774),(1736,1657386792661942313),(1737,1711436585126035509),(1740,132504909906056),(1743,71334445664062866655125668),(1744,9076798003793396162710),(1745,93091974038219369216114694),(1747,7932955736241568268438),(1748,631424986976148929155907903638),(1749,1148557009912266936),(1750,8818399452329718177942),(1752,9335174032860353724600),(1753,9408961009155191931064),(1754,126457663250599),(1757,1139548160517439581),(1759,1387141674136125463),(1764,16979533911),(1765,563016477431971876),(1766,8523251547150365376678),(1767,7261870235288784176542525006733350),(1769,1837528577726980174),(1770,9408924972660920205478),(1773,1002834799664626950784156082197),(1775,4464566959640202780692),(1778,114860054490519156277485638),(1779,1035927981732978822),(1783,16643711061),(1785,153935319040007),(1786,15436669071),(1787,9076599816267095859263),(1788,131957436235919),(1789,14093884491596093415511),(1790,1603336999258464292),(1791,3800484194429417340950),(1793,527425932572892044605072023612),(1794,1139543212379906212),(1797,180326148710470),(1798,136351858475049),(1799,490943492714561614),(1801,125358017388679),(1802,233649442463782),(1805,1657386792527716400),(1806,9261373532570748764310),(1807,631423777755100336306609701014),(1808,9261373532570816012438),(1813,846771848037433477),(1814,15385156547615750807578),(1818,970653193461077826065112825862),(1820,1153060609606721724),(1821,14093884495994609393686),(1823,13577362146732807004208),(1824,1261055728110870548),(1826,972894631593811989),(1827,5192925804921273141655914981753006),(1828,9335174030110769184956),(1830,504452641725202501),(1831,1612420065151197254),(1832,8707709976289488240677),(1836,1333122117302255623),(1840,38387933023129165116063788),(1841,15975159623998408925225),(1842,188023401275411),(1843,9335137989767267385484),(1844,1612349146651181143),(1846,1612349146651205719),(1847,139103120875733),(1848,1261055728110698504),(1850,1787975784867209222),(1851,15237582624166085640230),(1852,567505785891438668),(1853,1540287703248683030),(1854,13134590742771008118852),(1856,1148538315932745878),(1857,1396163716931960851),(1858,15385147574503101579341),(1861,14315123789751604518916),(1862,111225861386506744732426277),(1864,1531274456545263635),(1866,7010555477762455486575),(1867,115461677083684206663426110),(1868,6896328775944088573362408406745108),(1869,1657386790648406055),(1870,5192928280801130306443336580513926),(1871,77380587552798587014054061),(1874,115457101791187840623108118),(1875,38386900045993434027507756),(1876,855785096552194183),(1877,1022438075987951764),(1878,9335174030110970544343),(1880,9335174030109896794296),(1882,30829305680793252013326340),(1883,1720444884026351671),(1886,11363685274753373151252),(1887,954871434710155396),(1888,17531416839961858464342022),(1891,1148554808674156668),(1892,124833028351988749761298454),(1893,1148536114761842854),(1894,11363649242107862130708),(1896,1153060608667254963),(1897,114859316629765052390809620),(1899,418884249006489676),(1900,4686036006804967055413),(1901,13909417055807471452239),(1902,1540282755446358095),(1903,1540300897388216399),(1904,9445872508951737245872),(1906,122060220588204),(1907,9408965508355497320620),(1908,16980295801),(1909,1396163717401862197),(1912,139103053717710),(1913,1148550411634647206),(1914,10920927384338698674184),(1917,11437445230550093045801),(1918,14093884498193834369086),(1919,1062975421307985957),(1921,36573769570976976991485972),(1923,52894267924096489921495044),(1925,10920936392637465042952),(1926,1616848897383784530),(1927,1477237308465479748),(1929,77380587570814084632207510),(1930,1860038328989442086),(1931,66523675041830),(1936,1387164214124494893),(1937,4686017981958345646118),(1939,1697904892972613687),(1940,9408979025202364735701),(1941,14056914439506230026321),(1943,14093884496544566927407),(1944,222656809050118),(1945,10773132750418941878293),(1947,224854221955118),(1949,31131795439656287464644612),(1950,1121514519010779269),(1951,13134545706773861802025),(1953,1711436585126027349),(1954,1261054628465025046),(1956,1873531533537984534),(1957,162730942472228),(1958,544992185599803414),(1961,33249260523574189116170278),(1962,4612231004563861577748),(1965,1697926335664152631),(1966,1540298698364862486),(1967,169330495414325),(1968,13245334270803194994789),(1969,113949818819361076144414740),(1972,202865264607273),(1973,4686036006804967432262),(1975,11363649245956354228265),(1978,1531279404348096532),(1980,2140070035821533782020),(1981,216057591799814),(1982,1387177408666705956),(1983,1396149973305188390),(1984,1878056575655444533),(1985,1531292598890307652),(1986,1531292599561445461),(1987,1540300898462031959),(1988,33853944789819433645621292),(1990,1333121018059104264),(1992,1261054626384470024),(1994,13134536697925339521029),(1995,13208332683068834127879),(1996,210015244632123),(1998,10920756244804012417032),(1999,11437445226701668032534),(2000,1657386792527724585),(2001,1441214007326769193),(2008,9187564042126802657476),(2009,14093884498193834369118),(2010,1441214007326769197),(2011,1441220607819104301),(2013,30829748429675369062522886),(2015,4686036011203685048382),(2017,222109872152620),(2018,15237582624166085443646),(2023,1612356293946564646),(2028,1261055727171174407),(2029,122055858176063),(2030,1657386791655301168),(2031,15237452008780970213426),(2032,123625283092460846325055492),(2034,1076479072627450006),(2037,115465033918169381509677135),(2038,4685936921012873895977),(2039,100615448576132),(2040,191323345494095),(2041,31133566403653505653219348),(2042,1711436586065633325),(2043,12544240884268099321933),(2045,8560329707622524969126),(2046,208915598770235),(2047,1477228511097069575),(2048,945862663279975253389777682526),(2050,7748766889280406320438368174661726),(2052,1333091880732368901),(2054,563016477566214180),(2056,1387137825308483604),(2057,162730741145636),(2060,891803995751907463),(2062,1148550411634647238),(2065,9408695262138332397718),(2067,1783494178157273166),(2068,1711436585126035507),(2069,12282159236),(2070,13208364209364596613161),(2072,1085497268072390852),(2073,10920963410386737242150),(2074,180326282944580),(2077,855785096552431751),(2080,224855832305670),(2081,572025880273346599),(2082,28715308981103267223625772),(2083,8449613206687674122437),(2085,9445881518900173889758),(2086,74357830281905344559308966),(2088,15680304481935450497072),(2089,13577312605486631723077),(2092,882795696851320965),(2094,1387137825576951828),(2095,14093884496544566591535),(2096,999899734134145166),(2101,1153060608197492910),(2102,118207634522244),(2108,77078356174462170833584300),(2112,180325276221445),(2116,103366643581068),(2117,743160462191173640),(2118,26642366473),(2119,2250741493062791380996),(2120,13208440776058035019863),(2121,1153061709319602359),(2122,631424986976148929156377723030),(2123,111225824493011449615581232),(2129,37782363340203724858834988),(2131,1153060609606852813),(2132,120410818642060),(2133,841887481988622120654861598757),(2136,162738928484393),(2137,968375087236694163),(2138,1333122117772058631),(2139,9187478466036428349572),(2142,114361021595783),(2143,8449599695888791535749),(2144,1121518367771648213),(2145,9408979023553701331164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22425d80bb02ad 0x3ba4049882b023e 0x39414e82a91092 0x30c18a85db0496) (w 0x3a441b902b00ce 0xa9c43383508113 0x176c81583150112 0x1df40e6407180e2)) (q (w 0x15342b182f703e2 0x147408b8ffd1c36 0x1e943fe82290c86 0xf8c1c440898bb6) (w 0x46c3c481a901cb 0x2f3408788470c2e 0x1ecc508811f0112 0x1f1c3e6882b110a))) (q (q (w 0x30c42585eb0126 0x20dc81580671dd2 0x137400588491086 0xc5426c80e90056) (w 0x30c0ab408980e2 0x2ec0368343001e 0xc541658b510976 0x1c603880890496)) (q (w 0x211a044c5d50705 0x1f144228237077e 0x3c2f4808f1632 0xef4151806d109a) (w 0x157c178816305f2 0x92c2f080e907e2 0x10c4242408f80e2 0x21da08bc24b074e)))) (q (q (q (w 0x20ac218846b00f6 0x19c1de829d0126 0x40ac06183b30546 0x20aa08bc24b022e) (w 0x24c16c802d1c06 0x40ac06182970d22 0x8141e2411b8b7a 0xef405d83ff0536)) (q (w 0xecc151846d0af2 0xf1208fc24b0186 0x8c4188800f1d52 0x20ac423843114f6) (w 0x211412580930132 0x212c08d811f0bbe 0x20dc42681171dd2 0x2bfa047c071011e))) (q (q (w 0x1b4007835f0eae 0xc2c06180bd0176 0x22415083a7077a 0x92c42485d5058a) (w 0x336c14e4089811e 0x19c1de80bb0042 0x30c1c3827504ee 0x224424902b0baa)) (q (w 0x126a010c08f0496 0x2794499408986fa 0x2c1432d408f8a52 0x192c563855d0ab6) (w 0x17a43e288a90c06 0x2f3c16086848133 0xc7c17e8ea70dc2 0x3fd404780990606))))) (q (q (q (q (w 0x1f4436d86031f2e 0x24c443e87c7110a 0x7ba047c5e90f8a 0x1c6204ccb0f046e) (w 0xa4c09540bda162 0x2ddc4154117825e 0x1f3c42589cd16c6 0xac42185e70a3a)) (q (w 0x1ff42a78581108a 0xaa442482a7108e 0x29403e8fda8237 0x180424980a70c96) (w 0x3ba431d8b0f01d2 0xb5208fc84905e6 0xc0c18e889f1d4e 0x149468a8c610b32))) (q (q (w 0x11c1c8811f1096 0x19ec28d811b1f32 0x22a43e388850452 0x179c3e687b30f8a) (w 0x2124038884d108e 0x8415387fd0552 0xc741358ac6808f 0x21cc5c0843f174a)) (q (w 0x104a08dc7c7110a 0x1ff405580f52116 0xb2c2828112823f 0x193420382f908ee) (w 0x4be125860907d6 0x2ee4097810311dd 0x2d445ed811f141e 0x37245b180e91056)))) (q (q (q (w 0x46c42582f31dd2 0x2bac422802b1086 0x11c70d86d70b1e 0x1f3446888a90f66) (w 0x8a42f387c70f8a 0x1ff4125867b108e 0x2124038884d054e 0x399a023c0210552)) (q (w 0x124c0378119068e 0x33c4772410385e6 0x260c08180a50712 0x2b1c17c80bc8207) (w 0x24c41b81031096 0xa9c3fe824b0802 0x1f4436d84b9008e 0x2124038884d0bce))) (q (q (w 0x20da08dc0210552 0xdfc4de808f017a 0x2af432a839708fa 0xbe4181831d0e82) (w 0x3fd46308ac71f86 0xa9c3fe824b0c06 0x1f4436d80470afe 0x22a45dc87c7110a)) (q (w 0x1c442685e70f8a 0x46c01082a91092 0xbcc24884ec811f 0x46c415808f1096) (w 0x23e01082a70972 0x33945598d631095 0x9e431680bb05e6 0x3d2c399813502c6)))))) (q (q (q (q (q (w 0x1f443e286db1152 0x1ff412582a50bd6 0x2f61548849054e 0x19540b190332145) (w 0xbe418e8719157a 0x3184563855d0ab6 0x1b404c411b9772 0x1c6410483bd08ee)) (q (w 0x1ccc09a816302da 0x24c41b855b1e96 0x11dc46b40999092 0x14cc08f80992002) (w 0x22a408d884b05e6 0x1f1c3e286db11a2 0x24c2f488370fa2 0xac42280bd1056))) (q (q (w 0x1ff4125808f1086 0x2124038884d054e 0x23e02380210552 0x39642ad8f311a8d) (w 0x12e401590ab108a 0x266425882b0206 0x34f420984d109d9 0x26415284910aea)) (q (w 0x1a8430086090d7a 0x193c326887117e6 0x1b6c46888a91772 0x17b43e887c70f8a) (w 0x2b1c42582f31dd2 0x23c10e8223063e 0x1c442682a70ffa 0x11c01082a91092)))) (q (q (q (w 0xe242498112811f 0x8dc0f78be704e2 0x3b940e3853b00da 0x21241798ee91306) (w 0x4041c440998552 0x1694138886d07c6 0x269418e851b03de 0x2f9c177860315f2)) (q (w 0x226a05ec23700da 0x40403b838907c6 0x11dc08c8115001e 0x1b411b8be7017a) (w 0x19dc1f88ee505de 0x212c2f387c7110a 0x11c04784950132 0xaa44248071109a))) (q (q (w 0x255434f40bd8042 0x1f4028889b022e 0x4d41c48b5707c2 0xc84209878b1516) (w 0x20ac32d82a505b2 0x2f441b80930932 0x23c24a80991096 0x1c442682a70ffa)) (q (w 0x11c01082a91092 0x11e2578efe8043 0xe22038c60f16d9 0x3b5a047c49f094a) (w 0x124420d4099871e 0x40e1968828817b 0x165a08bc4a71ab1 0x176c063411993e6))))) (q (q (q (q (w 0x46e0058cba818f 0xa6208fc00b1229 0x3142a5412f8b7e 0x78e2eb81e282af) (w 0x2d8a102c5d9058d 0xfec3c641b18362 0x9ae17a8bee8423 0x2482138c00b1799)) (q (w 0x2e410b42938aba 0x7ce0fb81f2842f 0x196214ac00b0c35 0x175c27a429785c6) (w 0xb0630189b28533 0xec2163c6710e6d 0x42c1cf434386aa 0xd4628a87fc8217))) (q (q (w 0x1ff2119c2330ff9 0x5343fe4235846a 0x52e0a587fc829b 0x1ff21bec5130ff9) (w 0x141c3fe437f8a22 0xec628587fc8723 0x1ff2155c2ab0ff9 0x8bc3fe42398472)) (q (w 0x8b611687fc845f 0x1ff2031c0630ff9 0x5443fe406180c2 0xa9e15387fc82a3) (w 0x1ff20d9c1b30ff9 0x5fc3fe417d82fa 0x6060c087fc82ff 0x1ff20c3c1870ff9)))) (q (q (q (w 0x53c3fe4185830a 0x5560aa87fc829f 0x1ff20d5c1ab0ff9 0x6bc3fe41ad835a) (w 0x60e0c187fc835f 0x1ff200fc01f0ff9 0x6d43fe41b7836e 0x6f60de87fc836b)) (q (w 0x6420dcc1b90ff9 0x65c0c94191832e 0x5860cb81608327 0x14620afc19702bd) (w 0x65c28b43b3832e 0xad60cb82b4878b 0x9b20cbc19703b9 0x54c26b41dd8126))) (q (q (w 0xfee0c284fc84db 0x179c3e382e3073d 0x6461068190873f 0xfea1ffc37f04d9) (w 0x173c6d943fb8bbe 0x280c3928f808827 0x21cc46880b7065a 0x10e61718f548863)) (q (w 0xa2412281fd09f5 0x3f843d5443f850a 0x24c4647847307de 0x11ae43e8e65069e) (w 0x10fa236cf870e89 0x180c1808d531fea 0xd3c1348eb4887f 0xd345e04473807a))))))) (q (q (q (q (q (q (w 0x8cc031808c88eb 0x60c007447d80d2 0x13461148f16890b 0x13662e280c30f05) (w 0x13b618b85730529 0xc3c08e82ef1c55 0x156c45b411d8186 0x8d411781cc89eb)) (q (w 0xdee338837a89f7 0xfcc19e80c50841 0x14d419d84da89fb 0x142e03b81928a0f) (w 0x6940b6801d15cd 0x1d6c36a8e650e66 0x25a466b805f069e 0x144e2a887a68a23))) (q (q (w 0x35c68b84df14b5 0x1c08c44df8b62 0x42a08cc425084e 0x350c317410b8a3a) (w 0x109e2f083f319be 0x27e228ac2e11f69 0x3dc1218f3b0072 0x1acc09e8ecd1202)) (q (w 0x17c3e388730d36 0x145e3e886db13e2 0x179c3e886db0a4d 0x99228cc13d108e) (w 0x3da293c0ad0486 0x9ea01bc0370076 0x12a46a2403b85b2 0x152e06290b68a53)))) (q (q (q (w 0x2944423835118e9 0xd0442184b115ba 0x384074800f1036 0x11dc2a587db064a) (w 0x173c2548d572182 0x3341f9800b108a 0x4344bb454b8a52 0x171426c82790976)) (q (w 0x305c08e8f3d1712 0x129415285290972 0x123c1c4887b079a 0x8141f9854b0b22) (w 0xd0483644a58016 0x1f6c29484a51086 0xe2443d835d054a 0x8142a58591091e))) (q (q (w 0xd761f988490016 0x1296247833b0845 0x14a61a0815b0e91 0x1902112c3f30449) (w 0x2ecc5c4454b8736 0x40b45b3854d0b66 0x158e0b588831262 0x29822bcc239037d)) (q (w 0x163e1c884b502aa 0x1eea2cbc3410fb5 0x169649888a90fea 0x83e052833b041d) (w 0x151c24a8163181d 0x153c49888a9200a 0x32fc5ec8fc48a8f 0x125451c45bd9152))))) (q (q (q (q (w 0x22a421f45bf9822 0x1f1c3e28707110a 0x1b440d1443f8fa2 0x4f46718f3e8c2f) (w 0x2674686800e8c37 0x32479e83848c5f 0x12544698b708cb3 0x174c66f8d450692)) (q (w 0x243c6d185bc8cb7 0x5b40d286d30da2 0x8a42a78f53027a 0x3ac40cb83508d3f) (w 0x3b440c446d59d5a 0xd141d083a30fba 0x143c1f98009017a 0x206a05ec6751d5a))) (q (q (w 0x64a025c04b0892 0x38c859829f041a 0x39dc30b40e384a6 0x6fc6f381ba8313) (w 0x7b40de41bb82aa 0x12120dec29b0542 0x7b646788cb04a6 0x35021d0c3510825)) (q (w 0x8fc42182610962 0x4d40a5814f05c6 0x3fc59b800e84c3 0x104e096813101fa) (w 0x425a1c7c38f1cf1 0x1f9443183271006 0x1a243aa87610f72 0x4d4406461787d2)))) (q (q (q (w 0x98c132884b05b2 0x33aa36bc23f06ca 0x1c960e781370446 0x2baa39bc3dd169d) (w 0xea21b7c54f06de 0x7fa1d4c30113a2 0x307200dc01d0036 0x2e441c0474585be)) (q (w 0x1d266c785231efa 0x47ff871d0671 0x147429187490e76 0x1d5e0c284f88e93) (w 0x88c5f9825b1efd 0x5ac77988448eb7 0xe5c7c4477d82c6 0x339c7ee8edc8eff))) (q (q (w 0xb8c64b8d931576 0x1f1443e87c7110a 0x1e0e2f487cd0f66 0x52c007830d086d) (w 0xef4178443782a2 0xbc60a8814b2056 0x40ac1af83a70749 0x36c21d3c5d505e2)) (q (w 0x3241c2478d86a2 0x10940a482f1074e 0x3140a442f18baa 0x2c7421043a7884a) (w 0x47c246833d02fa 0x1e3433783152126 0x3d74797411f8baa 0x22fc7cc8cf30dce)))))) (q (q (q (q (q (w 0x1e4c4cb87ad0fde 0x424407d87951262 0x1ea424c854f069e 0x136c31a8eaa891b) (w 0xdf453083410bf2 0x109408f81488c6b 0x55431a411f874e 0x47c426848d1086)) (q (w 0x2c4228011074e 0x10940a4878d108e 0x7b208fc2f10baa 0x31c2178c11f2056) (w 0x8cc03683a780c2 0x29ec680800f091b 0x21343d484952056 0x1e34423811f05e2))) (q (q (w 0x21142ea84250292 0x81c0db411f8016 0x18c2bc4207853a 0xc0c2ae8b0685e3) (w 0x47e155811e8af3 0x3541ab8a431fb1 0x18d60b5870c86af 0x299429581410985)) (q (w 0x152a261c2e70a56 0xe2429c859f058e 0x175c6998565093e 0xab20f1c1e30c1e) (w 0x1c431c83a50736 0x3ba2038c60f0a72 0x206a156c84b03d6 0x1f443838efb13c6)))) (q (q (q (w 0x34cc17c88450bd6 0x15fc24f866b16b6 0x2a5a1cdc60f1dd2 0x206c42185e711b2) (w 0x24441bd90a705b2 0x183c156839b0712 0xab64258ee9172e 0x2d6a0f1c3b103c5)) (q (w 0xe2424f866b13c6 0xdee5cb857f06f6 0x39d43ce852f1405 0x244441582d91a46) (w 0x260c1c4838b18ca 0x206c11f8c891e42 0x1c1c5cb857f06f6 0x1f1c43987d10d36))) (q (q (w 0x12c42f587c51262 0x3ba415681e3108a 0xbb20f1c8431096 0x2b2c1bf82c70ada) (w 0xab42ec81e30a66 0x5d20f1c84b1dd2 0x6fa0bac3670c6e 0x5fc02081cd0296)) (q (w 0x4f44668b5c8083 0xec40c0904c858f 0x1c1c0b5898686cf 0xdee3e289310fa2) (w 0x136a016c02d02bd 0x11aa1c5c37f02a6 0x31fc3ba837711e2 0x21f449882b3139a))))) (q (q (q (q (w 0x1f1c3e287cf10e6 0x2c32159c4b1069e 0x56e2a1815b067e 0x142a020c041036d) (w 0x184467a439b80f6 0x142e43185b507de 0x86c045818b0105 0x14be2a68df90b1a)) (q (w 0x53c036823303dd 0x15040a784d48a73 0x6f40a684848a87 0x12162ed8da8837b) (w 0x1d340ba454b81d2 0x293422285cb079a 0x176c2548315088e 0x178c22a860f079b))) (q (q (w 0x206c2f1867d01d2 0x15b62f1867d1dd2 0xa9c0c180eb0abd 0x157e2d9836c81d7) (w 0x12a418a80e9096d 0xf4c40d856d096f 0x5e60bc83808adb 0x2e400d85d111f9)) (q (w 0x1f1c46887d10d36 0x2e62f387cf139a 0x2d0a2e8c233061d 0x26bc7af81430172) (w 0x211c2448c8711f6 0x1c1c34d882b108a 0x15b42f3823f0fa2 0x425413f830e8173)))) (q (q (q (w 0x50e25485d9088a 0x3c11e815104f1 0x33407382850a0a 0x17440a1461187e2) (w 0x18422e8c611212a 0x31542bb8fe50176 0x110a2bbc5d90cc6 0x19a42e18d79193a)) (q (w 0x3a31bc5d90cce 0xc3c2bb84d91af2 0x15de33e863705f2 0xf6403380630109) (w 0x37e4073858d001e 0xc7c33690950a9a 0x21625485d905f2 0x176430782f30ba2))) (q (q (w 0xfc42bb83f10952 0x1f3438387b30952 0x24c2f588370fa2 0x115405c882b108e) (w 0x1e7205cc5e30ada 0xe222b6c1470d82 0xe222bbc769178a 0x17645cb820500e2)) (q (w 0x38841e6458d8ce2 0x17462ec80e90952 0xabc18785931711 0x9b41c5876d0b82) (w 0x3f7a1c5c37f0952 0x42f4007445b88b6 0x2f9c1c4843507c6 0xdfc0a9838b004e)))))))) (q (q (q (q (q (q (q (w 0x19c40f1438b8472 0xdfc04344359096 0x1f1c21a84311086 0x161c1c540878bca) (w 0x20ac04988370952 0x1b1479987f88717 0x32342958381028a 0x3e142588a031bfa)) (q (w 0xe2c421832d1742 0x814043858d1096 0x21cc49889cd08aa 0x1f3c41b86b311a2) (w 0x24c3e887c70f8a 0x15fc41588450bca 0x4aa043c5e30172 0x1414084807f01ce))) (q (q (w 0x1e41c4407f8176 0x1e685e808b00de 0x2e6119822d0399 0x1b8a084c16315ad) (w 0x1f41c441458ada 0x181c12282c28717 0x1bb435b86a301f2 0x7f476044318456)) (q (w 0x176471081428a57 0x8cc0b181b48287 0x6d617c830f1312 0xa5a2b6c67d096d) (w 0x14e22c6c7451f12 0x2a9c5fd45398a82 0x1aa2c9c74504c6 0x14744cc8d930c0a)))) (q (q (q (w 0x181e17d82e30e52 0x1aa199c3331cf9 0x1fa2035c4790c42 0x136c26a83250b92) (w 0xe2231bc51b0c43 0xb6431b46c5893e 0x7bc1ce83e48c6f 0xe76036808d0792)) (q (w 0x2282008c0110ca1 0xc7425483e716ea 0x2dc47d85d71eea 0x1f1c46887d10e0e) (w 0x115400880350bd2 0x206c04384dd0bc6 0x2dc78188368023 0x21c26e80110d8e))) (q (q (w 0x23542e583708023 0x22ec25a8543061a 0xd60c283911ff6 0xe4401a87b71095) (w 0x8cc1ce4035810e 0x1d9c84683ae86e3 0xfb41f584810dd6 0xcb47ba83330816)) (q (w 0x211c421826f009e 0x1f3c4688873139a 0x2dc01a85ed0f8e 0x2c8a008c8090022) (w 0x222476540358ce2 0xd4425404f830a 0x9543ab40358aca 0xd417188fb1036))))) (q (q (q (q (w 0x441d885650bae 0xc32008c809010e 0x3ac6e6800f0546 0x92c15381852166) (w 0xd600880871036 0x135c28d83250491 0x92625a815309aa 0x19c4038866b0711)) (q (w 0x9341394255972e 0x18c1b884ba84df 0xbcc32884ed02a2 0x442f184550952) (w 0x2321f5c84b010e 0x922046c06d0466 0x71c30f42498722 0x9b41d184770a92))) (q (q (w 0x54c26a81770492 0x4404384b50722 0xa12124c3eb0c3a 0x6418e86bd100a) (w 0x13241728f330b66 0x1c04196898d0982 0x4412488430a3a 0x1f44383884707d6)) (q (w 0xd42f487c710e6 0xd9c2e088a6806b 0xd6c1c442498bae 0x14f408e84451b42) (w 0x1cc26c81ef04e2 0x194405d814b046a 0x115425482490976 0xd42b282550bc6)))) (q (q (q (w 0x202404385d70022 0xac27b881a8023 0x39c80c4035896a 0x1ce1b0818700c2) (w 0x20aa043c2330ab1 0x159402740118022 0x8b410c404f8762 0x15cc0c0831700f6)) (q (w 0x61e1d18d8a823b 0x71c1898dad1dcd 0x2e24147812e84ab 0x206a097c29b11fe) (w 0xa3e2f184550ba2 0x20da097c255025d 0x96012828f851e 0x19f440d84b71011))) (q (q (w 0x3de2012c5e3004a 0x48417d81370276 0x211c6438efb1f3e 0x1b6c383823f108a) (w 0x4401285e90fa2 0xd2470e8666804b 0x3e7c34b82f9019a 0x17643e887071df6)) (q (w 0x4be2e2812e8243 0x1214098839b18ed 0x2c474843eb81d2 0xfae18a83ea890b) (w 0xa6646585cb0531 0x12a407483151876 0x942f1860f056a 0x206c2b6881b0022)))))) (q (q (q (q (q (w 0x33c40940258bc6 0x8a47af87331e8a 0x4dc2cd86db0d66 0x17b43e8869b13fa) (w 0x964238011004a 0x30ec07485c50531 0x9601288088533 0xf3225bc5cd0399)) (q (w 0x17c785881b01d2 0x211400885e308aa 0x17b43e886db0452 0xf36425860f0022) (w 0x130615184550ca1 0x8470684ed0976 0xf3400885e30952 0x2a547a143cd804a))) (q (q (w 0x132644288d11f06 0x136630e85e30ad9 0x11546ab45499036 0x5ac2684559801e) (w 0xf3400888450a92 0x136626c83cc89a3 0x383427684c11621 0x9400885e30cfa)) (q (w 0x134426c861d0bb2 0x5da012c4a9079a 0x58c76543cb8796 0x141422b43cd8e66) (w 0x1fc2b388a688af 0x9344ac407f8176 0x20dc01288468983 0xedc6c840258126)))) (q (q (q (w 0x134602f83db06ee 0x1ad2012c0251055 0x2f2c40280f10d7a 0x128c080810e89b3) (w 0x18ac1c7842e821f 0x16b43028fa11c36 0x8a417289c90a4a 0xa2e7ee828a871f)) (q (w 0x16602c90091ce1 0x204c408831d0515 0x96c3a182fb0452 0x1a2a145c0d7071e) (w 0xa2c7418b550066 0x35c1c7870704b6 0x1f1443e87cd0f66 0x8a402c87c7110a))) (q (q (w 0x179c3e886b30db6 0x8a41c780590dba 0x1f4436d86b30e0e 0x1f1443e87c7110a) (w 0x35c2f387cd0f66 0xa2e21a80248067 0xa2c41b81eb1095 0x3a0f5c689004a)) (q (w 0x140c45d89c102b6 0x267a0adc271165e 0x56c63b884302c6 0x1c942c9415b84e2) (w 0x56c42282b50912 0x24c4096857701fa 0x1f443e286db0d36 0x9432185e30bda))))) (q (q (q (q (w 0x44171861d05f2 0x206c07484a903d6 0xf3441b412d9012 0x17b43e886db0126) (w 0x44096881b0496 0x2e5c03886c4825b 0x1c62ec86711736 0x1c20adc1391d15)) (q (w 0x212c41b867103c6 0x2112038c0250d12 0x19b4138854d167a 0x3e220f1c6010b56) (w 0x7ae313862508f6 0x2d540cf801502b5 0x15fc42186e30efa 0x4e43cc8011004a))) (q (q (w 0xfb47988408802b 0x2344323832d000a 0x12a40f1801504b6 0x17643e289310c3a) (w 0x1c43e886db110a 0x442f487c705f2 0x26a209cc837025a 0x4e400b8f952012)) (q (w 0x1f4436d81e3002a 0x1f1c442887311a2 0x442f487c51262 0x176417c80710c3a) (w 0x24c09688370952 0x7643be819e802b 0x78c7fa86251086 0x24c41b85d90952)))) (q (q (q (w 0x22143e886db004a 0x17a43e289310f8e 0x1c4172861d0022 0x5617c812d002a) (w 0x9440d84350041 0xb8c010881a825b 0x1c5c191812d0273 0x4b600a85ed0fa2)) (q (w 0x15341a480cd1c3d 0x5ac1bd86610512 0x56e3e887070bb2 0x67c364877d1085) (w 0x4d47068272833f 0x211413885c5033e 0x9f401285e302b6 0x187416c86db0f8e))) (q (q (w 0x44191807105c6 0x17943e88717002a 0x2072038c4a9025a 0x19c456582c71732) (w 0xb643e38873004a 0x17b43e887170646 0x2092096c0150022 0x4b4207415b862a)) (q (w 0x12a4012830f02b6 0x4e4191412d80e2 0x4b42f687d10e2e 0x2cbc0c8412d802a) (w 0x19c442541399de6 0x3cc144415b855a 0x1b6c3838f0b02d6 0x3cc0d141918fa2))))))) (q (q (q (q (q (q (w 0x2d4c5e788130dba 0x64442281391086 0x1b6c383827d00e2 0xc8c012815b05ba) (w 0x1f4438b80150022 0x24c41b812d0bca 0xc8c172815a80e3 0x442f687d10e2e)) (q (w 0x560388015004a 0x1c68148e851f11 0x92096c47b0b19 0x2e120adc01102b6) (w 0x100c133419185be 0x96e049828e833f 0x377a145cf890c45 0x914038428f816e))) (q (q (w 0x1c644285af0b6a 0xc6c0f584a903c5 0x176430e82f905f6 0x428c03841e38446) (w 0x198414183b7048a 0x1f1c44281e306f6 0x1f1449881f502d6 0x1c611187d10e0e)) (q (w 0x2e846068f850ddd 0x20dc0b5875b00e2 0x15fc049815b108a 0x1f443838015004a) (w 0x1f1449887c711a2 0x1c6008825b0bd2 0xdd40ce80570135 0x1a1a02bc0b1105e)))) (q (q (q (w 0xb8c2d18057025a 0x140c80e802b0692 0x15fc111821d0972 0x27343e8869b0f8e) (w 0x67c3b5402b8f9e 0x84171813d14ea 0x1a6c00a802b1086 0x56c2f687c70fa2)) (q (w 0xae03880250022 0x20047c2868f174d 0x2734468821d065a 0x17b43e38ba10f9e) (w 0xa3c0f18b1480af 0x8740ad900d05c6 0x1f1c44287d1002a 0x15fc2f687c51262))) (q (q (w 0x440498837004a 0x9c204dc02b1036 0x14d41c48615093e 0x159423281390a1a) (w 0x1d6c1d786ee8163 0x4b61968199033a 0x1ba41d7819b13fd 0x4b42638a4f0b66)) (q (w 0x24c26e857f065a 0x273443987d10e0e 0x17b43e38ba10f9e 0x210c40d801508f2) (w 0x20dc015809b0162 0x1c40ad861d0126 0x210c02b8011004a 0x20dc015809b0162))))) (q (q (q (q (w 0x44049815b0c3a 0x460128071002a 0x1a6c38382e3017d 0x20aa00ac2ff05f6) (w 0xb8c73140118022 0xbb46b980de8057 0x183c1f985d915f6 0x38484a40578922)) (q (w 0x1c62ec82f9010a 0x23f403081350369 0x3340778175212a 0x211c02b80711142) (w 0x183c2ec80110bc6 0x1f343d987d10e0e 0xac440d84a90bd2 0x15c65640858bc6))) (q (q (w 0x12a427585751422 0x178c33e80850022 0xc3c1198a7280af 0x199c331807d078e) (w 0x18c007408598aa 0x1f2c045409b80c2 0x2cc39488a08163 0xd94806899901de)) (q (w 0x22a05fc9c905c6 0x11dc1ec861f0416 0x19a43138df90a5e 0x4415282f9063a) (w 0x2ec0a58370825b 0x184209cc317061e 0x14bc09883d90162 0x4b409c86691bf2)))) (q (q (q (w 0x212c05f85870136 0x12a404286010c1e 0x22143d988471036 0x1f1c3e687070d36) (w 0x15c2ec85ed0fa2 0x15b4307854a80af 0xe2202bc0570bc6 0x31945cb90c3090e)) (q (w 0x3f400740b18bb2 0x1bc03080630222 0x2fe11c8d99091e 0xe24007806f074d) (w 0x226c4e041118502 0xf8403e82190cda 0xe2417c81630ad6 0x8e405f88a114b6))) (q (q (w 0xd940558a1101de 0x1c1c34d881b1096 0x442f480b10fa2 0x1132096c0570bb2) (w 0x6e2024cdb50092 0x4420adc15306fe 0x442c38a110472 0x161c3c4800e82eb)) (q (w 0xfcc2ec81751ae6 0x4b602b812d0022 0x4be2ec812f053d 0x37a0bac2ed01bd) (w 0x124445382ed00e6 0x66600880570c1e 0x9c439486011331 0x67607788a08337)))))) (q (q (q (q (q (w 0x73c0ce82f90335 0xd9405984ed1622 0x206c425900d05c6 0x1c1c34d8885108e) (w 0x17642f687d10f8e 0x178c0cc867d00ae 0xd84129800e8333 0x1764566844d2046)) (q (w 0x28441c4419b830a 0x67e0628bbf067a 0x295400785450209 0x1134189830d06c2) (w 0xfcc2ec8acd0336 0x3bc40cf8ef10c1e 0x15b4008819900ae 0x3632082c1990bc6))) (q (q (w 0x15c1f9810506b6 0xe22082c1990022 0x242c208800f067a 0x17646ae83f11422) (w 0x44082805707e6 0x1a41198082820b 0xc3c070800f00c6 0xd6c2268d73024a)) (q (w 0x4142b882950bb2 0x15e00883f300ae 0x58c3708b3b14b5 0x6740db82ff05f6) (w 0x1f4c09a80190e0e 0x17b4171900d0fa2 0x7340e7881b1096 0x92417b82b109f6)))) (q (q (q (w 0x178c09685650762 0x4402b80b10bb2 0x2b0c03a83888107 0x284405d82790b92) (w 0xbdc0e6814b054a 0x4b42b283b10492 0x4402b85d90106 0x16140c084b680eb)) (q (w 0x42fa041cef3096a 0x1f5c6c64105818a 0x441f9831501d2 0x1d402b804f00ea) (w 0x3e7c6248562809f 0x206c422860f0bb2 0x1f1400883f31096 0x13c2f387d10e0e))) (q (q (w 0x206c090884480af 0x13c2f385e30cfa 0x5d202bc0570c3a 0x212c24884ed1aba) (w 0x4402b83f30bb2 0x5600a802a80af 0x15c40d85ed0fa2 0x3a4097402b809e)) (q (w 0x58c07488ca80af 0xad436d82290e66 0x178c42385ed0fa2 0x3632015c02b009e) (w 0xa640c9407584fe 0x232c2e2804d04aa 0xc540748d8d1876 0x1f4400a881b056a))))) (q (q (q (q (w 0x13c1f985e30bd6 0x4401580b11096 0x2c63c482808057 0x11341c480431b31) (w 0x2c400780e71ae6 0x38342654043887a 0x1fc13d40b18bc6 0x3c2c09a8845054a)) (q (w 0x1b6c42382291e96 0x3834008802b00be 0x206c2f487d10bc6 0x2844021404f809e) (w 0xac1f985d907e2 0xac010804f0022 0xe2c045402b8952 0xf841c440439b32))) (q (q (w 0x8e46cc8043009f 0xc1c100864e8087 0x1924541864e80ff 0xe242538ee48243) (w 0x49629f85411306 0x4b62e182f50c75 0x1f444d84a720c1 0x3632097c0e907c2)) (q (w 0xc44026c193009a 0x2f5414f82a1092a 0x5d62f085c30b8a 0xc0473187e3211d) (w 0x6063e887071126 0x64e5558f6f1f11 0x104a0ccc4a90f35 0x66e033806d061e)))) (q (q (q (w 0x4420cec3370391 0x67e53d8239025e 0x60e03081832031 0x13520dac3511d59) (w 0xc5402b41c98722 0x17e202bc00b0556 0xaac1d041e386fa 0x237c3ff87ea83d7)) (q (w 0x53c6cf84da83eb 0x279a100c2350a6e 0x338c4c5420b877a 0x12463b4249827a) (w 0xb343338e9d0b86 0x174c005831501d2 0x129c82340498ce6 0x19bc853808e84ab))) (q (q (w 0x134a12dc60f0f36 0x32ac2e08d5f005a 0x96c42e402d8a66 0x113c1f9860f0cde) (w 0x4f434a82668503 0x1a6c4548120851f 0x113c05e8618852b 0x19d4287802c817b)) (q (w 0x65c2548048805b 0x3fcc2da8afc8093 0x28d41244299827a 0x349c19283450156) (w 0xfcc225844f1862 0x19d43ee81c7005a 0x71c01688431056 0x20aa156c6750fba))))))))) (q (q (q (q (q (q (q (q (w 0x19d415683511376 0x210a156c00b108a 0x2b3402542c784aa 0x153c07d8fc30cb6) (w 0x954421884d108e 0x30c469388990502 0xfcc860844b089e 0x20ac00588450ba6)) (q (w 0x187423f8741055a 0x3464421404b88ee 0x9244224255909a 0x30c419280ab058e) (w 0xb8c00590c10896 0x180c0fa42819056 0x1254155884d1036 0x430422786f51866))) (q (q (w 0x20ac1a882e307e6 0xd7442641f58502 0x213401f82c68503 0x2c422884706ba) (w 0x1254227884b05c6 0x7d441590c10896 0xfe23b804b1096 0x2a22025c02d04a1)) (q (w 0x3b841c4856f07c2 0x12c1a8822f1306 0x7d633a87dd038e 0xbe40928ed10e31) (w 0x23a44cd425188e2 0x18f428d860115d6 0x58c12882d90c82 0x18d440d82290312)))) (q (q (q (w 0x3b92128c05f108e 0x206c2448251092a 0x41ac0e388470c6a 0x7d4005884508ee) (w 0x240af425188ee 0x17c44c28cb905ea 0xa6c2e485cb167e 0x3a40528719024a)) (q (w 0x206c2e9847105f2 0x12540c481630c6a 0x2c422805f0452 0xa543d6415f908e) (w 0x1e842988aeb0f72 0x59c0af82e11e6e 0x187423b84950312 0x2114423854f0452))) (q (q (w 0x57e02f88430016 0x111c17a85c31989 0x11dc0af80e91dca 0x211c31a881b0ba6) (w 0x57e421800b108a 0x11c416c81250c7d 0xa8414d85c505f2 0x125421d818902c6)) (q (w 0x211c31a881b0452 0x170c02682a08313 0x2bc417a8d39167e 0x174c00581251a02) (w 0x17cc02f818901d2 0x174c421825102be 0x211c31a881b0912 0x2c422847703ea))))) (q (q (q (q (w 0x1bc422d8480809b 0x3cec3508ecd0ec6 0x3d4c1c9833702ce 0x12c414c840d01f6) (w 0x211430e854f009a 0x211c11484890016 0x210a026c47703ea 0x96c28d82d9051e)) (q (w 0x13442688b31182 0x122423b800b108a 0x1f0416c8cb6809b 0x1fac34d88d110f2) (w 0x29465f853f0fe6 0x30d42de40fb892a 0x33b20afc3011106 0x4d43cc81b90a62))) (q (q (w 0x1eb47af89fd0d42 0x5bc04d815f0de2 0x211c2a7870d02c6 0xc0456280fb015e) (w 0x174c2fe82ab1036 0x7d442384890c3a 0xdf4005884508ee 0x14e20c4c04d1086)) (q (w 0x3ec40d425185ea 0x3f409482f9077a 0x8b403d8a850136 0x294253853f180a) (w 0x3ee42382510876 0x19c1e19019001d 0x26c1098a850116 0x8b4095813101fa)))) (q (q (q (w 0x5540dc408b80f6 0x384073809b001e 0x4a61be822d0116 0x1f4033809d0195) (w 0x14fc07f8389022a 0xbb43ea8c05039a 0x1c340b189830252 0x94407d8ee51036)) (q (w 0x1004421837d0312 0x11dc0fa8847009a 0x1b7a04ec00b108a 0x3dd42d683e71612) (w 0xaac07485470e96 0x2d4c34540fb8ba6 0x1bc43f98c810e0e 0x85c4638cbf02e6))) (q (q (w 0x8fc180870d02be 0x3ec40d40ff8962 0x34fa07dc48901fe 0x111c2a3832d07ce) (w 0x3fe2e982ab01d2 0x320419987410901 0x5cc0b786f10f02 0x626258870d02be)) (q (w 0x11640c480ff1035 0x122430e80fb092a 0x1e3c3f590048313 0x454091829e8427) (w 0x280c16c851b167e 0xaac10988731f02 0x11d45b84123892a 0x1fb446888730f22)))))) (q (q (q (q (q (w 0x85c65f81730fd6 0x206c11f83010e1a 0x10ec052806f0246 0x12c424485d3092a) (w 0x7d4423800b108a 0x3c014839c8247 0x4541d380fd0136 0x8cc17a81c70226)) (q (w 0x2524007402980da 0x22c07080e70136 0x146c602822d00f6 0xc04386822102c6) (w 0x48c0148ee51036 0x2c422809d0312 0x13423b81f5108e 0x1340cc884c809b))) (q (q (w 0x962026c03f08ee 0x1fec19f82370196 0xf8c0378c670756 0x22e09783890a6a) (w 0x2c074811b13a6 0x28440d850f0ba6 0x100423b85951086 0x28204ec84b0c86)) (q (w 0x186c12a40a19fda 0x211442582e3013a 0x167a04ec4890016 0x1bc29a8c670afa) (w 0x14dc72340cb87c6 0x29477281c7046e 0x38a065c12f0196 0x362e9800b001a)))) (q (q (q (w 0x128408082d11b19 0x17cc006808b07f2 0x143c00580e90196 0x11dc32180a11036) (w 0x2c422884b0802 0x27604e85951086 0x274426804909fd 0xa7a04ec5951086)) (q (w 0x94c1f1806f024e 0x2c04583890422 0x22e09780e90ba6 0xfe425080751dc9) (w 0xd1c451820a80eb 0xf8c037806318ce 0x1d41c480430116 0x174c0058239025e))) (q (q (w 0x1d607482ab06a2 0x1d2045c32f0289 0x1d632188470802 0xd94180886f0de1) (w 0x122421280751036 0x11ec23c84771096 0x1d6423809d1096 0x3dc00780cd1841)) (q (w 0x9840dc805100c6 0x2c42285d304fe 0x12241b286f90d62 0x1b4050c3a7032a) (w 0x206c11a83510016 0x12a41578d2f03d6 0x27403a884d0ce6 0x363a03ac84b108e))))) (q (q (q (q (w 0x153c53f893907b6 0xed47b48fdc813b 0xc0c04e82d507b6 0x211421288e305fa) (w 0x276114884b0016 0xd940b58e150ded 0x8a400588451036 0x213425483ea8197)) (q (w 0x32c2bf800b013a 0x276425848905c6 0x3a437981e31085 0x3b6433c881b0556) (w 0x211442585d30c86 0x50a065c57f0016 0x2e625489dd0172 0x4a40dc82331381))) (q (q (w 0x3c038816302aa 0x3340738285050e 0x2c057809b0172 0x8fc254857f0ba6) (w 0x1bdc3d986f11106 0x3afa038c37d06ca 0x134c0aa81af035a 0x1804051851b09aa)) (q (w 0x2c04285f90b82 0xc3c56c408586fa 0x282051c9dd039a 0x8cc0e3881b0016) (w 0x12a4425819b0146 0x26c0dd800e8143 0x17cc05080e101ce 0x210c1be8071010a)))) (q (q (q (w 0x2c20085d303ce 0x213425480571036 0xb8c244857f0196 0x11e403a809d1096) (w 0xfc026884b08f6 0x143c2e08e9e807f 0x165429d88430c72 0x82a025c6750096)) (q (w 0x2cc414d854302fa 0x15e2d6888a809b 0x360201fc03f1091 0x153c4114071845a) (w 0x21617385b680eb 0x17746ae858f001d 0xcbc840409d87e6 0x28e4a38d228143))) (q (q (w 0x44411682ed1209 0x260c0148ee5094e 0x260c0cf40298922 0x178409789ce8173) (w 0xcbc4bf80a08197 0x172c1cd8da68143 0x101a070cdf51b1a 0x1aac46888a900ae)) (q (w 0x3bc410140578d5a 0x38e1f98d4313a6 0x3bc2070c0e10261 0x73207ec85d048e) (w 0x44603882ed2112 0xbb4119814d0739 0x44603380710222 0x129c226812d1a01))))))) (q (q (q (q (q (q (w 0x49478980a706b6 0x3a402641158bba 0xdf42e983bd0556 0x2d4c7af8c8a809b) (w 0x46e11f87070d36 0x46c3aa86af0395 0x1c34562817302de 0x2dc026881b0602)) (q (w 0x2c422844f1056 0x7ec73041239086 0x3d7c6a9823f158a 0x1c1c34d88a91036) (w 0x1d543a58751009a 0x28420583dd07b6 0x210c1288123065e 0x2c422854f016e))) (q (q (w 0x222a026c44f1056 0x4846d182d50c12 0x22dc646833306a6 0x24c445487310f0e) (w 0x1d543a587510d36 0x13419684b10816 0x211442380b70a9e 0x2c01f84251056)) (q (w 0x1364268849089e 0x20ac091c74f1095 0x2124227803f024f 0x3a4070404d809a) (w 0x59c0f981a28253 0x4be524840a825b 0x1ccc8088f5f012d 0x1b6c34d88d11e8a)))) (q (q (q (w 0x36443dc87af0d66 0x20ac05b80a10452 0x2c422854f089e 0x16b42d88d4c812f) (w 0x153c205840706d6 0x1d2c3048c528143 0x125450782d501c2 0xa543a540e1884a)) (q (w 0x3a407080a10eaa 0xf741ed86351036 0x113c41580b7012e 0x2c42288470a9e) (w 0x1c1c0b58304812f 0x5b460340a18d36 0xf6c205820906d6 0x13404b884c81c3))) (q (q (w 0x1cba026c849007e 0x174c5ac830f0a82 0x2ec440d40978cde 0x146c61e82d910f2) (w 0x1d4434d87871406 0x210c196840b0eaa 0x2c422866f012e 0x48c227882b0912)) (q (w 0x2124227803f1056 0xdf42fb404d809a 0x183c1f980fc8287 0x45e08b800e81fb) (w 0x109a0a2c66f0449 0x3a4005865b05f2 0x35a406680e282ab 0x11241a481cb0e0e))))) (q (q (q (q (w 0x211442683010a9e 0x2c42a82ab1036 0x2dc2071c3f30ba6 0x196c1a480cd109e) (w 0xfcc2e983010892 0xaac0aa41738a9e 0x211442681731036 0x211c00580e31086)) (q (w 0x19bc0a280fc81c7 0x38e00580e3040a 0x102c20383ed170d 0x57c6f986f10e96) (w 0x8fc180848900ae 0x206c422884d1056 0x2c25c88550556 0x2c42240578ba6))) (q (q (w 0x20ac24489d681fb 0x57c3a58843028b 0x15c07e881b109a 0x125407f415581c6) (w 0x20ac42180fb0912 0x15c07e8155109a 0x2124026803f01c6 0x315c1e3808c80af)) (q (w 0x12a45ac8b23061e 0x36ac0d9866f0016 0x212442380570122 0x3bc7a44057809a) (w 0x180c18080a30ffe 0x364a046c2e3047e 0x1f946438cbd19ce 0x1a6c2d586ff0f1e)))) (q (q (q (w 0x8fc1b280a30d26 0x19e40a140a385c6 0x3cac45840e38ba6 0x3ee28e88f90a9e) (w 0x214c0518e45013d 0xfcc005808d10ae 0x206c1558698813f 0x212c071809f0cf2)) (q (w 0xd74425409f908e 0x13402b809f01c7 0x20aa04fc849007e 0x212c04f80ff8e9e) (w 0x215202bc03f00ae 0x2ac1e7409f8556 0x3c44c85968287 0x174c1078d5b015e))) (q (q (w 0x1a7a057c849009a 0x5ac0a1881b01d2 0x12c407d85fb1096 0x211c4268843027a) (w 0x2bc02f800b108a 0x212402b804d007e 0x1d543cb85ee815f 0x1dda050c0a102d6)) (q (w 0x4044181831d02da 0x1b6c34d85bd0e66 0x3ee11487550e96 0x16c46c885a50f59) (w 0x101c07085b50b5a 0x206c11480e901f6 0x2134423854f0142 0x174c422882b0912)))))) (q (q (q (q (q (w 0x15c026803f0016 0xf12050c0af1092 0x2460058091012e 0x13402b80a101c6) (w 0x24442580ff1092 0x15c0268849007e 0xb64353404d8142 0x2dc1008537029e)) (q (w 0x24610a884280af 0x2134425808d1035 0x113c37a81b50556 0x25e287808d87e6) (w 0x8242d6855b1aa5 0x1ac44928df3080e 0x1b5c37886f91152 0x48a050c00b108a))) (q (q (w 0x28440d82ab0f1a 0x25c426882b0912 0x83c6a240978ba6 0x143c37a819701d2) (w 0xf842cf40a1812e 0x124c24583890ade 0x3924299804b05da 0x48c415850f0cea)) (q (w 0x12e04b80a11056 0x46a046c3510119 0x1c1c49886530282 0x1d2c3a8819d1a96) (w 0x122411f83010eaa 0x206c0a284b1065a 0x210c42688451056 0x174c005878d0556)))) (q (q (q (w 0x234093808d0096 0x13405e8848811b 0x2124026844f0daa 0x149c5f68b34812f) (w 0x12c44f88f8d1efa 0x1e144228843027a 0x1f943ef86db0d36 0x25c42582e315f2)) (q (w 0x2124005803f00be 0x2124026808d0096 0x12c048884d007e 0xfc424804d011a) (w 0x1a6402483508097 0xaba046c6731866 0x19cc155881b00ae 0x124415850f09fe))) (q (q (w 0x89a024c08d09fe 0x7ac40d40578ce6 0x5143aa869b135e 0x15c425882b1086) (w 0x1240488049011a 0x134025803f011a 0x424651403f9092 0x1261a7854f1262)) (q (w 0x180c1aa84990dbd 0x1eb48298f0e8097 0xf743ca8931139a 0x364428887b0809b) (w 0x15c448540578452 0x25e25a81c8811b 0xfbc44f89951cf5 0xa5c3968e0a8143))))) (q (q (q (q (w 0x1dbc2918f7b0146 0x35c050849d1cf2 0x28e1a78af505c6 0x12d40c2839109f1) (w 0x21f473c886a815f 0x26bc51f86f106aa 0x2cd205ec68905c6 0x170462140e19efa)) (q (w 0x375427c88890e9a 0x10c2071c185062a 0x243c44280ad00ba 0x2a437f88c903ee) (w 0x35c6c48301189e 0x2a630182e3047e 0x180c57c8e0f0c49 0x99c0ec808a81f7))) (q (q (w 0x221414b89371f02 0x1632045c2e3121e 0x99c1cb8a3d027a 0x1a4c14b88a9010a) (w 0xb8c35686ab121e 0x61439e410981ee 0x48e4b386488237 0x44a093c31119f9)) (q (w 0xcf41f241138922 0x1a40a683c9005e 0x1bba017c23308fa 0x1fbc40383271006) (w 0xb8c38a87e10ea2 0x506184881a80d3 0x175404f4143908a 0x221c6fd80fa813f)))) (q (q (q (w 0x363c8288068829b 0xc0c17e8887092e 0x8a417187a911c6 0x3f408f814080d3) (w 0x294c72788428283 0x1d7418788190f26 0x206c24a80d70866 0x173c337879b0f7a)) (q (w 0x504426811f069e 0x212441b80fd0922 0x62c10c411f807e 0x734116807100f2) (w 0x123403b830f0cba 0x19c017825880f3 0x47c4254141818a 0x3bd438e8a58823f))) (q (q (w 0x1b44395873b04d2 0x1d4c24b83dd0d56 0x153c3d488871a0a 0x2ce20a7c05f069e) (w 0x2d2428d8ca70f5a 0x183c33788b30f7a 0x206c2ea814f109a 0x2c422834f1b0e)) (q (w 0xfc41b82290d12 0x53e424884b0922 0x1b443d68ef506dd 0x1dc09882f9038a) (w 0x34040e782f501be 0x1ea44438495092e 0x17c24888450452 0x210c25887c881bf)))))))) (q (q (q (q (q (w 0x146c52988190a9a 0x213433788b3062a 0x2c422834f01be 0x206c2ea884b0922) (w 0x20dc0a780cd01ae 0x20ac08f8849007e 0x211c01f88370d12 0x47e7f781ec81bf)) (q (w 0x29ec08f809b0281 0x212415580df0c3a 0x1243ec80fa8263 0x144a024c4970932) (w 0xd920a0c92d11d6 0x1d4c378872b09de 0x35c05183db0aa2 0x732051c34f1db2))) (q (q (w 0x1c603e80710cba 0x242c062802f00ce 0x213418a8131023e 0xaac53d80490136) (w 0x100424a80a31036 0x2c42280df05c6 0x12601f88371092 0x1c8432b83dd0671)) (q (w 0x343c303837706ea 0xd944bc831f01ea 0x1cc43d988a104d2 0x1c1c359869b110a) (w 0x10cc3b087590eba 0xd3c17180d715ea 0x19c25580708147 0x26c48580c5005e)))) (q (q (q (w 0x29ec18a8131023e 0x2134051881b0556 0x37c20080490f52 0x20dc424800b108a) (w 0x3e82017c847007e 0x53473c83dd0a46 0x1ec43f6889f1fba 0x8a469285110fbe)) (q (w 0x2c422840105c6 0x1a6c43e850a8093 0x1cd439585510a46 0xd3c4ea80571f42) (w 0x349411485110f62 0x335c0238e6880af 0x1b6c3988793034a 0x146c2c087610eba))) (q (q (w 0x18141f78a6b10c6 0x3c32023c22900be 0x3b5c313877b0b5a 0x15c1ed83dd008e) (w 0x349428888430fbe 0xd3c02482e30452 0x20dc00588450802 0x212406f802f007e)) (q (w 0x125c054402f908e 0x27c40d40478f6a 0xd3c4158843147e 0x36c005884505c6) (w 0xbc41b884908a2 0x1dda024c03f01be 0x1a6c399808502ce 0x2dc30b83570db6))))) (q (q (q (q (w 0x8a4415806907d2 0xfc41b88450092 0xb8c01788490016 0x2f2017c84701be) (w 0x1d3c23c847b01ae 0x19c85480428093 0xfc41b405780c6 0x175415585f880d3)) (q (w 0x49c0de820a80e3 0x21604d8239037e 0xda2051c057001d 0x1ec030856f07c2) (w 0x39bc3ee80430712 0x212c24882391dc2 0xd3c2198047092a 0xbc1a8857f007e))) (q (q (w 0x265c005884501ae 0x21240348d890e0a 0x31ac12e40a99056 0x213442580bd8c1e) (w 0x20d206dc0a9005e 0x213206fc833102e 0xfc06f80db0b9e 0x2124054802f06a2)) (q (w 0x284422e804281b7 0x35c1b286f90d62 0x15ac1f085a681bf 0x284411c80bf0712) (w 0xd4442680df0156 0x20ac4248069005e 0x1c440d80a901b6 0x2a6424802f06a2)))) (q (q (q (w 0x206c42280470091 0x1a4344802f0afe 0x1c405488490016 0x126424802f06a2) (w 0x15fc42580471035 0x1a401780490cea 0x124339884d1092 0x212a023c02f1092)) (q (w 0x212401780490cea 0x40ac062805680e3 0xdca02bca7b010a 0x3fac19680f30e46) (w 0x1d643f588431cf6 0x2dc045809f0e5a 0xd3c415845107d2 0x211430180690afe))) (q (w 0xaac02b80ff0016 0xfc1a880470baa 0x2124024867300e2 0x124339884d005e) (w 0x23c02f1092 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,139102516093015),(5,2040039),(6,9187446923794593243177),(8,17114497145),(9,15090913876957219430418),(10,1950127361819582505),(11,544973491284549637),(13,1387146622072692741),(15,136901613223976),(16,1499188),(18,140203840405625),(19,14228693133),(20,633901773527610872454391676968),(21,17114521721),(22,626472924403035518565576253481),(23,16107110453),(25,38085775548876929548869673),(26,6937351681630947822201299899441204),(27,153936392781831),(29,828752501322260532),(31,14429388853),(32,574460400068223070638363279400),(33,132505781993512),(34,4686036006804833140821),(35,8053497896),(37,38388006967746293205229647),(38,13245271212161403379789),(39,132505782591692),(41,1139547609486762036),(44,89470841220007243649720325),(46,114859316620756203868667949),(48,9195020328),(49,9195003944),(50,1022631564349912296997626748969),(52,8053768245),(53,61147023387112168762206374225057808428),(57,127008022519848),(58,38387896287284599861149758),(60,631421963776057062663436427304),(63,115457101791179044060307503),(65,631423777865821340842898915368),(67,113811064422440),(68,1576312102153994317),(69,1032479776197380110303776538644),(70,1148549312122953941),(71,140202699579596),(72,125358553079849),(73,8120885333),(74,155037179535383),(75,1062976521021718568),(76,418884249006514254),(77,9799016488),(78,69823915691447922885541928),(80,37782732320128344095424534),(81,8892289991622293241896),(82,14967038156),(83,16980353230),(87,9076870067985376010280),(88,9335011868081341759529),(92,9335137987019025080360),(93,12685000756),(94,9445881522749001572565),(95,1085484621943177256),(96,117107988783156),(97,10000310324),(99,140754602909879),(100,117107988668468),(101,8892303539258707599510),(108,4706086072894101286256379634688020),(112,51177813393951385548995943207044005892),(113,5172623588277066692124414475427880),(114,132505782591694),(117,968374534258720808),(125,114852638899383930905542716),(126,2039910),(129,126039962567322489536028725),(130,1031445275377049733),(131,126037305659656299185086516),(132,2576175538526974664718821697421320),(133,1032507282617142326724179435561),(135,140202430595124),(136,9335133446580590387240),(137,139102516527252),(138,77380587548294986648182934),(139,972895730904744068),(140,1139477233024032821),(141,72846340961463739788476456),(142,140203236122664),(144,115463779539564123392483348),(145,38387896273766103323918406),(146,1139541013222318263),(148,8486502191233922162729),(150,945894399795930544750801002504),(151,3394583759515912667144),(156,9408920446514927927336),(160,4169450606049742217295),(161,1035927978377093207),(162,1531340428317261877),(164,16980295892),(165,95118829191208),(168,90718635196456),(169,125905154768936),(171,981903480318443653),(172,125905692565556),(173,72846230033291969760231464),(174,30226466282644251840389124),(175,1022603762376655268019213623349),(176,1026915284114505769),(178,1031443076218921053),(186,7748501984015826919401668821901353),(187,8560320698774942154901),(188,4169369527510876241969),(189,6003902758218343486327861125914642),(190,100617059360808),(191,96218475716648),(192,113945944219400641257291780),(193,891813341600735272),(194,127005875298344),(195,1135039063399112893),(198,8117540287062052216884),(200,1711436584052023349),(201,419248647505930095806747381927993737068585),(211,4612172462716038299684),(212,1085481871888990341),(213,101716033871912),(216,9335174029560946270260),(219,8560118009300832780328),(223,8560118009300698333224),(224,13909417057456000319541),(225,933516806482952131245741875241),(234,14020966716627682312237),(237,13578244852260778000429),(238,38388007003780588386312247),(239,9408924972660919164967),(240,8892375605649576943782),(241,9445854497301805334568),(242,115457101809191245627097150),(244,224858516987950),(255,1387138925356941332),(259,4990047223805073543605530114949160),(260,12544200348022692020230),(272,38387564223370526039121982),(278,11879702568),(279,132503030849576),(282,132503030833192),(284,16174686248),(285,1720444884832100399),(292,31133566403657354145243156),(293,12282388532),(294,12550823988),(295,12013690932),(296,139103590260776),(299,140201625632918),(300,9298149899635568771125),(308,153935184838661),(309,1139543208688459940),(310,8560320698773867495464),(311,846779546632224820),(312,9408974522152426127550),(313,846777896962129972),(314,846777896961998900),(315,828760198978109492),(316,846774597487591476),(317,846777896022474804),(319,126457193300141),(320,7969961830868856053880),(325,63140865403075183620079013154968158252),(326,1697926885889466390),(328,114859316620748507757060116),(329,4686022490508392587311),(331,1878069771338424340),(333,855785096552431766),(337,101166680678452),(338,14295408692),(339,101717106917416),(340,136901614297140),(343,1153061708514386092),(344,136351858475061),(345,933444875396685066310223847478),(346,136351857418281),(347,4686036011203685105772),(348,1396149423549374486),(349,572023680042459191),(350,15238487854838012633143),(351,1031427681042202664),(352,14094753694022233456687),(353,126035017979635242799349786),(354,1121500773102043188),(356,959370087072161844),(357,1040435979809603719),(358,1148554810352066750),(359,9371945888629166096526),(361,114860054490519156277485576),(362,427891448395448396),(363,1873559574641500228),(372,12685107252),(373,139100906020916),(375,12684992564),(376,8892375579807630532648),(377,16980090932),(391,17114325164),(396,4686036011202946457653),(403,14021056788619625930829),(405,124830151204862004552196151),(410,12544168821175965876229),(417,15237582630763155349583),(424,136905372803112),(427,3800421137434477232135),(428,1153060609606778932),(430,9408812373323178549368),(431,1121499673590530100),(435,9076883578784056729640),(438,762659319474213650280250245124),(446,136904835899432),(447,132506789388328),(448,224306412503116),(449,9076626847211917049908),(450,1121496923536261172),(451,828760199582089268),(456,128108608659496),(458,222105442885678),(463,65289853135181856356343849),(464,1148554810351878184),(466,139100905914420),(468,7748821399743546596138310248661047),(472,132506789404712),(473,1117024664621465641),(476,9408979025202163466292),(479,15237582624166085378086),(480,1860056472676393039),(482,1080992019110461481),(485,574473397053855650222317936692),(488,1022418281489924148),(489,14363033721),(490,1139529467276443700),(491,463918595073040422),(504,14429610036),(506,1032498819066385770107799896116),(509,8560329705973257527336),(510,93698687734529903271772181),(511,8892362092100639424552),(522,8412706206641659805748),(523,959370085729984564),(524,1139547611097309236),(526,1026939476591665204),(527,77380661402831873436524596),(533,77380587498732847335899188),(534,1540282205959020614),(538,1148550404453113909),(539,77078208303230768560635944),(540,563016480049242132),(542,140203907227700),(543,933445177628139969417761447958),(544,1396207702229049394),(546,999917878962077846),(555,1031427681109983284),(559,1531276106215890964),(562,1085494519158989007),(563,140754468692020),(564,12618969110134265290759),(565,8376947161051763234319686775177220),(566,846789374398507463614048878668),(567,38387859393793700441432086),(569,5679290112049692235092119580229650),(570,7221379649260275209736745771909124),(575,191323345494100),(577,93091014622874453569339398),(578,1531274456545533971),(594,1031443076219510932),(598,15385147566806989971524),(601,77077913330979720786182196),(605,140199410892852),(606,103366442246196),(608,9076816018191838306356),(609,4612235513113841410093),(610,74659729681894428019818548),(612,126038966321514534566322261),(614,1148557009911996468),(615,139100570148916),(616,1657504990363246633),(620,732890728431811546300861833237),(623,103374595022301687643037749),(628,1612345296145604655),(632,8560320691626237272116),(633,1153058408301518900),(634,13208440770560342483014),(635,6937351681630947822201299698114615),(637,132503634845736),(638,990910129817362565),(640,8892375604550803234868),(642,10000318516),(643,8892375604549931081892),(644,8449568153646620778548),(645,6937346686646379314057910080151593),(646,4888650045273899197649841059971124),(650,1441214007326711853),(651,113944984984205208934752276),(652,1080930437800828969),(659,169328347742227),(660,7707882691215480816635343312756796),(661,33549831559837081724575750),(675,8377170021391663199715618162876519),(681,111225344796597990827106352),(684,614092616614777675253462220932),(687,762659319474420817512376729604),(688,6652942344741666346644805528174610),(700,1720444885033345071),(701,1121523865061089332),(705,574473397238435683150463270964),(706,1085494519158644788),(711,1040457422299242536),(712,990910679573217332),(715,8449581681490282053765),(716,13909417057456738656304),(718,6004321182253595136336352428212229),(734,1022603762376758858507896021054),(735,7647003275658099775292760694005798),(774,4686017986905678192681),(784,6896603643066257636832965005320244),(788,37783433323425291303231529),(790,102815344263220),(791,4990007617582904154594447344156804),(792,572025880273592390),(793,70126147029240944149037108),(795,6896593738636850556526258238758964),(802,107603732989098573951705156),(809,1052357243690982082456530075695),(810,572025880273846332),(812,9187446939737511731252),(815,1022632168001088806074351689766),(820,1153061708313116862),(831,213856219611140),(832,1032519373351505834276999733268),(833,216055242866692),(834,218254266122244),(836,8322211925),(837,222652312633348),(838,3318039),(840,1112490274037334068),(844,1153058408234655928),(845,3547445),(846,1860056471401062438),(849,216057927548972),(850,1612345298024325127),(852,3350807),(856,3514649),(857,3547417),(859,3219739),(860,10920963413135516311560),(861,3350811),(863,3219749),(864,3252517),(869,3252519),(870,1724912745834659862),(871,4685981958111746252841),(877,3547433),(880,217707194990636),(882,222105241501740),(883,224854020571180),(885,558497487125069900),(887,222657145061452),(890,1121523864994226360),(893,4685968447310246895654),(894,2287643989510520619030),(899,3547447),(900,1121500773101895732),(901,8458066892923630353929916713107506),(903,886453927976558133305177079814),(905,4686022494356817502249),(907,3547457),(908,968378385771675814),(909,4612194981816908349525),(911,3318085),(915,3285319),(921,162730942472230),(923,307043285919019038964047265836),(924,3219805),(925,217709342736460),(927,3318097),(928,3318109),(929,3318111),(930,1387177408666705940),(931,13909417057456738852951),(932,29964218050204044556054531542029285333440171155474),(937,15237506057473788264470),(941,14906365357681660993574),(943,3800421139085154246694),(946,6287802010311564384735479185162244),(950,8892375604548789968948),(952,933483867534552765533872906295),(955,762589200042650530363560067078),(959,33853944789828779494457388),(961,309521583996766950913705639982),(963,3481957),(965,117111747215508),(966,9335174032860353331240),(968,3449191),(975,626472924587502940611713089588),(977,517250301749860366105068318181662843682862),(985,3481969),(986,572025878461734967),(991,9076798001589942640711),(993,544968543817842708),(1006,1153060609002799278),(1009,1396149973036736519),(1011,3137845),(1018,7748766908019974302307960992096339),(1019,7221379674953011108132994792587316),(1024,1878056576125411364),(1027,1000371018179327176932072497205),(1028,14362288213),(1029,1540300897656692758),(1031,61147063951927446503109544175716057092),(1033,17531453724441157293981700),(1034,120411020501140),(1039,1112515566226948150),(1040,93695846661227923003334678),(1043,4650222623863016916914412688895564434901418028),(1046,11474338738489728098345),(1053,1148550410090381364),(1054,1130506872912248884),(1064,115465993148859566883962927),(1066,9187586560124268249128),(1068,51512777764945384584791770691508035606),(1069,1032507282617245916113484423228),(1072,63140905975322333021616137185668841518),(1073,1540287703718486098),(1074,30527590793275403088855048),(1076,1720444885033271358),(1080,1720444882952806462),(1081,3416421),(1086,3383639),(1088,3800452665382459850760),(1089,3383607),(1090,3416445),(1093,14093884496544566927422),(1096,3800421139084550152214),(1098,37783433323425292444385340),(1099,114358605643911),(1100,14295408774),(1102,1130524467246309524),(1103,1711436584253612092),(1105,8892321549808993599661),(1108,3383679),(1115,1612349146651205702),(1116,11437553349376742924335),(1117,9408884439714383716527),(1128,3416405),(1134,17114587340),(1135,1720444884831944759),(1138,2875675),(1143,3320765255823988736044),(1144,13209409044479287631951),(1148,14020097521898996146268),(1155,126449676116009),(1157,14832804046),(1161,126458198941737),(1176,3383655),(1178,9076626847212990808115),(1185,1715904446934171668),(1189,38388006873147058443141158),(1190,1396185707164614694),(1201,1333121018596024361),(1204,3449161),(1206,38387896201690914952200230),(1207,14021182889409796513869),(1208,2140029502323630850052),(1212,1387141674270367780),(1217,16980336855),(1227,3514711),(1228,14020088513050473963580),(1234,1711437685778645084),(1235,1396185707164639270),(1244,38387564223370526038982704),(1248,140204578291884),(1249,1261054627659563013),(1252,1711436586065731629),(1253,14020088513050473570349),(1254,3514697),(1258,180325276237865),(1260,1531279404817883218),(1266,1711436586065436741),(1269,125358554259621),(1272,1333121018595975206),(1280,1711498158918287452),(1281,1603340847884836949),(1286,15385147558010427047996),(1287,102762199935973787097989140),(1288,17114554581),(1292,178676478173188),(1294,66525822763076),(1295,31133566403654604560826376),(1301,3800421139085556785172),(1312,3481897),(1314,1720444885033148487),(1315,8377269068684285226894576910385174),(1319,1878056575655247892),(1324,99143871148965503038455812),(1325,1396146124611698710),(1333,1711436586065690677),(1341,14295687315),(1349,120410818969748),(1351,1720444885033271351),(1352,124826276857168573564903465),(1355,11363649245956488470569),(1360,38387490413869084560539692),(1366,9408979020804318355639),(1369,1071957328440713382),(1373,563017031751532604),(1374,572025880273715260),(1375,12544204851622588293140),(1376,544992186069606422),(1380,968374535333134468),(1382,118209782145156),(1385,8892371100950437871782),(1391,38386900045998382567800838),(1393,1612349146651205670),(1396,828762946816958503),(1398,9408965512753543889007),(1399,9076626847213796245567),(1404,1711437685778513980),(1405,1148555360443424943),(1409,4685981958111276490793),(1410,38388006886672702141603886),(1415,9335169525961855828156),(1421,1153060608667197628),(1431,1148550411634647175),(1434,31131979875570177766735876),(1439,1139540462862303411),(1442,13208364209366676987945),(1449,170428463505427),(1450,544961945942671368),(1451,544961945942654984),(1457,140754468642868),(1459,13208332681418425950249),(1467,1477236208819634217),(1471,13134644792563942072388),(1472,14020097521898996146236),(1477,1720444884831576111),(1487,13909417045359224873001),(1488,1878069770868924493),(1489,208915598639163),(1495,1612345298024915023),(1498,999917878962077875),(1500,210015244501051),(1502,1612345298225651719),(1512,66525151658025),(1515,15237402456538739040278),(1517,1878056575655616589),(1519,4464607518426269147177),(1522,72845935074564917356265607),(1523,132505044123788),(1536,8782892482311230442413473466187784),(1537,1531276106215891012),(1541,1333122118241820708),(1546,114361021612165),(1547,8412688192243149996164),(1555,121510666289349),(1556,8043753310768959438996),(1565,1148536114828992690),(1569,77078245480472634096861318),(1573,31133566489221897969254408),(1580,1148557009912176828),(1584,1720444885033402462),(1586,1148557009375371469),(1599,1603350193599430733),(1601,99143944944950097314693188),(1602,13208377720165357772847),(1605,6287802010311564371225781291073540),(1606,13209345994085242626116),(1620,76776087826073665461354680),(1622,1031444175731146949),(1630,1612350795918622799),(1631,14093884491596093440062),(1640,5132066196709777689115737393373368),(1642,9445854497302611009720),(1643,1477237308465381417),(1650,16174760113),(1660,33249260510085932839911446),(1663,1148557009912316094),(1664,122058073014422),(1667,76775681952659247189049484),(1668,11806479219254102499369),(1671,224853684822022),(1672,1603340847884836900),(1674,572025880273862718),(1675,1540278906820018231),(1676,1148554810352247000),(1681,1387141674270367764),(1688,4612231016111485501508),(1694,1139548160517644476),(1697,9076770979996205965462),(1699,102763269865144461029916692),(1703,3800484181234002763814),(1705,1720444884832075831),(1711,9335137996365948010660),(1713,1720506457818898526),(1715,1396185707164614678),(1716,1396185707164639254),(1718,1477288986585784361),(1721,9076798001593970188423),(1722,1153060607593439420),(1729,1441221703773904944),(1730,1400686560898859058),(1731,56630687752233),(1732,1396185709312139317),(1733,1135039063399170237),(1736,1657386792661942313),(1740,132504909906056),(1757,1139548160517439581),(1759,1387141674136125463),(1764,16979533911),(1765,563016477431971876),(1767,7261870235288784176542525006733350),(1769,1837528577726980174),(1773,1002834799664626950784156082197),(1775,4464566959640202780692),(1778,114860054490519156277485638),(1783,16643711061),(1787,9076599816267095859263),(1791,3800484194429417340950),(1794,1139543212379906212),(1798,136351858475049),(1801,125358017388679),(1814,15385156547615750807578),(1818,970653193461077826065112825862),(1820,1153060609606721724),(1821,14093884495994609393686),(1823,13577362146732807004208),(1824,1261055728110870548),(1828,9335174030110769184956),(1830,504452641725202501),(1832,8707709976289488240677),(1840,38387933023129165116063788),(1842,188023401275411),(1844,1612349146651181143),(1846,1612349146651205719),(1847,139103120875733),(1852,567505785891438668),(1856,1148538315932745878),(1858,15385147574503101579341),(1862,111225861386506744732426277),(1866,7010555477762455486575),(1867,115461677083684206663426110),(1868,6896328775944088573362408406745108),(1869,1657386790648406055),(1874,115457101791187840623108118),(1875,38386900045993434027507756),(1883,1720444884026351671),(1886,11363685274753373151252),(1891,1148554808674156668),(1892,124833028351988749761298454),(1897,114859316629765052390809620),(1899,418884249006489676),(1900,4686036006804967055413),(1901,13909417055807471452239),(1903,1540300897388216399),(1906,122060220588204),(1908,16980295801),(1909,1396163717401862197),(1914,10920927384338698674184),(1918,14093884498193834369086),(1921,36573769570976976991485972),(1923,52894267924096489921495044),(1925,10920936392637465042952),(1930,1860038328989442086),(1937,4686017981958345646118),(1939,1697904892972613687),(1940,9408979025202364735701),(1949,31131795439656287464644612),(1953,1711436585126027349),(1954,1261054628465025046),(1957,162730942472228),(1958,544992185599803414),(1965,1697926335664152631),(1966,1540298698364862486),(1968,13245334270803194994789),(1969,113949818819361076144414740),(1973,4686036006804967432262),(1975,11363649245956354228265),(1981,216057591799814),(1986,1531292599561445461),(1987,1540300898462031959),(1988,33853944789819433645621292),(1990,1333121018059104264),(1992,1261054626384470024),(1996,210015244632123),(1998,10920756244804012417032),(2001,1441214007326769193),(2008,9187564042126802657476),(2009,14093884498193834369118),(2011,1441220607819104301),(2013,30829748429675369062522886),(2015,4686036011203685048382),(2017,222109872152620),(2023,1612356293946564646),(2028,1261055727171174407),(2030,1657386791655301168),(2040,191323345494095),(2042,1711436586065633325),(2043,12544240884268099321933),(2046,208915598770235),(2056,1387137825308483604),(2057,162730741145636),(2062,1148550411634647238),(2067,1783494178157273166),(2069,12282159236),(2072,1085497268072390852),(2074,180326282944580),(2077,855785096552431751),(2080,224855832305670),(2081,572025880273346599),(2082,28715308981103267223625772),(2085,9445881518900173889758),(2092,882795696851320965),(2094,1387137825576951828),(2095,14093884496544566591535),(2108,77078356174462170833584300),(2116,103366643581068),(2118,26642366473),(2119,2250741493062791380996),(2129,37782363340203724858834988),(2138,1333122117772058631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752316 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206a024c0fd1091 0x1a402480579b0e 0x32b47d84071808e 0xbd401640858712) (w 0x212433a84911636 0x1a02016c02f0a66 0x22dc67c878f01de 0x27e1188ab30a9a)) (q (w 0x312c261869b01c1 0x2b43b0813d0962 0xb601680468153 0x40ac2b780e51829) (w 0x8c403d8d011566 0x39bc24887dd038e 0x1a44218c4b02c6 0x19d4023805f00e2))) (q (q (w 0x316016802f1092 0x12c4248809f0fb9 0x12544218c4b02c6 0xbc33a802d018a) (w 0x17c1a7884900e2 0xb603480470092 0x25a466b8e4d13a9 0x125c24c80fb0fbe)) (q (w 0xbf47c4409f869e 0x279416088690d72 0x1b6c44287f114d6 0x1d843ac89970e2e) (w 0xb8c1a788810866 0x341c2d040c58c06 0x71c11b853700da 0x3ec2da894281b7)))) (q (q (q (w 0x37e1718f8710c6 0x1fc435c82c10eed 0x1c5c36d869b052e 0xb8c3b08759132e) (w 0x98c3f38c6081c3 0x218c06f85b50ab6 0x17c06a80ef01c2 0x2cc05440df85c6)) (q (w 0x37c0848433018a 0x212c1718603013e 0x1004017857f005a 0x11c024834f00be) (w 0x218a016c82b00d2 0xfa43448adf01c2 0x2244515835701a2 0xb41f480b70092))) (q (q (w 0xb6023806900be 0x12642ad83550245 0x3e3479d8f6e813f 0x1e5a054c6db0d36) (w 0x33e427180cd1802 0x199409a84950a9a 0x172425785070cce 0xb3404283890b82)) (q (w 0x17542878315018e 0xb442688430ce6 0x1c402f8049069e 0x21240178069008e) (w 0x3160fe84e6810b 0x35b2042c0851055 0x96405488a30e6a 0x17c62580ab0166))))) (q (q (q (q (w 0x3cec28d81a68153 0xc9419882230756 0x242c054824910ca 0x212c17183e300de) (w 0x31c166838918ca 0x19cc625813d062a 0x214038882b109a 0x11c016805f0092)) (q (w 0x126424802f00d2 0x3462016c02d1099 0x212401f809108a2 0xb42008047005e) (w 0x33442ff402d8092 0x3a52017ccd50b76 0xd3c6ff8cf902c6 0xf452c403f8962))) (q (q (w 0x3a6c2308552808f 0x3eec11d88b900fe 0x1f8c28a8dbf05b6 0xc046b38d89134e) (w 0x1c5c11f8847109a 0x22a43e8869b0e0e 0x17a43e687b30f8a 0x7647464049805a)) (q (w 0x98c00c80ad1916 0x115200cc23f12f2 0x19ec42586011c72 0xb6476c8d5302be) (w 0xaec75b88370032 0x211c426854f0ca6 0x1a6c383823f0bc6 0x1f1445489310fa2)))) (q (q (q (w 0x1242f487cd0f66 0x1541bb4019805a 0x29ec014404986a6 0x1a607481148053) (w 0x210c0a284770205 0x3ba4014882b00d2 0xb42f287c711a2 0x2bc6e98d6280e3)) (q (w 0xc7c42186e70b32 0x2e0416089cb05fa 0x2be430181c10caa 0x19ec038884b05c6) (w 0x206c2f188450bbe 0x1f4438b884d0032 0x1f1445487c7110a 0x1c601688470bca))) (q (q (w 0x101c18f8e3f0241 0x20ac3fa85bd016e 0xa42f080e908aa 0xb42f1884b1dd2) (w 0x211c2a788a91262 0x1d0c2cc849a8053 0x3ecc403889f063e 0xa41718fbf0e8e)) (q (w 0x22a43d980710cf6 0x1c5c34d88d1110a 0x1f443e387c50f9a 0x211c40d884d0bca) (w 0x6600c802d0bc6 0x602014c5cb0595 0x1a440d8d69019e 0x3d2c77a813b1086)))))) (q (q (q (q (q (w 0x178c42282290cf6 0x17ac3e886db0e0e 0x2134423801900be 0x1a6016884b1dd2) (w 0x19ec15a81750c71 0x2b3401685e3024a 0x1f144548491020a 0x3ba440d84dd0bd6)) (q (w 0xb430685191086 0x64426884b00d2 0x33415a854680e3 0x1c422a882b1e8a) (w 0x3ba4034860d1036 0x1f4435985e31096 0x211c00c85eb0f8a 0xb2034c02d109a))) (q (q (w 0xe43bb40718632 0x8a417182c10e66 0x1b6c359871701ee 0x1f1445487d10d36) (w 0x221430189cb00be 0xb442385eb0f8e 0x704574873280ff 0x178c07482b50452)) (q (w 0x206c2f587d10db6 0x216423802d00e2 0x1c7c34580470341 0x64455d86e504be) (w 0x1f1c44287d10db6 0xb42f587cf139a 0x87c7ce905e808f 0x134417187a28123)))) (q (q (q (w 0x1ecc34d80b70e8a 0x1f1c44282d30f9a 0x180c04887cf139a 0x1b6c3e288a900be) (w 0x2a601685eb0fa2 0x3bc023880b1dad 0xf0403f80b3015a 0x14640548085106e)) (q (w 0x221416989cb10fa 0x2443e789cd0f8e 0x22a402f88470c06 0x17ac3e886db0f8a) (w 0x3e1c3a44047805a 0x20dc40483c11cca 0xadc17c84950252 0x153c7df8fb31036))) (q (q (w 0x24402384dd0c1a 0x211c42680690c06 0x1f4434d86db00be 0x27343e288a910fa) (w 0xb400c85eb0f9e 0x11e2538d728033 0x9c403c88991139 0xa444c40699422)) (q (w 0x9a2014c4230836 0x39e203cc00301ba 0x10cc1ed83dd07de 0x7e423983771a2e) (w 0x3bac05680f514b6 0x1acc3838f0301ae 0x27343e2887d0fa2 0x1fe01685e50f9e))))) (q (q (q (q (w 0x1a6334808d00d1 0xa40078399112d 0x2374485815700de 0xc5404d80690956) (w 0x61433e8a1114f6 0x94321807f1036 0x20dc42385e308a6 0xb400c802b1dd2)) (q (w 0xf6c4ea4029908a 0x59481540698696 0x58c0fc829b0f06 0xad440d873305f2) (w 0x210c00a82291a12 0x114c01280290216 0x3ba442588370bc6 0x1c5c3e380190056))) (q (q (w 0x211c2f287d10db6 0x37948224015805a 0x3d7465e83ef1396 0x3bac26f8d171582) (w 0x22143e8870701ae 0x1f14498887d0f8e 0xb42f287cf139a 0x291c5604029869e)) (q (w 0x3a037c34f005a 0x95c1b181570306 0x29ec18a806f019a 0x114c012867d1422) (w 0x179426e87c50bc6 0x212c00a80291036 0x6401588371dd2 0x572014c02d108e)))) (q (q (q (w 0xb41348f4d07de 0x1bc0778f6280df 0x2754192884307ba 0xecc66b810b00d2) (w 0x5426e834f0052 0x1f1c3e786b3139a 0x3ba42f2884b0fa2 0x942008847106e)) (q (w 0x178c00c802b08a6 0x177440f4015805a 0x960be829c8033 0xa6365859d0d09) (w 0x1a60788a1914b1 0x343c0c887a10385 0x1c1c720846900ca 0x22143e8869b0d66))) (q (q (w 0x17a43e2887d0f8e 0xa43ce4065805a 0x145c1cb852d01a2 0x10e4808829701ee) (w 0x1b6c35987c71fb2 0xb42f487d10d36 0x40ea014c06500be 0x2dc045406f831e)) (q (w 0x23bc2748d1480ff 0x3e1c3188ed31542 0xd3c498887d0686 0x1de2042c02d0e8a) (w 0xb5424d83dd0026 0x1f1c46890351806 0x5e2009c7cf139a 0x22e2c4858b07b6))))))) (q (q (q (q (q (q (w 0x4d411c8441036d 0x1f4434d870703fe 0xec411f802d0bda 0x1f8c7838112811b) (w 0x2b44a683011096 0xac404680ab0166 0x8fc00a85e3108a 0xb42f687d10e0e)) (q (w 0x2dc158808c8123 0x178c04888451056 0x23640d802d002a 0x24642b802b1071) (w 0xb4054c02b1099 0x19c42eb80bc815f 0x244057883f1082 0x4442640bd805a))) (q (q (w 0x5404680bd005a 0x13f46fb8e96811b 0x14ec1c48b3f0c7e 0x3a408d898305ea) (w 0x17b43e288a90922 0x78413e8019005a 0x212c42283b1030a 0x228a00cc08d002a)) (q (w 0x9ac24983e313d6 0x3a408d80cb04a2 0x211442582390762 0x542f1801908aa) (w 0x6641b802d011a 0x2bc41f8aad1081 0x6401680910762 0x212a00cc015011a)))) (q (q (q (w 0x6601680190232 0x2f440b1834915a5 0x40c409a83250342 0x1b6c02f85331c0a) (w 0x25c2046c5eb0fa2 0x2cc07782b903a6 0x2a5c77a81690a4e 0x27c409e8ddf12c6)) (q (w 0x1c1c02f88431036 0x17ac3e8869b0db6 0x3dba048c019005a 0xad419080e9126a) (w 0x210c4f88ef502c6 0x178c2ee808d0122 0x1a6c36d805f002a 0xb400c85eb0fa2))) (q (q (w 0x212c0168ee9108a 0x1c640d80710033 0x12fc1a483d91439 0x372c1fd8f890b52) (w 0x8f42e481cf046a 0xe5c07487190236 0x29ac55e82f90a36 0xb8c0e0830305fa)) (q (w 0x20dc1d881850cee 0x15fc2f18071108a 0x180c321861d002a 0x17a43e388850032) (w 0x410c5aa408d805a 0x1f1445486031716 0x64a048c02d0bd2 0xbe414f8397047a))))) (q (q (q (q (w 0xbf453582b5157a 0x178c07482e30382 0x22143e8869b0c06 0x17c04885e90f8e) (w 0x6442285df005a 0x1c441b80150afe 0x180c03f4071811a 0x1fe01685e90f8e)) (q (w 0x4234241803706e9 0x1b847c48243097e 0x1acc769826304ce 0xb043e789cd0d36) (w 0x1f1445487d10e2e 0x22143018a6b072e 0xb8c55e85e90f8e 0x1a6c3a28037805a))) (q (q (w 0x23601685e90fa2 0x16d44058edf01f5 0x376c7e1805d01de 0x1a6c0e082fd006e) (w 0xe5c3e2887d0fa2 0x180c53582e3157a 0xb42f487c7110a 0x542bf80710126)) (q (w 0x20da01bc019005a 0xdc016805d8152 0x128c2e38c2880e3 0x1dc427b80ab0956) (w 0x21f43e887071e06 0xb400885e90f8a 0x2462b285d70762 0x159404880e31035)))) (q (q (q (w 0x21141d8884d0bae 0xb400a85e308a6 0x2460388425006e 0x22ec29489c11885) (w 0x210c007901d0a06 0x29ec2eb839f00de 0x2134415881b062a 0xad4171801508a6)) (q (w 0x2ac422802d0bc6 0x24404980650052 0x10942f487c7110a 0x15fc00c803700e2) (w 0x48200cc02d002a 0xd3427083df0112 0x423400d837906ea 0x1b84645873f0e86))) (q (q (w 0x2d4c0eb82db072a 0xc040ff8d23134e 0x1c1c3e6823f0ca6 0x1f3c4e689310d36) (w 0x17943e887c51152 0x157c352401b805a 0x3dc06e8001177a 0x1f4434d86b3211a)) (q (w 0xb42f287c51262 0x2e40a240298d82 0x11fc01bc0151036 0xdb438784751096) (w 0xa400180050486 0x1a343a086c10d96 0x234434d86e50dc2 0x1f1449887c710e6)))))) (q (q (q (q (q (w 0xb400c85e50fa2 0x1e401b836c8007 0x1afc39c86a908fe 0x5c43b787791096) (w 0x3f3c5d7849b1a8e 0x16bc2d585ad0c12 0x1574181864f0c96 0x24c43e388d10d36)) (q (w 0x15fc00d87d10d66 0x17943e288a9002a 0x1f0a002c02d0032 0xa601682db0482) (w 0x15fc00d80050005 0x20dc00c8029002a 0xa7c0d580428007 0x178407487191306))) (q (q (w 0x8f400a884b1036 0xbe441b802d0f86 0xc170905d0646 0x17943e8869b0e2e) (w 0x15fc00c801b005a 0x423c6df4003802a 0x194c1808d670fc6 0x1605680b3047e)) (q (w 0x1c7c345835314b1 0xb0c23180f88037 0x1a8c1208bb90c16 0xc8c11586ed0d6e) (w 0xca427a83de806f 0xd4c024837514b2 0x12638f873f0d16 0x5440d80b91055)))) (q (q (q (w 0x1f3400288371096 0x24c43e8869b0e0e 0x2dc01685e50f8a 0x3f0a001c0190006) (w 0x24c407a80370092 0x22a42bc87cf139a 0x1c5c171807f0f8a 0x23405680b30fa2)) (q (w 0xde01685e50f8e 0x20ac77280bf0149 0x20dc05580151036 0x1f340028037039e) (w 0x1fc498869b0e0e 0x1f14001808d0fa2 0x15fc00c802d0bca 0x10d44264003802a))) (q (q (w 0xc02e4005805a 0x37244254003805a 0x1f4434d8085006f 0x17943e287c7110a) (w 0x12647264049805a 0x3d4560837506ee 0x15fc7c3804901de 0xd3c3e789cd10fa)) (q (w 0x12601685e50f8a 0x19fc38f805514b1 0x14aa02ac6bd0d86 0x39a42738f4d0072) (w 0x51c13285b30b6a 0x1d9201cc02d069e 0x7fc691826903ae 0x3994359870701ae))))) (q (q (q (q (w 0x1a6c3a287c510fa 0x19601685e50fa2 0x16cc734852b09cd 0x74133826505ce) (w 0x2734000805b06ea 0x1f14498834f0f9e 0x17943e8869b0e8a 0x3af41484001805a)) (q (w 0x402a803905ce 0x1a6c3a280650566 0x24c43e388850fa2 0x24c1a787cf139a) (w 0x17943e2887d1cca 0xb42bf8037005a 0x2ebc2b040018092 0x2b043a984e907de))) (q (q (w 0x35c77584df1a2e 0x273449887d10e0e 0x21f4732834f0f9e 0x7601685e50f8a) (w 0xfbc1dd80c50ac1 0x2b047a687530b62 0xd3c3e789cd1262 0x17943e2887d1cca)) (q (w 0x3dec71a4039805a 0x7401c80d500d2 0x15fc02480010166 0x1f3c4e687c51262) (w 0xb4049834f0bca 0x600c80150006 0x3d2a001c60d0059 0x126a00ec13720ba)))) (q (q (q (w 0x1384090864b0c12 0xc7419087430e66 0xd4c1a68777072a 0x17c096869b003a) (w 0x1b6c3e289311152 0x12601685e50fa2 0x1ddc3e185b30d49 0x3fc42424055805a)) (q (w 0x5c3428a5907be 0x1c7c39f8741216a 0xa41ca83210dc2 0x1244ea8bd1071a) (w 0x1f3c4e687c711a2 0x22a409680550a2e 0x3dc36d801d0006 0x1f14498805f0d66))) (q (q (w 0xb42f287d10d36 0x24c4096805505c6 0x1acc07b87c51152 0x1b6c34d801d00be) (w 0x17401685e50fa2 0xb400c80150afe 0x27c400d40038002 0x1f4436d8b350dca)) (q (w 0xb42f287cf139a 0x2b405980b700be 0x126c47280f8802f 0x3e64161855b08c6) (w 0x9045dc82fd0c16 0x4dc809401b85b6 0x1f1c096801b002e 0x22a449887d10db6)))))))) (q (q (q (q (q (q (q (w 0x17c01685e50f8a 0xc016805d015a 0x11b2001c0010032 0x23c466b838d0afe) (w 0x21f43e789cd13aa 0x17943e28931069e 0x10e40024017805a 0xe342858e79085a)) (q (w 0x23c43e8869b19ae 0x21f43e789cd13aa 0x17943e28931069e 0x1a2002c02d002e) (w 0xe400280b308d6 0x2754478838d002e 0xc1a78cd70126 0x21f449889cd0002))) (q (q (w 0x642f287c50f9e 0x600a857f005a 0x354a001c0111069 0x11e40f2400589c2) (w 0xeb41c4401588f6 0x11dc249848b0412 0x1e2c1c440178062 0x16fc2f640199516)) (q (w 0x34f200dc30102d6 0x130200ec00105e6 0x32b40e680298002 0x1614232836707fe) (w 0xb600085dd096a 0x163c04183f7001d 0xc60008b2f0bae 0x203a01ccf5b0bd9)))) (q (q (q (w 0xa242aa82b9007a 0x360c4058f2716a6 0x1c5c06b8301051a 0x1ecc3e2887d0e0e) (w 0x8a436d80590f9a 0xf62f687d10d66 0x1f1414680cd0b79 0x72024c54f0602)) (q (w 0x14cc1bf8d5f0b82 0x2d8a00ec00102a6 0x178c02ac0010cf6 0x76425801d0056) (w 0x8bc0bf806102b5 0x7441b40598002 0x2c2003c84b000e 0x8200ec00104fa))) (q (q (w 0x19640d805b8002 0x1e4258007003a 0x76000801f10a9 0x2122034c0c90b2d) (w 0x113c1ea4007800e 0x442583f3000e 0x7c33a802e80df 0x81a017c00106fa)) (q (w 0xafc38483a5041a 0x7c0a985d50496 0x211a038c00106fa 0xbc27880710286) (w 0x20dc005801f06fa 0x4425800700de 0xb14185879e805f 0x92c15485092056))))) (q (q (q (q (w 0x21146c3881b0baa 0x1bc41b800b005e 0xbe000884b000e 0x206c6c3801f03c5) (w 0x21342e7866f099a 0x1bc41b884b005e 0x2c4228001000e 0xb6400c4007800e)) (q (w 0x1be2a78712805f 0x91414284290e15 0x125c442860310c2 0x25c0c384d680e3) (w 0x54c003861d0722 0x220c32f40798002 0x1b8430289c880ff 0x18c82c40838e76))) (q (q (w 0x73402c800f0682 0xa941f8862d01b6 0x18e000837f02a6 0x21612780c104ed) (w 0x190c30e867700c5 0x20dc42384dd000e 0x2114016884680c7 0xb602e883700c6)) (q (w 0x272031c3011f7d 0x9b41d18417014a 0x12d41c8809700f2 0x1c0a98063108a) (w 0xb441b80010afe 0xcac422402d80ba 0x1f14423837f0576 0xaf442240638bd2)))) (q (q (q (w 0x18c42688470062 0x17a43e789cd0f8a 0x15c442c4031805a 0x1c2031c4b50722) (w 0xc04547855712de 0x1c1c30182bb03ba 0x22a43e388850fa2 0x17a43e687b30f8a)) (q (w 0x2374031884480e3 0xeb4038884d057a 0xa9440a84a50712 0x1f3c4e684010972) (w 0x1f4438387c501ae 0x19f400080070bd2 0x1094229857f0c3a 0xb60188007005a))) (q (q (w 0x2122018c00100d1 0x4042402d805a 0x2aec3bf862480c7 0xc8414185af048a) (w 0x3c2c0e8821d063e 0x211402f816b1816 0x1f1c38386db110a 0xba034c5e70fa2)) (q (w 0x20dc1d48465054a 0x426e800700ba 0x1f1438b88851152 0x1a42f487d10f8e) (w 0xbe42380070972 0x1746c182a50075 0x1b6c7a581350002 0x179c11487d10e2e)))))) (q (q (q (q (q (w 0xb413e8e0d005e 0xce01e8032805f 0x21342eb85650069 0x140c19580010a06) (w 0x1f1443e8707120e 0xcc42385e90fa2 0x21240168007005e 0x8600080211036)) (q (w 0x16441f881171215 0x113c018800107e6 0xa94348402d8042 0x840a9801f003a) (w 0xb441b401d8002 0xcec6c584d4805b 0x1c30e863307a2 0xa9405d80590002))) (q (q (w 0x13c40a98063001e 0x4010801f06fa 0xdf400e81530b06 0x1e0008021003e) (w 0xb4010800b120d 0x220c7644007800e 0x16c003881a803b 0x860b18aee800f)) (q (w 0xb60008dbb0c41 0x457c86371349 0xbcc2e0802c805f 0xdfc0a985331abe) (w 0x129c2ac402d8002 0x16e429f80c30712 0xd645878d750856 0x1c1f8898305e6)))) (q (q (q (w 0x44400740318002 0x22145008620806b 0x20ea01dc00111a2 0x12b437f403d8002) (w 0x4174826e80b3 0x30c011863280c7 0x13ec02081bf001e 0x40a983f100c6)) (q (w 0x1c1e5827a8047 0x5ac1df40418002 0xdf402040698602 0x1060008153003e) (w 0x8b41f8809b037d 0x13142fe80bb08a2 0x54c00f837d0082 0x20da038c001000e))) (q (q (w 0x417740798d12 0x2260008272810b 0xa8a046c00104ed 0x413a40918002) (w 0x2760008278812f 0xa92054c00104f5 0x406440ad8002 0x2c6000824a815f)) (q (w 0xbaa059c0010499 0x40ac40b78002 0x2f600082f28173 0xd7a05fc00106b1) (w 0x41c140c18002 0x2ee00080ba8187 0xe1a062c0010709 0x41ea40c78002))))) (q (q (q (q (w 0x32e00083f08193 0xfd2068c0010fed 0x41fe40d58002 0x376000841481b7) (w 0x107206fc0010831 0x420f40e18002 0x396000842a81c7 0x119a074c0010879)) (q (w 0x45b140f18002 0x3d600084b281e7 0x12f207bc0010975 0x426240f98002) (w 0x3fe00083b881fb 0x13ca081c001099d 0x40d841058002 0x42e00082c88213))) (q (q (w 0x1432088c0010a01 0x42bd41138002 0x45e0008584822b 0xaa208cc0010b21) (w 0x4029411b8002 0x47e000818c80a7 0x41a090c0010a09 0x431641078002)) (q (w 0x496000876c8247 0x54a00fc001003d 0x441e41278002 0x4b600081508253) (w 0x52a098c001054d 0x421b41378002 0x3ae00080ea8277 0x115a09ec0010cb1)))) (q (q (q (w 0x409c41438002 0x51600084d88273 0x2122000c001021d 0x5ac03f401b8036) (w 0x16d4122882680ff 0x25342bc8a4503aa 0x180c0b58b9f0602 0x22143e887070e2e)) (q (w 0x179c3e288a90f8e 0xa40f881cc821f 0x44c2b481cc828f 0x23ba0a5c007022e) (w 0x3ff41c4847b028e 0x14d41dd89a51e86 0x44c0ea8a8f0a36 0x153438b88851152))) (q (q (w 0x34543e887c70f8a 0x12d400383010bd2 0x17742328603022e 0x1f1c468802c8227) (w 0xb6003882b0bd2 0x283c08bcabf080d 0xa241da85b5028a 0x5ac5cf894d1e46)) (q (w 0x1c1c25c8301005a 0x1f1c46887d10db6 0x20ac008884d0bd2 0x11e416a402d800e) (w 0xdfc1dd802f08f6 0x43c5478d53024e 0x1f1c44288d10972 0x20ac2f487c51152))))))) (q (q (q (q (q (q (w 0x1094016884b0c06 0x1c008884d108e 0x9140a28e98805b 0x43e14182890b6a) (w 0x1c415802d1011 0xa4613863e805b 0x40c40a580b70c26 0x20dc29984650bba)) (q (w 0x1c41586891096 0x44c4154029896a 0x211c01688450052 0xa60038011109a) (w 0x140c014832b106d 0x17a43e2802d108a 0x211c0038011109a 0x1c05e8e488053))) (q (q (w 0x143c00f8022805b 0x1c1c3ad83228047 0x7a40f287f30e2e 0x15742ad86ef0702) (w 0x11ec23c830102d6 0x1d2c0ea810e816f 0x43e38887d90da2 0x302c16c81350075)) (q (w 0x1c0c4428a410c4e 0x754145403b8dfe 0x29044428e850e2a 0x51406c41138da6) (w 0x11342e381131816 0x1a7403f84950692 0x43c2da8245019a 0x2dc01d894d0512)))) (q (q (q (w 0x12e4389855d0ab6 0x5ac21280071056 0xc0400588450046 0x174c016884b0c06) (w 0x211c01488490a1e 0x12a48258110805b 0x86c399403b855e 0x1e5c04286db03de)) (q (w 0x153401384af09ca 0x2e429b81250222 0x213433982af0076 0x174c011816b005a) (w 0x2114423850f000e 0x8e01488490016 0xc040db81630ebd 0xe84031884d09f6))) (q (q (w 0x1c4158127003e 0x361c00588450a1e 0x8c41b800b108a 0x8e42380291092) (w 0x9e30484590c99 0x22144548015005d 0x17a43e387c511a2 0x5618080071056)) (q (w 0x1cda011c0231035 0x162c30481db1fba 0x1bc38887ad1b22 0xc04034854f1606) (w 0x5dc01a40298452 0x12d41c880730136 0x115402488450196 0x1c2bf85e30bd2))))) (q (q (q (q (w 0x102016c023024e 0xb60168849017a 0x2f40a180db002d 0x4d438388d10062) (w 0x17945ab87d10f8e 0x2c424867b1c1a 0x8a402f8029108a 0x8c2bf84b90602)) (q (w 0xb4003882b0c86 0x45c16a40179096 0x139422f83b50b62 0x24c42a78a9117be) (w 0xa60b5846f028a 0x5402483911089 0x5c2f48127084a 0x1c2f184550046))) (q (q (w 0xdf400f8ca8802b 0x15fc00a88490ba6 0x8c00b861d0c86 0x2d5c09a84c8802b) (w 0x22a4180822903ca 0x1b6c0148845096a 0x12e421287c50fa2 0x2344442832700be)) (q (w 0x20ac00a85e90f8e 0xa600b8023000e 0x2124005806f1089 0x180c00a8029005b) (w 0xf4c00ac023002e 0x3f42fc4017800e 0x190c011857f0cf2 0x7c1be8127000e)))) (q (q (q (w 0x540a480171092 0x24c0164017800e 0x20dc4258603002e 0x1c41580150292) (w 0x410419a40158046 0x126c3b787790d06 0x182427183b505aa 0x32fc06985ab0b5a)) (q (w 0x1c1c752864b16a6 0x24c43e388d10fa2 0x153c2f687c51152 0x1aec04a8d66802f) (w 0xe0412282dd1c5a 0x33c7c8402991de 0x409c2928622805b 0xbe34586850dca))) (q (q (w 0x2d41ba87bf0811 0xc4184031865e 0xd602e88488007 0x37bc001403b802a) (w 0xe01d8007002a 0x1ac203403b80e2 0xa247db80ef05ba 0x220c36988d11f46)) (q (w 0x1ee452087150da2 0x5ac11487330db6 0xbfc17d80828083 0xc426880410d0a) (w 0x34c07f884b064e 0x1b4c44288d1019a 0x373c36d87b9139a 0x12a436889311106)))))) (q (q (q (q (q (w 0xb42e98015109a 0x5ac39986d90d62 0x8a4001800b108a 0x1c415805f0046) (w 0xd4c01740318076 0x16cc67f8b671096 0xbfc17d85510b5e 0x7414389c305f2)) (q (w 0x1ac401680310dfa 0x1b6444288831262 0x17c39986d30da2 0x21140b580071056) (w 0x213425480030016 0xec0118229002a 0xc0058912800f 0x16c40d803b000e))) (q (q (w 0xb6409a80c08007 0x4ac0808042800f 0x56073807700c2 0xc05e849101b9) (w 0x2b400a80a2803b 0xc840bd40238196 0xb444f80fa805b 0x345424a83bb0046)) (q (w 0x212c3018ff5151e 0x22144548b53003a 0x1f1c3e287070db6 0xc041f985e90fa2) (w 0x20ac4248837108e 0x16c00188431036 0x11dc16c80dc803b 0x212c30188f91332)))) (q (q (q (w 0x17a43e3888500aa 0x20ac424883707e6 0x742bf86431086 0x26c021401d8006) (w 0x3e145d081e48047 0x1c9c641402d91a2 0x126c375877317b6 0x191446f8d530776)) (q (w 0x21cc1808477004e 0x6c0688027865a 0x260c05e80231c1a 0xcb4016884b0196) (w 0x206c423830108aa 0x21cc46884011086 0x22a43e789cd0f8e 0xc00e85e90f8a))) (q (q (w 0x102c00988708037 0x212c05e802713b2 0x2d4c00b832d005a 0x6c421881b0602) (w 0x1c1c46888a9139a 0x1f443e387c50f9e 0x4e001801d0bd2 0x25b200bc2d901a9)) (q (w 0x4fc2da83ed1026 0x221440084051746 0xc0454787eb11a2 0x212200dc603065a) (w 0x4e41b805b0026 0x3c00ec12d0151 0x3c057801c8047 0x8e0908022803b))))) (q (q (q (q (w 0xbc200ec10b0039 0x125400a800f025a 0x30c0968ac8802b 0x7c0758121018a) (w 0x323401440278ba6 0x22144b487911fea 0x1fcc3f587ed0e0e 0x12c423c847b03ca)) (q (w 0x180c1498301065a 0x5e00b8a0c8053 0x5c3f58015151d 0x9c40d80290196) (w 0xd4437a882b065a 0x21144218837003e 0x5600180130016 0x11e423d81791371))) (q (q (w 0x114196834d05fa 0x3dac34c882b0442 0x5442386790a3a 0x210c41b88451096) (w 0x4c00f800b0c86 0x293c3f540158006 0x22444580ab026a 0x18fc59f86010252)) (q (w 0x3adc7308d528053 0x29c06a83ad0fd6 0x14840b7802908ee 0x88437d851b0a3e) (w 0x20ac40d832d0602 0x210c0848027017a 0x211c00588450a9e 0xc00f85d30f1a)))) (q (q (q (w 0x560098015106e 0xa22013c13d0c5d 0x110c0668349105a 0x6a2014c16b088e) (w 0x48400780672112 0x12543f988de801f 0x5ac14480290e0e 0x3401340298602)) (q (w 0xa440d80b10236 0x212c6a18603019a 0x113c08c80c91216 0x210c25885d307e6) (w 0x54009800b108a 0x48404e400d8006 0x9e2228bb501ce 0x16844a6851b00b1))) (q (q (w 0x48c04e8ce5047a 0xf6416785a68053 0x48409780e700ee 0x9c2fa80290156) (w 0x2252014c11b0c86 0xb6301894b0b6a 0xb6401385f30051 0x6c1a48495005a)) (q (w 0x287c3148d4f026a 0x153405b805f065a 0x20ac42386030df6 0x5ac1808843001a) (w 0x2c422811b1036 0x6e00180150026 0x35d407280470241 0xb3c5f24027817a))))))))) (q (q (q (q (q (q (w 0xf8403e800f01ce 0x4d406580a5004e 0xe2402f832d143e 0x2f433a80f101be) (w 0x46c40d801b1096 0x211442385d30c86 0x3441580130016 0x3e00180151086)) (q (w 0x5c19086d30e65 0x1bec05b832d005a 0xc04006882b1086 0x4c005884502d6) (w 0x48200bc003002a 0x9c0548ce517ca 0xcb450f813500c6 0x3c406f838900be))) (q (q (w 0x5c42580bd0cea 0x2c42288470ba6 0x210c006882b0026 0x3c0328003002a) (w 0x543678064801b 0x2c4228843001a 0x3641b80030026 0x305a007c0c702c1)) (q (w 0x19d407940138b96 0x212c00680371092 0x15fc0844015908e 0xdc424884b002a) (w 0x10fa00ac003001a 0xc0471d8bd71042 0x1f44383884301ae 0x342f487c51152)))) (q (q (q (w 0x5403280178006 0x2f5c00282888037 0x3406b88831152 0xa4c58240058602) (w 0x12c420080fb18fe 0x1ed424b84991086 0x143c087d9001a 0x54301800b108a)) (q (w 0x6c42480650006 0x34c42d98d668037 0x202c15c886113ca 0x1c1c76d840101ae) (w 0x22145c0887d0fa2 0x1f1445488510f8e 0x17943e687b30a3a 0x180c421801b001a))) (q (q (w 0x9e0328003002a 0x125c03a809911f1 0x143da83010fb2 0x34025851d0802) (w 0x2c42288430c06 0x5400d80271092 0x8477e40298006 0x5449888a915c6)) (q (w 0x210c00588450a9e 0x175408d80b10036 0x9c42480291036 0x1c68840218006) (w 0x843ec87811702 0x2c42280291036 0x6c28e80271092 0x1e0018843002a))))) (q (q (q (q (w 0x1c41580170d11 0x3fdc7534015801a 0x341f486892146 0xc42180071056) (w 0xfa46c28d66802f 0x1c41586890c06 0x1b3200dc00d01ae 0x91400b857902de)) (q (w 0x1f643a581d50036 0x1ed4180809f0e22 0x2c42284b1000a 0xfa406b80151092) (w 0x20ac34486031086 0x194001800d000e 0x1a247b08e6c800b 0x212400588450a9e))) (q (q (w 0x34003882b0126 0x1600180051086 0x1e001800f0119 0xd2006c00500b9) (w 0x1401c400f800a 0x56424800f1036 0x4c405883130049 0x16c00a40178bb6)) (q (w 0x6e002884c802b 0x125478a81df0865 0x1f1443e83b10ee2 0x21c07b402181ae) (w 0xb6404d811d0032 0x211c07080ad10b6 0x1f1c22980371086 0x44006802b0bd2)))) (q (q (q (w 0x211401080030036 0x3400d85e9002a 0x3602d88491036 0x7342108afb1215) (w 0x25c09b85cb0166 0x173c00f81290152 0x3b1c029884a802b 0x20ac006801f0036)) (q (w 0x1e2c70980148033 0xc056801f003a 0x76227835c802b 0x13473c40218bc6) (w 0xfc2a680a11cd2 0xc5c03d822d0432 0x12c400a82d90176 0xe84423851d0282))) (q (q (w 0x7c421800b108a 0xf5c0b18003000a 0x8441b80d7069e 0x6c005881b108a) (w 0x564158019001a 0x23c04485cb1ae5 0x316401180a7026e 0x2f408180bf20f2)) (q (w 0x183c00f83a10ba6 0x2134001800d0cde 0x1400a80791096 0x6c1d088468033) (w 0xc4214021803e 0x4e43008aec8047 0x3ff404d86250116 0x1f8425480cb03d2)))))) (q (q (q (q (q (w 0x11e423d87870702 0x12c438d8b7f190a 0x1e3c2e7857f108a 0xcb408382d70f5e) (w 0x2c00d80230a3a 0x640068021003e 0xaf441b4025802a 0x141968b7f0f02)) (q (w 0x41c3968025108a 0x8400c801f0046 0x206c006800b002a 0x30407c813a802b) (w 0x5c006801f0176 0x13a006c01b002a 0x56074803d1b32 0x1a00bc67101e5))) (q (q (w 0x1e00680030026 0x25c040810d0265 0x12ac18780f501ee 0x47c0ab809101da) (w 0x2b440a80070012 0x114c706800301c2 0x1e00685e30056 0x21146c3801d106d)) (q (w 0x206c424884b0016 0x3400d8007002e 0x1e423882b00b6 0x3402e8033006d) (w 0x2124004c81b000a 0x20dc794884a8027 0x206c483800c802f 0x2c1e2801b002e)))) (q (q (q (w 0x34003857f0026 0x22009c05b0006 0x1e003884900b6 0x361c41b844f0501) (w 0x178c005881b108a 0x1c02d800d000a 0x1004003c82b0026 0x217c049800e8013)) (q (w 0x2122002c005000e 0x1600480050022 0x14429e8e51143d 0x1b45f380150712) (w 0x482007c00d01d2 0x3c0008e8101ce 0xabc07180e904fe 0x210c422881b065a))) (q (q (w 0x1c33985d30016 0x30ea000c4a90006 0x4007c0b10236 0x2dda000c01b000a) (w 0x27345018b450b02 0x1b4436c88731262 0x17c0b581a30da6 0x210c42388450452)) (q (w 0x206c0018007001a 0x3c00080050016 0x20da000c01b000a 0x211400680011b0e) (w 0x206a003c0050016 0x19cc0008451020a 0x2400380050036 0x45402b8836800f))))) (q (w 0x1c1e2800108a2 0x2400680050016 0x1400588450006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h112 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2752316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4031,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1144 21),Z2117,Z3105⟩,⟨(R u79 Z346 79),Z1358,(R (R Z2353 u14 14) u48 48),Z3318⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 Z1560 32),Z2646,Z3575⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2862,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1191 32),(R Z2168 u122 122),Z3178⟩,⟨(R u65 Z441 65),Z1391,(R u79 Z2421 79),Z3408⟩,⟨(R u79 Z764 79),(R u32 (R u16 Z1620 16) 32),Z2766,Z3641⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1936 101),Z2907,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1242 57),Z2211,(R Z3210 u122 122)⟩,⟨Z495,(R u21 Z1462 21),(R (R Z2562 u52 52) u58 58),Z3491⟩,⟨Z901,Z1758,Z2797,Z3670⟩,⟨(R u21 Z1044 21),Z1983,(R u121 Z2939 121),Z3841⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4167,(R u72 Z173 72),(R u72 Z173 72)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2290 37),Z3257⟩,⟨(R u79 Z551 79),(R u32 Z1511 32),Z2613,Z3521⟩,⟨(R Z932 u81 81),Z1811,(R Z2830 u53 53),Z3724⟩,⟨(R u85 Z1105 85),(R u72 Z2047 72),(R u121 Z3041 121),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4041 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1158 85),(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨(R (R u72 Z403 72) u80 80),(R (R Z1366 u28 28) u59 59),(R u78 Z2362 78),Z3323⟩,⟨(R u78 Z703 78),(R Z1579 u15 15),Z2678,Z3589⟩,⟨Z979,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2880 u52 52) u64 64),Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1200 32),Z2183,(R Z3183 u58 58)⟩,⟨Z455,Z1424,(R u79 Z2427 79),Z3430⟩,⟨(R (R u79 Z771 79) u80 80),(R u36 Z1724 36),Z2770,Z3651⟩,⟨Z1020,(R u101 Z1941 101),Z2911,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4138 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1256 u17 17),Z2220,(R (R Z3232 u59 59) u64 64)⟩,⟨Z505,(R u85 Z1481 85),(R (R Z2567 u52 52) u58 58),Z3500⟩,⟨(R Z908 u17 17),Z1765,(R Z2803 u117 117),Z3694⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R u121 Z2943 121),Z3860⟩⟩,⟨⟨(R u72 Z285 72),Z1315,(R u101 Z2310 101),Z3261⟩,⟨(R u79 Z557 79),(R u78 Z1532 78),(R (R Z2619 u52 52) u59 59),Z3540⟩,⟨Z944,(R (R Z1815 u97 97) u100 100),Z2839,Z3746⟩,⟨(R u85 Z1109 85),(R u57 Z2067 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z4047,Z35,Z35⟩,(R u85 Z1168 85),Z2152,(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),Z1372,(R u78 Z2374 78),Z3328⟩,⟨(R (R u78 Z719 78) u80 80),(R u79 Z1596 79),Z2686,Z3614⟩,⟨(R Z983 u81 81),(R u37 Z1908 37),Z2886,Z3787⟩⟩,⟨⟨⟨Z88,Z4121,Z88,Z88⟩,(R u72 Z1218 72),(R (R Z2194 u44 44) u59 59),Z3192⟩,⟨Z469,(R (R Z1443 u76 76) u96 96),(R u57 Z2490 57),Z3437⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1728 36),(R Z2778 u53 53),Z3656⟩,⟨Z1033,(R u37 Z1960 37),(R u57 Z2926 57),Z3828⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u121 Z1274 121),(R (R (R Z2271 u76 76) u100 100) u112 112),Z3239⟩,⟨(R u12 Z516 12),(R u85 Z1488 85),Z2586,Z3508⟩,⟨Z923,(R u36 Z1774 36),Z2812,Z3712⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),(R u121 Z3027 121),Z3864⟩⟩,⟨⟨(R u72 Z289 72),Z1328,(R u101 Z2320 101),Z3292⟩,⟨(R u12 Z567 12),Z1544,Z2633,Z3563⟩,⟨Z955,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2849,Z3753⟩,⟨Z1129,(R u57 Z2080 57),Z3096,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,Z2161,(R u121 Z3150 121)⟩,⟨Z429,Z1381,Z2399,Z3337⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1601 u96 96),(R Z2698 u100 100),Z3620⟩,⟨Z990,(R u101 Z1932 101),Z2899,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u72 Z1227 72),Z2201,(R Z3205 u122 122)⟩,⟨Z479,(R u21 Z1452 21),Z2541,Z3447⟩,⟨Z896,(R Z1737 u33 33),Z2793,Z3663⟩,⟨Z1038,(R u37 Z1971 37),(R u121 Z2935 121),Z3832⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4162,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1288,(R u37 Z2278 37),Z3245⟩,⟨Z528,Z1500,(R Z2592 u122 122),Z3514⟩,⟨Z927,(R Z1791 u33 33),Z2816,Z3718⟩,⟨(R u21 Z1083 21),Z2011,(R u121 Z3037 121),Z3873⟩⟩,⟨⟨(R u72 Z333 72),(R Z1339 u122 122),Z2335,(R (R Z3314 u96 96) u112 112)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1553,Z2642,Z3569⟩,⟨(R Z960 u17 17),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2855 u117 117),Z3757⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),(R Z3100 u122 122),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1154,Z2135,(R u57 Z3106 57)⟩,⟨(R (R u72 Z400 72) u80 80),(R (R Z1363 u28 28) u59 59),(R Z2354 u14 14),Z3319⟩,⟨(R u78 Z650 78),(R u32 Z1562 32),Z2674,Z3577⟩,⟨Z970,(R u101 Z1889 101),Z2863,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1193 32),(R Z2169 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z446 65),Z1392,(R u79 Z2424 79),Z3410⟩,⟨(R u79 Z766 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2767,Z3644⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1937 101),Z2908,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4133 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1245 57),Z2217,Z3211⟩,⟨(R u78 Z502 78),Z1470,(R (R Z2563 u52 52) u58 58),Z3495⟩,⟨Z903,(R (R Z1760 u97 97) u100 100),Z2798,Z3680⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u121 Z2940 121),Z3854⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z1311 u28 28) u58 58),(R u37 Z2291 37),Z3258⟩,⟨Z554,(R u32 Z1513 32),(R (R Z2615 u52 52) u59 59),Z3522⟩,⟨Z936,(R (R Z1812 u97 97) u100 100),(R Z2832 u53 53),Z3742⟩,⟨(R u85 Z1106 85),(R u72 Z2053 72),Z3052,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),(R (R Z2143 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨(R (R u72 Z404 72) u80 80),(R Z1367 u59 59),(R u78 Z2365 78),Z3325⟩,⟨(R u78 Z706 78),(R u79 Z1591 79),Z2680,Z3591⟩,⟨Z980,Z1905,(R (R Z2881 u52 52) u64 64),Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4115 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1205 u8 8),Z2188,(R (R Z3184 u58 58) u64 64)⟩,⟨Z459,Z1429,(R u79 Z2428 79),Z3432⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z1725 36),Z2771,Z3652⟩,⟨Z1023,Z1957,(R u57 Z2923 57),Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4139 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1265 121),Z2221,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z509 u76 76),(R u85 Z1482 85),Z2579,Z3501⟩,⟨Z920,(R u36 Z1770 36),(R Z2804 u117 117),Z3707⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z2944 121),Z3861⟩⟩,⟨⟨(R u72 Z286 72),Z1317,(R u101 Z2313 101),Z3262⟩,⟨Z558,Z1533,Z2626,Z3543⟩,⟨Z945,(R u36 Z1819 36),Z2840,Z3747⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1169 85),Z2154,(R u121 Z3138 121)⟩,⟨(R u1 Z414 1),Z1373,(R u78 Z2375 78),Z3331⟩,⟨(R (R u78 Z720 78) u80 80),Z1597,Z2688,Z3615⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),Z2887,Z3789⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u72 Z1220 72),(R (R Z2195 u44 44) u59 59),Z3193⟩,⟨(R u12 Z473 12),(R (R Z1445 u76 76) u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3439⟩,⟨(R u79 Z776 79),Z1729,Z2790,Z3658⟩,⟨Z1035,(R u37 Z1961 37),(R u57 Z2927 57),Z3829⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4147,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u121 Z1277 121),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3240⟩,⟨(R u12 Z520 12),(R u85 Z1490 85),(R Z2588 u122 122),Z3509⟩,⟨Z924,(R u36 Z1775 36),Z2813,Z3713⟩,⟨(R u21 Z1078 21),(R u101 Z1999 101),(R u121 Z3028 121),Z3866⟩⟩,⟨⟨(R u78 Z290 78),(R Z1336 u122 122),(R u101 Z2322 101),Z3295⟩,⟨(R u16 (R u12 Z570 12) 16),(R u78 Z1545 78),Z2636,Z3564⟩,⟨Z956,(R (R u36 Z1840 36) u44 44),Z2850,Z3754⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),Z3097,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4056 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R Z2164 u122 122),(R Z3155 u117 117)⟩,⟨(R u65 Z434 65),Z1388,(R (R Z2404 u15 15) u48 48),Z3339⟩,⟨(R u79 Z761 79),(R u32 Z1608 32),Z2753,Z3632⟩,⟨Z995,(R u101 Z1933 101),Z2900,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1230 u96 96),Z2203,(R Z3206 u122 122)⟩,⟨(R Z484 u14 14),(R u21 Z1455 21),Z2547,Z3449⟩,⟨Z897,Z1755,Z2794,Z3665⟩,⟨Z1039,(R u37 Z1972 37),(R u121 Z2936 121),Z3833⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4163,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1293,(R u37 Z2281 37),Z3246⟩,⟨Z532,(R u32 Z1501 32),(R Z2593 u122 122),Z3515⟩,⟨Z928,Z1808,Z2823,Z3719⟩,⟨(R u21 Z1085 21),(R u36 Z2017 36),(R u121 Z3038 121),Z3874⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z1340 u122 122),Z2346,(R (R Z3315 u96 96) u112 112)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1554 32),Z2643,Z3570⟩,⟨(R Z962 u17 17),(R u37 Z1873 37),(R Z2856 u117 117),Z3763⟩,⟨(R u21 Z1141 21),(R u121 Z2106 121),(R Z3101 u122 122),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4033,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨(R (R u72 Z401 72) u80 80),(R (R Z1364 u28 28) u59 59),(R (R Z2355 u14 14) u48 48),Z3321⟩,⟨(R u78 Z651 78),Z1566,Z2675,Z3578⟩,⟨Z971,(R u101 Z1891 101),Z2869,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1195,Z2170,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z447 65),Z1393,Z2425,Z3417⟩,⟨(R u79 Z767 79),Z1712,Z2768,Z3645⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1938 101),Z2909,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4134 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1248 57),Z2218,Z3225⟩,⟨(R u78 Z503 78),(R u85 Z1475 85),(R Z2564 u52 52),Z3496⟩,⟨(R Z904 u17 17),(R (R Z1761 u97 97) u100 100),Z2799,Z3689⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R u121 Z2941 121),Z3858⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3259⟩,⟨(R u79 Z555 79),(R u32 Z1515 32),(R (R Z2616 u52 52) u59 59),Z3524⟩,⟨Z941,(R (R Z1813 u97 97) u100 100),Z2837,Z3743⟩,⟨(R u85 Z1107 85),(R (R Z2058 u100 100) u112 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),Z2145,(R Z3129 u53 53)⟩,⟨(R (R u72 Z405 72) u80 80),Z1369,Z2372,Z3326⟩,⟨(R u78 Z707 78),Z1592,Z2682,Z3610⟩,⟨Z981,(R u37 Z1906 37),(R (R Z2884 u52 52) u64 64),Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u72 Z1214 72),(R (R Z2191 u44 44) u59 59),Z3186⟩,⟨(R u12 Z462 12),Z1435,(R Z2429 u112 112),Z3433⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1726 36),(R Z2776 u53 53),Z3653⟩,⟨Z1026,Z1958,(R u57 Z2924 57),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4140 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),Z2222,(R (R Z3234 u59 59) u64 64)⟩,⟨Z512,(R u85 Z1484 85),Z2580,Z3505⟩,⟨Z921,(R u36 Z1771 36),Z2806,Z3708⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),Z3862⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z1325,(R u101 Z2316 101),Z3263⟩,⟨(R Z562 u76 76),(R u78 Z1536 78),Z2627,Z3546⟩,⟨Z946,(R u36 Z1822 36),Z2841,Z3749⟩,⟨(R u85 Z1112 85),(R u57 Z2074 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),Z2156,(R u121 Z3143 121)⟩,⟨(R u1 Z417 1),Z1375,Z2382,Z3333⟩,⟨(R (R u78 Z721 78) u80 80),(R u79 Z1598 79),Z2691,Z3617⟩,⟨(R Z988 u81 81),(R u37 Z1911 37),Z2888,Z3791⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1221,Z2197,Z3198⟩,⟨(R u12 Z474 12),(R (R Z1446 u76 76) u96 96),(R u121 Z2516 121),Z3441⟩,⟨Z883,Z1730,Z2791,Z3660⟩,⟨Z1036,(R u37 Z1969 37),(R u57 Z2928 57),Z3830⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4152,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u121 Z1280 121),(R (R (R Z2275 u76 76) u100 100) u112 112),Z3241⟩,⟨(R u12 Z521 12),(R u85 Z1493 85),(R Z2589 u122 122),Z3510⟩,⟨Z925,Z1782,Z2814,Z3715⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),(R u121 Z3029 121),Z3868⟩⟩,⟨⟨(R u78 Z293 78),(R Z1337 u122 122),Z2325,Z3301⟩,⟨(R u16 (R u12 Z576 12) 16),(R u78 Z1546 78),Z2639,Z3566⟩,⟨(R Z957 u17 17),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2851,Z3755⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),Z3098,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1187 32),(R Z2166 u122 122),Z3158⟩,⟨(R u65 Z437 65),Z1389,(R (R Z2406 u15 15) u48 48),Z3341⟩,⟨(R u79 Z762 79),(R u32 (R u16 Z1609 16) 32),Z2764,Z3635⟩,⟨Z1001,(R u101 Z1934 101),Z2902,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,Z2205,(R Z3207 u122 122)⟩,⟨(R u78 Z491 78),(R u21 Z1458 21),Z2551,Z3488⟩,⟨Z898,Z1756,Z2795,Z3666⟩,⟨Z1040,(R u37 Z1973 37),(R u121 Z2937 121),Z3835⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4164,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1296,(R u37 Z2284 37),Z3251⟩,⟨(R Z538 u15 15),(R u32 Z1504 32),Z2594,Z3517⟩,⟨Z929,Z1809,Z2824,Z3721⟩,⟨(R u85 Z1103 85),(R u36 Z2023 36),(R u121 Z3039 121),Z3875⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z1341,(R (R Z2351 u14 14) u48 48),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1557 32),Z2644,Z3572⟩,⟨Z967,(R u37 Z1875 37),(R Z2858 u117 117),Z3773⟩,⟨(R u21 Z1142 21),(R u121 Z2109 121),(R Z3102 u122 122),(R (R Z4025 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4034,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨(R u72 Z402 72),(R (R Z1365 u28 28) u59 59),Z2361,Z3322⟩,⟨(R u79 Z656 79),Z1571,Z2677,Z3579⟩,⟨Z972,(R u101 Z1895 101),Z2875,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1197 32),Z2181,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z450 65),Z1422,(R u79 Z2426 79),Z3428⟩,⟨(R u79 Z770 79),(R u36 Z1723 36),Z2769,Z3647⟩,⟨Z1017,(R u101 Z1939 101),Z2910,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4137 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1251 57),Z2219,Z3231⟩,⟨(R u78 Z504 78),(R u85 Z1478 85),(R (R Z2565 u52 52) u58 58),Z3498⟩,⟨(R Z906 u17 17),(R (R Z1762 u97 97) u100 100),(R Z2802 u117 117),Z3690⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R u121 Z2942 121),Z3859⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z1314 u28 28) u58 58),(R u101 Z2307 101),Z3260⟩,⟨(R u79 Z556 79),Z1518,(R (R Z2618 u52 52) u59 59),Z3525⟩,⟨Z943,(R (R Z1814 u97 97) u100 100),Z2838,Z3745⟩,⟨(R u85 Z1108 85),Z2064,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1167 85),Z2148,(R u121 Z3132 121)⟩,⟨Z406,Z1370,(R u78 Z2373 78),Z3327⟩,⟨(R (R u78 Z718 78) u80 80),(R u79 Z1595 79),Z2684,Z3613⟩,⟨Z982,(R u37 Z1907 37),(R (R Z2885 u52 52) u64 64),Z3786⟩⟩,⟨⟨⟨Z87,Z4120,Z87,Z87⟩,Z1215,(R (R Z2193 u44 44) u59 59),Z3187⟩,⟨(R u12 Z463 12),(R (R Z1441 u76 76) u96 96),Z2488,Z3436⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1727 36),(R Z2777 u53 53),Z3654⟩,⟨Z1029,(R u37 Z1959 37),(R u57 Z2925 57),Z3827⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,(R u121 Z1271 121),Z2252,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u12 Z515 12),(R u85 Z1487 85),Z2583,Z3506⟩,⟨Z922,(R u36 Z1773 36),Z2811,Z3710⟩,⟨Z1076,(R u101 Z1997 101),(R u121 Z3026 121),Z3863⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1326,(R u101 Z2317 101),Z3291⟩,⟨(R u16 (R u12 Z566 12) 16),(R u78 Z1543 78),Z2630,Z3560⟩,⟨Z954,(R u36 Z1831 36),Z2842,Z3752⟩,⟨Z1128,(R u57 Z2076 57),Z3095,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),Z2158,(R u121 Z3144 121)⟩,⟨(R u1 Z421 1),Z1377,Z2394,Z3335⟩,⟨(R u78 Z722 78),(R u79 Z1599 79),(R Z2696 u100 100),Z3619⟩,⟨Z989,(R u37 Z1913 37),Z2896,Z3792⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4124 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u72 Z1224 72),Z2200,Z3199⟩,⟨(R u12 Z475 12),(R u21 Z1449 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3443⟩,⟨Z894,Z1732,Z2792,Z3661⟩,⟨Z1037,(R u37 Z1970 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3831⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4153,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1282 u81 81),Z2276,Z3242⟩,⟨(R u12 Z522 12),Z1496,(R Z2591 u122 122),Z3512⟩,⟨Z926,Z1785,Z2815,Z3716⟩,⟨(R u21 Z1081 21),Z2009,(R u121 Z3036 121),Z3870⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z1338 u122 122),Z2329,(R (R Z3313 u96 96) u112 112)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1548 u96 96),Z2641,Z3568⟩,⟨(R Z959 u17 17),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2852,Z3756⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),(R Z3099 u122 122),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4058,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1189,(R Z2167 u122 122),Z3167⟩,⟨(R u65 Z440 65),Z1390,Z2420,Z3401⟩,⟨(R u79 Z763 79),(R u32 (R u16 Z1614 16) 32),Z2765,Z3639⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1935 101),Z2906,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1239 57),Z2207,(R Z3209 u122 122)⟩,⟨(R u78 Z492 78),(R u21 Z1461 21),Z2560,Z3489⟩,⟨Z899,Z1757,Z2796,Z3668⟩,⟨Z1041,(R u37 Z1974 37),(R u121 Z2938 121),Z3840⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4166,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1305,(R u37 Z2287 37),Z3252⟩,⟨(R u79 Z550 79),Z1507,Z2610,Z3519⟩,⟨(R Z930 u81 81),Z1810,(R Z2829 u53 53),Z3722⟩,⟨(R u85 Z1104 85),(R (R Z2035 u8 8) u48 48),(R u121 Z3040 121),Z3876⟩⟩,⟨⟨(R u79 Z343 79),Z1352,(R (R Z2352 u14 14) u48 48),Z3317⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1558 32),Z2645,Z3574⟩,⟨Z968,(R u37 Z1879 37),Z2859,Z3774⟩,⟨(R u21 Z1143 21),(R Z2112 u97 97),(R Z3104 u122 122),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
