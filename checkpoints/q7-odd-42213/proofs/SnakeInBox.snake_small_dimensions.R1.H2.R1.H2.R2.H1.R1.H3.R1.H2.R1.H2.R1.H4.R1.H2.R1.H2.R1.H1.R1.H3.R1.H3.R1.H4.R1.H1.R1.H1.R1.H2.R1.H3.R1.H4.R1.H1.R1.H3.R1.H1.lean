import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2740138 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139654083887216) (lf 286725) (lf 286725)) (lf 132503030833297) (lf 123710025195679) (lf 3391797)) (node (lf 44531361882121) (lf 69823350956079) (lf 8121098345) (lf 3391859)) (node (lf 10478020867438799962132) (lf 13356277897) (lf 141303419363565) (lf 15771877406)) (node (lf 127005875364007) (lf 15101206733) (lf 1720444884831944766) (lf 125357211287616))) (node (node (lf 4630683653) (lf 1387137825643986964) (lf 9371954918371161129118) (lf 3293509)) (node (lf 1243008891726479364) (lf 7084410014100092207262) (lf 1007723) (lf 3506557)) (node (lf 1318945) (lf 1925325) (lf 2023635) (lf 15033172003)) (node (lf 1532079) (lf 1728661) (lf 141304358904033) (lf 16107044931))) (node (node (lf 4765048839) (lf 2040001) (lf 130307766132901) (lf 3277145)) (node (lf 14429642899) (lf 581699) (lf 139104396091621) (lf 123154966773776)) (node (lf 10805813393) (lf 15906480325) (lf 16577781975) (lf 17046986878)) (node (lf 15906349229) (lf 1794203) (lf 9482761497348356702400) (lf 139652339056726))) (node (node (lf 1187977) (lf 68723839311901) (lf 9076870068535266394310) (lf 3457383)) (node (lf 1237129) (lf 56630687948871) (lf 110620845065368920025317422) (lf 123155772080156)) (node (lf 1351717) (lf 16040845519) (lf 17114816731) (lf 1491011)) (node (lf 12819226767) (lf 1135030266031079580) (lf 3391773) (lf 15435915366)))) (node (node (node (lf 1106053) (lf 1080969475564863632) (lf 140202833862863) (lf 3522869)) (node (lf 7674638256168252850316) (lf 11732417495893935505438) (lf 15638257893) (lf 3424633)) (node (lf 10537312397) (lf 127557309087940) (lf 9445818464107210014896) (lf 139648580960286)) (node (lf 1035923583015338118) (lf 123709085556881) (lf 9445881521099734106302) (lf 136352327729216))) (node (node (lf 13221568645) (lf 846776247694688404) (lf 123710025113761) (lf 3227975)) (node (lf 99516339626131) (lf 11806208975238779502624) (lf 2056427) (lf 3408255)) (node (lf 35736342749201) (lf 1794243) (lf 2056371) (lf 15435874339)) (node (lf 3288703013) (lf 12617996332616565440534) (lf 141304224751841) (lf 16912449603))) (node (node (lf 11208351879) (lf 12685107355) (lf 1062975421309026468) (lf 3408225)) (node (lf 12282159239) (lf 1728707) (lf 139104396091565) (lf 136349106503696)) (node (lf 15100813457) (lf 1695823) (lf 25233924200) (lf 13087703092)) (node (lf 4228259887) (lf 1843419) (lf 3252619) (lf 15772418144))) (node (node (lf 86321394720901) (lf 139101174472891) (lf 9076870068535266164902) (lf 3178861)) (node (lf 87970997764232) (lf 15503843527) (lf 132507191861423) (lf 136349911810076)) (node (lf 6778298373) (lf 1712209) (lf 208915598884972) (lf 15302312036)) (node (lf 4362477615) (lf 53332690034719) (lf 3408159) (lf 138553901154406)))) (node (node (node (lf 1204359) (lf 12282405043) (lf 122610245099679) (lf 3408193)) (node (lf 1812111379) (lf 106115691307167) (lf 136905372803301) (lf 3539321)) (node (lf 86441664234464075638292494) (lf 127557309087880) (lf 9445818463007429755056) (lf 1491107)) (node (lf 1333122666856742920) (lf 132506252353681) (lf 9408965512754617893054) (lf 14362894422))) (node (node (lf 11074183301) (lf 12953510069) (lf 6913040483) (lf 3293515)) (node (lf 1286293) (lf 1441187618913386528) (lf 62129722662957) (lf 9663963152)) (node (lf 53328528777233) (lf 5436448837) (lf 1126035161941164210) (lf 1925283)) (node (lf 11879686309) (lf 1108007568553951382) (lf 141304224555201) (lf 123159664394326))) (node (node (lf 13356032135) (lf 68723839311931) (lf 13208364209916567371846) (lf 3539297)) (node (lf 118208171532435) (lf 1679557) (lf 8855504637150434525356) (lf 10469269532)) (node (lf 303139) (lf 7449731087) (lf 8523849851) (lf 126455917625396)) (node (lf 7449600047) (lf 1843405) (lf 3416479) (lf 139653010145376))) (node (node (lf 9961593105863934074886) (lf 7084401006900703232156) (lf 66527500755045) (lf 3285391)) (node (lf 87421711769747) (lf 15503777927) (lf 8855513644349823500462) (lf 10940039198)) (node (lf 125906229436549) (lf 12396644407632502292496) (lf 208915598770236) (lf 16107618416)) (node (lf 62126769446957) (lf 69825498701855) (lf 3457321) (lf 16643981419)))) (node (node (node (lf 1597587) (lf 12282388627) (lf 140202699579551) (lf 3522881)) (node (lf 7748434236364146507923) (lf 105015642808479) (lf 1117024664621465828) (lf 3391869)) (node (lf 8191075032088930599054) (lf 12175328519692063703106) (lf 811059) (lf 1335363)) (node (lf 1433773) (lf 1794259) (lf 141304359002305) (lf 15302418532))) (node (node (lf 1543577607) (lf 2039991) (lf 13134568226422340206660) (lf 3359063)) (node (lf 1237015) (lf 141300197744801) (lf 68726792429613) (lf 105562780467216)) (node (lf 88521357631633) (lf 14027432133) (lf 16712130743) (lf 16644333688)) (node (lf 12684992677) (lf 23086432342) (lf 9482770506747171700928) (lf 15772336214))) (node (node (lf 9731907719) (lf 35738221977629) (lf 13208364209366475784230) (lf 3457381)) (node (lf 118209782210711) (lf 15369543813) (lf 69826572574823) (lf 105563585773596)) (node (lf 1351843) (lf 14027448463) (lf 8523833403) (lf 136351522422836)) (node (lf 11879702671) (lf 2072781) (lf 3178761) (lf 131956697071716))) (node (node (lf 113810124972175) (lf 1564735) (lf 8121032807) (lf 3441009)) (node (lf 981886983952629915) (lf 127008023044231) (lf 13577312605488510992464) (lf 13087522846)) (node (lf 1368103) (lf 14027448465) (lf 1153060609606910140) (lf 12885450816)) (node (lf 62126769446929) (lf 69825364418591) (lf 3244331) (lf 17046683755))))) (node (node (node (node (node (lf 286727) (lf 138555109113976) (lf 286727) (lf 286727)) (lf 864788446912544912) (lf 123710025162959) (lf 3424565)) (node (lf 97316511015049) (lf 69823350956063) (lf 13282196226605860044900) (lf 3252619)) (node (lf 10478020867438799962124) (lf 15638077639) (lf 141303419347153) (lf 131951999451166)) (node (lf 127005875298439) (lf 16174948557) (lf 1720444884026638398) (lf 126456722931776))) (node (node (lf 9463472261) (lf 11363464594523139899412) (lf 1843297) (lf 3342661)) (node (lf 10537312403) (lf 9371810785588751548590) (lf 1941739) (lf 3539325)) (node (lf 18144022470673) (lf 1695939) (lf 2023603) (lf 15033720928)) (node (lf 1925295) (lf 1613973) (lf 141304358904001) (lf 16107724912))) (node (node (lf 10134560903) (lf 136352328237236) (lf 1062977070778040516) (lf 3342681)) (node (lf 10671546503) (lf 811075) (lf 132507057823949) (lf 125353990062096)) (node (lf 12953329821) (lf 1941709) (lf 16577781943) (lf 12215287860)) (node (lf 15906218125) (lf 14967070931) (lf 3162371) (lf 125359358771296))) (node (node (lf 24740957921293) (lf 33538661785629) (lf 9076870068535266394278) (lf 3539303)) (node (lf 1319061) (lf 56630687883271) (lf 140203907735783) (lf 125354795368476)) (node (lf 3557138469) (lf 14966972559) (lf 17114816699) (lf 1597622)) (node (lf 16040583343) (lf 1826911) (lf 3490077) (lf 15772467302)))) (node (node (node (lf 1204357) (lf 1466419) (lf 123710025097375) (lf 3211583)) (node (lf 7674638256168252850312) (lf 106115691405471) (lf 136905372803303) (lf 3449251)) (node (lf 6936696433977169445004) (lf 114362498449544) (lf 8892402629997261095088) (lf 12080021539)) (node (lf 3288653861) (lf 16175079633) (lf 9445881521099733975230) (lf 138551351017536))) (node (node (lf 10000375941) (lf 12819292327) (lf 17248821457) (lf 3162443)) (node (lf 10537312403) (lf 1441187619047702576) (lf 1941613) (lf 3539327)) (node (lf 53328528793617) (lf 1925339) (lf 1859795) (lf 15436374118)) (node (lf 4094042157) (lf 122609976533143) (lf 141304224751809) (lf 16913031292))) (node (node (lf 13355835527) (lf 12819325083) (lf 1062977070777794724) (lf 3473761)) (node (lf 14429642887) (lf 1859779) (lf 139104127590605) (lf 138548129792016)) (node (lf 15101075617) (lf 5436465223) (lf 17249018089) (lf 117659824472116)) (node (lf 7449485359) (lf 15101288605) (lf 3293443) (lf 131956428636256))) (node (node (lf 112709673787525) (lf 103916399665309) (lf 9076870067985174806694) (lf 3309933)) (node (lf 1269787) (lf 13893165191) (lf 140203773452495) (lf 138548935098396)) (node (lf 55528894341157) (lf 62128917192783) (lf 1711436586065690684) (lf 15436529766)) (node (lf 7583703087) (lf 69825498701911) (lf 3227943) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 12550840499) (lf 140202699612319) (lf 3440961)) (node (lf 10134659219) (lf 140200686117039) (lf 16175145189) (lf 3187075)) (node (lf 86441664369572614550798358) (lf 127557309071496) (lf 1007715) (lf 12885426211)) (node (lf 1333122667527847944) (lf 8855446076609906966672) (lf 141304359002361) (lf 15033172035))) (node (node (lf 13221798021) (lf 1499317) (lf 15504023779) (lf 3342667)) (node (lf 1220741) (lf 12953575601) (lf 68727060930637) (lf 10939924496)) (node (lf 53330676293661) (lf 7315529805) (lf 17114800375) (lf 16107044899)) (node (lf 12685025453) (lf 1108003719927611542) (lf 141303956250849) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 33539064504349) (lf 13208364209916567371814) (lf 3375461)) (node (lf 118209782145171) (lf 15369609413) (lf 9298240007368015970476) (lf 10940022812)) (node (lf 319523) (lf 14027448519) (lf 8389615707) (lf 12080472116)) (node (lf 7449468943) (lf 2072801) (lf 3482023) (lf 126459138850916))) (node (node (lf 87420906365063) (lf 9298023808194401697948) (lf 7047274597) (lf 3342703)) (node (lf 102815008792731) (lf 127008023109831) (lf 9372026984762365821102) (lf 98966650126366)) (node (lf 810742502000967812) (lf 12396716465226540220432) (lf 17249050875) (lf 16644489336)) (node (lf 4362477585) (lf 69825364451415) (lf 3522857) (lf 16644923512)))) (node (node (node (lf 873787397950718084) (lf 1482805) (lf 140202699514015) (lf 3547567)) (node (lf 1220629) (lf 140200551833775) (lf 893035) (lf 3416479)) (node (lf 8191210140627843104918) (lf 1695949) (lf 1666398938913718322) (lf 1597603)) (node (lf 1532077) (lf 1728659) (lf 141304358969585) (lf 15435874371))) (node (node (lf 2617319431) (lf 1581237) (lf 13134568226422340206628) (lf 3408215)) (node (lf 47830836371463) (lf 17248559265) (lf 110016382146554406048989228) (lf 9664225296)) (node (lf 10805829777) (lf 1712333) (lf 17114783975) (lf 16912449571)) (node (lf 11611185293) (lf 12765696389844703002650) (lf 9482770506747171569856) (lf 131955757547606))) (node (node (lf 1122439) (lf 68723839311925) (lf 128108608413863) (lf 3539301)) (node (lf 118209782145159) (lf 15369609413) (lf 62129856897071) (lf 10469531676)) (node (lf 1368227) (lf 14966972615) (lf 17114833147) (lf 138550545711156)) (node (lf 12819226791) (lf 1679517) (lf 3326221) (lf 136354743648356))) (node (node (lf 927837190414786694) (lf 35738356244511) (lf 66528037642341) (lf 3457393)) (node (lf 981886983818403986) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 117658348077086)) (node (lf 6912598055) (lf 132506252353743) (lf 2089087) (lf 13087801408)) (node (lf 132504104607919) (lf 69825364353055) (lf 3309867) (lf 17047576702))))) (node (node (node (node (node (lf 286739) (lf 139654620758136) (lf 286739) (lf 286739)) (lf 1080969475564880044) (lf 140202833862871) (lf 3473717)) (node (lf 7674566190327676371080) (lf 69823216705567) (lf 132506789404901) (lf 3375481)) (node (lf 10478020867438799912972) (lf 15637995657) (lf 141303419314353) (lf 136350046027806)) (node (lf 819750800901554310) (lf 14027432081) (lf 140203773386943) (lf 15772155968))) (node (node (lf 10000343173) (lf 1387141674136010772) (lf 1585320401457250336) (lf 3162439)) (node (lf 12147925139) (lf 9371810785588751483038) (lf 1958123) (lf 3359103)) (node (lf 35736342749213) (lf 1794255) (lf 2056419) (lf 15301640227)) (node (lf 1925307) (lf 14094467220) (lf 141304358772929) (lf 16643981379))) (node (node (lf 11208302727) (lf 4228358203) (lf 1062977070778040484) (lf 3391835)) (node (lf 12282224791) (lf 1614019) (lf 132507057823917) (lf 15771762704)) (node (lf 15100813469) (lf 1679501) (lf 16577650871) (lf 105565196386356)) (node (lf 8707709976289488437388) (lf 16846151899) (lf 3187075) (lf 126458870415456))) (node (node (lf 42333143965709) (lf 68723570810925) (lf 8781695141208057757862) (lf 3178857)) (node (lf 1220745) (lf 12027664488512300269574) (lf 132507192058063) (lf 126454307012636)) (node (lf 3557072901) (lf 16040714383) (lf 2072701) (lf 14362787926)) (node (lf 16040452239) (lf 53332690034775) (lf 3522845) (lf 131956831289446)))) (node (node (node (lf 1335429) (lf 3959857203) (lf 140202833862815) (lf 3350935)) (node (lf 7674638256168252833928) (lf 140200686117051) (lf 16175145191) (lf 3473785)) (node (lf 1302559) (lf 1044949476048404616) (lf 9445818464107209818288) (lf 12080930868)) (node (lf 1333091880531165192) (lf 15101206673) (lf 9445881521099197104318) (lf 139650862661696))) (node (node (lf 11074117765) (lf 12282290327) (lf 1153045214564843680) (lf 3195211)) (node (lf 12147925139) (lf 1441187619047702560) (lf 68727060930661) (lf 85771570872336)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 1859763) (lf 1925155)) (node (lf 7315267629) (lf 1108007568553951430) (lf 141304224686305) (lf 17046683715))) (node (node (lf 11208417415) (lf 1548349) (lf 1892455) (lf 3490145)) (node (lf 14429905047) (lf 1613893) (lf 139104127590573) (lf 139647641436176)) (node (lf 8265006124671624773776) (lf 7449747535) (lf 140754200477928) (lf 123157382692916)) (node (lf 4228243495) (lf 2072795) (lf 3326211) (lf 136354475212896))) (node (node (lf 918828892453707908) (lf 106115557073053) (lf 1908841) (lf 3342701)) (node (lf 32437673631771) (lf 15503909063) (lf 131407143362735) (lf 139648446742556)) (node (lf 125906229502117) (lf 62128917192781) (lf 208915598884924) (lf 1491051)) (node (lf 62126769446959) (lf 53332690001951) (lf 3408169) (lf 16107044971)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 140202699579599) (lf 3473729)) (node (lf 12013707411) (lf 140200686117023) (lf 16712016101) (lf 3219847)) (node (lf 86441664369572614550765582) (lf 745549) (lf 1007699) (lf 12886237248)) (node (lf 1333122667527831560) (lf 1728595) (lf 141304359002353) (lf 15033983072))) (node (node (lf 7231862348606289805445) (lf 16711606453) (lf 1876069) (lf 3178833)) (node (lf 1482901) (lf 12953575585) (lf 68727060930605) (lf 98965710602256)) (node (lf 53330676293649) (lf 5436448781) (lf 16712130791) (lf 16107462768)) (node (lf 11879686285) (lf 1108007568553853078) (lf 141303956119745) (lf 126458199326806))) (node (node (lf 1122313) (lf 68723570860085) (lf 13208337187768711561254) (lf 3391845)) (node (lf 100615985488007) (lf 1876165) (lf 9298226494919463764140) (lf 98966515908636)) (node (lf 417827) (lf 14966989007) (lf 8389615675) (lf 15772057652)) (node (lf 11879702695) (lf 1843357) (lf 3514795) (lf 15301697636))) (node (node (lf 113809185431687) (lf 9298023808194401632412) (lf 66528037642343) (lf 3375473)) (node (lf 102815008776339) (lf 118211393151111) (lf 9372022478413690945710) (lf 12215107614)) (node (lf 1026915284114751620) (lf 15101206735) (lf 17249050861) (lf 16912924796)) (node (lf 7583834161) (lf 69825364451359) (lf 3162411) (lf 16912449643)))) (node (node (node (lf 1089541) (lf 1387141674136125476) (lf 9371954918371161194702) (lf 3227973)) (node (lf 29139004465171) (lf 140200551833759) (lf 909419) (lf 3441021)) (node (lf 8191210140627843072142) (lf 1679555) (lf 2056439) (lf 14362001443)) (node (lf 1925293) (lf 14698602707) (lf 141304358969569) (lf 1925187))) (node (node (lf 4764852231) (lf 16711688373) (lf 13134550210374361710628) (lf 3178841)) (node (lf 10671546515) (lf 1597507) (lf 110016824881924623630434348) (lf 13087408144)) (node (lf 12953329823) (lf 15906513101) (lf 17114783959) (lf 16912769148)) (node (lf 15906218149) (lf 1827035) (lf 9482770506746634698944) (lf 136353804124246))) (node (node (lf 9731907717) (lf 35738221912093) (lf 127008828350631) (lf 3359079)) (node (lf 7896026205551422750854) (lf 15369543813) (lf 69826438291535) (lf 13087506460)) (node (lf 1466531) (lf 16040714439) (lf 16980599003) (lf 139650057355316)) (node (lf 11745419407) (lf 2072733) (lf 3244303) (lf 138553766936676))) (node (node (lf 927837191354310790) (lf 69823350956091) (lf 7584161893) (lf 3482023)) (node (lf 981886983952621714) (lf 14027382981) (lf 13577312605488242360368) (lf 123155906297886)) (node (lf 6912532487) (lf 123709085573265) (lf 1720444884832075870) (lf 117660629778496)) (node (lf 132503030849681) (lf 123710025195735) (lf 3326251) (lf 136355548954736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654889193596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1080969475564880016) (lf 123710025162911) (lf 3506485)) (node (lf 7674638247921714299016) (lf 69823216607263) (lf 136904835916005) (lf 3408249)) (node (lf 12684861595) (lf 15637979273) (lf 9445818464107210014928) (lf 138549069316126)) (node (lf 1035927981531652258) (lf 132506252353741) (lf 9445881521099734106334) (lf 131954281152576))) (node (node (lf 11074084997) (lf 12148056213) (lf 17248821471) (lf 3211591)) (node (lf 1220755) (lf 1581121) (lf 1925347) (lf 3383707)) (node (lf 53328528793629) (lf 1925327) (lf 2056403) (lf 15302156388)) (node (lf 1053944579064430754) (lf 1761367) (lf 141304224751857) (lf 16644595832))) (node (node (lf 13355786375) (lf 12819341499) (lf 1044961022799544484) (lf 3318163)) (node (lf 14429708439) (lf 1630403) (lf 139104396091597) (lf 131951059927056)) (node (lf 12953329809) (lf 15906480269) (lf 2039929) (lf 12080144436)) (node (lf 3288719399) (lf 14967070875) (lf 3227907) (lf 15033262176))) (node (node (lf 9887797121270329483268) (lf 68723570810909) (lf 9076843046387410583718) (lf 3260777)) (node (lf 1319049) (lf 14430101703) (lf 140203907735759) (lf 15771861020)) (node (lf 6778429477) (lf 8781650092566125265038) (lf 68727732019261) (lf 15033876576)) (node (lf 1450033) (lf 69825498701915) (lf 3359007) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 3557187603) (lf 140202699612375) (lf 3375425)) (node (lf 1543675923) (lf 140200686117047) (lf 16712016103) (lf 3506553)) (node (lf 34636696870935) (lf 127556637982856) (lf 9445818464106941382832) (lf 1490979)) (node (lf 1333122667527847972) (lf 16174948497) (lf 9445881518900173848766) (lf 14362001475))) (node (node (lf 13221601413) (lf 9076653868811560468630) (lf 1859683) (lf 3244363)) (node (lf 10537312389) (lf 1441187619047604256) (lf 62129722662989) (lf 86871082516496)) (node (lf 35736342732817) (lf 1679437) (lf 1728691) (lf 1335403)) (node (lf 7315234853) (lf 999917328870719638) (lf 141304224686273) (lf 17047249022))) (node (node (lf 13355901063) (lf 35738222026805) (lf 61029808365607) (lf 3514795)) (node (lf 100615985488019) (lf 1459208065340948484) (lf 130307497500845) (lf 86871887822876)) (node (lf 1335331) (lf 7449731143) (lf 2056315) (lf 125356405981236)) (node (lf 7449468967) (lf 1794205) (lf 3350935) (lf 138553498501216))) (node (node (lf 43432789794823) (lf 139101174472877) (lf 62129454243941) (lf 3211631)) (node (lf 50029859676187) (lf 14430036103) (lf 9372026984762366017742) (lf 10603487262)) (node (lf 125905692565637) (lf 53331750395921) (lf 1711436586065690684) (lf 1925302)) (node (lf 4362477613) (lf 69825498701903) (lf 3424553) (lf 16108052592)))) (node (node (node (lf 1335443) (lf 12550856883) (lf 122609976598687) (lf 3506497)) (node (lf 12013723795) (lf 140200551866551) (lf 16712081641) (lf 3375485)) (node (lf 7010483411371519295630) (lf 745551) (lf 1007667) (lf 1597475)) (node (lf 10994736881380318609442) (lf 1761491) (lf 141304359002337) (lf 15301640259))) (node (node (lf 1105927) (lf 1581239) (lf 59930162274341) (lf 3342673)) (node (lf 12147925125) (lf 17248559295) (lf 68726792429645) (lf 12214992912)) (node (lf 10805829789) (lf 7315497029) (lf 16712130775) (lf 16643981347)) (node (lf 15906250925) (lf 8120967255) (lf 141303419248833) (lf 14362173526))) (node (node (lf 1188959098322862084) (lf 35738221977645) (lf 13208364209916567142438) (lf 3424613)) (node (lf 118208171532423) (lf 1613957) (lf 1957999) (lf 12215091228)) (node (lf 811043) (lf 16040730831) (lf 8523833435) (lf 131953475846196)) (node (lf 12819243183) (lf 15101173917) (lf 3547567) (lf 15772450916))) (node (node (lf 96217938927759) (lf 9298023808193998979228) (lf 7584161895) (lf 3408241)) (node (lf 120407194820755) (lf 127007486173319) (lf 1974385) (lf 10603749406)) (node (lf 1026919682161262724) (lf 16174948559) (lf 16980484285) (lf 17047142526)) (node (lf 7583703057) (lf 69825364418639) (lf 3195179) (lf 16913358972)))) (node (node (node (lf 2483200005) (lf 1387141674136125460) (lf 8265145767599913156766) (lf 3260741)) (node (lf 29139004465157) (lf 140200551768223) (lf 876643) (lf 3473789)) (node (lf 8191210140077751713934) (lf 1794253) (lf 2023651) (lf 14362632278)) (node (lf 1433763) (lf 14430134419) (lf 141304358969537) (lf 1925315))) (node (node (lf 2617434119) (lf 2039989) (lf 13134568226422339960868) (lf 3227993)) (node (lf 12282159251) (lf 565315) (lf 110016824868412175078228012) (lf 117657408552976)) (node (lf 15100813471) (lf 1679557) (lf 17114783927) (lf 17046683683)) (node (lf 12684992653) (lf 2056411) (lf 9482770504547611443392) (lf 138552827412566))) (node (node (lf 1122437) (lf 68723839311917) (lf 131407143297191) (lf 3408231)) (node (lf 1319063) (lf 1630279) (lf 69826438291503) (lf 117658213859356)) (node (lf 1859747) (lf 13893165199) (lf 16980598971) (lf 12886392896)) (node (lf 16040452263) (lf 16980222109) (lf 3277077) (lf 139653278580836))) (node (node (lf 1187857) (lf 35738356146207) (lf 8121032805) (lf 3539313)) (node (lf 1286173) (lf 15637995717) (lf 13577312604388730732592) (lf 125354929586206)) (node (lf 10847144907794593103878) (lf 132505178595473) (lf 1720444884832075838) (lf 123158187999296)) (node (lf 132504104607917) (lf 140202833862875) (lf 3375413) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20263be83b70efd 0x1d94405c3b70ecd 0x203e1ee86e8901b 0x15442c0481184b2) (w 0xa3414981a69027 0xa4e28a8580851b 0x205602d805f0035 0xeb232ac69b0ca9)) (q (w 0x18e240bc53d082a 0x1a6c34c46398d4e 0x1ea40dc6491033 0x13642bf481d83ca) (w 0x1b403a8086903f 0x149c2c34075865a 0x14f41d840878a42 0x1a92411c0c71043))) (q (q (w 0x209e34b88258d4e 0x15441fc856d0b02 0x2f4061801a9053 0xebc29083b49057) (w 0xed620182e7075f 0x19da416c2d70749 0x19de27c85691032 0xa2e1458291034d)) (q (w 0x1a122f0c69b0bc1 0x1842417c6a50d4e 0x164c3c548318d36 0x16ac3c648338b3e) (w 0x18b22d5c833100e 0x164c2a648338d2a 0x180e3458602906b 0x14a41bc47509f9)))) (q (q (q (w 0x16643c4483985de 0x16ae2d58803100a 0x1802326c64f0c99 0x1934212464f9062) (w 0x20f632484249077 0x15e241fc2ed0765 0xbbc1d748418ab6 0x2116353860e9087)) (q (w 0x178a423c0b50da9 0x2d43ae45d58baa 0x17ec32386308bc7 0x6a424c1970632) (w 0x173c2fe484b815a 0x2c407445fd832e 0x213e28c843c909b 0x208a428c279055d))) (q (q (w 0x4dc07448238832 0x211e058884690a7 0x21561e783db0659 0xce618783390621) (w 0x6a42bc69b0c01 0x69a3d3c7390f4e 0x21143524297852e 0xac242cc2af108b)) (q (w 0x52c3a2485b8c9e 0x1a2c344485d8e9a 0x1524430c61310bf 0x1972432c2af10c7) (w 0x155c2c0465d8d4e 0x17ee2fd819690cf 0x21a609f840d0859 0x19ec2a485d30d19))))) (q (q (q (q (w 0xd061a085068ba7 0x30437886f90035 0x1bea37cc0c70196 0x1be438f87911056) (w 0x32405f801a8df3 0x1a72415c7af0eee 0x1a2c34e46038c06 0x180e301856c90d7)) (q (w 0x2dc425486d844a 0x7d442d8224816f 0x9c114484b82ce 0xf6419d82750626) (w 0xe6c196801b05a2 0x14c242dc52f0732 0x6c1968215077e 0x216c1d282d705a2))) (q (q (w 0xcec18940b7816e 0xe6c196881505a2 0x142c2de48158732 0xf341df859109aa) (w 0xb5417e832d077a 0xb1c40a83a505a2 0x2cc053801a902b 0x3a240ac2c7102a)) (q (w 0xb741d2485b80c2 0x21c61cb83b090df 0x21ce11c823f0e85 0xab4418c8310d31) (w 0x180434d85ec90eb 0x7d423e821d031e 0xba440a487782ce 0x117c22d805102b6)))) (q (q (q (w 0x6640d181db03aa 0x108c1208239030a 0x14d42a6805102b6 0xb5422341db88b6) (w 0x15b42eb86a2902b 0x68442a80b690f3 0x87205bc1850332 0x2da301c2670c06)) (q (w 0x2de0ad823d046a 0x8d618c88330cdd 0x8f60968283055d 0x171a337c55b0b0d) (w 0x20ce00385f90d06 0x110c22381bd09a5 0x17be34585ee90ab 0x110a43dc5130875))) (q (q (w 0x59c21e44cb8996 0x17362e785cc90fb 0x14c22e7c2150131 0x1741894217842e) (w 0x22060b3818e90ff 0x15442b6488388fa 0x1da42568770910b 0x193e32782ac910f)) (q (w 0x6dc2834889843e 0x141c26a888b8a1e 0x223e0ea8184911b 0x1a2b1c563034d) (w 0x5ca2e3c5c90b8e 0x17f433945c98066 0x224610887548ce7 0x18222f9c5d70be5)))))) (q (q (q (q (q (w 0x20cc0cb45d78bae 0x17e62fc81968c13 0xc62419c5130871 0x20c42b8462f8c5e) (w 0x19ee33e867a9063 0x157c10b48938c96 0x222c0ea81a7030a 0x220a10bc15b0a1e)) (q (w 0x145c2c0489583ea 0x17142e18006912f 0x171630882b08b87 0x162244cc67d0be1) (w 0x12a42b1489b851e 0x22762ad85888ac7 0x19ca447c15b111d 0x16040e884e104fa))) (q (q (w 0xba405b46738afa 0x116c0288535058e 0xb7422340b788ba 0x21e643c8618913f) (w 0x15b2450c29d0b21 0x229610f88a38a2e 0x17462e886010d32 0x2ae05580f10131)) (q (w 0x2292300c39b0432 0x872303c6a10c0e 0x12b42b446998c9e 0x12d4132856a914f) (w 0x22ae0f982b09153 0x1a7a456c2670db1 0x145c2f8856b0cfa 0x12b412d8877112a)))) (q (q (q (w 0x9cc0cd82768be3 0x14d422d854c84e7 0x1a7e29a854c84ef 0x111c01384cf02e5) (w 0xe0416983130886 0x172422248778436 0x21dc2e4c4d310aa 0x6140cc85f10fbe)) (q (w 0x1440ad81790472 0x201c2da878d0ff6 0x86c2d988010b52 0x76c3e8845d08b6) (w 0x1fec05b487784ee 0xc4a05bc8770eba 0x110c0b9833d00be 0x1f0c2e482d3088e))) (q (q (w 0x56c0bc874d0be2 0x8fc3e587cf0f92 0x56c11c81850332 0x164c22e845b00a2) (w 0x76c2cf877f0b36 0x2de13b80b70b3a 0x194a13bc3970749 0xa0c2c0445b8d4e)) (q (w 0x146421d445d87f2 0x143c19e85088b27 0x1de03b808a8b3f 0x21222e4c4d90af9) (w 0x1a92076c0ed01de 0x21ac32b40ef88b6 0xeb22f8c56b08b7 0xff41d646538806))))) (q (q (q (q (w 0xe7c1d946a5873a 0xeca43bc54501a6 0x10342c548af872e 0x19e634586789163) (w 0x195a459c51308a1 0x125c3f746578d16 0x198633e86608d17 0x10b245ac37b0859)) (q (w 0x100c21648b7880e 0x12b42b548b986f6 0x196633e86589177 0x1a2233ec0290749) (w 0x22f62b6886b90d6 0x1fda45fc4c10af1 0x11c23348c18af2 0x231605a83a49187))) (q (q (w 0x2312235c54108d5 0x173400348c7872e 0x41403180ec8b9b 0x118a031c1230202) (w 0x11fc3ec40ed8a76 0xa0c41448c98902 0xa5e14d82969053 0x114a14dc8450b05)) (q (w 0xbc418848cb8862 0x19e633c8688919b 0x376005800901b9 0x1b1a344c4d909f5) (w 0x1862363c1f503e6 0x10c422a46198c36 0x23462b18588919f 0x234e1c5848d0621)))) (q (q (q (w 0x23561378269034d 0x1e1a46bc43308c1 0x234a35cc6b903ee 0x154422e48d985e2) (w 0x1dd413086d688bb 0x237613c858a91b7 0x216622e828310b1 0x16362c6851d0b1d)) (q (w 0x163e01681bb02e9 0x163a40ec3651039 0x56c0c3458f82b2 0x13d625284f4830f) (w 0xbea277c4a509dd 0x129427842fb858e 0x6160ad818489e3 0x13ca0c4c15b0311))) (q (q (w 0x128c26844f3894a 0x134e25184d289a3 0x5d226ac4a309a9 0x5640b9417582b2) (w 0x5de0ac817682e7 0x12fa46fc5370a99 0x126c25e44bf8936 0x12ee24d84ba897b)) (q (w 0xb920bfc15302fd 0xafc16742e58582 0x138624e84e0859f 0x1d2415c7411055) (w 0x172c0034075802a 0x172e2fa8196800f 0xc620cbc5f7032d 0x18b418c45f58c56))))))) (q (q (q (q (q (q (w 0x18ae31883188bef 0xeea18cc6330631 0x1a0428d43bb8c8a 0x179e35385e68a37) (w 0x146a1ddc69b0775 0x186c2f2451b8d36 0x186e34986248bcb 0x17d22e5c6930b95)) (q (w 0x1a540cb45f58d26 0x17de34a85f6832f 0x18722f5c6830bd5 0x1a0c314461d8d06) (w 0x18a6341863e8c4b 0x187a316c6710ccd 0x191c310461f8ce2 0x1e32380068c43))) (q (q (w 0x176a315c6470c55 0x1e7c00d45db8c1a 0xc8e191801a8c1b 0x6a164c2c90035) (w 0x1c5c00d42c5858a 0xaf615e801a8c63 0x6a163c2c70035 0xc7400d42cb8596)) (q (w 0xca6194801a863b 0x6a319c7990035 0x1eac00d463f8ef6 0x191e3d7801a8c8b) (w 0x6a333c7a30035 0x1d8c00d46718f22 0x1a0e3ca801a8d03 0x6a349c7490035)))) (q (q (q (w 0x1b7400d46958d7a 0x6600c832c8037 0xcb234dc71b0659 0x54196400f801e) (w 0xcb6398869a802b 0x18c2306c7310c19 0x1c6415e4631829e 0xb2e0af82ca857b)) (q (w 0x18fa319c7270c65 0x1cf4322463f8e2a 0x191e3a086468c8b 0x19c2333c7350ccd) (w 0x1c4434046718e3e 0x1a0e39186828d03 0x1a52349c70d0d25 0x1b4c00d46958d66))) (q (q (w 0x1d600480748037 0x14ac2b884ab0891 0x218c158469b874a 0x10fe0b3843e8d4f) (w 0x1ace0b3884f0439 0x236235ec28310c9 0x96c37546d380b6 0x83430446dd84b2)) (q (w 0x87c0b28715841e 0xb541894717844a 0x1aca38dc38b0926 0x1e9a359c8570caa) (w 0x1fcc00780150032 0x1d8e32a843a8e93 0x124c1c582d90625 0x32405f87a68ef7))))) (q (q (q (q (w 0x164e2c9821c817f 0x1a8c34e85d70cae 0x59c23e84ad0ad6 0x1e562a184668f23) (w 0x1e6626183870a0d 0x1e7e1ff84090029 0x1a9a3d1c8610559 0x1e8c2a447ab84b2)) (q (w 0x1dda3d7c2830f47 0x7e4432484f8506 0x11c423d87e490c7 0x96c13086d490cb) (w 0x19e633c84fe91b3 0x144c30286590875 0x59c23e8791043a 0x18163c88517095a))) (q (q (w 0xac23c8c8190ae1 0x7d425688319062 0x10ec289856891c3 0x1822471c6551032) (w 0x162a304c17b02fa 0xf9c43348e58ab6 0xdac1b6831890cf 0x239e29383b286d7)) (q (w 0x63a474c1f50561 0x262475c15302a2 0x3c410a839f01a2 0x19ac25f40a98152) (w 0x11f43ed466b8c56 0x12ac42048ed8902 0x23c603c808891df 0x205a479c2eb0615)))) (q (q (q (w 0x10443a4481785ce 0x151406c83b1082e 0x191a47ac39707b2 0x23de3fd800f002a) (w 0x1a6034805d0119 0x10c447cc4d908a1 0x55c21d872491f7 0x35c42148fd82a2)) (q (w 0x23fe25684389087 0xeba480c4a10ad1 0x15542b64903882e 0x7240e5857e920b) (w 0x24262cc8840920f 0x242e2a082ed0759 0x188a25ec1ad0979 0xafc01082cf0b9a))) (q (q (w 0x24362ca866e8c47 0x21c2487c29d11c9 0x10ea488c54501b2 0x126c4804913893e) (w 0x54c0a881909203 0x245e0d58570922b 0x15a2482c2511209 0x246625b83311066)) (q (w 0x1c1a32cc6590d19 0x143a48dc8070832 0xc541b9450f89c6 0x16bc3b84315862e) (w 0x19b218bc7750ebe 0x247624d84bd0bfa 0x1286250849d0af9 0x244a48fc2ed08c1)))))) (q (q (q (q (q (w 0x6ac2b549138936 0x20cc2b541ab8972 0x248601982c49067 0x6ae25c887b0355) (w 0x3c00c80150c65 0x245e0d689169247 0x2482492c183045d 0xfbc2c0492182b2)) (q (w 0xdcc2ed8636924f 0x15fa033c33500ce 0xcfc1f043358ab2 0x1984346433f874a) (w 0x176e264884086e7 0xb1a31bc179045d 0x5433846618032 0x24a63dc8019001e))) (q (q (w 0x151417780db0765 0x24b630c82ac9257 0x234214dc29b055d 0x168c0ff81fb051a) (w 0x24be1ec874891a3 0x167a498c8250b01 0x138c468848d09c6 0xb441d245a38b46)) (q (w 0x242e1cb890a9267 0x24d624682ed0621 0x24de1bb83830e91 0x15e243ac8751109) (w 0x54490455f8abe 0x161c29284629273 0x24ee245859b09c6 0x76c2c3852508c1)))) (q (q (q (w 0x166c245893b09c6 0xfbc1f3862e9277 0x1fec00c88f6927b 0x237e2cd88de91ef) (w 0x7fe0ff81fb034d 0x198617382ef0cc1 0x1fbc00c80150ccd 0x224e4498424927f)) (q (w 0xbb41d7494189fe 0xb9c20b83ac9287 0xe3c02e8310928b 0x11840ef8184928f) (w 0xe3c188494988ce 0xa4184494b80b2 0x2b41d2494d8622 0x78e0f184f0929f))) (q (q (w 0x22324a8c39f0591 0xa0c14d495389ce 0x166c2a6495587e2 0x14cc41a49578a66) (w 0x25661ab84f2906b 0x1142020c04105c9 0x2224adc34d0696 0xeb24aec08b0046)) (q (w 0x2dc231495f881e 0x2de299857b08c2 0x1522299c25b0ad5 0x8c036496188e2) (w 0x232011c0890116 0xdd4216496380da 0x19da4b3c40b12cb 0x1ea4b4c4d90aa2))))) (q (q (q (q (w 0x1ee08d811903c2 0xac1a2810900d9 0xae042808b036a 0x230a084c53f1139) (w 0x206c21241e1808a 0x230e06683b09037 0x1440ef845f0311 0x25ae02d82c888bf)) (q (w 0xa0c1f884d90b05 0x11840ed846292db 0x25be219844483b7 0x25c624384330885) (w 0x22ba47fc43111fd 0x245c15840db81b6 0xe2c216491784be 0x25d612d860492e7))) (q (q (w 0x13ac4bbc2e908c1 0x11fc21e49798a76 0x14ec271858692f7 0x25fe1cb882292fb) (w 0x16324c0c541123d 0xaf24c1c4e70812 0xe924c2c019001e 0xd6408e498785aa)) (q (w 0x15041d94989885a 0xafc0b3897a9317 0x1a1c2a442bf8586 0xafc4c6c65512f7) (w 0x263e0de8172857f 0x1c6c40a844300be 0x1e6c3cb843305aa 0x120423c847f0f42)))) (q (q (q (w 0xb5434d499188da 0x20fe2a0883e8d37 0x16324c6c98d0879 0x9bc2bc49938836) (w 0x22c2137c4cd0ab6 0x10cc40a48b18b42 0x265e16a844a932b 0xc3c1a9833b001d)) (q (w 0xb9c1d949998626 0x267609d885a9337 0x215c4cfc1670439 0x125c4ab49a18c22) (w 0x2696247869e9347 0x23724d3c1f3055d 0x12542a648dd8a9e 0x14d4245854c9353))) (q (q (w 0x1a7e243869e9357 0xeb24d6c171113d 0x13c1d849af872e 0xbd41d749b1875a) (w 0x10e206bc0d705eb 0x16cc2a644398ace 0x3f24dac5371367 0x133c0b949b78782)) (q (w 0x161c0f1858a9373 0x26ee16a844283c7 0x3a24dec2d504ed 0xbbc19c42bb8576) (w 0x2706178830e937f 0x11424e1c05b01d1 0x90a1b9c54906e6 0x271e15389c58436)))))))) (q (q (q (q (q (q (q (w 0x15224c8c9910a91 0x2624e4c65d0d0a 0x3040528215073e 0x272e1cb883e814b) (w 0x157a4c2c0151309 0x1e744c2455f8982 0xbd606582f4930b 0x134a4e6c05f0ef5)) (q (w 0xe6c4c349cf8386 0xff4201898493a3 0xd541ab858c93a7 0x275e174830893ab) (w 0xc2a4ecc47f0f2d 0x16c17d49db80be 0x277e0fa84fc93bb 0x20fa4f0c25b0439))) (q (q (w 0xd5c28449e3873e 0xb5418449e58a22 0x279e17383770926 0xc2a4f4c1330559) (w 0x32c1d7805b06aa 0x27b602d832293d7 0x21ba4f7c2ef0579 0xe5c40b486f8166)) (q (w 0x21dc4f6830e93e3 0x1e7438c8661130a 0x29c04c49ed8ec2 0x24ac1e382bd0432) (w 0x15144f6839d0762 0x8ba4f6c761019a 0x218c0c489f384f2 0x1de40b981350332)))) (q (q (q (w 0x86423a82370466 0x1e4c22582bd0f36 0xbbc17687a10d76 0xe0c1c28381067a) (w 0x1e940668313061e 0x27b43b085450472 0xe7c072898690c7 0x218e431805b057a)) (q (w 0x274c4f6c39d0761 0x1d842a28381130a 0x7cc1c786ba93a7 0x136409686bd0f42) (w 0x103c20887ad0dee 0x1524342865d08a2 0xec416182c108f2 0x26643b08545073a))) (q (q (w 0x1e6c3ce82370ef2 0xd4c4e9879305da 0x33402f8313061e 0x8e43d288630ec2) (w 0x33443846bd8ec2 0x14ac221479d8a8a 0x111c4c7844290c7 0xaf24ccc52b131f)) (q (w 0x39402f805b13a2 0x27d61c5831293a7 0x1e4c4fbc1330f55 0x11e422a83d30316) (w 0x10cc2b7879b0f52 0x58422584470956 0x197410f82250a2e 0x1a1c34285d71032))))) (q (q (q (q (w 0x96416182c10d22 0xedc4c887928adf 0x2c404d86db0ade 0x1d1c11c87a5074a) (w 0x1d8411b87790466 0xc4a2b7c6bd0f1e 0x26141db879306ea 0x14ac1cc84430686)) (q (w 0x8e43d289d30ade 0x15be35e878f0ec2 0x27ba35ec0a713a1 0xe941d980a70166) (w 0x26463b08545072e 0x149c09088510b21 0x2cc1ad83a501d2 0x1d8429f82bd05f6))) (q (q (w 0x96c1ec87a893a3 0x8bc4c282790556 0x1d8429f852f0732 0x1aec09787aa93a7) (w 0x38c058802b0db6 0x12c17589d3074a 0x1de4182830313a2 0x5e43488619046e)) (q (w 0x197422884d708aa 0x8cc3a385490d0a 0x11b43b082390f4a 0xc16161879b0582) (w 0x1eac1e481330f25 0x2c419d86db130a 0xc2c1ac89d3074a 0x1a4430c805b00a6)))) (q (q (q (w 0x214411746bb8a92 0xe94074852f0242 0x1aec15e805f0166 0x13643d6853f060a) (w 0x197422a845102f2 0x152434886850c32 0x1af43d0879b03ea 0xb0c16084930912)) (q (w 0x8dc3bc856f08da 0x1e944c882330e8e 0xaaa15ec7610472 0x494353430584f2) (w 0x1e8412d86db03ea 0xf4c24987a907aa 0x1e3c37b83b70f26 0x1e9415e80cd018a))) (q (q (w 0x8cc11c87790e8e 0x1d842b7846d046e 0x15be2a2822e857b 0x1d1c3d2847f057d) (w 0x1aee3b082330472 0x276236dc2390ec1 0x1bde36d87a5057a 0x1e5c36d82bf0f49)) (q (w 0x1d1a15ec6f7057a 0xaf63b082bd0466 0xaf416a86bb0f2d 0xafe2a28870857b) (w 0xb0e16182c111f1 0x5ca0bfc5eb02fd 0x14fc45041bb8376 0x17602e830a8bd7)))))) (q (q (q (q (q (w 0x168418d837b12a5 0xec417c89508d77 0x277236dc541075e 0x1bde184831306ba) (w 0x6e43bcc03302e5 0x2b42e741b98886 0xe0400a45cf8736 0xa5c084478f86ea)) (q (w 0x1fbc007893e8213 0x1c5638a821e8f2f 0x1e6e29e839d12bd 0x15b23d4c0c310a5) (w 0x22862a8885184ce 0x13c249fc2650ad9 0x27820f2c1e506ca 0x193c4a8c15102aa))) (q (q (w 0x1c3a327c70b04b6 0x16c31849538472 0x261626c845292bf 0x264613081250f45) (w 0x226644c868d0a91 0x142a4e8c1250559 0x154439f49d38716 0x277635e863093b3)) (q (w 0x22a4f7c0cd1395 0x1ca24fcc3910292 0x54c16f82ed119e 0x12040fa88ea93f7) (w 0x5400c863091d7 0x14ec44e49fd801e 0xe7c31849ff89c6 0x247e219891e9403)))) (q (q (q (w 0x1cb4208841713f9 0x55c0a989849407 0x15441f5857c930b 0x1b4c4e689dc940b) (w 0x1c3a4eec7290e4a 0xd8400a4a078466 0x152432c88fc9413 0x282e13386d08cb3)) (q (w 0x55404d80b10446 0x88e503870b02a2 0x10f421d84b7059d 0x28360ab81510002) (w 0x283423f82410e6d 0x88405085df0c3e 0x55412d82670e26 0x1c2c0a880050002))) (q (q (w 0x87442b8655140e 0x5440aa89870e4a 0x215c1118a070e16 0x281c4a8870a8003) (w 0x28611b870e800b 0x88e42b80050e26 0x1c822efc4810a91 0xedc23c847f13ba)) (q (w 0x1c4c47587330a92 0x1c3c11c82370e6e 0x17b611186870bda 0x96430fc3dd0da1) (w 0xf4c39048eb843a 0x1cdc2f6873b076e 0x11c439445ed92a6 0x281c32749518e4a))))) (q (q (q (q (w 0x277604d83a48c9f 0xc3a4fec72d13f9 0x283e16c8a0d80be 0x28224f1c0c113c5) (w 0x20fc1d78339073a 0x278c31880cb03c2 0x10cc1768461141e 0x17b438e872d0a82)) (q (w 0x1cfc32e89848c63 0x542a4879b0d0a 0xebc188833906aa 0x1cb406582ef00b6) (w 0x1ca423a85ed0e3a 0x28264a987370c62 0x1cdc23a89c91309 0x272439b498592a6))) (q (q (w 0x28041d949c992a6 0x272422a82df141e 0x1cdc23a815702a6 0x1cfc29e8a0912a6) (w 0x1c743188729130a 0x33438749c98bda 0x17b438e89c91403 0x1a442f989149393)) (q (w 0x27f419c854900aa 0x135c3cd866f082a 0x11ec0a988cb13f6 0x254c39b89c90e4a) (w 0x1c744c2873f0a7a 0x934477479b8bda 0x175c32a821d11fa 0x1cfc3cd86630cbe)))) (q (q (q (w 0x1c2c0a88155130a 0x2724392847b140e 0x6423cdc9530e6e 0x6460a8815300aa) (w 0x23be2f68a010e39 0xebc1ce835513f9 0xc4419c88ef107e 0x1c7417685f30322)) (q (w 0x17c4af41918bda 0x196c21e82cd061e 0x1ca417689e30322 0x2724392847b0f36) (w 0x17b438e815702a2 0x64639989530e6e 0x1424288835709e9 0x11fc3188724873b))) (q (q (w 0x23aa23dc9530e6e 0x281c385815102aa 0x1b4412c89e88c63 0x196e503870b07ba) (w 0x1ac43778391116d 0xab4090812f024a 0x1c74503870b04b2 0x196c390861f0bda)) (q (w 0x1c4c31888570c22 0x27f230fc1910142 0x1c7420a840f07b2 0x4cc2e246318bda) (w 0x1444368885703ce 0x93419d83df043a 0x1c2c0a881550af2 0x85a1efc4c7140e))))))) (q (q (q (q (q (q (w 0x8bc028845f0676 0x149429385290766 0x280c2a2872107be 0xa0c377870f080e) (w 0x1c7439686310e7e 0x187c13c81910bda 0x1c3a050c0a10e26 0x17b438e80a1057e)) (q (w 0x196439b40a191de 0x272c38e419192a6 0x27f210bc8ef0bda 0x161c1a1840f082a) (w 0x114c12684d71082 0x1a142eb865d043a 0x5440aa81530d22 0x11b4503870b02ae))) (q (q (w 0x17b438e853d0142 0x28423685490ab6 0x261439f89530e6e 0xafe39982170e52) (w 0xf7e0a483910859 0x19a41a7861b05c9 0xcdc25e845508a6 0x644394818f087a)) (q (w 0x1974249848d0e4a 0x1a1c34285f30caa 0xc0a985490d22 0x1cdc2f6815702a2) (w 0x13dc050846d12a6 0x2212001c73b057e 0x1a8c503870b04b6 0x28600180050bae)))) (q (q (q (w 0x2c44e5898712a1 0x1c742a488ef072e 0x6464a987370bda 0x11b426b81e70b3d) (w 0x4b422a84590562 0x1ca420789fd05be 0x21c440b83b30dde 0x23bc4bf8397042e)) (q (w 0x54c050873f0a7a 0x96c2f6871d02ae 0x17fc32e8a070e16 0xc00288570c22) (w 0x193c46e856c8143 0x14f420289730242 0x1c2c12d85ed0e3a 0x142eb86a3140e))) (q (q (w 0x28605087210006 0x96c05088850e7d 0x175c3518a070e16 0x1b42002c003000a) (w 0x430186870322 0x281c385815102aa 0x62f6871d072e 0x1a1410e81911415)) (q (w 0x1164331865d0bae 0x54c47783b305be 0x1c740ab815102aa 0x286503870b0bda) (w 0x135c23688d10b3d 0xb7c05089fd08aa 0x205c41083b3081e 0x1cb40a781530a7a))))) (q (q (q (q (w 0xe5c002871302ae 0x23bc32f85ed0e3a 0xc11182170e52 0x6001800113b2) (w 0x85c39484750a91 0x439982230d0e 0x64a987370006 0x266a001c4050759)) (q (w 0x11ec3944005819a 0x254c39b846d08f2 0x1b440a086b08143 0x3a4389825903e6) (w 0x54c0c788ef0576 0x17cc48a8055043a 0x1a442eb82210136 0x254c39b80010a92))) (q (q (w 0x544503870b02aa 0xd1c4e740018142 0x53e2cc826e8143 0x233a0a8c59513fd) (w 0x11c4465415388e2 0x55e29d893a82ab 0x36a0c8c53503b5 0x11bc47d40db8a8a)) (q (w 0x85e19386ba83b7 0x168a111c49b0cd5 0x4b44aa426f8a76 0x6a60d481aa857f) (w 0x6ae10381990411 0x81e232851f08d1 0x1f4a104c32104dd 0x21f2137c47908fe)))) (q (q (q (w 0x6449c42e58862 0xd1e19b82ce8643 0xb3e317861d059d 0xd3e26482010a21) (w 0x248a22cc53f121d 0x304323445f8fae 0x4dc07d44658196 0x1f0207dc11d023e)) (q (w 0x1c22234c3f107da 0x11a623486fb07d6 0x11a223dc87b1175 0x149c29083e30b16) (w 0x1abc09886ce897b 0x49c09586ac898f 0x73c27e44c7898e 0x11c1d741c7838e))) (q (q (w 0x20bc2a440438086 0x150417686a48b3f 0x17616b805c8b47 0x17162ab83f30af9) (w 0x41f983f71091 0x17fe30c82aa8bdb 0x1532301c59708b1 0x19ca30dc5370b4e)) (q (w 0x4031461d8002 0x187e000871680c7 0x170a304c0010c11 0x42e645c38002) (w 0x171e00085c68b9b 0x17ea003c001000d 0x42fe45fb8002 0x17e600085f88bfb)))))) (q (q (q (q (q (w 0x65a2e5c0010b95 0x442441978002 0x188e00086228c63 0x1c52327c0011239) (w 0xef420f40018002 0x196e29a876a8cb3 0x222232fc2d7061d 0xa0c1f88897025a)) (q (w 0x19ae1de84208cc7 0x21c4339c3b306b6 0x334352c545072e 0x1ecc4ca87b48d63) (w 0x1aec06686a50d77 0x26f43b446bb8846 0x11b435d46d1901a 0xedc23c84230da2))) (q (q (w 0x1aee0b381610a92 0x1ff2368c489123d 0x122424987e709b2 0x1f6c4c3852b102a) (w 0x4342bd81670d76 0x26c14183f10b06 0x8740b0861310be 0x4b4156861110ae)) (q (w 0x198c14183f1112e 0xee4314862e8d77 0x24408946ef86da 0x58c2e5408f811e) (w 0x74c2c08559093a 0xa0c2c1812d022a 0x151c1dc409187e2 0x18bc1b780708227)))) (q (q (q (w 0xea401e85c70bba 0x1094048863d0226 0xa4c08a81d306a2 0x23c31c801f093a) (w 0x160c43385e7025a 0x17e201ec28307e2 0x24624e807182c6 0x1994089c4830325)) (q (w 0x137c0e581cf02ce 0x18bc1b780570122 0x176424e834d06d6 0x2ec2e385cd084a) (w 0x16042ac88670b06 0xa0c1f8812d011e 0x151c31e83b9003e 0x72c0b381128123))) (q (q (w 0x18a4316807109be 0xd3437783b90c82 0x2ec01f8039084a 0x127401e80910b86) (w 0x4b4047801f0a8e 0x15642c188670bce 0xaf414183f10b02 0x184c30b85ef0c9a)) (q (w 0xa0c09682ad0c1e 0x4b434c86bb0cc6 0x7e14183f1112e 0x1aaa01cc1670f65) (w 0xa0c00f803d925a 0x6c4285401f825a 0x170c2ec403f837a 0x23e1f5858280e3))))) (q (q (q (q (w 0x6400780150d05 0x34c1d840918f92 0x9c2089c39f0a8a 0x138208ac1990342) (w 0xa5c2c841cb8396 0x12941c5850683a7 0x14423042938946 0xd4625384a508c6)) (q (w 0x26ea1b5c551103d 0x15221b7c4a70946 0x13862a88483917a 0x1dba2acc8990329) (w 0x18c22c0c5890a7e 0x59c1124583896a 0x176611b876e8b87 0x1f5a2eec3b70fe5))) (q (q (w 0x151429845e786de 0x84425384a9072e 0x18be2a885688c5b 0x19063fb83dd0dcd) (w 0x198e22287790885 0x199625384a3033a 0x1b9a34cc2dd0891 0xb1a35dc26707aa)) (q (w 0x123410246ef814e 0x1c2e2ec81a3033a 0x8b416b86ef01d1 0xe3c3e483130292) (w 0xbb43dc83b700c2 0x11841018205030a 0x674385846306a2 0x129c0d18731094a)))) (q (q (q (w 0x150c3b7422d8bb2 0x141a116c7f3045a 0x6443e485b30722 0x8b410182050916) (w 0x128c0d184a5033a 0x1c02116c5d9094e 0xb1a1a8c2af025a 0x50407480af0146)) (q (w 0x96c12c86408ddf 0x1fdc12d87548c83 0x179e23885e68e17 0x93e12782570bf9) (w 0x1822387c0610621 0x1dba389c20d041e 0x252c16247158472 0x1c5e184894710ee))) (q (q (w 0x86420382a5045d 0x6940d180d30226 0xb5c30640d38a8a 0x34c306887f05de) (w 0x15ec398871705de 0x81410183910ede 0x17643e481a3033a 0xc9c17d870e81a7)) (q (w 0x8cc3aa4113845a 0xb341b787d705ca 0x34c089805913ea 0x152434386550ede) (w 0x81410187c90722 0x1f8c23c81a3033a 0x176438a87f3045a 0x44e1db87b881a7))))))))) (q (q (q (q (q (q (q (q (w 0x69606987150fe6 0x9e43d588910add 0x4e415786e7054b 0x17643c281e70242) (w 0xa94157413981b2 0x17643c281e70266 0x1c5c177860c854b 0x1b9c42d80a3015e)) (q (w 0x1dbc06c8139054a 0x11e439886910c32 0x1c543f9822d0fc6 0x814101838f01a6) (w 0x6940d185d9033a 0x1a4430c823d0e02 0x1f8c23c81e70a92 0x1e1438a87f3045a))) (q (q (w 0x1f5a051c0d30bb2 0x8cc3aa866502ce 0x9e414e835081a7 0x6962ec878503ce) (w 0xc9c06280cd083d 0x1684283423d8656 0xa9625184a50722 0x1d5202bc07100ad)) (q (w 0x8bc119820b13c2 0x6942c8823d01a6 0x18642eb876f0a7e 0x15242ca86910fee) (w 0x12a423c838f0a0e 0x1f8c3c284a3094a 0x1fec15287c9045a 0x176410182050146)))) (q (q (q (w 0x1fca038c1a3033a 0x28c3fd807112ae 0x17640d1819d040a 0x28e29e811280e3) (w 0x28c2c481a50edd 0x1fcc2a486910c32 0x67410284f70d16 0x17640d184a50952)) (q (w 0x812051c07108da 0x67405180d38a0a 0x28e03885d90346 0x17640d1819d01a5) (w 0x9e42c040d380e2 0x17fa0d2c4a50952 0x1524373869104c2 0x79c1e987f707aa))) (q (q (w 0x17643c281a508da 0x1f240698071047b 0x13dc34540a38146 0x28c3f980d3840a) (w 0x1c42ec81a3033a 0x68c0ce80d28147 0x1c2a069c0710bb2 0x128c25482330af2)) (q (w 0x814282876f049a 0xaac03881a3033a 0x18642ec878503ce 0x96c46042a58d22) (w 0xd4625184a9049a 0xd4410f809b10b5 0x8bc10582110eaa 0xa0c38080d90272))))) (q (q (q (q (w 0x81428282a504f2 0x11b40d1819d0406 0x1e1406987f300e2 0x151405187fb0bb2) (w 0x1a442eb86190ede 0x1fcc038846d0a92 0xa0c155413981a6 0x79c06287010c82)) (q (w 0x11b42a486910c32 0x1e1406987f300e2 0x84605187fb0bb2 0x47437380831099) (w 0xc9c3e4841d0266 0x17643c281390656 0x20e38081210146 0x20c1e988850fed))) (q (q (w 0xa0c13c86871032 0x1a4430c82b10556 0x79c038846d0a92 0x17643c280d30fe6) (w 0xd4410180a30ff6 0x68c0ce85050422 0x1e1403882330eaa 0x68c0ce82050bb2)) (q (w 0x120a038c76f0bb2 0x1fdc041c55104c2 0x1f241ea83d30dce 0x812051c46d076e) (w 0x34e0d185d9033a 0x252c05180db0f71 0x1e140ce820301a6 0x62402881870bb2)))) (q (q (q (w 0x28e038822d0346 0x6240c3805101b5 0x68c116807101b7 0x168411e82928273) (w 0x1ee41db80d30f92 0x28e05187fb0272 0x61c05182390fe5 0x1c611680710346)) (q (w 0x2772051c5510ad5 0x211415540d385ae 0x14fc44d413986d6 0x1ee20cec4a50952) (w 0x83410e42118c5a 0xfbc26e857c845b 0xa4e2e58668847b 0xe6c10c80cf0155))) (q (q (w 0x5f417181528157 0xc9e13e8334854b 0x1722195c1f50555 0x16940ce43518aa2) (w 0xdbe2cf8812833b 0x1a1c40c84b30ad1 0xa0413e85fa87df 0x1376119876e8907)) (q (w 0x1fcc1e984e10fed 0xf4c3fb86bb0e2a 0x14163e484dd0eaa 0x1b142d083910a19) (w 0x12940fa81f30fde 0x16421c8c0710946 0xaac13c81a5084e 0x96c25284a90722)))))) (q (q (q (q (q (w 0x1fcc2a486910c32 0x14fc1e987f70e2a 0x90a0d2c7550f0a 0x1fec3e481a50e2a) (w 0x1dba0d2c4dd0a0a 0x1fec3e481a5033a 0x274c3f7419d8a0a 0x1c425184a50902)) (q (w 0x11b43e487150fe6 0x7cc3d54071833a 0x6962898452833b 0x17721c8c4d90b92) (w 0x844213c0710e2a 0x128e10586368423 0x86410f80d30c19 0x36c11740d38416))) (q (q (w 0x152434885d701a6 0x9e44e583971256 0x1ee42a280cd0346 0x1fcc1088755084e) (w 0x2c442d40d38e2a 0x48409986c50dce 0x186415582ad03e6 0x33403885490d22)) (q (w 0x1fcc3c284270f72 0x8dc3b780d30e2a 0x13743aa40d38ede 0x176406987850c82) (w 0x36e09a89a681a7 0x1c20d1c04b0231 0x260438a87f30226 0x34c23685e70fc6)))) (q (q (q (w 0x129425387150fe6 0x34e206860280e3 0x892089c4f90fd9 0xc22108c16704b2) (w 0xc22213c48d0716 0x124c28844a5891a 0x12a61198766894f 0xb86170817b0c61)) (q (w 0x1dd226ec18308cd 0x18bc3fa44f98466 0x95c11245058936 0x1334224456982c6) (w 0x160603980528adf 0x1dda2d2c53f045d 0x17763c685d9846e 0x179e26084930895))) (q (q (w 0x17e2116c2550459 0x1f2a12ac27b04fe 0x1dfa2ffc5970b2a 0x6ea2d6c5ad0b5e) (w 0x16c43e841bb805a 0x16642cb877e8b5f 0x165c2d7878c8b2f 0x58c13182248b2f)) (q (w 0x16c609786a68b5f 0x5ca27cc4f90eb5 0x1c414644cd899a 0x69e03881a6851b) (w 0xa2a03ac07100e9 0x1c442a428b80e2 0x1836038888c8c07 0x235214bc071052d))))) (q (q (q (q (w 0x1c4007462d80e2 0x560388014801f 0x1e7a00cc0710031 0x1c40ff463780e2) (w 0x1906038866083ff 0x1e3a084c0710211 0x1c4190466180e2 0x1c603881d28643)) (q (w 0x1a4a0e9c4a90e99 0x7d427f4665801e 0x3c00c86808cd3 0x1aee00c86448d17) (w 0x1b1600c80150cc9 0x15c2373c4310875 0x145c10e470184b6 0x1c3e271860c8e17))) (q (q (w 0x1aee00780150d75 0x10f2385c70b0ad9 0x79408e443d8862 0xd6c1ae858683cb) (w 0xd8420f471585f6 0x6a20fc8e5113a 0x1c5e0078019002a 0x104e209841b0121)) (q (w 0x13f2345c0150d15 0x354341471d89b6 0x6bc10e40cf819e 0x2f406187a6835f) (w 0xffc1eb87488e43 0x102c3a447258812 0x1cb626c88b28e53 0x160a05ec0bd0d01)))) (q (q (q (w 0x13c0d145838966 0x130c169844a8347 0xffc20487488e63 0xc4c1a982fa8e67) (w 0x147c2234737861e 0x2f606180bc8e77 0x8ba061c2930975 0x8e43b542938532)) (q (w 0x53e0a7828c8533 0x156c2c4836111c9 0x12ee2d7861e851b 0x139410345898bae) (w 0x110c2668446840f 0x1cfe02d87a6899b 0xc82026c04d08cd 0x15740ff82d313ca))) (q (q (w 0x1f0a190c4450886 0x1494190455d88fe 0xc8626088bf0abe 0x2002292c47f0fbd) (w 0x11fc3a747558902 0x1de624087e48edf 0xe4632e88250721 0x18e082806500c5)) (q (w 0x1f2c3e184930641 0x1f6423a87d280cb 0xc862058988820b 0x132a103c2e9040d) (w 0x6cc28444cb85a6 0x7f403b45098992 0x1cfe02f873e80ef 0x1b9a3c2c4e512ed))))))) (q (q (q (q (q (q (w 0x211444b46e788e6 0x1e6e062822e8f1f 0x26723cfc48512dd 0x8e43b847b9818a) (w 0x128407789128f93 0x104e209845881df 0x9c222cc19b0545 0x6041494247848e)) (q (w 0x9fc0bf82548303 0x3140f285ea82ff 0xec0bf41e5853a 0xabc44a819504ae) (w 0x7d430c85f30562 0x111a0bfc47d02ce 0x17c16c80e90062 0xb663c788888527))) (q (q (w 0x1b420c0c5430301 0x31405e46d18a82 0x1cc62498730817b 0xb92103c48d040d) (w 0x12343c242e588e6 0x6b60d6864e8f0b 0x1c2327c4750d11 0xaf402b40718a7e)) (q (w 0x34e069841280af 0xb82209c49b0b05 0x128430e42c18582 0x160e2d489a485c3) (w 0x141a30ec13f12cd 0x1b9c16684ab0dee 0x1474294822e8d13 0x100620087288a53)))) (q (q (q (w 0x3a37bc05b0621 0x3ea394c38106ea 0xb64156429f853e 0x121c27580b685b3) (w 0x169c4d540b78866 0x18dc00c866489d7 0x1bfa31bc40907fe 0x11e43e2466588fe)) (q (w 0x1f5e24087ca8f1f 0x15e23f1c4790fd5 0x138c14b84c90a12 0x5462ad859502a2) (w 0x6e621981b90f3d 0x142639384710e55 0x57c3a084e301d9 0x219408240ed82b6))) (q (q (w 0x1d5c23a8750820b 0x16602c85808f3f 0x1622c0c28f0519 0x47202cc18305e2) (w 0x20523f6c40b00f2 0x24ba3f7c4330912 0x98c2fd47f3879a 0xb44345425384a6)) (q (w 0xb541c6831284c7 0x1fde14687f28feb 0xcb400a80190589 0x27da16dc2dd05b6) (w 0x2cc34147fb83ea 0x59c2c9481f814e 0x20be0b3843a8b27 0x211625584c10f86))))) (q (q (q (q (w 0x1e04e809f000d 0x128e4cf84a31105 0x1602003c00704a5 0x16c47942538a7e) (w 0x124c43189868b03 0x188a424c4c105aa 0x2156112884d841e 0x6e626084850371)) (q (w 0x132626481b30a19 0x218e3af82590dad 0x132220fc3cd083d 0x66c15044c986aa) (w 0x125c2a642a18332 0x14e629c865a90cb 0x10fa32dc24d0af1 0x8dc3b3487b859a))) (q (q (w 0x1f142a1878490fb 0x12ac42286e7085e 0xddc286442f82ce 0xf341ec809109d2) (w 0x1c8c134862d03fe 0x13dc39180650982 0xa5c20f4065886a 0xf64391853f01a6)) (q (w 0x424264866e81a7 0x25f2084c4e70a7e 0xdfc36041ff87fe 0x9a60f381f30a1a) (w 0x1c8c06981090bb5 0xf341ec809081a7 0x261c2c0881e883f 0xa344ea852105aa)))) (q (q (q (w 0x1f44391814f083e 0xcb4164414f8efe 0x6640fe80228993 0x13a60f482ae83fb) (w 0x556373818b02a9 0x21f20c5c28109d1 0x34c3b344e9876e 0x33a069c3a7083e)) (q (w 0xd9409d899d12ba 0x143436086fd0136 0x79c0f987af044a 0x59c3d58259085e) (w 0x1a1c32a86910bae 0x1d32067c3770a92 0x1b843b380cf0466 0x34c3e883dd083e))) (q (q (w 0x13a43bf87c30aba 0x3143b340cf876e 0x1e4030802b01d2 0x4bc09286c10dfa) (w 0xf7420f86e106ee 0x13a43bf80cf0242 0x6fc011402b876e 0x92408b40238112)) (q (w 0xaa044c271048e 0x129a032c3b700ca 0x33e0f3826906ae 0x222069c6e10f56) (w 0x1e406280230366 0x49436086fd06fe 0x1d9c0698121025e 0x13043a681b90f1e)))))) (q (q (q (q (q (w 0x2122044c6e10efe 0xddc28340d3816a 0x34c04441b988da 0xac1ee83d9083e) (w 0x1a9a044c3b700ca 0x13940dc40cf819e 0x124c1a741b98f1e 0xdfc03c81fd034e)) (q (w 0x4bc09286c10dfa 0x130412c80cf0242 0x1d32067c6e10e46 0x107c0dc80cf01a6) (w 0x2242af83dd07b2 0x13041db80650efe 0x13640aa402b8056 0x197434386550c9e))) (q (q (w 0x196346867b0d0a 0x812044c09b0449 0x18418940cf8366 0x27c0be85cc81a7) (w 0x58c2d7818f013a 0x13f419983190446 0x17cc26c864f0b8a 0x1a1441286910bae)) (q (w 0x5562a4868d0cf6 0x4541aa80cf0045 0x9e40628233023a 0x186403c82ab0ece) (w 0x49434886c10dfa 0x1a9c2a48121025e 0x1dfc0fa824d0fae 0xf6420f86e10f96)))) (q (q (q (w 0xac1db84e907ba 0x1dfc12987668047 0x12ac3e1859304b2 0x9e44c986fc819f) (w 0x13ec155812509ae 0x53c0fa82590f56 0x175c32a867b019e 0x1a44343868d0c32)) (q (w 0xac3e587d70a92 0x1b8420f88410956 0xedc01187d107ba 0x1d3411d877e819f) (w 0x1b0447886fc822b 0x53e090812f024a 0xa3429180b50451 0xda40a782af04f2))) (q (q (w 0x19ec08a81f50cd2 0x1524348868d0c32 0x13440db81bd0386 0x12ac01587cb0fae) (w 0x1b8420f88410686 0xedc3a6802307ba 0x16c175830e822b 0x8a422081710d06)) (q (w 0x1af405a88c50a5e 0x33c3a6811505aa 0x8c3e8841f1082 0x12bc42640cf876e) (w 0x164c4cf86b3044a 0xec34386550bae 0x1a442f981951106 0x1dfa08ac1670a92))))) (q (q (q (q (w 0x6de1db814f90fa 0x12241748a0d0999 0x1b820dcc43305aa 0x7f612c81bf87ba) (w 0x1f2c0db81f5022a 0x74c01583b70fae 0x1f1208ac3b70f86 0x107c1a481b902aa)) (q (w 0x1f1c3c985650436 0x6dc0fa80cf0fae 0x10d41db802b0f96 0x12244eb41b9822a) (w 0x193c1b487c505aa 0x12ac2e981f50cd2 0x149c05a8986840b 0x1d3420f82050af2))) (q (q (w 0x33c01187d70372 0xedc01587cb036e 0x8e1db81bf022a 0x59c4cf88550d65) (w 0x33e25087f88057 0x45612e81ef0561 0x44a0dcc4890625 0xb22089c49b093a)) (q (w 0xf4c4054205801e 0xcdc0fe802a8447 0x59c17282a50dce 0x195434885d7076e) (w 0x1524342865d0d0e 0x89404d8848848f 0x5841ee86e104b2 0x91c3e182d50bce)))) (q (q (q (w 0x1d342a486910bae 0x8cc1db80230b5a 0x88c1db87c50f1e 0x914015422387a6) (w 0x8c4160874d066a 0x232c2e284b1095e 0x136403281db0ece 0x1f2c3e3877f0b2e)) (q (w 0x209434885d70d0e 0x1524342865d054a 0x88c23c83b70046 0x1b9c19b802a80cb) (w 0x19540b382e504b2 0xf7437081d303b7 0x175c32e82a500ca 0x152434886870d0a))) (q (q (w 0x1961db84790f86 0xfdc4ad85130b91 0x209432e815509fa 0x1524346867b0d0a) (w 0xd7c045415589b2 0x1840a383790616 0x5540f381f70d82 0x1dfc2cb823b0e9a)) (q (w 0xedc3e387930aca 0x106c0f2824282ab 0x1eac09081250dfa 0x12a415385470e9a) (w 0x55415381f50b7e 0xf7420f85730dc2 0x151c032843505aa 0x88c3e5802308f2)))))))) (q (q (q (q (q (q (q (w 0x8ba032c3d3076e 0xf4c3e240d581aa 0x2742032c3b700ca 0xe0c007415584b2) (w 0xb0c3d0422386ee 0x95c0d7864e8463 0x4940df41af83e2 0x5fe3e187c702fe)) (q (w 0xa7406281fd0945 0x17cc3e1817f0dfa 0x74c3b381f50bae 0x14ec2a48691089a) (w 0x8c3e885ff00ca 0x275a0bfc3b7036e 0x1acc20f82cd06ee 0x1d340fe848d0f86))) (q (q (w 0x15ec2df85490d0e 0xa9c2a3802302fe 0x8cc03283b7036e 0xedc2ae83b70ece) (w 0x60c06a417f87a6 0x6de0b8869881ab 0x110c1e985750045 0x194244843305aa)) (q (w 0x4d4356402382fe 0x268415840658266 0x20fa0bfc13304b2 0x20bc3ea41bf819a) (w 0x1db44f787e083e3 0x11e41b941fd8f6e 0xecc16f849f093a 0x33411c87f1072e)))) (q (q (q (w 0x7f43b687b70a8a 0x90e435854883fb 0xf82122c4e511ad 0x14ac1cc84430986) (w 0xfa123c2d5130e 0x66418d838309ea 0x94e09688e8807f 0x12ac331819908b1)) (q (w 0x1dac40c84330a66 0x9e415581390c22 0x1da40fa87770aa2 0x284225425792ea) (w 0x2f404282dd005a 0x1adc3f6807901c2 0x1a8c30c82b1025e 0xf4421588850d16))) (q (q (w 0x1b5c36e813f0792 0x1dc44ba876903ea 0x213c43a40a18eea 0x95c05086f5024a) (w 0x16742d987770ee2 0x90436b87750ece 0x1b7411f82390a96 0x5844cb40a190e6)) (q (w 0x15b42558517043a 0x184442b88190ae2 0x1dc447082530ed2 0x4cc00f87770b36) (w 0x1b7436b87750dea 0x28443982390a96 0x94e066822e817b 0x95e3e7871b0fb9))))) (q (q (q (q (w 0x27e41258201034d 0x1dc3f680790232 0x13ea03bc14906f6 0x180a100c4ad08fa) (w 0x9643d7424b8a3e 0x676097819c84bb 0xeb2134c051045d 0x2592138c40305ce)) (q (w 0x11fc3d942a58806 0x19ec41b42af8f7a 0xb0e0fb82c18d1a 0x239a001c53d0005) (w 0xf0c21042dd8a3a 0x1ad218cc3af0766 0x92413a433580c2 0x19b425f4107820e))) (q (q (w 0x24c430742758bfa 0xdce12c801e86cb 0x7a1e1c487088d 0x154c209441b84b6) (w 0x57c23344218aaa 0x1c7c2a082ed02b6 0x105420786c48857 0x1106011874a885f)) (q (w 0x11aa223c491131d 0x1a0222cc15f02b6 0x3400b846b8472 0xaaa248c7390026) (w 0x167c2bf449d84b6 0x211c11444a18aa2 0x93412d82610e1a 0x802251c15902ba)))) (q (q (q (w 0x18cc39a81f50ba6 0x3400b8489091a 0x7d427d44a78026 0x221407644a9895a) (w 0x206433d84a90cce 0x152431986870d1a 0x5c25384a30fde 0x3b60ac8013001a)) (q (w 0x5c3f7847f0c65 0x564253c013001a 0x150c3cd40ed81da 0x9e414186810de2) (w 0x4c006815d002e 0x3b439544a982b6 0x5c076863e8963 0x3b63958013001a))) (q (q (w 0x94c0668585075d 0x19c40ad815d0d02 0x4c00680170046 0x13060668680897f) (w 0x12fc2798361075e 0x10ac2a082ed091a 0x3b439e80230ce2 0x3400b819f09ae)) (q (w 0x1162076c72b0026 0x12dc11a419f85da 0xaac2b588bb0396 0x1fbc30c88190c66) (w 0xfdc1f986910d0e 0x5641b785490946 0x12a4258872f0e32 0x8c39e85510e56)))))) (q (q (q (q (q (w 0x129c00680170026 0x1cac0cf871f02b2 0x177c3c886868397 0x18cc39a84a3095a) (w 0x14ec2318489091a 0x8c39e81cb0c8e 0x1cac076819f0e3e 0x5c31f815f02b6)) (q (w 0x1a4a076c013001a 0x5c04d80b5114a 0x1a020cfc013001a 0x5c00981cb8466) (w 0x267c3194235801a 0x145c11a86930d36 0x175c40c819f0ada 0x152425186910d0e))) (q (q (w 0x8c39e815908da 0x4c00680170c7e 0x8d44cf8692833f 0x18cc251856d0a2e) (w 0x1a1c40c86910bae 0x56440a85090a92 0x3b431f844d02be 0x5c00980230e7a)) (q (w 0x67e248819f001a 0x1c4a11ac4370ae1 0x267c0d481530042 0xecc15582df05ca) (w 0x151412980cd04f2 0x1c640ad815d0d02 0x186425183970e5e 0x206432a86910bae)))) (q (q (q (w 0x1524342865d0d0e 0x5c006867108e2 0x1a442eb85c30026 0x6a623884a30a92) (w 0xdcc37886f91205 0xcb440b82e70e82 0xe5c1e983cd0e46 0x19c41ee801b07b2)) (q (w 0x1cf400680170026 0x3431f80ed0352 0x2052076c013002e 0x6a60af815908da) (w 0x5c009800d0d01 0x94c12c830487e7 0xfcc00d81f50a8a 0x26f424980b10e6a))) (q (q (w 0x15243488619102a 0x57407687270352 0x19c40af815b02b2 0x4c00680170c7e) (w 0x3b40e5870c81db 0x67c009800d002e 0xd7c08c40ed8922 0x1a0203dc3af00f6)) (q (w 0x5c0768159846e 0x1812006c00d0026 0x136415f401384ce 0x114c0208450802f) (w 0x56e20189ae8083 0x5761e883c90659 0x12820afc4071221 0x1a020cfc47509b2))))) (q (q (q (q (w 0x125430141a98a8a 0xeca129c97508be 0x3416482c70352 0xf4c32241a98982) (w 0x6c13388a4857f 0xc164c3809b0162 0x12b4196c16711c5 0x175c40c83050c66)) (q (w 0x12042ef86910d0e 0x18fa182c00d0592 0xc143a4824104a6 0xb1419482cb09ee) (w 0x1594006831d0646 0xedc3d34253857e 0x24a4129809108d6 0xc7419183290352))) (q (q (w 0x72c3494253801a 0x134c22441cb84a6 0xfbc0e685ec84a7 0x216215fc45706d6) (w 0x9c18643058252 0x110c0de833d02e6 0x2cc1d240278c06 0x30443782ca861b)) (q (w 0x14ac28f83b11362 0xdae256862e867b 0xfce3cb800f0395 0xfde1c086610032) (w 0x215c40c88a3133d 0x10de09a88aa880f 0x115e42b88190e15 0x11660f981290561)))) (q (q (q (w 0xdf61be838911ed 0x11540c982e300ad 0x1eb43fc87e30c12 0xb5430140578fd6) (w 0x261c16a89988327 0x201c1ee86ec85c7 0x115620889ec8713 0x1272231c2390eed)) (q (w 0x118c402447183ea 0xcc01883a488c7 0x23da248c3970067 0x127620183fd07a2) (w 0x1af4323892b0eed 0x128e4de8031072e 0xecc1de835b05b5 0x129e2a083970db6))) (q (q (w 0x150423083610759 0x136026894886c3 0x11861ed83cf001d 0xce1cb803308c9) (w 0x12a62a082f30ca5 0x20fc3f584311319 0x5840bb88c7059a 0xcc29287df072e)) (q (w 0xce24884630946 0x253a251c4330f29 0xe641d244b18736 0x1d540fa86a6897f) (w 0x16c32344c19002 0x130e35e89cd0e36 0x1b340a480610119 0x163c35381e703e6))))))) (q (q (q (q (q (q (w 0x13041c584c30a4a 0x13041db87d08983 0x1f04011880704c2 0x1f42260c4630066) (w 0x1bb4268c3b707aa 0x118c01987c10982 0xcc26887c08983 0xb4036403388c6)) (q (w 0x1e404580850362 0xf441e488f706fa 0x1b3438487d100c2 0x1bb409781250266) (w 0xb626081210066 0xce2ef84c31001 0xac2016c02d0bb9 0x142a03cc261025e))) (q (q (w 0x20741ac85b9060e 0x102c08e83210fda 0x6cc0e080f90546 0x23dc08382490332) (w 0xf541e883c90452 0xe6c4a785cf042a 0x3a411989c30c8e 0x8c2a3802d1056)) (q (w 0xcc29241078bb2 0x184c35381b190be 0x1b34130845903e6 0x4fc0a486ed0e12) (w 0x8c4038121028a 0x1eac0d886128367 0x8c403812f00f2 0x14942a441b183e6)))) (q (q (q (w 0xb434d40338066 0x96c01986871032 0x41c3ae8023100e 0x7062ec878d0366) (w 0x96c0e084070fbd 0x6cc40381070eba 0x17643c680330d0e 0x150c49241078046)) (q (w 0x7a4155805704f2 0x83410787771056 0x12ec0b2820b0a32 0x89410f80370362) (w 0x15a412d86470dda 0x26c2f180a70162 0x17cc2eb865d020e 0xcc34886850c32))) (q (q (w 0x8c40385d90f1a 0x1a1a019c7ad0ff2 0x41e2a48057880e 0x1f0424e879d0eed) (w 0xff44f640338066 0x6ce21983c28363 0xcf20e0c2d70619 0x1cc44f388f7077a)) (q (w 0x7a60168493102a 0x153407285030625 0x7a43e083b7100a 0x147c29583a50896) (w 0xb4249881505aa 0x115c308843683d3 0x83e1db8462841b 0x20fc23280e10cbd))))) (q (q (q (q (w 0xa8e1cb82ed091a 0xac0ed825b0711 0x1b9c0a9833702fa 0x175c32a865d05ca) (w 0x152434886870d0a 0x1fac1d9852505be 0xa8c066878d100a 0x1ddc2a282370472)) (q (w 0x83c3e0839702ce 0x1dda0edc1e90fbe 0x76e0ed875d0466 0x186a0f4c5130871) (w 0x6e417d420f892e 0x269a0dcc00900be 0x168428741298252 0xc1e06083b28547))) (q (q (w 0xc3618d832507c1 0xc8632082e7001d 0xef41aa833b0d89 0xdf61ea88d8867b) (w 0x2be057805f01d1 0x10241c4c3d10d89 0xc160f983048787 0xff606580c10d25)) (q (w 0x1722050c3d50141 0x18942fb893d0aae 0xc841d944398c4e 0xe5c1ec88710822) (w 0x11662d388648897 0x1b12225c0d90895 0x13d21bdc37b070e 0x1d0a0fdc50703f6)))) (q (q (q (w 0x268c3ac4387819a 0x1196439875888c7 0x1020fdc1fb0a21 0x10632e88250872) (w 0x10e61db83d50e99 0x127636a88d90b61 0x2541d883c50a61 0x25c29840938126)) (q (w 0x24c1d283bf094e 0x24e2198541072e 0x242c176833d0611 0x25e0598328812b) (w 0xb5404a84790ea1 0x208204ac76f08da 0x90c31743bf885e 0x10be1cb81c0878b))) (q (q (w 0x230a253c387075d 0xdd436244c18a8a 0x129a261c33b0792 0xcec19e870d0642) (w 0xe940538096894f 0xe5c38682ef05fa 0x7041fe4097894e 0x1d2c1cb8097075e)) (q (w 0x1d3204bc33d076e 0x46204bc0970986 0x31c4f642fd80e6 0x25c232433d8a6e) (w 0x36e13c80da812f 0x119a253c0c71339 0xbb4219848903be 0x119e27784f30a82)))))) (q (q (q (q (q (w 0x272a261c05b0615 0x17c4b544d181b2 0x1d641cb844089d3 0x151400244ef90e6) (w 0x13bc22086c50e86 0xf641e688730eb2 0x105429e890c800b 0x25c21644ef89ce)) (q (w 0x13ce17c898a812f 0x13d61cb892b0e85 0x19f227dc14307c1 0xa0c1b745038166) (w 0xff602f83fc8a0f 0xf6c3a281f30939 0x21dc1de8321046e 0x1a4c3ad87430f3a))) (q (q (w 0x13d419a800500be 0x9da284c0950e1a 0x11c34980a70602 0x1d6429b85030766) (w 0x11e1fe83970a12 0x2cc05384f50351 0xe1c1cb83bf1266 0xefe1a684248767)) (q (w 0x141a1fec0050eb5 0x1d1227ac3e3012a 0x13d43ae4503846e 0x1b54423885289eb) (w 0x13d437980830a0f 0x1d6c2818095008e 0x1d0c3ce8387000a 0x1d0a023c3b30eba)))) (q (q (q (w 0x11c23240838a06 0x2562b081e2808f 0x20ca0f1c3c90711 0x270a1c3c6551032) (w 0x95c3ff43898196 0x9fc13d85ca8767 0x150c17884dc89eb 0x2b6056822889bb)) (q (w 0x3520e5c1cb0ccd 0x5b42b740d58a86 0x142636386b882db 0x133c287c2db0885) (w 0x143c4dc81b2899f 0x6ce243843305b6 0x143e05380b30645 0x1f6a288c1f300f1))) (q (q (w 0x115c20381610fde 0x1b240f982b10c22 0x144e12d81210276 0xb1421383b70d05) (w 0x128c332451d858e 0x12344a5452388da 0x7cc0fa86af0e06 0x60c17885230d4e)) (q (w 0x8bc29684dc8a63 0x1e8c3638279091a 0x13760c185430d4e 0x1f641c583b70ab9) (w 0x120423f86f70946 0x14c402c84dd08da 0x1f0a26ec18305e2 0x1bdc25187d90716))))) (q (q (w 0xbc4236848108fe 0xe8c18744a38306 0x1ad2296c05b05e2 0x82c10f884700f2) (w 0x1b1c1558279045e 0x18642eb852d091a 0x19425185490d22 0x26c0c1854300b2)) (w 0x16c09080e90162 0xcb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177427936563469212387987540404125700),(1,1148541614467727558),(2,16980017204),(3,262463237855265752723526688774),(6,163),(7,119860593524869),(9,563012082606710813),(10,119860593524871),(11,38387564200849226951163935),(12,119860593524883),(13,702641815212294172),(15,4685909879624235917343),(17,16979533911),(19,5111761501465225093723290602995877),(21,1032535083889495148391741956102),(22,17047003262),(25,1144038009269633145),(28,1026938368556441637),(30,1724914395572043808),(31,76775681921134051743604901),(32,37726427264749947154101270990001396369246539841602),(33,122060220211335),(35,14429880372),(38,74357498236005667501949079),(43,1697925785773899829),(44,8523220008206863573127),(46,114362498031749),(49,386578382675321619935310031556661039235089),(50,314451316776578159120243658556354761031713),(51,33852911673054519103692804),(52,7674638256169058181253),(56,77078245444448234050519202),(58,4422080338314117699579800034803847),(59,4888617854600751663623987992338568),(60,11806479192864883712017),(61,549710363109187388973622886534),(65,12080119860),(67,1153061708313116883),(68,1387190602873348132),(71,14093884489946423287870),(72,1008926177124515936),(73,69823915677937120580886660),(74,633902378211994207992644591822),(75,9445746397713320378420),(80,9482761497897104834625),(81,1711437685778645052),(82,118209647952019),(84,968373436358566035),(85,100615985537171),(86,846776247694688403),(87,87971467542661),(91,1148554809681158351),(94,9482761497892609032257),(95,1116993323036344440),(97,277331515939669825596911108140),(103,210023767433310),(105,127557309071505),(106,8523251546600273862791),(107,999917328669073543),(109,1441256890629103633),(110,963870386419851397),(118,1573027),(119,4685954937063738163236),(125,549711270910478344306795102350),(130,1080990369707925609),(131,4612231011163682865205),(132,633902378470253115977607078050),(137,1657456611449176144),(138,1441187617906622493),(148,1441187619047464977),(156,314474553079777614144354091056),(167,15033172032),(168,77078356138428975969394850),(169,13208413748962578186278),(170,11806208975238309601309),(171,9408961006405741690977),(172,106112671072388),(173,1108009217821368518),(174,15101182115),(175,123709488029855),(182,9335083949869669720237),(185,98967590576260),(186,125355869642884),(187,125356406513796),(191,30528955906382802507399197),(192,8523220018653901873302),(194,100067236438150),(195,126456052433063),(196,126455515504774),(197,1441221704109383712),(200,9187550532977523703905),(201,9298240004618901536972),(203,1769972931565568044),(206,4464580475936642932753),(207,4686036011203685048382),(209,8191250673024489439367),(210,13208422760010325221414),(211,102266259734690),(212,118207298977924),(213,131954281685136),(214,37480832969660160073408558),(215,61150735102737399022023700040867266605),(216,1108009218089869462),(217,616563963479792805475801006212),(219,1062975421308903557),(220,69218899316263053487014021),(221,12080947341),(223,127008023134391),(224,1720453),(227,13577312602188096593959),(229,131951194325124),(233,15033172020),(237,139654150996065),(240,9076843046387410083975),(241,123708884025396),(242,631424986754742959874925396127),(244,107599010185720359486521405),(248,107602810147447198712610869),(253,5192925804921273141655915116216513),(254,876630),(255,77380661420846272550281435),(256,13577366650333441073200),(258,65894242622850079749456006),(259,132506654990502),(260,9408924972109419520162),(262,37782510824074426047561745),(263,139104932995287),(264,11363649248705133125652),(267,77078319244940828349309135),(273,132505782591621),(278,1387177408666705956),(280,13208949690512576405571),(282,14020088501502648746021),(286,14093884496543895789647),(289,25569468520),(290,74357830281905344760897734),(291,76171219011326188675367060),(293,76171440408285519812329668),(295,15089914069593136472110),(297,623994323798635247737742131364),(298,14610298723676822274079),(299,9298244455434923311200),(302,314473343821745462803484106781),(305,119860593467574),(308,74356280566225577106915463),(311,126459139006569),(312,1108009217821393103),(313,1135012671898681500),(314,307042076882518952194490089516),(315,14430011540),(325,869299742987010207),(326,9445881522749001294014),(329,8560320698771452379269),(331,1148522920622260386),(332,16711991398),(333,38387453479834795660148768),(335,5172564160201938812958670295548046),(336,864796144030818462),(337,77077913376038260135559344),(338,1153045214095073440),(343,1117018066275606614),(349,1157531217173840008),(350,67),(351,157164619157637761876743976406331886706657696103026796103035469868),(352,113945723119711875372810288),(353,113945723119711875372810257),(354,887298196832829572),(355,896305396087570564),(356,950348591616016516),(357,124804368744580),(359,32039854985043497856811012),(364,314465182133603519358027694100),(365,125908712800453),(366,138003139313814),(368,7748194942241286616875219410231340),(369,1044961019712143492),(370,1603338098971279413),(378,122060220784775),(381,1035945575865442438),(382,67101286662872519467475079),(386,4686035992508765560849),(387,1108003719927611539),(390,138553499181212),(394,1513271053555212304),(395,1157525168114761792),(396,628947897159989211547749826710),(398,923326993851793540),(400,981902929958592674),(401,932334193106534532),(403,1720444884026400827),(404,986377388634980484),(405,1441214007528112188),(406,15385147566807795408949),(410,98965240840208),(412,127557107761288),(414,1121518367704539295),(415,9298167939327006572692),(416,77380144857964063808397509),(419,178128199131140),(423,77380587593332631719485585),(424,14093884498193834369118),(432,70126220951342273326080198),(434,1445725307562344510),(437,1711437685778686053),(439,4686036011203080994878),(441,4685909879623765975069),(445,8892344073304956895284),(446,1013408880594001981),(451,126035128867289459990233148),(452,118208238616711),(456,124826276857169123925016614),(462,633902075796053850299794063534),(471,122060220711062),(473,9297771570876174336096),(474,123709488226454),(477,15385134048311459332122),(479,12987007780782785290272),(481,9408852910118207389748),(482,572025880273846376),(495,1153054010859307153),(503,1697925787183620173),(505,8855419053362740609158),(507,1080987620258488526),(510,12080611380),(512,9150598493085333971064),(515,1878069770868719669),(521,309519165997544756919495245870),(525,4686035998006323879967),(527,139103254986848),(528,37783470270965980770877486),(531,1085494518890414276),(533,127558852304982),(535,1761413),(539,1441205211435073553),(540,810734252710354996),(542,13134550211474074664996),(543,13134568226422339960885),(544,1139528365549494324),(547,75264524633102766765932676),(549,9335160505015148495007),(554,1108005919286091926),(555,1878069768117198884),(556,139104933036273),(557,3121509),(558,14093884498192089227295),(559,1026940575633997924),(560,13825712261),(561,1148550408211202100),(562,12080578612),(563,9372026984762030350542),(564,1144031963700273247),(565,136898996650116),(568,11806479219254303899701),(573,7708197100478707265419444872511524),(577,14905541226988472623148),(584,14429757573),(590,3651220003732954158389372043788305),(592,4686036011203483729982),(594,1085494517749563588),(595,118208171507857),(596,1040455223410835663),(600,13154820243),(605,6247244621162532862840329503670278),(606,77379148612163800453095519),(607,14698446996),(608,122060220809399),(609,114362498449543),(611,711654512695975969),(612,65894242622850078675615876),(613,1139538264443338957),(614,76473118411324069168709764),(615,70126147164367627486863533),(616,127008022913183),(617,1135039063399170220),(618,1135037413527748780),(622,38385170430669731582315002160411312158),(624,572025880273813564),(628,116009349562505),(629,139104932995303),(631,1148557009375387855),(632,1080995317645164718),(633,1040449725516660871),(634,14352044306644888551455),(636,16912449588),(637,9298167939326604222625),(641,100617394061364),(642,208924121751659),(643,6641544021348689805340),(644,131954281414705),(647,113810326331526),(648,1441220604597608465),(649,614088080892199093987562758197),(653,1878068121400131634),(654,596756920379038716439846395991),(657,571988146730172626532922368030),(658,1144039658134380649),(660,1130507972356915350),(662,127558852190343),(668,16712130662),(684,544992732737994760),(686,1026943868463816800),(689,1148555905367113890),(705,139104932913377),(708,8782545821618991665833735914422278),(710,1153061708313116862),(721,127008694296791),(722,9408695262138332397718),(725,1157494381789249600),(727,1387137825308385300),(728,36573843258876828470976529),(739,1787965337157812228),(740,14093884496544566927454),(744,1878069768117198868),(746,3514653),(747,3547445),(749,9445881522748665594029),(751,25233924209),(752,3416349),(754,3547421),(757,9408965508355497320607),(759,3449129),(760,1607853794636169276),(761,3547433),(762,14352044320389790793794),(764,1783483730447679532),(765,1819512527466643500),(766,1842030525603495980),(768,824246153520529555),(769,76171182117838041390874820),(770,563012082606768181),(771,1927609364018274324),(774,633901471333153050184327495884),(780,3547457),(782,140752589545631),(783,6247244621162532862840330510303238),(784,3318085),(785,342311506240749574),(788,3252569),(789,14942340130748496445506),(792,262470492037476332793191841836),(793,1026900988382969956),(795,9408852910117267865652),(796,3383639),(799,864771401797632064),(802,1134987379439861884),(806,3514721),(807,111225861422538290866479152),(810,3416421),(811,3449189),(812,1008928926440472734),(813,1153060609606910013),(814,3383655),(816,123709689569415),(817,8707908163813707776172),(820,13577312604388730732609),(821,1144037465621381278),(823,9445881522749001547998),(824,963850593599782998),(825,628947897160025245293376422038),(827,37783433377478385121165392),(828,13909353997715502661680),(829,3481969),(832,100065357119620),(833,1008886589873487968),(836,484604630679916677459190122537687011860516),(837,119860593524918),(841,810728206269186100),(842,657604719426961424),(847,140754200355045),(850,9371954913970765414550),(851,4464580475937112850464),(856,1144037465084321950),(857,15385052987364913676341),(861,1135026966690889852),(862,1876115),(866,981897982156111924),(867,131951059542065),(872,130857387729111),(873,132506655137927),(878,1134992872366907445),(883,1603340847884836900),(887,60150036978055297937506438),(891,127557309087879),(896,1711436585125814325),(903,5192928284126082183797983338430668),(905,262474420603564631530274086916),(906,633902378359595182179548192902),(907,981897982155915292),(910,111225344837137533896097839),(912,1116980128896811128),(914,9408956494009483894904),(916,123709689569413),(918,108203546882508916916019270),(920,132506520756388),(921,9408956494009484279928),(923,8560325195776425787526),(925,1112516666678870180),(927,136349240860792),(932,1117012568181407864),(945,15385071003414905503780),(951,1026919679208005684),(956,1080990362527146086),(957,1085493419378278533),(962,1108018014988288207),(967,1035951067718557792),(972,77380144857964065217847501),(974,14899929271),(975,8855473082259047522356),(977,4464580475937247166496),(979,1116972980930379896),(980,716158662347915399),(981,36573843258872980180303901),(988,100615985463441),(996,16712073328),(1003,1080987063992262752),(1014,68009715161141307633746065),(1015,15504023716),(1017,139104865599608),(1018,1044961022732017800),(1019,77380661434360920729436280),(1021,36574175475930882816516125),(1028,1008923977161056320),(1030,123159665098873),(1031,139104864895004),(1032,9335169459979681243189),(1033,1720444885033271358),(1036,3416445),(1037,1715924790650994720),(1041,140202162667679),(1042,3383679),(1043,3137917),(1044,4686035992508765798431),(1046,14094073989),(1048,4612172442925298745376),(1050,140204713124072),(1051,111225640025578959729721392),(1052,7932847631706153353351),(1053,1932097572764778528),(1054,1873550777608962080),(1055,127008023134358),(1057,122060220391559),(1061,34155880939183128199823380),(1063,1144014365272825887),(1064,1711436586065240093),(1067,3416373),(1069,87970997764241),(1070,810736450055700532),(1071,3449209),(1072,3088705),(1073,864791194482745397),(1074,140754200477937),(1075,1720444883154198590),(1076,1153061707440586911),(1078,4612235490570833002516),(1080,135254830145686),(1081,2039860),(1084,176480005865532),(1085,13134969048988400787509),(1088,10920940921526195453990),(1089,10920981453922841788454),(1090,208915733127228),(1091,1080989267109322861),(1093,9445818464106941382829),(1095,100067437764742),(1097,1661881595122548768),(1098,10920981453923647135782),(1099,1720444882952634419),(1103,1044961022799282309),(1104,1711437685778194461),(1107,1711436586065731685),(1108,14020088513050473570349),(1110,7084252354570109820981),(1111,135254360244374),(1112,77078245480487479248666783),(1114,9445818456959444705440),(1116,9445818456958974943392),(1122,14094467253),(1123,14430011573),(1124,131956697145449),(1126,1044962121102721159),(1129,1085494518890414216),(1132,810733703222796349),(1133,1135007172125007933),(1135,1148554810352271575),(1137,15385147566807795408932),(1138,9445881522749001416894),(1140,1441214007528095776),(1142,136354743591017),(1145,936862535100989575),(1146,9335169512214403211384),(1147,1144034165945630846),(1148,108203546837467972772839494),(1151,107599010140684363347304516),(1152,25502392427),(1153,968387732626989206),(1154,208915598417979),(1155,1720444884831576111),(1156,1148557009039663292),(1157,15503966423),(1163,14020966716623856967712),(1164,114861087508177387602452557),(1165,9298163434072474353694),(1168,108312969494662),(1171,14093884496543492988990),(1172,981902380337037398),(1173,118211594346631),(1177,14094540948),(1178,1085494518219407496),(1179,1117025213370474616),(1183,1711436586065240109),(1184,279807093712985205292776423456),(1185,127008492937366),(1186,1108003719927685279),(1190,127557309087877),(1196,1144046262788169902),(1200,206716307038309),(1201,4219246330294658346999938901147780),(1204,38388006967749042185756752),(1206,115457101755155197662339103),(1208,1121526065091354820),(1209,1153054010859307168),(1210,563012082606809141),(1212,1148545463832297679),(1213,27918278760),(1214,9445881521099398504670),(1217,9445881516150522241214),(1219,15369650324),(1224,37783396443433098956496925),(1228,8560320690527531335812),(1229,1108003719927685270),(1230,87421241950353),(1233,17114800369),(1236,140754200477925),(1238,1044961022799421573),(1239,135254830145734),(1240,1108007568553951367),(1241,1121531563320606945),(1242,1121528813937500375),(1243,102265185853586),(1247,1044953324808372359),(1248,1044962120297414791),(1250,136352328237109),(1251,136351656190005),(1253,15503909014),(1261,114362498449541),(1263,13577312605488242360385),(1265,15503909011),(1268,11806353092076257116189),(1269,968387732627292295),(1271,15503909047),(1272,17114521807),(1273,9076622340864584368191),(1282,14093884498193632993367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740138,get4 s2740138 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740138 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84437b84890dfd 0x1bf435785d7071a 0x1524099812f0d22 0x19437985230d9e) (w 0x484074809b0162 0x16c0c182f109ba 0x96c28386f280cb 0x25d43fe418384c2)) (q (w 0x14b4244848d0fb6 0x1c143ac851301d2 0x8e402d818300ca 0x29c05987a680cb) (w 0x153c14e88b085e3 0x1574442856d0a4a 0x15241db876f04b6 0x1844309881910be))) (q (q (w 0x14443f686c2871b 0xf541e886e308be 0x17c34a445f8792 0x2c430080e9133a) (w 0x180402f86928947 0x60e12d88d90306 0x1a0c16284270395 0x3a409a805f058e)) (q (w 0x48405886010946 0x6c0978694884f 0x11fc0b3855889bb 0x7cc09786e30daa) (w 0xcd423f81068a0f 0x137435e85070d86 0x8cc02a805f00c2 0x4cc469809089bb)))) (q (q (q (w 0xb1c18e83290396 0x29c059850f0036 0x48421384dd01d2 0x72c246830e8037) (w 0x88a048c2c7058a 0xb5c2468313097e 0xedc3eb42238166 0x267411186c70d4e)) (q (w 0x31405980e9027e 0x109e28987588447 0x60c05980e90446 0x12fe0628239021a) (w 0x137636388c90d4d 0xcfa283c3830625 0x26407480f7027e 0x2441cd80a70432))) (q (q (w 0x3b40628565097e 0xabc2ac44bf854e 0xac201cc74b0072 0x8cc0c1801b071a) (w 0x31415380ed0a86 0x79c0d58039021a 0x272c1a28343038a 0x16c02a899d0472)) (q (w 0x3a402f86bd02ee 0x1594119860104e6 0xe6c04c80f5034e 0x3b406282190302) (w 0x7cc2d84039854e 0x15636f82af0d7e 0x117c019847f09c1 0x8ac1c6833f0b42))))) (q (q (q (q (w 0x139410383771116 0x39c24680390032 0x15400d84bf09ba 0x60407b80f5034e) (w 0x2643008183133a 0xe6c35e80a70432 0x4342b2800b0022 0x31411c82331396)) (q (w 0x2e15380ed0a86 0x137428e805f0445 0x1940c1801b0016 0x3b4062810d0466) (w 0x128c25f4011854e 0x4403f80610276 0x43403281830036 0xa9c07680c50466))) (q (q (w 0x3a409b80548023 0x96c059805f133a 0x1ea402a401b8e96 0x19c402d80590a5a) (w 0x25d43dd848d0036 0x443a587b304b6 0x31411c82331396 0x4dc123400b8016)) (q (w 0x2cc02f877b0526 0xd0c0de860302e6 0x12243f782d50886 0x101c30840118866) (w 0x1804374812f0562 0x1b2402f81f30f4e 0x96c178899d01d2 0x1d643ed842700ca)))) (q (q (q (w 0x1594008800b0f7a 0x8e406289cb021a 0xccc318400b8466 0xac415685710392) (w 0x1072008c917120a 0x158a00dc31b063e 0xce151897d03ae 0xe61e483d10e91)) (q (w 0x1de202ac1dd0309 0xf4c20f405988f2 0x1fe208833c80cb 0x912073c5950bb5) (w 0xe7c18340f5890a 0x4262ca8108825f 0xd820bbc49b04e9 0x102c03b418185e6))) (q (q (w 0x18e091806280ef 0x42015c8570055 0x76403e40119202 0x25ca03ec08d010a) (w 0x7fa046c5b70296 0x18320c1c5a10ac2 0x11e435341a78682 0x7162d088688357)) (q (w 0xba427689590611 0x3d20ebc48f0322 0xb2400a860305ee 0xe9425883430732) (w 0x125c4da40f58866 0x88e11c877483ff 0xbea115c3b70f9d 0xb540134245891a)))))) (q (q (q (q (q (w 0x200a013c4330fde 0x12e441842478456 0x712139c1ef04be 0x10e424e41c58716) (w 0x1d0c11b874503e6 0x11c3a580050eb6 0x1a4c35e876f066a 0x9d6231805f00b6)) (q (w 0xa8e1db80470e95 0x16841e88637012d 0x6ae0f981aa855f 0xb44189848d0ea2) (w 0x2364439875904ea 0x102422086c50eb6 0x1d64202842907fe 0x21740a2812110e6))) (q (q (w 0x9d63a681490d6a 0x16341bd888b0065 0x168438684e30306 0x13f40e882aa8067) (w 0x1a341b886190cf6 0x18d42ef849d0d22 0x12cc21085f503da 0x1d4c2b685710aa6)) (q (w 0x74643987590e8e 0x3fc0f183490486 0x1d6404b85a10eae 0x1e204bc74d10e6) (w 0xa8c3ac407983f2 0x7e6151874c83db 0x5a42a982cf03d1 0x11f447188a70ae2)))) (q (q (q (w 0xd3440c8655095a 0x19ec10086691232 0x195440c81f50d1a 0x11f425685490d0e) (w 0x11941fe87530e8e 0x5ec22940838106 0x3ac04c416989b6 0xbbc03086ee83d3)) (q (w 0x9413b4201875e 0x11b419a87f48487 0xa0c182836f0d6a 0xb3e439875907f2) (w 0x1d74167800b0de5 0x1d2c28180050eb6 0x140a167c74d008e 0x11c3a5875d08ba))) (q (q (w 0x8dc005874485e3 0x1a1441282f10de6 0x1d6c167876f0a92 0xa8c4398759000a) (w 0x7b2002c8730eb2 0x9d42c641ed90e6 0xa8c3a685a1055e 0x1d5c27188730eb2)) (q (w 0x1b12041c0050106 0x138c0c185a10f32 0x110c1a186028547 0x21cc3ac844105aa) (w 0xb3c15181f8859f 0x1d64002848912f2 0x20c3a7843310e6 0xbcc0f14083808e))))) (q (q (q (q (w 0x7b43a68405135e 0x4a41ef86b48547 0x11b42a486910c32 0x21cc3ac85a10066) (w 0x18641be82aa8067 0x1d640fa85df0d22 0xf0c01942ab90e6 0x1d6c15587570306)) (q (w 0x7e443987590882 0x1bcc43987590546 0x9e4147829d0e8a 0x162a180050106) (w 0x143a884790a91 0x1b52019c8730eb2 0x20e0f6874d07aa 0x206404182611109))) (q (q (w 0x11043ad80330d0e 0xce4398759008e 0x20e43981f90eb1 0x51435a88d90355) (w 0x168415783df0242 0x60e43987590eb6 0x52430c80790d69 0x23640e880970d46)) (q (w 0xf541a484090daa 0x143ab879f03c6 0x20c21180330eba 0x1d6402384410eb6) (w 0x9d40c1407990e6 0x11c2208079055e 0x143a888730eb2 0x20c21180330eba)))) (q (q (q (w 0x122401340058a06 0x160028742804f 0x22d2019c3250129 0x8ec00240478812) (w 0xef41ec892880f3 0x25639685c88107 0xe7204bc0cb09e5 0xacc1458291098a)) (q (w 0x6ae1db87ba8307 0x278c17684c30395 0x3a402d81ca83a3 0x6ac3e541e3815e) (w 0x7b611b87708357 0xc2a0fcc5450895 0x56a028c051008a 0xef4216415b85ce))) (q (q (w 0x9860cc84d48477 0x18c213ac48d0855 0xc8a142c285050e 0x8c3da4025804a) (w 0xa3e01187b0850f 0xa22148c0230f65 0x134a0cbc1970c16 0x1a2a144c6630686)) (q (w 0xc7c0c942a3899e 0x2dc14484330546 0x121c219869f0b7a 0x115c35440b78482) (w 0x1ddc2228a0502c2 0x96c05b859b0a02 0x64426b82410ebe 0x1a7c24384330ece))))))) (q (q (q (q (q (q (w 0x2de3ba80050eca 0x108c2da80a10ebd 0x25c2050c69f016e 0xb544d6822701ea) (w 0x121c21985350fde 0x13ca050c0a10e22 0x6ca026c2f9009a 0x24c34582db0962)) (q (w 0x1340c087110d02 0x14d42198487072e 0x134248889e809b 0x13605084870866) (w 0x132c0eb83cd0d15 0x20d42d3843305aa 0x1342d48767090e 0x218a026c2390d3e))) (q (q (w 0x24e3af82b107ba 0xac28c84af0875 0xf7436b886302fe 0x17bc44a81950076) (w 0x11f430886130caa 0x25d43ba81f502ce 0xf7436b40a18ebe 0x2840498133016f)) (q (w 0x1dd40fa85830ece 0x1da43b8875f12ea 0x8e44398241009a 0x195440c847a8127) (w 0x26dc08540a1895a 0x60611c876681eb 0x24c24585351366 0xddc1c1868a8323)))) (q (q (q (w 0x64c07089348327 0xef43b289cb0126 0x98a070c7651216 0x6ce189831105d2) (w 0x81c1b3804500a9 0xc24168868b09ca 0x24c24581930366 0xe941cd84e880ab)) (q (w 0x15418080e50e22 0x24c0c9848b0366 0x28141df82e080ab 0x1864412864d022a) (w 0x15b435186970d42 0xf3c36b88db0266 0x1ddc2a883eb00aa 0x1d7c2b2844d02ae))) (q (q (w 0x64404984f70482 0x3961de805581c2 0x223c0c282610a15 0x139410381b3008a) (w 0x6c072841d0326 0x13429a88650b36 0x15940c884230916 0x15407083a70126)) (q (w 0x1142758774808b 0x2b2022c2390126 0x2064380404d842a 0x24e22d836a80ab) (w 0x282056c0c71205 0x20642568387046a 0x3860f088cc8143 0x1b7a05ac0b50009))))) (q (q (q (q (w 0x1ca44a640e587ba 0xdd43308204822b 0x3c26441578702 0x2140da806c830b) (w 0x541f9406d8116 0x540c240858032 0xf341ec8084830b 0x10fc19884fe8323)) (q (w 0x1a5c1b680408327 0x12b423788a70cee 0x8f42a8843109b2 0x2417140418aa2) (w 0xe94274823f0e6e 0x1af416a8495008a 0x68e0d182fa8013 0x23fa0adc53702b5))) (q (q (w 0x209c1b541b388de 0x149c1d240418082 0x2b617380ac836b 0x4520ebc2e713d5) (w 0x32c4e541158b46 0x816114800483c3 0x12103c2330009 0x9ac00242138426)) (q (w 0x5c60b88004842b 0x120b9c21b02e5 0x231c0024227918a 0x2a605480048453) (w 0x2662052c0a50009 0x86c26642338436 0x6de0db8004846b 0x6ea11ec21b088d)))) (q (q (q (w 0x5b400241bb8436 0x9e10d802682db 0xdba002c04d0009 0xfd4142404d88f2) (w 0x1744308421b87f6 0xdd41fb423f91d2 0x84c10a820484c3 0x3e61e080f88427)) (q (w 0x74210ac3eb0721 0x1d220e8c2ed13b6 0x2282131c3bd0676 0x1744343426b9036) (w 0xf12142c2670a92 0x1f4c3f284ad020a 0x4163f487e70fd6 0x1dc43ba80930365))) (q (q (w 0xed2049c7770ed2 0xf441e480190182 0xc2c02180248367 0xe5c16a8987004b) (w 0x961d180248087 0x24a144c1ed0f0d 0xb34006804313e2 0x940828397074a)) (q (w 0x12a413885450086 0xc840ad89f10806 0xe5c006808504c2 0x6cc1e883c907a6) (w 0x9441683228087 0xbd400682e7072e 0x10c1c581b30806 0x15b41338228804b)))))) (q (q (q (q (q (w 0x15442a486871032 0xc18488f708da 0x1aec38b82c7058a 0xe400a815d001e) (w 0x10c1c581ff004a 0xf241e883d50366 0x1a1a001c39707a6 0x96133854908ae)) (q (w 0x1dd2021c2370ee9 0x1f3c38387bf02be 0x66c13680f48127 0xc40de817281eb) (w 0x148439d8443074a 0x3943df40318a3e 0x1d92072c25b04b2 0x96c2b641058472))) (q (q (w 0x57603c877c82b7 0x9aa082c1050f79 0x15dc26941b3824e 0x7fe11b8764837b) (w 0x1d94135c2370ef9 0x9c6058898684db 0x2712151c2bb1389 0xa5615180dd052a)) (q (w 0x5bc22481c30069 0x16440388294806b 0x271214ac71502df 0xf4c2dc428b8516) (w 0x24fc15f42ab8b7e 0xea426c8551045a 0x175c3b2876b0eea 0x18e434388190d22)))) (q (q (q (w 0x141434288250cba 0xaf42a486871032 0x13ea157c397072a 0xabc05c80e90296) (w 0x11240b0802d0ee6 0x14ac01a839909a6 0xabe01187648173 0x11b40f680b90ee6)) (q (w 0x149c1cb829505be 0xb1c29580350a42 0xd741ad82eb0a1e 0x124c244831b0616) (w 0x1af42748313092a 0x12544e2800d05aa 0x1af427482d50626 0x146447c40b9801a))) (q (q (w 0x115c10e83b30fd2 0xedc269844902c2 0x175c34384350046 0x1524342865d0d22) (w 0xccc0d781768567 0xc9c28c864f0502 0x7d419584e113be 0x1eec3be84d908a2)) (q (w 0x186421a82b30f6a 0x209432e86910bae 0x1524346867b0d0a 0x396072877c82ef) (w 0x96c36e83d50f9d 0xa0601286d8835f 0x6bc3bf878b07aa 0xedc269844902c2))))) (q (q (q (q (w 0x5de0bb80e50046 0x1f04016802304a5 0x3cc1f0417782ee 0x31430e80fb023e) (w 0x20a409c870504f2 0x3ce18d880304b6 0x183c11781790429 0x1c144748279018a)) (q (w 0xdcc09982590536 0xf743e686e907d6 0x13640fa80f307a6 0x1f9c3fe8789100a) (w 0x14bc15581770f7a 0xb7c249846d0732 0xd414a835f0636 0xd6c28782c70a56))) (q (q (w 0x1254244835d05d6 0x13a416a830b0626 0x148429383970d7a 0x2e411b80b9001a) (w 0x6dc0de82048173 0xb1c01a80b902e2 0x14bc18d82eb0a1e 0xc4c249830b0a56)) (q (w 0xb5435e800d09d2 0x6ac46d88e88173 0x152434886191012 0x3a409080790ee6) (w 0x2d41e883db07b2 0x124c24a846d040e 0xbec0278399030a 0xc4c24483970172)))) (q (q (q (w 0x3427482d50616 0x12f43b340f38d7a 0x1a1432e8825012a 0x163401687730a92) (w 0x271409e82b50cb2 0xe8407483970546 0x1e24140878a812b 0x943f340fb846e)) (q (w 0x3ec04a86e50fd2 0x1efa04ac1610512 0xab43088457048e 0x1b744e2822f04f2) (w 0x6642788095054e 0x1124090816102e6 0xf641e8834301d2 0x14bc29083a107b6))) (q (q (w 0xb7c249849508da 0xbec02780510372 0xc2c1898489072e 0x3cc00684e905aa) (w 0x1af41cc80b9030a 0x99c3ba40518a56 0x4cc11f40958dae 0x3ce19d83e08173)) (q (w 0x49c1f6883b0c0d 0x3ee13387210e0a 0x3ca05cc2670171 0x1af41cc805102ae) (w 0x8dc3b9411f801a 0x5c610681398f12 0x5c60b8825b0271 0x3d62e082b901e9)))))))) (q (q (q (q (q (q (q (w 0xb242c385910f52 0x70c4b48035100a 0x58422484ab09a6 0x1b2401387e702e2) (w 0xde41a983550ffa 0x24dc40187cd06ae 0x2c41ed8009030a 0x149c29082d5023e)) (q (w 0x55c1b484e90a56 0x1af41cc800d00a2 0xd4c007411f872e 0xc3c119833b02e3) (w 0xe6416a811f08da 0x14435e800d09d2 0xf9c2c887c0823f 0x3741dd828b07ca))) (q (q (w 0x3ac0e385670826 0x42c0c784ff046e 0xaf40a181f703c6 0x115c12d8289049a) (w 0x13642c3802c81bb 0x1e0c2e08509106e 0x1ada0bbc2890a8e 0x96c0bb80dd046e)) (q (w 0x175c22b867b045a 0x1a44343868d0be6 0x58423685470a92 0x159c28d40dd8376) (w 0x13fc27e8713089e 0x115c33d818f04ca 0x1a44343868d0be6 0x1f1c36081f70bbe)))) (q (q (q (w 0xaf406e87c50f96 0x760b0801d08da 0x7406ec22b0f7d 0x148401a84d30892) (w 0xda427483950a4e 0x340ab80f30742 0xd541bc83570692 0x9c16a852b0c06)) (q (w 0xcec0c2837706a6 0xe5c02886bd0732 0x584116401d823e 0x136c1f484490c62) (w 0x109425584b50966 0x7dc09584ff09fa 0xaf41db87b50df6 0x1a3c32686910bae))) (q (q (w 0x2064480868d0cf6 0x10da095c5490d0e 0x1864095828904b6 0x1afa095c5490d22) (w 0x1642095c12b076e 0x6ec0b9858701ea 0x12ac26c8449005a 0x1a3433d84ff09fa)) (q (w 0x1f2c36081f70bbe 0x1ea406e812b0f8a 0x9c236801d0592 0xde41a983550c06) (w 0x6141a4837706ae 0xb541d0833b01e6 0xe5c29585270a42 0x1440ab836909d2))))) (q (q (q (q (w 0x151c35e8399001a 0x14640b4401d823e 0x19742d7821f0c3e 0x99c34886850bae) (w 0x1f2c37087c70bbe 0x5a400040278f8a 0x87c0b181650a32 0x7ac38e4001844a)) (q (w 0x3d613385d081bb 0xc3c11984cb02e1 0x1364016411f8a56 0x19ec3be84fd0b32) (w 0x4c40fb868d0f56 0x1eec36f86bf0a92 0x4ae0118287051e 0x58e15d80bf0ee5))) (q (q (w 0x1dcc0bc80c900a5 0x10dc30985ef031e 0x7dc0b187891022 0x13f2064c2c90ffa) (w 0x58e26c83eb1126 0xd40b1816f1009 0x1ba409881f70192 0x1f343fe87e70d92)) (q (w 0xe5c290812b020a 0xe84295844902c2 0x58a01ac52707ba 0x1b24374813103ee) (w 0x4143e687fd0fce 0x136416185488193 0x8c14387bb0d7e 0xd4337802d0192)))) (q (q (q (w 0x14ac290844907ba 0x7dc33c402d872e 0x8c3dd86bf0a92 0x1e244b68704806b) (w 0x1dcc1178237018a 0x854047817904f2 0x2094297852109b2 0x164406d85aa811f)) (q (w 0x186404788050cde 0x7dc27f867f0cea 0x1f343fe87e70d92 0xb42558035020a) (w 0xd5c1ac837906aa 0x124c24483030322 0x159408f846d092a 0x149c29082d5003a))) (q (q (w 0x55c1b484e9072e 0x1af41cc800d00a2 0x20140388772803b 0xb60b683dd0192) (w 0x4d42c381631009 0xb403c87890b82 0x1f9c3e6810506d2 0xb63fe86c903ee)) (q (w 0x14242a484d90581 0xedc3e287cb0fa2 0x1d92047c36900f2 0x1d92047c08f040e) (w 0x17040b6802300e2 0x1e42e04071854e 0x161c038815d0046 0x11b4244802d011e)))))) (q (q (q (q (q (w 0xde41a98355061e 0x240c2837706ae 0x55c00e80b50676 0xe641cb84e900a2) (w 0x3429085270a56 0x1f02004c6bd05aa 0x39427e890909b2 0x12ac00081f7049a)) (q (w 0xa1c01a87bb0d7e 0x44c1c9830d0046 0x1a442eb83690676 0x1a3433d86850cba) (w 0x3d43df40018a92 0x9c3e7401d8dbe 0x9e0c8801d076e 0xdc000830b05d6))) (q (q (w 0x212000c5490d0e 0xf241e8866111e6 0x1af40e5805b05aa 0x23ca016c0090382) (w 0x1524343802706f2 0xdc04d82bd0002 0x12244e0400180b6 0x6441de80f2804f)) (q (w 0xbbc0eb83af0616 0x201ac05b0196 0x261c113803500b2 0x72c016805b004e) (w 0x2413881c10d7a 0x11a40d9400185aa 0x1ba44018705100a 0xce4d480330f9a)))) (q (q (q (w 0x3d409383ed1079 0x1f3437488030e0a 0x16605e875e80a3 0xcc02882410472) (w 0x41404d80e30232 0x21412583bd0782 0xd4c027804b0322 0x9c4c382270606)) (q (w 0x72c016803500b6 0xb5413881c10d7a 0x2419d83690002 0x51c17e80508067) (w 0xf0405c80fb0f12 0xe4c04282631006 0x1f3419d83690322 0xa7a025c6e90ffa))) (q (q (w 0x1c62f581870342 0x93412c89090f11 0x179433d80dd00c6 0x2504328864b0956) (w 0x7dc3f883ed084a 0x1c402940638262 0x156c03187050e42 0xd6436480c9100a)) (q (w 0xde41aa830d06ae 0x1ba402583250692 0x12543e687fd0fce 0xda4019830f08da) (w 0x261c04d8227057a 0x4082805b004e 0x1af40e5802d006a 0xb5400482710382))))) (q (q (q (q (w 0x200c05c81388067 0x1f343fe86e90322 0xc4c185849505d6 0x16c01680010066) (w 0xb5411386bd0396 0x261c04d81c104e2 0x16c16340018012 0x8f2019c3130612)) (q (w 0x89c35e87a70596 0x400481c105aa 0x38c0d18058806b 0x90411c80310a9a) (w 0x9c4c38271044e 0x541e683c1077a 0x70401983770676 0xbbc004800d0d7a))) (q (q (w 0x4249805b061e 0x68c028403185aa 0xc4082809b01c6 0xef41e083cd05de) (w 0x16c00a8027061e 0x261c1388227006a 0xddc1c5833b06d2 0x240e084930066)) (q (w 0x400682d50d7a 0x7423c897a8063 0x1b8200ec3b70f6a 0x743c78257050a) (w 0x9c18783cd05de 0x9c421a805b002a 0xe2c19d89870136 0x704249803306ee)))) (q (q (q (w 0xc4000800d0d7a 0x7616a8009044e 0xca4165823507c1 0xcc19d838b003a) (w 0x9c40e080010926 0x3435e8009044e 0xe640c2400185aa 0x13c13440098736)) (q (w 0x9e2d08982803b 0xc622e82830079 0x72a019c961050d 0x1d2201ac09104ea) (w 0x195421e403d86fe 0x13e00087688097 0xd2028c0010fbd 0xc8201ac3a713c6))) (q (q (w 0x17f2029c3d9079a 0xab4158827d03de 0x1b7a02cc18b049e 0x14c1d640638046) (w 0x10540424053872e 0x341624071881e 0x23e2a289f2810b 0x19c4011846b0e91)) (q (w 0xc7419483230352 0x982048c645001a 0x105c06b40b98716 0x3260228298817b) (w 0x972061c49b0185 0x2411340d7824a 0x36e25781928013 0x18ca06ec0010f01))))))) (q (q (q (q (q (q (w 0x18ca072c47f0002 0x96c000854900ae 0x39404881590c7e 0xc74191800880af) (w 0x21402b807901da 0x2423587a68013 0x2202bc0a70013 0x119c1ab80e1129a)) (q (w 0x150436884890866 0x96c083408585da 0x1f0c0a7809188fe 0xa3c070c7cf0002) (w 0x3844f8806481cb 0x6043e640e181ca 0x3860e980e101cb 0x1f3a01fc03f02e5))) (q (q (w 0x53c3e180230122 0x24403287ce81db 0x3341cb899b029e 0x1f0c07687b10a8a) (w 0x141a032c001040e 0x212076c2d30926 0x1943b3408593c6 0xa4121406581ca)) (q (w 0x39623f88808053 0x17c425c816b0875 0x80a07ac2650972 0x5400440fb83b2) (w 0xf24007c00f0032 0x102c007401587a2 0xf5c00740198792 0x41e0a588b90796)))) (q (q (q (w 0x44e21683c90171 0x44c20483ff001d 0xd0c007411387a2 0x1eaa08cc2a50476) (w 0x77c0c4411f824a 0x7600e85910b4a 0x72093c1dd0311 0x14f426083af0a5e)) (q (w 0x124093401d819a 0x31408e81e50a52 0x49e03c875e8093 0x14f41ec807100a5) (w 0xf340074053801a 0x3040e0800880e3 0x14f41cb89b10762 0x4c605980088257))) (q (q (w 0xe5c09ac0b51265 0x103c1ed800e828f 0x1d8a0a7c12b082a 0x9ec0fa8687035a) (w 0x1e8c353854904fe 0x1dd40df87e90862 0x1f7436e847f02ce 0xf64000878b1236)) (q (w 0xcbc1cb857b07b6 0x4ac20a840f001e 0x34c28486a682af 0x10142a3849901e6) (w 0x416881570aca 0x1054207800f07b6 0xcec0e840f38256 0x18143c3415985a2))))) (q (q (q (q (w 0x5640ab80f301ba 0x4ac20a840f001e 0x56612d88ac81e7 0x7bc34380c300a9) (w 0x1a9c2a4827f04f6 0x106404886ff0f46 0x3cc27b8001065e 0x103c00783db02b2)) (q (w 0x1560ab812b082a 0x92061c2ed0949 0x15406e86d902ce 0x1054207800f07b6) (w 0x30a012c1570256 0x94464826f0706 0x103c00782d10002 0x10a012c12b082a))) (q (q (w 0x103c007802507b2 0x1da2021c12b082a 0x2542a48687080e 0x10c00083db046e) (w 0x103c007802507b2 0x9ba021c12b082a 0x12040f680010412 0x1054207800f0086)) (q (w 0x9600680250256 0x1f4074806b00ad 0xe1418582ef0756 0xb441ed84c700c2) (w 0x1054207800f0832 0x4d401281210256 0x1054207800f072e 0x4ac20280e10256)))) (q (q (q (w 0x82c0478896804b 0x1560a0885a8087 0x1f7202bc1d5030d 0xd94156406b8002) (w 0x41a047c28300fb 0xf3c00740c38b6e 0x13bc3f940e187b6 0x2514230800881e7)) (q (w 0xe5c2a280ab1256 0x4ae22a800e820f 0x4d61da81b1001d 0xc8a0abc00d052d) (w 0x340844159801a 0x1de00680768213 0x60a0aec00d09d1 0x340fc4161801a))) (q (q (w 0x596006820082c7 0x452006c00d02a1 0x58c401411585da 0x5461b988a10e0a) (w 0xa7441185270039 0x4c401401d8832 0x1ff400080530fb6 0x184440c8151100a)) (q (w 0x1ff43b981f50562 0x4e437482590266 0x27bc3b941518f9a 0x5ae31485f882d3) (w 0x1620a8c00302a1 0x200c20386430c22 0x447a87db0772 0x1c1409987f1074e)))))) (q (q (q (q (q (w 0x7e3748259003e 0x3b4398805f007d 0x7c3b9403f8926 0x13d431e401f900a) (w 0x9cc30883b902aa 0x1f6c401816708ae 0x1fc41d3800101e6 0x1ba4099825902a2)) (q (w 0x7c3b9801d0e0a 0xc0b487cd0272 0x7e1ee8802803b 0x1a943b981070039) (w 0x740a78773019a 0x2f40ac401d8006 0x2f60af86fe80b3 0x7f43b080410ed1))) (q (q (w 0x3b600187668083 0x3ce12082390ebd 0x1ddc02083d90ee9 0x1fc0078239074e) (w 0x1bd2020c0c9015a 0x8e400bc777002e 0x3cc06481f50082 0x8e400e800101da)) (q (w 0x10600e87c9003a 0x1da44ba80530ee9 0x602029c0f30472 0x14c3e440ed8006) (w 0x10600e80010082 0x222029c0bd0f85 0x1adc3b484a702ce 0x175c0078437007e)))) (q (q (q (w 0x1a8c056807f0c32 0x106c12d856d0dea 0x3cc3bb87750aa2 0x3b410780450472) (w 0x74020849711be 0x1060538130803b 0xf4036407f80e6 0x47408b801b078e)) (q (w 0x29c05987a700e6 0x1cfc074401b8276 0x4dc06280ab0162 0x14ac3c287fc807b) (w 0x5e40e088830fe6 0x150c06a822f0012 0x1b606280010fb6 0x63c19b817d0055))) (q (q (w 0x59c23982e50dce 0x20421240738caa 0x5e4075818d0206 0x1b4117839b0132) (w 0x200c03987e70a86 0x84445082790136 0x20642f7864d00fa 0x82c28b85e110ae)) (q (w 0x5fc30886130c2e 0x4cc1f581f3086e 0xdcc38280c504b2 0x59c09c8773100a) (w 0x743de80010fb6 0x1ff413c801a80db 0x267404d884b05b2 0x31403686c900c2))))) (q (q (q (q (w 0x4cc12c83730e0a 0xfac09c842301fe 0x43ed8773100a 0x7a00dc01d0f7a) (w 0x1ba401e87050836 0x4e440287730036 0x165429f87f68037 0x1b64e38138803f)) (q (w 0x22540ca803b0055 0x19542f7867b01b6 0x23a430886130c2a 0x11f40fa813304b2) (w 0x200c407802b82ce 0x4e400087db12ea 0x4243f940738ffa 0x7e00f815701ce))) (q (q (w 0x4ec074807f0115 0xd2c1d4407d818a 0x1a8c0808011021e 0x21b42eb85d50a2a) (w 0x18ec30882110c0e 0x1fe12c816708ae 0x174186824501a5 0x40a02ec38f05ae)) (q (w 0x4403386a30bca 0x7a2008c11100de 0xe6c10c8011017e 0xdc05d805d0012) (w 0x26c04e809f0b8e 0x109431a831500fe 0x1c141f6825509ea 0x79c030838f00fa)))) (q (q (q (w 0x14444f482b10d92 0x115c30885e90c92 0x1ba4099825904e6 0x1ef421187f10f4a) (w 0x59c09c84f7003a 0x7c40180010fb6 0x4600d806d00e6 0x96c00084070fb5)) (q (w 0x1b4039801f1006 0x3a202ec1390036 0x1841c78069017e 0xac436481e70282) (w 0x4b402e8611086e 0x96c058803d0e0a 0x6c00f88030022 0x46039806d0272))) (q (q (w 0xf7a00dc1250061 0x1b242d083d10e66 0x4c01687da8063 0x200c3fe80110f9a) (w 0x443e686e907a6 0x441ea87cc8027 0x1442009c013007b 0x176046878910f2)) (q (w 0x154402e83d10801 0x1f341e9880304ce 0x4c36488050022 0xf4c3e6405d8dd2) (w 0xc1409c40678022 0x17438280671006 0x1b2400e87bd100a 0x17600887cd07aa))))))))) (q (q (q (q (q (q (q (w 0x1c1406280770071 0x99c11b87890036 0x201400983d31006 0x1dcc00e87bd0dd2) (w 0x443e6805d00c2 0xb34025403d807a 0xaa40da87e70c22 0x9e42c3846d091a)) (q (w 0xe401384e7042e 0x1f6c0b387db0b42 0x96409180e30002 0x7cc3b9801f0a7e) (w 0x714382814b0f12 0x1f34009803d0dd2 0xf44399401f8022 0x443e6803d003e))) (q (q (w 0xf400985a10226 0x4c01880110f9a 0x7e00887cd007a 0x7c0a2872512e5) (w 0x1f3401e80130b42 0x1c11040118022 0xac3af4007843a 0x1dc40088241009e)) (q (w 0x7e12087808027 0x1f4a015c2390021 0xac00940318002 0x4302801e8027) (w 0x7e13380110512 0x1b5a01cc0010fb1 0x4c01ec0110472 0xf4c111401380ca)))) (q (q (q (w 0x17600980110097 0x25d43b4401f803e 0x174009802d0ee2 0xf7401e802b003e) (w 0x4c01587748027 0x7e07980108027 0x25d4015c239009d 0x1f240098011003e)) (q (w 0x22d400740138022 0x661e883c90032 0xb632a86890d65 0x8e437a8373016d) (w 0x14e422c403d8022 0x6202ec0450fd2 0x1aa200cc5b3027e 0x19e12d845d080e))) (q (q (w 0x125c022801d0059 0x11cc0b380110026 0x1b9c0108346805b 0x21b434e865705ca) (w 0x204c2418621110a 0x8620380f50d52 0x169c016837700e1 0xb6009801107b2)) (q (w 0xe3c1a7813b12c5 0xac435b81e700c2 0x4cc0168611086e 0x7041ec88630dae) (w 0x116401e852107ba 0x125c11c87750b4e 0x76c153805d0056 0xb6008801f0026))))) (q (q (q (q (w 0x10c423980ef0041 0x96c064802b02ce 0x76c1f5802d0aa2 0x7408280130022) (w 0x12c0324021803e 0x1bd2016c0110042 0x1ddc015801900ce 0x840328239005a)) (q (w 0x7408280130022 0x4c00889a3003e 0x4e03186ea8023 0x201a00cc3d30f7d) (w 0x943bb401d8046 0x127c0f8401f8eca 0x12e405140218936 0x943be402b84ca))) (q (q (w 0xabc3ba402d8f1a 0x73c0e684a0807b 0x1a442f9890701ca 0x442a48685104a) (w 0xf64038404b8aa2 0x1da411b878080bb 0x36246800c80c7 0x137c0bd81a50af9)) (q (w 0x1bb401286de80cf 0x8c410d85c880d3 0x206432e88251152 0x1524343868507de) (w 0x4427b8475033e 0x13443b4406d8aa2 0x1be23f826f0dfe 0x12c409822d032d)))) (q (q (q (w 0x21c437183e302ce 0x1a442eb80d9020e 0x440378685104a 0x249c31540718a8a) (w 0x65c2fd84b710ce 0x59c025832d045a 0x154403886ff0097 0x209434885d70d0e)) (q (w 0x1c6008806f0d0a 0x1544038804b0ed1 0x209434885d70d0e 0x12e008806f0d0a) (w 0x1ea037c3d50dc5 0x1dd2038c0f101a2 0xedc008407387a6 0x31c056812a80ef))) (q (q (w 0x1f6406801080f7 0x20a03fc3b700c9 0x27a413c88e5051a 0x16541ee86df04b2) (w 0x42040c77d0a7e 0x35c370408381ae 0x2712044c0110efe 0x19aa045c0110a8e)) (q (w 0xb5c185809986aa 0x1e7204fc2ed1216 0x24436540a38cd6 0x129c36e84370d86) (w 0x1040518163020e 0x4401280011256 0x151406683971336 0x442a486910c32)))))) (q (q (q (q (q (w 0x1c36c40a78116 0x5e40be81070086 0x59c0a980670146 0xaf44e580dd0f06) (w 0x175c1d381fd004a 0x1a14412865d0d22 0xe5c4cd80110a92 0x22bc16f879d07c6)) (q (w 0x29c04580cd0a8a 0x1b040588054800f 0x1bf414180890252 0x1a4430c808b019a) (w 0x1c3bf80110a92 0x14c04880928087 0xe9c008800102c6 0x1dfc0458043021a))) (q (q (w 0x943584007800e 0x24cc00740438022 0x3342a283971336 0x1514066804308aa) (w 0x7242c440438116 0x15243d186a70d22 0x4415e8041006e 0x96404d83a703fa)) (q (w 0x10c05880690266 0xe9c003802d0fa2 0x1e0018011004a 0xc2016c19d0021) (w 0xc441aa83190a82 0x11b401282ef075e 0x32c008847908fe 0x10bc004404380b6)))) (q (q (q (w 0x278c01840538182 0x11e423f805f0012 0x278c00440558022 0x45401a405f80be) (w 0x11fc018403580be 0x1a6008803188f2 0x250c18883550631 0x10c02a806905da)) (q (w 0x10e2368011004a 0x156236805b137d 0x1a6137803f0fc9 0x9409a8055006a) (w 0x4423c848108da 0x1a2044c0cd0a8a 0x1a600884790902 0x1a402f82ed0671))) (q (q (w 0x224021807b00aa 0x15142368011004a 0x1e0458007019a 0x1c0a180b10711) (w 0xb3417280628087 0x15600382a704ee 0x12ac3ba83170cb5 0x59c37388a10976)) (q (w 0xa9c15e87690dae 0x175c02a809b000e 0x1a4434388190caa 0x406782dd006e) (w 0x1a1432e882500ce 0xebc1f180250a92 0x10c00882ef0196 0x441d3801f09ee))))) (q (q (q (q (w 0x26418840378ed6 0xebc00080370932 0x151c065805b05de 0x9da01bc011004a) (w 0x1da417282cd0082 0x152434386550002 0xde01b876b0022 0x78402f809f0011)) (q (w 0x9401b804193c6 0x214436b40378022 0x152434388190186 0x10e00380370022) (w 0x1db437a806d0ed5 0x1dd42a8804303da 0x7c003803707a6 0x21ea02ac011074e))) (q (q (w 0x2140e88769110e 0x195403985510086 0x4401285490d0e 0xdc02a85a30172) (w 0xde00883a7003e 0xde01b8237000d 0x9402080110062 0x1b4c01a40318022)) (q (w 0xe2c201811903f6 0xc40a5808d0b6e 0xdc236848103da 0xc60038011004a) (w 0x3dc08d82b702c1 0x104414988430012 0x124c03d800f0a3e 0x31c0088025007e)))) (q (q (q (w 0xc40568007027a 0xde056805c806b 0xac025403f8062 0x1da401f87751142) (w 0x43400382a7057a 0xd401088190062 0x442a486870caa 0x2b40c840218ece)) (q (w 0x22015c7750062 0x2bc421816500e2 0x22841a886d707c6 0x840f6876b0056) (w 0x1c018813d018e 0x1a1441286871032 0xe9c00f80110a92 0xc406389cb0022))) (q (q (w 0xd413740218006 0x1c008848103da 0x1ec0ae83388057 0x15044f182ed107e) (w 0xc4063846d0056 0xac11b80208057 0x8c3834007800e 0x8600380110df6)) (q (w 0xf2015c0010521 0x1eca018c011000e 0xf600380358002 0x1ba01fc0010dfd) (w 0x11c00a40418002 0x10e003807c802b 0x13c1ea8095080d 0x442a486870086))))))) (q (q (q (q (q (q (w 0x82018c0310aca 0x20c04d86bf0f72 0xf7436f8211005a 0x1c3df803104da) (w 0x442a486910bae 0x1efc00880010522 0x21840194043800e 0x400682910102)) (q (w 0x1f04008800703fe 0x1efc01887bb0086 0x9aa006c00700ca 0xc41ee86df0ff6) (w 0x4400380650f7e 0x1c00c400d801a 0x244008400d801a 0x8dc3be800d006a))) (q (q (w 0x1fc006c0070062 0xce1ea80198022 0x4e00880070026 0x10200ac5a10029) (w 0x4c00880190122 0xcc11b86d88027 0x82009c0310026 0x3a400e80c50106)) (q (w 0x26c0a48061002a 0x1ffc01682110d96 0x1a442eb878b00d6 0x4c00680230a92) (w 0x640188011046e 0x99c2708010803b 0xffc1e8800e8043 0x9c0ad854f0b16)))) (q (q (q (w 0x71401f899104f2 0x14429f88190b42 0x101c11b80dd0042 0x4c00e82670032) (w 0xc400885490d0e 0x7413384070072 0x4c00885490d0e 0xec04e8622803b)) (q (w 0x84435980db0ab2 0x17cc12c81f5112a 0x1a1c32a86910bae 0x442a4868d0cf6) (w 0x8dc3c5402d82ce 0x8c018806b005a 0x740098011001a 0x10340058048801b))) (q (q (w 0x48401f802100a2 0x7d44748279023e 0x13dc30c803108e2 0x743488019080e) (w 0x1a1c009800d04ce 0x37200cc0110a92 0x99c2038019046e 0x15243438031001a)) (q (w 0x52006c0130022 0x1c01540138292 0x1e008800d08fe 0x44006847f0079) (w 0x1c3a00cc077002b 0x6c037401d8b42 0xfc1e8801d00a2 0x2324137838b0016))))) (q (q (q (q (w 0x8dc06e825b0002 0x5400c8065009e 0x11fc236800700d6 0x22003c011001a) (w 0x150404b82f3025e 0x3600388728017 0x1382008c00700f1 0x49c00f801591b6)) (q (w 0x81a00cc0070aca 0xfc4047401b800e 0x2a402c80e0803b 0x1c1134021800e) (w 0xb600382288057 0x2d2018c0070149 0x1c27c4033800e 0x160038004806b))) (q (q (w 0x49a01cc0070425 0x1c0a3403b800e 0x15c0cc8074800f 0x16c41c814d030e) (w 0x5d4002403d8712 0xc407c819b0492 0xd8c01e40058002 0x1400480cb05ea)) (q (w 0x1c019842f06ee 0x1fc40b583b8800b 0x1aac30c818b009a 0x74409825f04a2) (w 0x15ec096884f07e2 0x1dac01d86f50aa2 0x9342708772800f 0x69c07e846d0216)))) (q (q (q (w 0xbc06f83550072 0x266c09789af1242 0x25c00584e505e6 0xd42dd80070a82) (w 0x15ec1ee83cf01c2 0x40168033072e 0x14217800a8013 0x1602e83cd072e)) (q (w 0xcfc00383bd1215 0xcc0048005006a 0x1943b28771072e 0x1e2178020800b) (w 0x4dc010802901d1 0x11fc01b80350032 0x43b48033018e 0x6c00287650ee6))) (q (q (w 0x260658052800b 0xe5c2a086731285 0x2c00b876a8017 0x2e00281f50af6) (w 0x1c01b80190069 0x1c004800a800f 0x1dcc000800511da 0x6c3af80650eca)) (q (w 0xd2002c00d0022 0x6c3b940078046 0x3400283b70013 0xe001800580ca) (w 0x2e000801b0ed1 0x6200bc3d30069 0x5c23f801b07aa 0x41200bc00b000a)))))) (q (q (q (w 0xe00380170006 0x142b283d50029 0xc00d800b08fe 0x6c3b9801b0076) (w 0x76c4004003801a 0x2032002c0030fa2 0x340028773004a 0x6c3bb40058036)) (q (w 0x943b240078006 0x143407d83668017 0xa8401584d505fe 0x9c2738217010e) (w 0x442d08013038a 0xf4400784090172 0x1dc4007c0010792 0x1c002800b0046))) (q (q (w 0xf4c007400b8036 0x2c00687fd0036 0x7a002c007000a 0xe03283b70006) (w 0xe001800d0ee5 0x11f423b80450fa5 0xa003c00111da 0x236c05040038036)) (q (w 0xf4c00383d50ed2 0xd400085df0d0e 0xc002801b07a6 0x400680088003) (w 0x400d803a8003 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h58 h59 h64 h76 h92 h100 h106 h110 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2740138 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4164,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1224,Z2412,Z3564⟩,⟨Z366,Z1562,(R u20 Z2665 20),Z3835⟩,⟨(R Z694 u46 46),(R u100 Z1848 100),Z2887,Z3976⟩,⟨Z980,(R u100 Z2048 100),(R (R Z3234 u59 59) u64 64),Z4071⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1312 u28 28) u58 58),Z2432,Z3639⟩,⟨(R (R Z481 u12 12) u42 42),Z1600,(R u37 (R u21 Z2720 21) 37),Z3878⟩,⟨Z777,(R u101 Z1892 101),(R u121 Z2937 121),Z3999⟩,⟨(R u85 Z1066 85),(R u110 (R u106 Z2150 106) 110),Z3298,Z4095⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u76 Z1439 76) 92),Z2580,Z3729⟩,⟨(R u76 Z542 76),(R u37 (R u1 Z1672 1) 37),Z2790,Z3909⟩,⟨(R u76 Z814 76),(R u101 Z1937 101),(R u121 Z3039 121),Z4016⟩,⟨(R u85 Z1111 85),(R u110 (R u101 Z2311 101) 110),Z3316,Z4132⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1516,Z2641,Z3789⟩,⟨(R u92 (R u76 Z599 76) 92),Z1782,Z2829,Z3952⟩,⟨Z883,(R u101 Z1998 101),(R u121 Z3143 121),(R Z4051 u27 27)⟩,⟨(R u85 Z1169 85),(R u110 Z2379 110),Z3452,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1234 u84 84),Z2416,Z3570⟩,⟨Z403,(R Z1574 u27 27),(R u100 Z2676 100),Z3860⟩,⟨(R u110 Z715 110),(R (R u100 Z1865 100) u108 108),Z2907,Z3980⟩,⟨(R Z985 u84 84),Z2052,Z3259,Z4076⟩⟩,⟨⟨(R u65 Z65 65),(R Z1339 u122 122),Z2470,Z3645⟩,⟨Z491,(R Z1627 u28 28),(R u101 (R u85 Z2746 85) 101),Z3882⟩,⟨Z785,(R u101 Z1898 101),(R u121 Z2941 121),Z4003⟩,⟨(R u21 Z1077 21),(R Z2196 u59 59),Z3302,Z4099⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1481 85),(R Z2592 u122 122),Z3759⟩,⟨(R u76 Z546 76),(R u101 (R u65 Z1703 65) 101),Z2794,Z3915⟩,⟨(R u76 Z821 76),Z1958,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4037⟩,⟨(R u21 Z1131 21),(R u110 (R u106 Z2356 106) 110),Z3322,Z4136⟩⟩,⟨⟨Z284,Z1530,Z2645,Z3810⟩,⟨(R (R u76 Z613 76) u108 108),(R u100 Z1797 100),Z2842,Z3958⟩,⟨(R u20 Z899 20),Z2011,(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4057 u27 27)⟩,⟨(R u20 Z1187 20),Z2386,Z3462,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),Z2421,Z3615⟩,⟨(R u1 Z411 1),Z1587,Z2684,Z3864⟩,⟨Z746,(R (R u100 Z1869 100) u108 108),Z2911,(R Z3986 u27 27)⟩,⟨(R (R u20 Z1013 20) u28 28),Z2057,Z3263,Z4084⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1421 92),(R u57 Z2490 57),Z3668⟩,⟨(R u106 (R u76 Z498 76) 106),(R (R Z1632 u28 28) u64 64),Z2766,Z3898⟩,⟨Z792,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122),Z4008⟩,⟨(R u85 Z1103 85),(R Z2219 u108 108),Z3306,Z4124⟩⟩,⟨⟨(R u65 Z130 65),Z1504,(R Z2615 u59 59),Z3764⟩,⟨Z551,(R u106 (R u100 Z1749 100) 106),Z2802,Z3941⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1974 37),(R u57 Z3106 57),Z4043⟩,⟨(R u21 Z1144 21),(R u110 (R u106 Z2366 106) 110),Z3331,Z4140⟩⟩,⟨⟨(R Z323 u5 5),Z1547,Z2649,Z3823⟩,⟨Z645,(R u100 Z1801 100),Z2855,Z3962⟩,⟨Z929,(R Z2033 u36 36),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4061 u27 27)⟩,⟨Z1197,Z2392,Z3512,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1277 121),Z2427,Z3619⟩,⟨Z455,Z1596,(R Z2695 u84 84),Z3874⟩,⟨Z772,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3991⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2096 106) 121),Z3294,Z4088⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u76 Z1430 76) 92),(R Z2562 u58 58),Z3716⟩,⟨Z512,Z1642,Z2771,Z3903⟩,⟨Z805,(R u101 Z1932 101),(R u121 Z3029 121),Z4012⟩,⟨(R u85 Z1107 85),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3312,Z4128⟩⟩,⟨⟨(R u100 Z174 100),Z1512,(R Z2620 u59 59),Z3780⟩,⟨Z557,(R u100 Z1754 100),Z2811,Z3946⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1988 101),(R u57 Z3118 57),Z4047⟩,⟨(R u85 Z1158 85),(R u110 (R u106 Z2372 106) 110),Z3351,Z4144⟩⟩,⟨⟨Z335,Z1553,(R u20 Z2656 20),Z3828⟩,⟨(R Z668 u69 69),Z1811,(R Z2880 u64 64),Z3968⟩,⟨Z936,(R u100 Z2044 100),(R Z3206 u122 122),Z4065⟩,⟨Z1202,Z2401,Z3521,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4165,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1229 u84 84),Z2413,Z3566⟩,⟨Z385,Z1563,(R Z2668 u36 36),Z3854⟩,⟨(R Z695 u46 46),(R u100 Z1850 100),Z2899,Z3977⟩,⟨Z982,(R u100 Z2049 100),(R (R Z3236 u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z62 65),(R Z1313 u58 58),Z2435,Z3641⟩,⟨(R u76 Z486 76),Z1601,(R u101 (R u85 Z2736 85) 101),Z3879⟩,⟨Z779,(R u101 Z1894 101),(R u121 Z2938 121),Z4000⟩,⟨(R u85 Z1068 85),(R u110 (R u106 Z2161 106) 110),Z3299,Z4096⟩⟩,⟨⟨(R u65 Z116 65),(R u92 (R Z1442 u84 84) 92),(R Z2588 u122 122),Z3732⟩,⟨(R u76 Z543 76),(R u37 (R u1 Z1678 1) 37),Z2791,Z3910⟩,⟨(R u76 Z815 76),(R u110 (R u101 Z1939 101) 110),(R u121 Z3040 121),(R Z4034 u27 27)⟩,⟨(R u85 Z1112 85),(R u101 Z2313 101),Z3317,Z4133⟩⟩,⟨⟨Z261,Z1517,Z2642,Z3792⟩,⟨(R u92 (R u76 Z603 76) 92),Z1785,Z2837,Z3953⟩,⟨(R u20 Z894 20),(R u101 Z1999 101),(R u121 Z3144 121),(R Z4052 u27 27)⟩,⟨(R u85 Z1170 85),Z2382,Z3456,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1235,Z2417,Z3608⟩,⟨Z404,Z1582,Z2678,Z3861⟩,⟨Z718,(R (R u100 Z1866 100) u108 108),Z2908,Z3983⟩,⟨(R u20 Z990 20),(R u100 Z2054 100),Z3260,Z4077⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1372 92),(R u110 Z2475 110),Z3661⟩,⟨(R u106 Z492 106),(R (R Z1628 u28 28) u64 64),Z2753,Z3886⟩,⟨Z786,(R u101 Z1901 101),(R u121 Z2942 121),Z4004⟩,⟨(R u21 Z1078 21),Z2214,Z3303,Z4100⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1487 85),(R Z2593 u122 122),Z3761⟩,⟨(R u76 Z547 76),(R u101 (R u65 Z1704 65) 101),Z2796,Z3916⟩,⟨(R u76 Z822 76),(R u37 Z1959 37),(R u92 Z3096 92),Z4040⟩,⟨(R u21 Z1133 21),(R u110 Z2359 110),Z3325,Z4137⟩⟩,⟨⟨Z286,Z1532,Z2646,Z3816⟩,⟨Z618,(R u100 Z1798 100),Z2849,Z3959⟩,⟨Z901,Z2019,(R (R Z3180 u58 58) u64 64),(R Z4058 u27 27)⟩,⟨(R u20 Z1189 20),Z2388,Z3501,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1268 121),Z2424,Z3616⟩,⟨(R u65 Z434 65),Z1588,(R u100 Z2685 100),Z3866⟩,⟨Z747,(R (R u100 Z1870 100) u108 108),(R u57 Z2923 57),Z3987⟩,⟨(R (R u20 Z1014 20) u28 28),Z2061,Z3291,Z4085⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u76 Z1423 76) 92),(R u121 Z2516 121),Z3670⟩,⟨(R u106 (R u76 Z500 76) 106),(R u92 Z1637 92),Z2767,Z3899⟩,⟨Z793,(R u37 Z1908 37),(R u121 Z3026 121),Z4009⟩,⟨(R u85 Z1104 85),(R Z2220 u108 108),Z3307,Z4125⟩⟩,⟨⟨Z139,Z1506,(R Z2616 u59 59),Z3775⟩,⟨Z554,(R u100 Z1750 100),Z2803,Z3942⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),(R u57 Z3111 57),Z4044⟩,⟨(R u21 Z1145 21),(R u110 (R u106 Z2367 106) 110),Z3335,Z4141⟩⟩,⟨⟨Z331,Z1549,(R u20 Z2651 20),Z3825⟩,⟨Z647,Z1808,Z2856,Z3964⟩,⟨(R Z930 u84 84),(R Z2034 u36 36),(R u110 Z3187 110),(R Z4062 u27 27)⟩,⟨(R u20 Z1199 20),Z2394,Z3515,Z4157⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1288,Z2428,Z3620⟩,⟨Z459,Z1597,(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨Z773,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3992⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2100 106) 121),Z3295,Z4089⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u76 Z1432 76) 92),(R Z2563 u58 58),Z3718⟩,⟨Z530,(R u92 Z1651 92),Z2776,Z3904⟩,⟨(R u76 Z808 76),(R u110 (R u101 Z1933 101) 110),(R u121 Z3036 121),Z4013⟩,⟨(R u85 Z1108 85),(R Z2299 u46 46),Z3313,Z4129⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1513,Z2630,Z3783⟩,⟨Z558,(R u106 Z1755 106),Z2813,Z3947⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1995 101),(R u121 Z3132 121),Z4048⟩,⟨(R u85 Z1166 85),(R u110 (R u106 Z2373 106) 110),Z3380,Z4145⟩⟩,⟨⟨(R Z349 u69 69),Z1556,Z2658,Z3829⟩,⟨(R Z669 u69 69),Z1817,(R Z2881 u64 64),Z3971⟩,⟨(R u20 Z943 20),Z2045,Z3211,Z4066⟩,⟨Z1217,Z2402,Z3524,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4166,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1230 u84 84),Z2414,Z3568⟩,⟨Z401,Z1569,Z2674,Z3858⟩,⟨(R Z697 u46 46),(R u100 Z1854 100),Z2903,Z3978⟩,⟨(R Z983 u84 84),(R u100 Z2050 100),Z3257,Z4074⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1314 u28 28) u58 58),(R (R Z2459 u46 46) u64 64),Z3642⟩,⟨(R u76 Z488 76),Z1603,(R u101 (R u85 Z2742 85) 101),Z3880⟩,⟨Z780,(R u101 Z1895 101),(R u121 Z2939 121),Z4001⟩,⟨(R u85 Z1073 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3300,Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),(R Z2589 u122 122),Z3735⟩,⟨(R u76 Z544 76),(R u101 (R u65 Z1692 65) 101),Z2792,Z3913⟩,⟨(R u76 Z816 76),(R u110 (R u101 Z1940 101) 110),(R u121 Z3041 121),Z4035⟩,⟨Z1128,(R u101 Z2316 101),Z3318,Z4134⟩⟩,⟨⟨Z262,Z1518,Z2643,Z3793⟩,⟨(R u92 (R u76 Z605 76) 92),(R Z1787 u36 36),Z2838,Z3954⟩,⟨(R u20 Z897 20),(R u101 Z2000 101),Z3158,(R Z4055 u27 27)⟩,⟨(R u85 Z1171 85),Z2383,Z3458,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1242 57),Z2418,Z3613⟩,⟨Z405,Z1583,(R u100 Z2679 100),Z3862⟩,⟨Z724,(R u100 Z1867 100),Z2909,Z3984⟩,⟨(R (R u20 Z1010 20) u28 28),(R u100 Z2055 100),Z3261,Z4078⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1375 92),(R Z2486 u108 108),Z3663⟩,⟨(R u106 Z495 106),(R (R Z1629 u28 28) u64 64),Z2764,Z3896⟩,⟨Z787,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z4006⟩,⟨(R u21 Z1080 21),(R Z2217 u108 108),Z3304,Z4101⟩⟩,⟨⟨(R u65 Z128 65),Z1500,Z2594,Z3762⟩,⟨(R u76 Z548 76),Z1712,Z2797,Z3917⟩,⟨Z827,(R u37 Z1961 37),(R (R Z3099 u108 108) u122 122),Z4041⟩,⟨(R u21 Z1140 21),(R u110 (R u106 Z2361 106) 110),Z3327,Z4138⟩⟩,⟨⟨(R Z298 u69 69),Z1540,Z2647,Z3817⟩,⟨Z621,(R u100 Z1799 100),Z2851,Z3960⟩,⟨Z927,Z2025,(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z4059 u27 27)⟩,⟨Z1191,Z2389,Z3509,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1271 121),Z2425,Z3617⟩,⟨(R u65 Z440 65),Z1589,(R u100 Z2687 100),Z3868⟩,⟨Z749,(R u37 Z1875 37),(R u57 Z2924 57),Z3988⟩,⟨(R (R u20 Z1015 20) u28 28),Z2064,Z3292,Z4086⟩⟩,⟨⟨Z87,(R u92 Z1424 92),Z2541,Z3689⟩,⟨(R u106 (R u76 Z501 76) 106),(R u92 Z1638 92),Z2768,Z3901⟩,⟨Z797,(R u37 Z1909 37),(R u121 Z3027 121),Z4010⟩,⟨(R u85 Z1105 85),(R Z2221 u108 108),Z3309,Z4126⟩⟩,⟨⟨Z141,Z1507,(R Z2618 u59 59),Z3776⟩,⟨Z555,(R u106 (R u100 Z1752 100) 106),Z2804,Z3944⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1986 101),(R u57 Z3112 57),Z4045⟩,⟨(R u85 Z1156 85),(R u110 (R u106 Z2368 106) 110),Z3337,Z4142⟩⟩,⟨⟨Z333,Z1550,Z2652,Z3826⟩,⟨Z656,Z1809,Z2858,(R Z3965 u27 27)⟩,⟨(R Z932 u84 84),(R u100 Z2042 100),(R u110 Z3198 110),(R Z4063 u27 27)⟩,⟨(R u20 Z1200 20),Z2398,Z3517,Z4158⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1310 u28 28) u58 58),Z2429,Z3635⟩,⟨Z465,Z1598,(R u37 (R u21 Z2716 21) 37),Z3876⟩,⟨Z775,(R u101 Z1890 101),(R u121 Z2935 121),Z3997⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3296,Z4092⟩⟩,⟨⟨(R u1 Z101 1),(R u92 Z1433 92),(R Z2565 u58 58),Z3725⟩,⟨(R u76 Z539 76),Z1659,Z2777,Z3905⟩,⟨(R u76 Z809 76),(R u101 Z1934 101),(R u121 Z3037 121),Z4014⟩,⟨(R u85 Z1109 85),(R u110 (R u101 Z2304 101) 110),Z3314,Z4130⟩⟩,⟨⟨(R u100 Z180 100),Z1514,Z2636,Z3784⟩,⟨Z564,(R u106 Z1758 106),Z2823,Z3948⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1996 101),(R u121 Z3137 121),Z4049⟩,⟨(R u85 Z1167 85),(R u110 (R u106 Z2374 106) 110),Z3385,Z4146⟩⟩,⟨⟨(R Z352 u69 69),Z1557,(R u20 Z2660 20),Z3830⟩,⟨(R Z670 u69 69),(R u100 Z1845 100),(R Z2884 u64 64),Z3972⟩,⟨(R u20 Z946 20),Z2046,(R (R Z3232 u59 59) u64 64),Z4069⟩,⟨Z1218,Z2409,Z3525,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4167,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1233 u84 84),Z2415,Z3569⟩,⟨Z402,Z1573,Z2675,Z3859⟩,⟨(R u110 Z707 110),(R u100 Z1860 100),Z2906,Z3979⟩,⟨(R Z984 u84 84),Z2051,Z3258,Z4075⟩⟩,⟨⟨(R u65 Z64 65),(R u92 Z1328 92),(R u110 Z2464 110),Z3644⟩,⟨(R u106 (R u76 Z489 76) 106),Z1606,(R u101 (R u85 Z2745 85) 101),Z3881⟩,⟨Z781,(R u101 Z1896 101),(R u121 Z2940 121),Z4002⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2170,Z3301,Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1475 85),(R Z2591 u122 122),Z3756⟩,⟨(R u76 Z545 76),(R u101 (R u65 Z1698 65) 101),Z2793,Z3914⟩,⟨(R u76 Z820 76),(R u101 Z1941 101),Z3052,Z4036⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),Z3321,Z4135⟩⟩,⟨⟨(R Z270 u5 5),Z1519,Z2644,Z3797⟩,⟨(R u92 (R u76 Z608 76) 92),(R u100 Z1796 100),Z2840,Z3956⟩,⟨(R u20 Z898 20),Z2009,Z3167,(R Z4056 u27 27)⟩,⟨Z1182,Z2385,Z3460,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1245 57),Z2420,Z3614⟩,⟨(R u1 Z408 1),Z1586,(R u100 Z2681 100),Z3863⟩,⟨Z736,(R (R u100 Z1868 100) u108 108),Z2910,(R Z3985 u27 27)⟩,⟨(R (R u20 Z1011 20) u28 28),(R u100 Z2056 100),Z3262,Z4083⟩⟩,⟨⟨(R u65 Z68 65),Z1393,Z2488,Z3665⟩,⟨(R u76 Z496 76),(R (R Z1631 u28 28) u64 64),Z2765,Z3897⟩,⟨Z791,Z1905,(R u121 Z2944 121),Z4007⟩,⟨(R u21 Z1083 21),(R Z2218 u108 108),Z3305,Z4102⟩⟩,⟨⟨(R u65 Z129 65),Z1501,Z2607,Z3763⟩,⟨Z550,(R (R Z1734 u36 36) u42 42),Z2798,Z3940⟩,⟨Z830,(R u37 Z1970 37),Z3105,Z4042⟩,⟨(R u21 Z1142 21),(R u110 (R u106 Z2362 106) 110),Z3328,Z4139⟩⟩,⟨⟨Z318,Z1541,Z2648,Z3820⟩,⟨Z622,(R u100 Z1800 100),Z2853,Z3961⟩,⟨Z928,Z2026,(R (R Z3183 u46 46) u58 58),(R Z4060 u27 27)⟩,⟨(R u20 Z1193 20),Z2390,Z3510,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1274 121),Z2426,Z3618⟩,⟨(R u65 Z446 65),Z1592,(R u100 Z2690 100),Z3873⟩,⟨Z771,(R u37 Z1879 37),(R u57 Z2925 57),Z3990⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2093 106) 121),Z3293,Z4087⟩⟩,⟨⟨Z88,(R u92 (R u76 Z1426 76) 92),Z2560,Z3696⟩,⟨(R u106 Z505 106),(R u92 Z1639 92),Z2770,(R Z3902 u27 27)⟩,⟨(R u76 Z804 76),(R u37 Z1911 37),(R u121 Z3028 121),Z4011⟩,⟨(R u85 Z1106 85),(R u44 Z2229 44),Z3310,Z4127⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1511,(R Z2619 u59 59),Z3778⟩,⟨Z556,(R u106 (R u100 Z1753 100) 106),Z2806,(R Z3945 u27 27)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1987 101),(R u57 Z3117 57),Z4046⟩,⟨(R u85 Z1157 85),(R u110 Z2370 110),Z3339,Z4143⟩⟩,⟨⟨Z334,Z1552,(R u20 Z2654 20),Z3827⟩,⟨Z657,Z1810,Z2859,Z3967⟩,⟨(R Z933 u84 84),(R u100 Z2043 100),(R u110 Z3204 110),(R Z4064 u27 27)⟩,⟨(R u20 Z1201 20),Z2399,Z3519,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1311 u28 28) u58 58),Z2430,Z3637⟩,⟨Z476,Z1599,(R u37 (R u21 Z2719 21) 37),Z3877⟩,⟨Z776,(R u101 Z1891 101),(R u121 Z2936 121),Z3998⟩,⟨(R u85 Z1065 85),(R u121 Z2106 121),Z3297,Z4094⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u76 Z1436 76) 92),(R Z2567 u58 58),Z3727⟩,⟨(R u76 Z541 76),(R u37 (R u1 Z1666 1) 37),Z2778,Z3908⟩,⟨(R u76 Z810 76),(R u110 (R u101 Z1936 101) 110),(R u121 Z3038 121),Z4015⟩,⟨(R u85 Z1110 85),(R u110 (R u101 Z2310 101) 110),Z3315,Z4131⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1515,Z2639,Z3786⟩,⟨(R u92 (R u76 Z597 76) 92),Z1765,Z2824,Z3951⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),(R u121 Z3138 121),(R Z4050 u27 27)⟩,⟨(R u85 Z1168 85),(R u110 Z2375 110),Z3417,Z4147⟩⟩,⟨⟨Z353,Z1561,(R u20 Z2662 20),Z3832⟩,⟨Z671,(R u100 Z1847 100),(R Z2885 u64 64),Z3973⟩,⟨(R Z962 u27 27),Z2047,(R (R Z3233 u59 59) u64 64),Z4070⟩,⟨Z1223,Z2411,Z3563,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
