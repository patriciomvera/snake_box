import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 125356405981236) (lf 286727) (lf 286727)) (lf 3288703013) (lf 16174948557) (lf 3227907)) (node (node (lf 42333143965709) (lf 16912449643) (lf 42333143965709) (lf 42333143965709)) (lf 12550840499) (lf 6376054863) (lf 3440961)) (node (lf 118208171532435) (lf 106115557187765) (lf 1925347) (lf 3187075)) (node (lf 1368227) (lf 1026932878448541828) (lf 1859763) (lf 15771861020))) (node (node (node (lf 4630618117) (lf 136351656640566) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 761877) (lf 3277079)) (node (lf 1220629) (lf 1098977826827436180) (lf 8634112179769926238370) (lf 3342667)) (node (lf 17044376608787) (lf 35738356211759) (lf 132507057627309) (lf 85771570872336)) (node (lf 125906229469349) (lf 14027382921) (lf 2039929) (lf 15771877406))) (node (node (node (lf 4764852231) (lf 15435874371) (lf 4764852231) (lf 4764852231)) (lf 35737416622097) (lf 1108007568553853078) (lf 3309861)) (node (lf 99516339626131) (lf 1107989974220062870) (lf 1612345298024710182) (lf 3391845)) (node (lf 12684861595) (lf 864796144299262110) (lf 132507191861423) (lf 138548129792016)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 1711436586065559612) (lf 14362632278))) (node (node (node (lf 9739988966106397196292) (lf 138552827412566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 132503030849681) (lf 8389369933) (lf 3424565)) (node (lf 30238650327059) (lf 68723839311931) (lf 16712081637) (lf 3375473)) (node (lf 1581215) (lf 565315) (lf 811091) (lf 131951596797976)) (node (lf 11879653543) (lf 7449747535) (lf 210014909087806) (lf 105564391079976)))) (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 1712273) (lf 3326211)) (node (node (lf 113810124972175) (lf 138555109113976) (lf 113810124972175) (lf 113810124972175)) (lf 12550824083) (lf 14967070935) (lf 3178821)) (node (lf 118209782210711) (lf 106115557138589) (lf 62129722662989) (lf 3416479)) (node (lf 29140078370853) (lf 12027664488512300269574) (lf 16712114405) (lf 10603487262))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 1761367) (lf 3473689)) (node (lf 3556941843) (lf 11437260579116744491030) (lf 1603340847750594596) (lf 3424597)) (node (lf 87421711769747) (lf 4362592303) (lf 8855504637150434525356) (lf 92368640737296)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1024123) (lf 11274616867))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 991257) (lf 3424553)) (node (lf 99516339626117) (lf 4094124083) (lf 15503777959) (lf 3539301)) (node (lf 34636696870935) (lf 1441187619047702576) (lf 1974385) (lf 10939990040)) (node (lf 127005875364007) (lf 7315497029) (lf 139105067180253) (lf 15436374118))) (node (node (node (lf 11342520455) (lf 131956697071716) (lf 11342520455) (lf 11342520455)) (lf 132504104607889) (lf 12839492372788972978204) (lf 3359031)) (node (lf 47832446984199) (lf 35738221977645) (lf 1876137) (lf 3482023)) (node (lf 1581213) (lf 1614019) (lf 2023669) (lf 10469269532)) (node (lf 792726454291169416) (lf 14027448519) (lf 141304224751857) (lf 125355600674856)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 712787) (lf 3547567)) (node (lf 1543675923) (lf 1387141674136125476) (lf 122609976598687) (lf 3227975)) (node (lf 7896026205551422750854) (lf 139100905971885) (lf 68726792429645) (lf 3539325)) (node (lf 55528088969221) (lf 15503909063) (lf 16443547829) (lf 100066161770526))) (node (node (node (lf 10000375941) (lf 15772155968) (lf 10000375941) (lf 10000375941)) (lf 11745419407) (lf 12617996332616565440534) (lf 3391773)) (node (lf 1677893637) (lf 1396149973036613654) (lf 15906676933) (lf 3211609)) (node (lf 981886983952629915) (lf 4228309039) (lf 62129856897103) (lf 9664225296)) (node (lf 30239724216359) (lf 1925325) (lf 1007675) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3195179)) (node (lf 810733705035423876) (lf 12685107379) (lf 1892581) (lf 3457383)) (node (lf 10551960982613777367054) (lf 175926223028272) (lf 13577312605488510795824) (lf 105563317338136)) (node (lf 26940786663461) (lf 14832738501) (lf 9445872513900345131228) (lf 16107044899))) (node (node (node (lf 11342520453) (lf 15772467302) (lf 11342520453) (lf 11342520453)) (lf 8855301943827497320592) (lf 16980353229) (lf 3506487)) (node (lf 118207768879251) (lf 68723839311917) (lf 2039977) (lf 3539315)) (node (lf 1581201) (lf 1613893) (lf 2007219) (lf 100066027552796)) (node (lf 1532077) (lf 1712209) (lf 17249050817) (lf 131952670539816)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 14430134419) (lf 3326221)) (node (lf 10403094675) (lf 103915996881045) (lf 2105567) (lf 3195211)) (node (lf 10268893321) (lf 9298010295745849426076) (lf 110016824868412175078228012) (lf 3441023)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 16712130743) (lf 117658348077086))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 1108007568553951430) (lf 3359007)) (node (lf 3557007381) (lf 855784546461073558) (lf 61029808365639) (lf 3211615)) (node (lf 51131384569883) (lf 106115691372719) (lf 7449927759) (lf 126453501706256)) (node (lf 56627600613383) (lf 1794243) (lf 1135045110511911098) (lf 1597475))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 91882494649641645491191824) (lf 1810525) (lf 3326251)) (node (lf 17044108140551) (lf 9224227824150620029082) (lf 16175128745) (lf 3342701)) (node (lf 1302685) (lf 12953575601) (lf 9445818464107209818288) (lf 125354526933016)) (node (lf 1333088032240467976) (lf 8707854109071898083468) (lf 9335178535360133824700) (lf 16912449571))) (node (node (node (lf 11342651529) (lf 16107044971) (lf 11342651529) (lf 11342651529)) (lf 3557187603) (lf 1135028616763637916) (lf 3277117)) (node (lf 100615582834823) (lf 68723570810909) (lf 876643) (lf 3424633)) (node (lf 319523) (lf 15369609413) (lf 2056419) (lf 117658213859356)) (node (lf 1925295) (lf 16174948559) (lf 17248952513) (lf 105565196386356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 14027432081) (lf 3252619)) (node (node (lf 9887797121270329483268) (lf 16913358972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 6376054815) (lf 3473729)) (node (lf 118209782145171) (lf 139101174472891) (lf 2056427) (lf 3219847)) (node (lf 1466531) (lf 1630279) (lf 1728691) (lf 131951865233436))) (node (node (node (lf 2483200005) (lf 138550679928886) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 565269) (lf 3375385)) (node (lf 1677893651) (lf 9002857884217955877012) (lf 1876069) (lf 3178833)) (node (lf 32437673631771) (lf 35738356211743) (lf 139104127590605) (lf 86871082516496)) (node (lf 99517413499013) (lf 1630345) (lf 3080313) (lf 131951999451166))) (node (node (node (lf 2617434119) (lf 15436636262) (lf 2617434119) (lf 2617434119)) (lf 62126769446959) (lf 991319) (lf 3227943)) (node (lf 86321931657349) (lf 9076653868811560468630) (lf 1612349146650951718) (lf 3424613)) (node (lf 12684861581) (lf 860289795624386718) (lf 1080995317913796814) (lf 85772107743256)) (node (lf 100617059377319) (lf 6241787981) (lf 14020088513050138345532) (lf 15301640227))) (node (node (node (lf 9731907719) (lf 126459138850916) (lf 9731907719) (lf 9731907719)) (lf 106114751766697) (lf 6241755165) (lf 3473717)) (node (lf 47832446984211) (lf 33539064504349) (lf 1974501) (lf 3408241)) (node (lf 10537345169) (lf 581699) (lf 811059) (lf 136349643374616)) (node (lf 11879653541) (lf 6375989319) (lf 210014908956734) (lf 11274838056)))) (node (node (node (node (lf 1597573) (lf 136351522422836) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 16174948497) (lf 3350935)) (node (lf 783713206245908614) (lf 1482805) (lf 14967038159) (lf 3227973)) (node (lf 118209782145159) (lf 139101174472885) (lf 62129722662957) (lf 3441021)) (node (lf 55528357437477) (lf 12027736546106338197510) (lf 16712114357) (lf 10940039198))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 6376054855) (lf 3490073)) (node (lf 29139004497941) (lf 1396149973036711974) (lf 1603336999258325028) (lf 3490133)) (node (lf 102814874558611) (lf 4362592287) (lf 9298226494919463764140) (lf 98965710602256)) (node (lf 8412490009117514285188) (lf 1695949) (lf 8389615707) (lf 11275624488))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 189124053745688) (lf 3457321)) (node (lf 702645114753925252) (lf 4228341787) (lf 9076870067985174806694) (lf 3359079)) (node (lf 52228882915351) (lf 1441187619047702576) (lf 62129856946225) (lf 92369177608216)) (node (lf 127005875298439) (lf 5167947789) (lf 139105067180221) (lf 1925155))) (node (node (node (lf 9731907717) (lf 136354743648356) (lf 9731907717) (lf 9731907717)) (lf 7084346957107568115856) (lf 16980353243) (lf 3408183)) (node (lf 84023517438318590189256710) (lf 35738221977629) (lf 2040049) (lf 3539313)) (node (lf 12953264273) (lf 1630403) (lf 2056437) (lf 10940022812)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 17249050873) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 745555) (lf 3383707)) (node (lf 1812127763) (lf 1387141674136125460) (lf 1004422578034032798) (lf 3293511)) (node (lf 1253401) (lf 139100905971869) (lf 68726792429613) (lf 3359103)) (node (lf 55528894341157) (lf 14430036103) (lf 1135043461982748852) (lf 105563719991326))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 122609976631495) (lf 3440925)) (node (lf 3556974613) (lf 11437260579116744491030) (lf 15906676901) (lf 3293529)) (node (lf 981886983952621714) (lf 4228309023) (lf 62129856897071) (lf 13087408144)) (node (lf 56628003282983) (lf 1695939) (lf 8255135803) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 16846135515) (lf 3244331)) (node (lf 1237015) (lf 12685107355) (lf 15504023721) (lf 3539303)) (node (lf 10671579287) (lf 175926223011888) (lf 1657386792661942320) (lf 10201096216)) (node (lf 22542605918217) (lf 15906480325) (lf 9445872513900345131196) (lf 16107462768))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 1466419) (lf 14832738461) (lf 3522871)) (node (lf 87421443301511) (lf 68723839311901) (lf 1117024664420122792) (lf 3252619)) (node (lf 864778000343957648) (lf 6778626117) (lf 2056439) (lf 105563585773596)) (node (lf 1925293) (lf 62127843434513) (lf 17249018097) (lf 136350717116456)))) (node (node (node (node (lf 1409359877) (lf 12214689846) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 761939) (lf 3358995)) (node (lf 10403111059) (lf 846776247694688404) (lf 2105565) (lf 3244363)) (node (lf 10268876937) (lf 1564735) (lf 139104396091621) (lf 3473791)) (node (lf 99517413531813) (lf 14027382981) (lf 16577781975) (lf 125354929586206))) (node (node (node (lf 7231862348606289805445) (lf 14362894422) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622121) (lf 999917328870719638) (lf 3490079)) (node (lf 3556941829) (lf 1107989974220161190) (lf 61029808136231) (lf 3318163)) (node (lf 10478164998020038606868) (lf 106115691372703) (lf 7449927727) (lf 15771762704)) (node (lf 56628540203047) (lf 1925339) (lf 2072701) (lf 1335363))) (node (node (node (lf 22541666164743) (lf 15772336214) (lf 22541666164743) (lf 22541666164743)) (lf 106114751783081) (lf 8389369947) (lf 3178801)) (node (lf 30238650343447) (lf 1548349) (lf 2040039) (lf 3211631)) (node (lf 10671562897) (lf 12953559217) (lf 1007715) (lf 126454038577176)) (node (lf 1333091880732508168) (lf 1695823) (lf 9445872510601273245884) (lf 16912769148))) (node (node (node (lf 6198790635083801870468) (lf 16108052592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959873587) (lf 1826911) (lf 3350935)) (node (lf 118207768879239) (lf 68723570745373) (lf 1007723) (lf 3449251)) (node (lf 417827) (lf 13758931077) (lf 2056403) (lf 125354795368476)) (node (lf 1532067) (lf 16174948559) (lf 3162371) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 16174948557) (lf 3260675)) (node (node (lf 25840603766799) (lf 136355548954736) (lf 25840603766799) (lf 25840603766799)) (lf 12550856883) (lf 6375989279) (lf 3522881)) (node (lf 100615985488007) (lf 139100906021045) (lf 1941613) (lf 3375485)) (node (lf 1859747) (lf 56630687948871) (lf 9224480056518695862450) (lf 136349911810076))) (node (node (node (lf 4630683653) (lf 12885450816) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 6241689621) (lf 3408153)) (node (lf 29139004465171) (lf 1098981675319459988) (lf 59930162274341) (lf 3211601)) (node (lf 50029859676187) (lf 4362592311) (lf 139104127590573) (lf 9663963152)) (node (lf 125906229502117) (lf 114362498449544) (lf 140754200477940) (lf 136350046027806))) (node (node (node (lf 4764917767) (lf 1925187) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 712729) (lf 3375401)) (node (lf 99516339658901) (lf 1531963) (lf 13208364209366475784230) (lf 3457381)) (node (lf 8117414155484147122316) (lf 1581121) (lf 1080995317913600174) (lf 86871619387416)) (node (lf 100616656707719) (lf 7315529805) (lf 14020088513050138345532) (lf 15302156388))) (node (node (node (lf 92919001325703) (lf 15301697636) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607917) (lf 8389369885) (lf 3506485)) (node (lf 30238650327047) (lf 68723570860085) (lf 2040037) (lf 3441009)) (node (lf 1286297) (lf 680003) (lf 679987) (lf 138548666662936)) (node (lf 11342749833) (lf 7449731143) (lf 210014103650366) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 16174948497) (lf 3416479)) (node (lf 927828394321764486) (lf 33538661834789) (lf 14967038111) (lf 3162439)) (node (lf 6715326495144419672198) (lf 139101174472877) (lf 68727060930637) (lf 3473789)) (node (lf 29139809902597) (lf 14430101703) (lf 16980549861) (lf 92369580261406))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 6376054807) (lf 3522841)) (node (lf 1946361877) (lf 1396149973036711958) (lf 1603340847750348836) (lf 3359063)) (node (lf 837756402579759250) (lf 4228341815) (lf 1957999) (lf 100065222246416)) (node (lf 8412526040113556504708) (lf 1679555) (lf 8389615675) (lf 12080021539))) (node (node (node (lf 13355786375) (lf 16643981379) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 6376104027) (lf 3522857)) (node (lf 810733705035423890) (lf 94905178124558541550665754) (lf 16175128805) (lf 3408231)) (node (lf 52231030431771) (lf 175926223028284) (lf 1657386792662171728) (lf 98966247473176)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 139104664527037) (lf 1335403))) (node (node (node (lf 92919001325701) (lf 138553766936676) (lf 92919001325701) (lf 92919001325701)) (lf 8855301943827497320616) (lf 14832853149) (lf 3424567)) (node (lf 87421443301523) (lf 68723839311925) (lf 16712081577) (lf 3359091)) (node (lf 1253521) (lf 1728707) (lf 2007267) (lf 92369446043676)) (node (lf 1433773) (lf 13893165199) (lf 141304224751809) (lf 11275165736)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 679955) (lf 3178761)) (node (lf 82814444134824463330082835) (lf 1387137825643986964) (lf 1827037) (lf 3342663)) (node (lf 1261021641035644936) (lf 7084401006900703232156) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 55528894275589) (lf 127008023109831) (lf 16712130791) (lf 10603749406))) (node (node (node (lf 11074183301) (lf 136352327729216) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 122609976533143) (lf 3490077)) (node (lf 29139004465157) (lf 105015642841239) (lf 9003074083391570215076) (lf 3391835)) (node (lf 1286173) (lf 4228243487) (lf 7584211023) (lf 117657408552976)) (node (lf 30239321546759) (lf 1794255) (lf 16980599003) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 14698569883) (lf 3260715)) (node (lf 17044108140563) (lf 16845873339) (lf 16712081639) (lf 3178861)) (node (lf 10671546511) (lf 106115691421873) (lf 1657386792527724592) (lf 13087473688)) (node (lf 26940786663433) (lf 15906611405) (lf 9445872513900345000124) (lf 16643981347))) (node (node (node (lf 10268844169) (lf 136354877866086) (lf 10268844169) (lf 10268844169)) (lf 3691421747) (lf 16980353181) (lf 3391803)) (node (lf 100615985504407) (lf 33538661785629) (lf 893035) (lf 3375481)) (node (lf 1335331) (lf 6778560517) (lf 2023635) (lf 10469531676)) (node (lf 1433763) (lf 1513254010252525584) (lf 141303956250817) (lf 138549740404776)))) (node (node (node (node (lf 4630585349) (lf 15772074038) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 6241804357) (lf 3391763)) (node (lf 12013723795) (lf 1098981675319574692) (lf 140752388325584) (lf 3260747)) (node (lf 84122707067016) (lf 35738356244535) (lf 139104396091597) (lf 3539327)) (node (lf 95119098552453) (lf 13356277897) (lf 16577781943) (lf 126454441230366))) (node (node (node (lf 2617319431) (lf 15301640259) (lf 2617319431) (lf 2617319431)) (lf 26941189333009) (lf 1108007568553951382) (lf 3522847)) (node (lf 86321931657363) (lf 1107989974220161174) (lf 1612349146651181126) (lf 3514795)) (node (lf 10478164998020038557708) (lf 105015911309471) (lf 110620845065368920025317422) (lf 131951059927056)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 1711436586065690716) (lf 1597603))) (node (node (node (lf 22541666164741) (lf 131955757547606) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849705) (lf 6241869853) (lf 3375413)) (node (lf 30238247673863) (lf 35738222026805) (lf 16711999657) (lf 3285391)) (node (lf 1302681) (lf 1153027620231151792) (lf 1007699) (lf 10201423896)) (node (lf 1333091880732491784) (lf 5436465223) (lf 8255299647) (lf 98967321215016))) (node (node (node (lf 1155085) (lf 16643981419) (lf 1155085) (lf 1155085)) (lf 3691405331) (lf 6376087639) (lf 3375425)) (node (lf 118209782161559) (lf 95507501207548606221221916) (lf 1941739) (lf 3473785)) (node (lf 811043) (lf 15369543813) (lf 2056371) (lf 126454307012636)) (node (lf 1925307) (lf 132505178595473) (lf 3187075) (lf 13087703092))))) (node (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 1974481) (lf 3293443)) (node (node (lf 43432789811215) (lf 138554572243056) (lf 43432789811215) (lf 43432789811215)) (lf 12282388627) (lf 12913148743045081579550) (lf 3547567)) (node (lf 118208171532423) (lf 106115557138605) (lf 68727060930661) (lf 3391869)) (node (lf 1351717) (lf 56630687883271) (lf 16980582645) (lf 138548935098396))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 1531274456344330260) (lf 3424537)) (node (lf 1946329107) (lf 1499191) (lf 1603340847750594628) (lf 3391829)) (node (lf 10404224882845128286226) (lf 35738356146207) (lf 139104127393965) (lf 10939924496)) (node (lf 125906229436549) (lf 647245) (lf 2056315) (lf 138549069316126))) (node (node (node (lf 4765048839) (lf 1597547) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 8120885273) (lf 3408169)) (node (lf 99516071190661) (lf 4228358203) (lf 15504007367) (lf 3506533)) (node (lf 1302559) (lf 35738356260913) (lf 1076488969238724782) (lf 10200834072)) (node (lf 127005875314855) (lf 6241755205) (lf 1711436585126035516) (lf 15435874339))) (node (node (node (lf 10268778631) (lf 15772450916) (lf 10268778631) (lf 10268778631)) (lf 132503030833297) (lf 68725718491165) (lf 3522869)) (node (lf 47832447049751) (lf 68723570860061) (lf 16711983273) (lf 3457393)) (node (lf 1286289) (lf 811075) (lf 1666398938913718322) (lf 86871887822876)) (node (lf 11879653513) (lf 7449862223) (lf 1720442135247568958) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 1728595) (lf 3514795)) (node (lf 9731956873) (lf 33538661834773) (lf 122610245099679) (lf 3211591)) (node (lf 7895918115861830975622) (lf 103915996946589) (lf 68727060930605) (lf 3506557)) (node (lf 55528894308389) (lf 13893165191) (lf 16980549813) (lf 98966650126366))) (node (node (node (lf 13221568645) (lf 12885778496) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 5839052823) (lf 3293467)) (node (lf 29138736029701) (lf 1396146124410372118) (lf 130307497681061) (lf 3473751)) (node (lf 981871590655615122) (lf 4228341791) (lf 7584211047) (lf 105562780467216)) (node (lf 1368103) (lf 1794253) (lf 1007707) (lf 12080930868))) (node (node (node (lf 10134610055) (lf 16644595832) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 8255168603) (lf 3162411)) (node (lf 810733704834072708) (lf 12819341499) (lf 16711999717) (lf 3424615)) (node (lf 10551960982613777399830) (lf 1441187619047702576) (lf 1657386792662171696) (lf 100065759117336)) (node (lf 1384489) (lf 15906513101) (lf 139104127525053) (lf 1925283))) (node (node (node (lf 10268778629) (lf 15435915366) (lf 10268778629) (lf 10268778629)) (lf 8855234388183685070992) (lf 139103053766813) (lf 3473719)) (node (lf 100615582834835) (lf 35738221912093) (lf 1974441) (lf 3391859)) (node (lf 1581209) (lf 1859779) (lf 2007251) (lf 98966515908636)) (node (lf 1417379) (lf 8781650092566125265038) (lf 17249050865) (lf 15771959336)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 14698602707) (lf 3293453)) (node (lf 10134659219) (lf 1387141674136010772) (lf 1827025) (lf 3162443)) (node (lf 10268893333) (lf 9298023808194401632412) (lf 110016824881924623630434348) (lf 3408255)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 16712130775) (lf 13087522846))) (node (node (node (lf 13221666949) (lf 138551351017536) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 135804653068439) (lf 3522845)) (node (lf 1946329093) (lf 105015642742935) (lf 1892455) (lf 3277149)) (node (lf 33537051025429) (lf 106115691405495) (lf 7584210991) (lf 125353990062096)) (node (lf 56628540153895) (lf 1925327) (lf 16980598971) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 9224371956933029675162) (lf 3309867)) (node (lf 30238247673875) (lf 12819325083) (lf 1974503) (lf 3309933)) (node (lf 14966579343) (lf 12953575613) (lf 16175194349) (lf 117657945423896)) (node (lf 1333091880732508196) (lf 15906480269) (lf 9445872513899808129212) (lf 16644333688))) (node (node (node (lf 11342585993) (lf 138553901154406) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 139103053652125) (lf 3178813)) (node (lf 118208171548823) (lf 68723570810925) (lf 909419) (lf 3408249)) (node (lf 303139) (lf 11953940561512599404548) (lf 2023603) (lf 13087506460)) (node (lf 1532079) (lf 1712335) (lf 17249018049) (lf 100067638165556)))) (node (node (node (node (lf 2483134469) (lf 131953610063926) (lf 2483134469) (lf 2483134469)) (lf 3288719399) (lf 761925) (lf 3227927)) (node (lf 7748434236364146507923) (lf 1098981675319574676) (lf 6913040483) (lf 3293515)) (node (lf 1269787) (lf 4362592315) (lf 139104396091565) (lf 83572547584016)) (node (lf 99517145063557) (lf 1712327) (lf 16577650871) (lf 10604077086))) (node (node (node (lf 4764803079) (lf 15302418532) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 1108003719927611542) (lf 3178789)) (node (lf 99516071190675) (lf 1107986125593821334) (lf 1612349146651181094) (lf 3375461)) (node (lf 10537361557) (lf 105015642808479) (lf 132507192058063) (lf 136349106503696)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 1711436586065690684) (lf 14362001443))) (node (node (node (lf 22541666230281) (lf 136353804124246) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607919) (lf 68725718605853) (lf 3391797)) (node (lf 47832447000599) (lf 35738222026781) (lf 1892521) (lf 3342703)) (node (lf 1302673) (lf 1597507) (lf 1007667) (lf 15771828248)) (node (lf 11342766245) (lf 6376005711) (lf 210014909087838) (lf 100066832859176))) (node (node (node (lf 24740957921293) (lf 16644923512) (lf 24740957921293) (lf 24740957921293)) (lf 12282405043) (lf 6376087583) (lf 3408193)) (node (lf 100615985488019) (lf 95509714816837451367415836) (lf 1958123) (lf 3539321)) (node (lf 1351843) (lf 125907840311429) (lf 1859795) (lf 10469859356)) (node (lf 1053944579064430754) (lf 1712333) (lf 3195139) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb02445c3230699 0xa9215cc2b90aee 0xc3c14dc29b0ae2 0xaf20d1c0c90346) (w 0x16a42f142a584fe 0x1b02187c3330583 0x223637186c18e12 0x175e2ed856b0bad)) (q (w 0x9d42edc0b30525 0x224638a86ac911f 0x1c1a449c7150cd1 0x6c415548958e12) (w 0x194c0cc81eb0662 0x18042fe86030c7e 0x178244bc0030bf6 0x26409648998a5e))) (q (q (w 0x157c1564099827e 0xab244dc5e3027f 0x227e073889d84ea 0x1c14450c7150e25) (w 0x22962e085e31147 0x5a453c5a90906 0x1102454c0ed01e6 0xe3421dc43b0aea)) (q (w 0x2b408a44418916 0x22b644a86e29157 0xa4a457c54d0b7a 0x159417588b18156) (w 0x184c38985e49167 0x162c2c78888916b 0x17ac2fb8836916f 0x22ee2b985d09173)))) (q (q (q (w 0x18c245ec49f0979 0x1c5437a46318e12 0x13c43ee48bf8e26 0x22d433e48c19016) (w 0x58441a48b58692 0x1c2433f48c38f4a 0x1a663818698918b 0x159a463c4070939)) (q (w 0x178a376c6130dda 0x232633e86130e26 0x1e4a330c6fb0cc1 0x15a465c16f02ba) (w 0x224c32e40578726 0x1a9e38486a6919b 0x233e3f084e91055 0xd24468c8c50cbd))) (q (q (w 0x23562cf82bc91a7 0x177a46bc391087d 0x6c14a48d98b52 0x23762c385a491b7) (w 0x109c31986fb0d51 0x123421e46a9827a 0x23862d485e091bf 0x178a471c3930875)) (q (w 0x239e2d488e5864a 0xd42474c7150cf9 0x1c4c30988eb8cfa 0x1c12477c5e111db) (w 0x224c33e48f18e2a 0x23d61a882ab11e7 0x23de3408661052d 0x15dc14f48f98692))))) (q (q (q (q (w 0x98e13181fe91f7 0xaaa47ec32506a1 0x9d414a48ff8cd2 0x240e38a86e09203) (w 0x161c40649058d96 0x146c2eb49078b16 0x183e30786349213 0xea432b86bb0d3d)) (q (w 0x165c2d2463583d6 0x163c2c3880a9217 0x243e0e282be921b 0xa7a488c5990b49) (w 0xe4c00b49138506 0x245e18585d4922b 0x182c32c49198b1e 0x15bc21f465983d6))) (q (q (w 0x197c38486f69237 0x247e0e282b8923b 0x12aa490c2870579 0x163c2ea49238ac6) (w 0x1bcc30f49258626 0x249e29785e48c3f 0x5a494c7090cbd 0x175a427c7d7109e)) (q (w 0x11de23b892b8a3a 0xae2496c313053d 0x23a4389492f8386 0x24ce47685e49263) (w 0x23441a949358a5e 0x141c29788ae926f 0x1af435549398b52 0x24ee0b787f88d57)))) (q (q (q (w 0x20a248ac36b1229 0x160c21f493d82de 0x184c3898926927f 0x12642ea49418d7e) (w 0x251628285d69287 0x1a044a3c6fb0df1 0xd444a5c5a31293 0x253e24488e2929b)) (q (w 0x1b2a4a8c48d0875 0x255635f89538e2a 0x255e2ba8583057d 0x115a4acc55f0bc5) (w 0x160c14e495b8b6a 0x257e23885d492bb 0x7aa4b0c4710939 0x240c38946578cae))) (q (q (w 0x24924b1c5e11207 0x15c42e8496588ea 0x178c2af829492cf 0x184c30687130cbe) (w 0x22624b4c67d0cfe 0x1834335496b91da 0x25b613a865f055a 0x1e5c00b496f9202)) (q (w 0x3ec078878b8f16 0x22a43cc479781ee 0x1e5e3cb87c11076 0x1ecc454c59f057d) (w 0x24b24b8c1810306 0xd32496c27f0b1e 0x1984385497391e6 0x25d637d870a8cc3)))))) (q (q (q (q (q (w 0xa5c4bbc6610b81 0x94c49b829692f3 0xc941a64937831e 0x197c306867f12f7) (w 0x17024bec2750526 0x16a42df497f8b52 0x222c47982a89303 0xc9415542a98646)) (q (w 0x261630986691307 0x25ce19289730555 0xd34462c8c50e0d 0x197c3848646930f) (w 0x63c129829103ae 0x192437d86809313 0x23f44c2867c9317 0xea434c86da930b))) (q (q (w 0x19b24c6c53d0db7 0x263e38c866d8df6 0x194c4c8c6f30c01 0xc440ff49938006) (w 0x192637d8648932b 0x1a6a4cac3051329 0x26461d480031322 0x12a24cbc2750521)) (q (w 0x9fc15049998ab6 0x23fe30988fe9337 0xaaa4cec5630555 0x63c255499f84ea) (w 0x182630586089343 0xa7c19e821103fd 0x182e13f82a50542 0xa7c06480c1002d)))) (q (q (q (w 0xbcc3a6874304fe 0x244a4d1c2db05da 0x169c2f149138182 0x269e0c781d6934b) (w 0x16f24d4c0c91259 0xc944cf49ab8b52 0x205c283881e935b 0x2346468834c935f)) (q (w 0x23142df49b18526 0x26d617683531367 0x16fa4dbc50f0b7d 0x184431649b98a96) (w 0x94c28389b48c5b 0x26ee056876e936b 0x180630186010005 0x8ae117822b06b9))) (q (q (w 0x16f2301c0d30561 0x9fc14e49bd8792 0x1936308864c937f 0xaac4e0c6110ce5) (w 0x271618d85e09387 0x7aa4e3c6110ccd 0x6944df49939326 0x194e32981ea9393)) (q (w 0xea24e5c55b094d 0xc040ff469b8d36 0x171e46285c68603 0x269a373c6e90dcd) (w 0x1b0432349cd84a6 0x155430886ea939f 0xd414f46118d0a 0x846108829e93a3))))) (q (q (q (q (w 0x26ea4e9c0b30529 0x157c47249bb8166 0x19a4389898311cb 0x36c15846138c26) (w 0x17f42fd80028cd3 0x17f619986688bf7 0x1624483818f10d9 0x2756374864a8e27)) (q (w 0x275e0bb817b13a5 0x2766306870712fd 0x27764bd89db8cfe 0xb62313c6fb0c4d) (w 0xc8c15849df850a 0x1ab647486ac93c3 0x1702474c275055d 0x279614989e38abe))) (q (q (w 0x1836306865f0e0e 0x170a32fc2730579 0x1c1e28285c38b52 0x1c3e387866513c9) (w 0xa424f3c7150c89 0x141c2de48d191a2 0x143c17b85be93d3 0xea434c86b893d7)) (q (w 0x1ae612b834e8d33 0x1dca4f6c25106a5 0x1ba438649ef85f2 0x27342af864b0b7e) (w 0x192e28382ed1312 0x153a180c3070601 0x1ffa4c4c5df1206 0xac24f8c74d088a)))) (q (q (q (w 0xd4a4f9c35111e6 0xcac2f149f585e6 0x3d415e49f78906 0x27ee2b184a893f3) (w 0x199c36189fd852a 0x1c4438586870df6 0x158c21282948ccf 0x1afc2de84a9095a)) (q (w 0x141c0c787050cba 0x258e4b1854e93ff 0x15dc2e984b30539 0x12ce2c585a50ae6) (w 0x177a500c0970195 0x10241d24a038a5e 0x48c0928634940b 0xe9420384f2940f))) (q (q (w 0x282e37d87189413 0x28360f681f10681 0x162c507c5f71215 0x284e4ba86c29423) (w 0xc6250ac48b0871 0x27444df4a1782d2 0x122421c49d184fe 0x106421f4a19882e)) (q (w 0x28762cf81031437 0x16f250fc103109d 0x220c1804a218ab6 0x13944154a238616) (w 0x16fc47886ca944b 0x23c624f8507097e 0x7c414081ab0539 0x14c02a82be944f))))))) (q (q (q (q (q (q (w 0x25c01a884e9453 0x28ae13f829f137e 0x28b629c853b0c69 0x12f2517c46512fd) (w 0x1b92482c54f120a 0x1b96367854f0df6 0xaf4518c22f0399 0x12fa519c58312ae)) (q (w 0x28c2372c5070dca 0x10fc15f82bd1452 0x5940674a3181fa 0x16a429788f0946b) (w 0x127c29786e4946f 0x28e6241830e8dcb 0x1abc15985650861 0x157c15946af8cde))) (q (q (w 0x1ba438c866f0bce 0x28ee36786d10df6 0x28ec25f849f1449 0x120c27588330a5e) (w 0x153a512c33301ce 0x14bc25e4a3d911a 0x2906297854e947f 0x1aba521c55b0979)) (q (w 0x1abe19980e70906 0x1a1c2b186730565 0x28e451d871d097e 0xace19980e70906) (w 0x1b0a339ca3b097d 0x284c25446c38df6 0x28e6289818b0b8a 0x4ea522c4eb10f5)))) (q (q (q (w 0x14142e94a47824a 0x282e50586ce9493 0x28e2368c6e90da1 0x3f44b84a3985f6) (w 0x1b2a518ca311497 0x21450346cb93ce 0x279e28385be810b 0x132621f84c9057d)) (q (w 0x34c15f4a4d81fa 0x1ba43624a4f835e 0x1ba62be829e8d8b 0x1be20e4c1c90575) (w 0x11d406546f992ea 0x1400685f10baa 0x294619b81fe92eb 0xae015802d0535))) (q (q (w 0xa82529c52f097d 0xa2b6c56d0b02 0x1fc50345818c12 0xafa304c13b027a) (w 0x14bc1594a078396 0x207c07387a28567 0x295e167834094ab 0x1702453c32b114d)) (q (w 0x7dc18b4a5988ca 0x16440d382a094b7 0x297e11982ba94bb 0x9fc152822f057d) (w 0x22d629788b494c3 0x15cc2db8a6103fd 0x299624f84be94c7 0xa92533c59d0391))))) (q (q (q (q (w 0x298452b4a698b3a 0x8441504a6b854a 0x1c00281108423 0x85423885288223) (w 0x15cc2e985d50966 0x162c2d28577053a 0x120c19588b494db 0x6bc18d82b894df)) (q (w 0x94c128873c94e3 0xbcc23288a694e7 0x1a163438684914f 0x29d638e834f869e) (w 0xa7c530860b14d5 0x9543b04a7784fe 0x17dc4884a798e3e 0x221a53ec58b14f7))) (q (q (w 0x32a53fc74104aa 0xaea540c00d000a 0x282c2f24a8380a2 0x1b3e37d86ce950b) (w 0x7fa37dc2a71495 0xc62525c30d0606 0x20ca543c1ed03ee 0x18f2544c72f04aa)) (q (w 0x16a44fb463d8d0e 0x208c17987709517 0x21dc179877c951b 0x2a463428350951f) (w 0x23b6545832b11d9 0x2a4e2e885790969 0x2a563ce80e71031 0x5fc01982130355)))) (q (q (q (w 0x16e628185b88427 0x150a2a3c4ff0a8d 0xdbc250454389fe 0xe061b483808943) (w 0x15120e6c1810399 0x13f4294454589fe 0x14ae27e852a8a53 0x6a20d5c17f0355)) (q (w 0x5fc0d641a982fe 0x2a5e2c589be835b 0x1c4a54cc5990549 0x162c4cd47138b0e) (w 0x146627a85189337 0x145228bc4f50a2d 0x5e40df451589ea 0x7060bc81c0837f))) (q (q (w 0xe221bbc36106ed 0xd8c1c5438986c6 0x65e0bb81968717 0x66229ec4f70a79) (w 0x16644fc419982ee 0x2a4e2c68a9293f3 0x28ca513c1fb144d 0x166c5264a338aea)) (q (w 0x28b627b8a2c949b 0x268a305ca610c15 0xa9c51849a38eaa 0x225e0bb88969463) (w 0xa303c6070005 0x181400145ff8bfe 0x181630d80948007 0x7aa04ac61d0129)))))) (q (q (q (q (q (w 0x19440f5461b8c9e 0x7ae32a81ea8c3b 0xea2166c6750599 0x1a741d4464f8d2e) (w 0x195634f83a88ca3 0x11421d4c6a10751 0x1bbc2b344518d6a 0x159e37885668ceb)) (q (w 0x181231cc7150c71 0x1c2404a46058e2a 0xb3638482cc812b 0x19d2228c70908a1) (w 0x1af431546758e12 0x18ee35e863a8c57 0x1a3231bc6870c6d 0x1c0430d46878e02))) (q (q (w 0x193e380864e8c37 0x18722ffc7030bfd 0x1bcc321461d8e06 0x1a2e379868a8c87) (w 0xa346c6f30d21 0x1b740f540038dba 0x194636e865083d7 0x18ba30bc6bb0c2d)) (q (w 0x1aec349462f8d76 0x1a4e35d86b28d23 0x1952303c6bb0c0d 0x19ec30c46558d76) (w 0xece1d980168c33 0x5a1b6c36d002d 0x1ee400b436986d2 0x1a5e42380168cf7)))) (q (q (q (w 0x5a1afc35f002d 0xdbc00b436b86d6 0xeb61d6801686df 0x5a1dcc3b9002d) (w 0x20fc00b469d8fca 0x1a8641380168d3f 0x5a359c853002d 0x20ec00b46b59096)) (q (w 0x1af640980168d77 0x5a36ec843002d 0x1ff400b46ef8eaa 0x1bce39980168de3) (w 0xef200bc777002d 0x1ef41de4015802a 0x2e00583bc8e03 0x1c02008c0110779))) (q (q (w 0x61425043bd8f9e 0x19ee0ba867a8943 0xd7a34bc7cd0d2d 0x6141b7435f8f76) (w 0xdbe2c589d0830b 0x1a7a34ec7ab0d39 0x1edc350469f8f8a 0x1ace3ed86b28d43)) (q (w 0x1aea35ac7d30d69 0x1ecc35e46bb8f82 0x1b763e486dc8d7b 0x1bc2377c7490ddd) (w 0x1c9c37946f18f5e 0x5e3b580168de7 0x28c2380c7491345 0x63c4fe47038b3e))))) (q (q (q (q (w 0x1c564a583528e13 0xa42393c18f0959 0x2532399c18f1246 0xbb43c347558656) (w 0x9dc4c9477785d6 0xa4c0c687b384f2 0xb40d547b9852e 0x1cca3dec2a10422)) (q (w 0x213a399c9290d82 0x21fc0058011002a 0x19fc36084a88f9f 0x141c4da83530ab6) (w 0x183433f47e5831e 0xbac23283530c1b 0x3bc42747fd8172 0x27ec148481381f2))) (q (q (w 0x1c4438589c70d86 0x209e0c785070b7e 0x20ee19180e70559 0x20fe38e89c10559) (w 0x210e29482170ba9 0x9d42d1891d0525 0x212e4a4834c908f 0x168a429c2eb0e29)) (q (w 0x2476195884b9096 0x13d410283c90c69 0x200a491c4a90956 0x25324d1c8090a5e) (w 0x252c44549b584ae 0x9fc0cf82a09297 0xbcc3b749d18b1e 0x7141b649fd85da)))) (q (q (q (w 0x210c2e84a3192ae 0x2a6e1fd849c9087 0x181613c81210c09 0x21c0a7808502a1) (w 0x1b14254408582a2 0xa4454ec55b0cc6 0x2a7e283818f104e 0x1f9612982ed0fc9)) (q (w 0x209e413855f153d 0x169c265852d0bc1 0x9cc15645798af2 0x2a8601a829c953f) (w 0x12a2513ca270502 0x288636088951442 0x264620a84131321 0x2a8e1ea82150a51))) (q (q (w 0x15dc2e985d5053a 0x6e44c94aa58ae6 0x8540d54aa78366 0x15f414e829f006a) (w 0x75a554c5d70baa 0x289c14f4aab835e 0x35c30042818502 0x14bc0db84be944f)) (q (w 0x15ec21f4aad893e 0x2ac60db8a64955f 0x226e19980db1135 0x153a559c25306a5) (w 0x75a55ac4f509ee 0x27a55bc17902ee 0x4a414184190202 0x1b5c28c41298182)))))))) (q (q (q (q (q (q (q (w 0x9f41564ab98caa 0xaf206bc0d71577 0x167c13f81090676 0x2afe41087a5157b) (w 0x19e2560c5b70ba9 0x29920f5c2ff03d6 0x11ec2f142ff8a5e 0x2b0e21e85a70cf3)) (q (w 0x127c562c1b70981 0xe3e1c783a4958f 0x123e248848f0f9d 0x21d4564c49f147d) (w 0x1a82565c3830722 0x2b360058011002a 0x178a567c55f0555 0x12a43e14ad1865e))) (q (q (w 0x289a569c17702fa 0xe443be40dd81ba 0x2b5606d82ac944f 0x129a56bc10711c5) (w 0x20f44288ad98a0e 0x220256dc36106ce 0x2b7627a84fb0b7e 0xbf256fc5a913cd)) (q (w 0x16b42e042fd8cee 0x26aa570c2e70cef 0x41c4274ae38a0e 0x42c50f4ae58202) (w 0x88411185e0943f 0x2ba6084843e95cf 0x13d432786d50a2d 0x96430d865a8c9f)))) (q (q (q (w 0x196e19682aa84b3 0x196a575c2050a2d 0x9fc14f465b84f6 0x2bbe27c84a895db) (w 0x60427f82331329 0x2bc62b184c08467 0x2bce08581030d65 0x19da57ac2210555)) (q (w 0x114260467785c2 0x88c10f8a6495ef 0x2bee36286fc95f3 0x2bb62c7830b15d9) (w 0x129a57bc04315ed 0xc2c4df4afd893e 0x15f42ea4aff8b1e 0x163c1858b018546))) (q (q (w 0x13ec27b85de9607 0x2c1e2d885e2960b 0x163c5804b09863e 0x2bbe27a8aee9603) (w 0x2c2e28982030b7d 0x16fa586c31f0699 0xe41b449cb9396 0x2c4628f81aa961f)) (q (w 0x1a7a589c02303b1 0x2c5600580150022 0x2c5e0c8805d03b9 0x76a58cc59f0549) (w 0x2c763148b1b93aa 0x288e18587db1445 0x10ea587c17f161d 0x4241614b1f81a6))))) (q (q (q (q (w 0x2c8e23d843a9643 0x2c8a566c8311599 0x2c9e0698b258706 0x1782193c32706a1) (w 0x1b4437e4b298b62 0x14fc1ca83ee9657 0x226248808907fa 0x14521fec01506d5)) (q (w 0x14f2248c6550dae 0x1a3434d46d78dbe 0x2c361708b0c8dbf 0x2cb611d82470cad) (w 0x5400580110d75 0xce41ae4b2f90b6 0xd444c581da9663 0x2cd64e082b09667))) (q (q (w 0x167c1c9810b087d 0x2ce6342834c966f 0x1e9259dc8c90699 0x123c21d4b3d8212) (w 0x2394156448f95ca 0x129a472c8931142 0x14441e085bd1426 0x2ac41f284c08783)) (q (w 0x10ea572c1b7093e 0x2d060698b3f8706 0xa062dc82d50501 0x174a16ac98712fd) (w 0xdbc0d549878b6e 0x174a5a1c58b137e 0x2d160ff89950a3e 0x2a645358a0d1685)))) (q (q (q (w 0x2d1e4e086d29687 0x26cc1a64b498556 0x23fe47f86449367 0x2d2e132825f03fd) (w 0x2d360c1817f0539 0xff61c6839307f9 0x19f45a7c8930559 0x143c2e3835296a3)) (q (w 0x23141a945c785e2 0x2d561c8843a96a7 0x1282472c32511c9 0x2a8414f44a18a02) (w 0x180e301843a8a03 0x1ac1bd84030749 0x25ae2d4896a8807 0x153a229c4530b71))) (q (q (w 0x1b9c2548a6503a2 0xe4c085843a8b73 0x2d5e20c836c9543 0x7225acc3810749) (w 0x1b3c34041c9867e 0x1404588829c96b7 0x2c462b985770ba6 0xc9a5aec5ed0b49)) (q (w 0x2be41a842418482 0x36c19182ac864f 0x2d86023838896bf 0x2d8e1f083dd0979) (w 0xaea126c24d06a5 0x36c4f04b658386 0x2d9e29684be93c3 0x1c5a5b4c2ed0b7d)))))) (q (q (q (q (q (w 0x16a44c44b6b8cea 0x17ac46e49898a5e 0x141c2d4896296db 0x250e24a894292c7) (w 0x2db25b7c5ef0ba1 0x146c2e84b718b32 0x2dd6264870296e7 0x237a503c59d140d)) (q (w 0x12c08e4b7781ee 0x3f421e4b79857e 0x2d762c38b5c96f7 0x17a62c385e90b49) (w 0x2df607e8957087d 0x4724aec56f12b9 0x2a925bfc0c70056 0x1a241bb4b119622))) (q (q (w 0x8440d546898bf6 0xcfc4fc4b818542 0x297e11a8a5e9707 0x9fc2cc8a831531) (w 0x2e1602881cc9507 0x153256cc49f15b1 0x14bc50189039206 0x4e609c814e970f)) (q (w 0x16a423282f91149 0x2e2650585e0914b 0x2d0a5c5c0c914b9 0x28a4085843b091a) (w 0x12a25a1c59904fe 0x5ec1554b8d893e 0x2cc45284b8f82f2 0xc941564a5186ba)))) (q (q (q (w 0xc8c17982d49723 0x5943ba4b9388ca 0x2e5e1918350972b 0x1c141a589b90bc1) (w 0x19d4376867f0e2e 0xd9c1b2827505da 0x129a4dcc3250b52 0x17bc4634b9995f6)) (q (w 0x2e665cc85a29737 0x212a5cec36706c2 0x2e8616d8b9f864a 0xb525d1c5071739) (w 0x1d4a5d2c2f308ca 0xbcc4bf4ba78892 0x2eae5ce883c9753 0xd7a5d6c4431071))) (q (q (w 0x1bda5d7c0150016 0x1bb24ecc5a313b2 0x110441c4bb18b52 0x2e41494bb38886) (w 0x2ede2cd843e976b 0x235a5dcc0790239 0x9d45a748d78b36 0x148c2ec4b4f8c46)) (q (w 0x2ef626d88409777 0x2efe1b383611341 0x2592099c1590265 0x271c36449658bd6) (w 0x2f0e13a8ad49783 0x17b45e2c5871215 0x2f2622c8426978f 0x237a5e5c64703b9))))) (q (q (q (q (w 0x1c444bf4bcd8b2e 0x2d465a8834c979f 0xa7a5e8c25106a1 0x282c25e4bd38b16) (w 0xd8c297889917ab 0x2f545014bd786ce 0x16a41b383630a5e 0x2f6e275884897b3)) (q (w 0x1b225eec1610f29 0x16925efcadb1522 0xccc5e14be18bee 0x10e4029843c97c7) (w 0xe5e1cb843a80a7 0x15325f2c59716d9 0x2f7a446c4a7111a 0x133c26e87e304a6))) (q (q (w 0x2f662418bd897bf 0x2f9e36989c11305 0x14bc5eb84c50abe 0xc940db836706c6) (w 0x2fa613a8292898b 0x2dca5f5c2eb0525 0x148c5d54b738b1a 0x168c59584bc9757)) (q (w 0x15ec0294bed8a5e 0x14145d54bef8ae6 0x2fc60ae87949757 0xe925f9c48d15ad) (w 0x168a5fac3ff06f2 0x2fe64a98bf78dea 0x1cc45fdc2510ea9 0x5bc0b68795104a)))) (q (q (q (w 0x27a5fec7e302ba 0x3c405f82830832 0x11044a7801097ff 0x2ebe0088bae929f) (w 0x2eba4c3c51b130d 0x2ff45d34baf908a 0x300617989d897fb 0xe5a5fec4ef17f9)) (q (w 0x300e245839781f6 0x253a602c3ff0749 0x19c07d839317ea 0x256e244895a97eb) (w 0x253a603c4990ba1 0x19c07d8393180a 0x211406380bf06be 0x1cc419189b4929f))) (q (q (w 0x5bc0b68795104a 0x2ff4424881102ba 0x17c448b4ba7974e 0x12242458bae922f) (w 0x301627787e297fb 0x124a604c06f0749 0xbc44db449382ba 0xbcc23289dc936f)) (q (w 0x2e9c2d2884c9817 0x254c1b18ac8981b 0x30342c48bbd107a 0x2102606cba7109a) (w 0xd8c6068595147e 0x254c5d3884d06ce 0x303e13a8b90981b 0x30462c3858915b5))))))) (q (q (q (q (q (q (w 0x6dc41286af17b9 0x1f8a262c363098a 0x242c41c84c509e2 0x304429784bd0da2) (w 0x2134408836706c6 0x2ef460686bf174e 0x21345ed8ba7109a 0x2f5c42444c5974e)) (q (w 0x2122357c8510b52 0xc94357884117be 0x20442f985f7104a 0x2e9c42684c50bd6) (w 0x1abe2768848898b 0xa42408c2530aa5 0x106446b4ba785da 0x2f5e03c87bc977b))) (q (q (w 0xd325edc4170879 0x3e45bc4bdd85d6 0x2f665ec879496f3 0x21041b3836317d9) (w 0x213426884e31092 0x17bc4844bdf89ca 0x15c42788b749213 0x131407e85990ade)) (q (w 0x1dd40628a7696eb 0x279c17682f30ff6 0x16a456d86c50e1a 0x17cc2fb8849104a) (w 0x1eec07e8b750b4a 0x16645ef883d108a 0x13145bacb7110a2 0x22845458bf097db)))) (q (q (q (w 0x21244128adb0d7e 0x2f7c2d285f30bee 0x13145b888510b32 0x2e525f6cbed1072) (w 0xd841b2842708ca 0xd962628b7110a2 0x2efc56d86af0fc5 0x2e45ca46af907a)) (q (w 0x1abc36386ab06ca 0x1fec5ef84c516e2 0xaf21b2cbed0b16 0x301442446af8b06) (w 0x1dd44298ba304a2 0x5b40b288250e62 0x20f41b2884d02de 0xf3c24e46c797be))) (q (q (w 0x1cc62b7857b0ba2 0x2b2442081c712ad 0xb6c39989530fc6 0x168c2ec86f70dea) (w 0x1cc42f788491756 0x20f4262836106c6 0x21442b7857b17be 0x1cc61b2884d0d8e)) (q (w 0x1cc456dcbb3175d 0x131407e8365109a 0x2b6a398c433082e 0x21441b2884d08e2) (w 0x105c26280fd0d8e 0x129c2828c0695b7 0xd842d186f70d82 0x20f41b2884d06ce))))) (q (q (q (q (w 0x15ec363885117be 0x2b6c398843b0ade 0x2472363c4c501fa 0x20943ba873185d6) (w 0xd94426816f02ca 0x167c3638b770f2a 0xd944268bad098a 0x20960e382be8d8f)) (q (w 0x20e407e894f1771 0x1fec1b2884d0886 0x235a56dc4c50d8e 0x4740e687bd0ade) (w 0x253c5bc82bf14c2 0x110c41c859f01fa 0x9fc1b2884d17be 0x2b6c26286c70ff6))) (q (q (w 0x2c3c1ce8a1c86cb 0x3f42cf8b79023a 0x6ac0b78a0c8d8f 0x2c3c5fa8bf3038a) (w 0x211401c86c7017e 0x167c15f82a506ca 0x1b1e26280fd04fe 0x15bc0b78a6b0539)) (q (w 0x167c13f8b3717e6 0xdc08e484581fa 0xe7408e402f805e 0xd7c50e80bf073b) (w 0x3f43638845005e 0xd9426284431072 0xd7c1ce8a1c8d8f 0x13141b280fd005e)))) (q (q (q (w 0x126416785d6873b 0x2294428816f0682 0xf4c1ce80bd0eea 0x8bc23d8bfd07a2) (w 0xafc21e8b770636 0xd7c1438419057a 0xbc2cf86c70ff6 0xd7e1b284c501fa)) (q (w 0x131407e802f1469 0x2df21b2c00d06ca 0x12e2cf804b009a 0xd7c02583650239) (w 0x2eb436384c501fa 0x12c5ba884c8097 0x5745ec435f898a 0x2dc442884db1082))) (q (q (w 0xd7c41c84eb1092 0x12e262804b109a 0x28fa1afcbd70239 0x7021b2c36706c6) (w 0xd9442441c18c86 0x10f41cc8b5686cf 0x98a1cec59b0876 0xdc1c0425b84b6)) (q (w 0xcb4198863484c7 0x1dd62c5890a8d8f 0x2c00880150ddd 0x105c4ad48458ebe) (w 0xffc00848a588d6 0xa40f4494f87ee 0x1ecc149495b8066 0x28d607e843a8f67)))))) (q (q (q (q (q (w 0x28fe0bb817b174d 0x1eb2535c9ad0f69 0xbac18d87b11532 0x27041a983511306) (w 0x2b6e0bd81790d0a 0x94c39280730f51 0x133c3e3407384ae 0x1c744f388990f86)) (q (w 0xbcc56d832b0e22 0x5940ae87690f12 0x1f642d4811d00e6 0x1ed42f985eb0fa2) (w 0x1ec2039c0a10bee 0x2ada56dc7bf01fa 0x262e12983511316 0x95c15488ed15b5))) (q (q (w 0x1f443b4872505e6 0x5e42f9816502da 0x34c2fb87b502f6 0x17ac3ec815d0f12) (w 0x16645ae407380e6 0x2b6e29787c68553 0x16642c585eb0b49 0x42c22287be96af)) (q (w 0x2dd604b80c90cf6 0x1f443e18a370f8d 0x2e562f984e509b6 0x2dd43b482f30b4a) (w 0x1f642cc858b02f2 0x5e45ca4b7596ae 0x2e5616d85990b4a 0x162c13f8b75053e)))) (q (q (q (w 0x1f625bacb570fb2 0x2e562c58b57172a 0x2dd65ba8a7d0f69 0x1ea4275898b0fa1) (w 0xa7415f831b03be 0x16642c5827f172a 0x1ed24c5cb751532 0x162c488898b0bee)) (q (w 0x2dd628384a89317 0x17843c4831b13f1 0x12fc368871b1516 0x16a40be81790a5e) (w 0x2adc4e78ad293f3 0x1ea43e182530a0e 0x2a624e7c4dd099e 0x1b4407e871b138a))) (q (q (w 0x14bc4fc84bf0f7e 0x17cc3e889cf0f8e 0x5e453e85a50f6a 0x16642c5827f02fa) (w 0x1f642d4898b0e8e 0x13ac3e8498b96ae 0x27e607e843e938b 0x1f445018a0b0981)) (q (w 0x10fc277847b0706 0x5f40bc8703087a 0x1c0e3e3859f01fa 0x1c5c2608b250bc5) (w 0x1c0c20786750d9a 0x5f40bd81790f8e 0x31c1af467581fa 0x13442b784190cf6))))) (q (q (q (q (w 0xc6c33a8a4d0396 0x3f42cf82a5057e 0x110c3df467584fe 0x262c3ea86750e07) (w 0x294c3e346758b52 0x138c26887d1149b 0x1bd44a9817d02f2 0x2e5622487d496af)) (q (w 0x19d64c586750e8e 0x2ada487c10b121d 0x78c5284ba384aa 0xc2c3e581750336) (w 0x19d43ec8aff0be2 0x17c0b7874683c7 0x1c940bb817903b2 0x1bf42d14a5182e2))) (q (q (w 0x1ea45288ba793aa 0x78e4c587d503c6 0x14143e38b670ab1 0x2d5c3e184a909ae) (w 0x1b040be817702f2 0x103437a89530dee 0x2adc11c82510e4a 0x17bc2d186ff0c9a)) (q (w 0x19d43ec898b0faa 0x1f52528c1e30f6a 0x1d1a5abc98b0b46 0x1bf45ab4b678892) (w 0x1f441298ab713aa 0x29460f187b514a2 0x12fa5abc98b1729 0x14bc595c5a31656)))) (q (q (q (w 0x1f440be81790f8e 0x27425d5c98b0faa 0x16745d549d1818e 0x71407c84ef057e) (w 0x274413f80bf0cf6 0x29443d48b570e8e 0x1e2233dc6750fb2 0x2eac2ce81c9123a)) (q (w 0xa7c16d899509de 0x5d452887a90cf6 0x262c3ea827f0f96 0x1ed433a87d90b1e) (w 0x110c3ea417583c6 0x5ec0bc88f48393 0x1e2419187a904a2 0x78e3da81750f62))) (q (q (w 0xd4412b84ef0fa1 0x5e44c188930cfa 0x17ac485467582f6 0x19d40f1467b8faa) (w 0x5b43c487250646 0x1ec40b787b502ba 0x94c55b41e382ea 0x5ec0bc89828ceb)) (q (w 0x23d64498bf68f13 0x1ec40b787b50f12 0x23d44c1478982ea 0x163c3c4867a9317) (w 0x12fc29789c48cf7 0x1ed23c4c17d02f2 0x13ac536830b1306 0x1f1c3c486d31382))))))))) (q (q (q (q (q (q (q (q (w 0x5e42f58b6d0b2a 0x5d43d887cb02f6 0x1f5433d87028f13 0x1f5233dcb670f12) (w 0x12fa33dc67b0f12 0x273c3e84703950a 0x263c2f0478989aa 0x16a44c187cb864a)) (q (w 0x5d43d8817b02f2 0x1f420bac67b0fb2 0x242c2f9878915b6 0x162c33d87d902ea) (w 0x1e2623d8a0282eb 0x162c0ba8a0f0f69 0x5ec20886ec82eb 0x1afc25449cf82fa))) (q (q (w 0x5f40bb8507139e 0x1f6427287c30b52 0x27140ba87bf0cf6 0x5f40bc8a5282eb) (w 0x27160b787b48cf7 0x273e2d18afb15a5 0x5d43ea81e316cd 0x1f0c2838ad282eb)) (q (w 0x1bd44a9867a83c7 0x28fc3d64a518b46 0x19ec3e34a5382ea 0x192c4e2467b8b2a) (w 0x139427887c30f52 0x1eb427587d102f2 0x275a325c1c902ea 0x2ec40ba87ad0cba)))) (q (q (q (w 0x1d1c208817d02f6 0xb6c4a2464b8c96 0x8e416d835c928b 0x2e3c55b82910636) (w 0x5ec4e0864d138e 0x27160ba87ad02ee 0x275c14a80730e8d 0x5d43d6817702f6)) (q (w 0x27044e28a6a80e7 0x1f443d4867b0da6 0x5e42d284eb09e2 0x2dc43d881750f5a) (w 0x72433dc5870bd6 0xd320e4c64b0fb2 0x242c3df464b8656 0x275c3d647b18392))) (q (q (w 0x133c52649c582ea 0x198c4a986c503c6 0x1f440be81790cba 0x19d43e849d789d6) (w 0x19d633189d509d6 0x19d633a84f10f51 0x16242c381e30fb1 0x198c36284eb0fa2)) (q (w 0x275c3ec47b18f62 0x19d43da87b10bda 0x1f62039c0730ceb 0x5d43d6867b147e) (w 0x5ac392467b8cea 0x193427887a91746 0x16243ec81e30d92 0x1efc2cb890b16ba))))) (q (q (q (q (w 0x1cc27587d10392 0x1d1a039c67b0f6a 0x1ce33a8073138a 0xa5405c81650ed1) (w 0x5d43d6817702f6 0x78e0788bbc82d7 0x19d60398a510fa9 0x16403c81d90f51)) (q (w 0x10f233dc17702f2 0x273c3ea46af8d5e 0x1cc5ca476980e6 0x1c941b88a048f63) (w 0x1ea43e18ba30956 0x137c26883910cf6 0x7243df817d02ee 0x19ee33189d50d8a))) (q (q (w 0x1eb40bb817b052a 0x1c963d8874702ea 0x5ae3e8867b02d5 0x1c940b580b30e8d) (w 0x5ae3e881750f5a 0x5ac3e386750fa1 0xf94343838882d7 0x2bac26084bf0daa)) (q (w 0x1f1c0eb84ab0792 0x135c3d487c30ed2 0x1b044a984ef09c6 0x1bfc37b86f50c9a) (w 0x5dc00081790b46 0x1cc3ea81c902fa 0x1bb2000c16b0a92 0x5ec2d4897f0836)))) (q (q (q (w 0x5d43d682ed02fa 0x294c4e387110cba 0x5bc5b340018002 0x43da80730faa) (w 0x1ce5058a028003 0x98a025c04b0ea5 0x16344c3416b87a2 0x5de2c7891682eb)) (q (w 0x18120bcc59f121d 0x167c5be417b814a 0x7262b48aa482fb 0xf02131c4f51571) (w 0x15a458843c18786 0x18162c78aa88837 0x13222bcc5730af1 0x163c5a244c98b3a))) (q (q (w 0x171e12785c68ceb 0x34233dca7d1685 0x1cfa066c0cd000e 0x286a03bc7f300ee) (w 0x25c451840d1812e 0x1c9650e859f087e 0x26823a3c19b15fd 0x2bdc4c94753893e)) (q (w 0xa4411082c70122 0x267c15781d7052a 0x9d44e0864d138e 0xa42110c001036e) (w 0x271c11081d70406 0x8860db82750c9a 0x2be411488ff03ad 0x181a3b4cab1036e)))))) (q (q (q (q (q (w 0xabc0128af70122 0x1b0444982950956 0x9d432386451252 0x63c24f82a7098a) (w 0x882012c001036e 0x131413a89c711b6 0x10542b34221854e 0x152c57586070b56)) (q (w 0x12a4491801d0792 0xfc11086c90956 0x1b5401281d903ae 0xa9c26286570c36) (w 0x127c0db84c115ca 0x13dc0c782750ed2 0x159a012c0011562 0xf2432785ad1322))) (q (q (w 0x104c2b3464f8002 0x814012864f0b66 0x1b2425584a90a96 0x2b9415384c50442) (w 0xfc0eb8ab109ee 0x127c0db84c103b2 0x6e402d81d88443 0x16ce00086888acf)) (q (w 0x6ac0a280070265 0x11bc49241338426 0x12842c241458b6a 0x11be1e985d68427) (w 0x193e14a8bc10955 0x1a2616382c90555 0x1e6a3b4c99d097d 0x219c58a47a98906)))) (q (q (q (w 0x147c18885d68f5b 0xf601e81be8f63 0x1ed60068005019d 0x279a3dfc509094d) (w 0x5437947c39332 0x1f1e39d80110016 0x154a3e8c4750bb1 0x1c223eac21f044e)) (q (w 0x109439347d98d82 0x271c3608a210e12 0x141c2d186ff0dee 0x10c0754727831e) (w 0x10ea46dc2ad0556 0x10ea47fc05100aa 0x168a026c049009a 0x142c31a48bf917e))) (q (q (w 0x425584a90792 0x166c1c88a18921f 0xccc07382b0922f 0x140318b589247) (w 0x16bc23e85de80c7 0xe2e34a838a924b 0x423e84810c69 0xd3e1a787108d2b)) (q (w 0x17422edc2770bb5 0x18224b8c8430a4a 0x451646098002 0x1ee600087b8930f) (w 0x17ea4c8c001154d 0x400145fb8002 0x17fe00085fe8007 0x18022c0c0010b01))))) (q (q (q (q (w 0x430346018002 0x195e00086568c0f 0x1962042c0010109 0x432946598002) (w 0x186e000861a8ca7 0x18d230ec0010c39 0x459646358002 0x96600082589327)) (q (w 0x3720f5c00103d5 0x436340dd8002 0x600087b28d8f 0x1ece29a853910e5) (w 0x26c24ccc6070cad 0x63c3f3499d8166 0x6bc17f49a190aa 0x271659c871c85ff))) (q (q (w 0x190230ac5fb0c29 0x6fa0ccc1990c0e 0xea20dfc6530c86 0x158c25f46418b02) (w 0x10f24e7c953055e 0x275e20c859f0206 0xa52237c3d108dd 0x144431a4a05831e)) (q (w 0x259e2be89669437 0x160c2ba80fd0579 0xa4c01181989443 0xf7c2a641998522) (w 0x228429a85df145b 0x28fe37e86e70dea 0x29360f681f70629 0x279229ec2230a79)))) (q (q (q (w 0x225449484650172 0x29460638a5c93cb 0xab4529c8f31115 0xbac5da4a5d8646) (w 0x20962ce882494d7 0x13f4281858f0ba5 0x9d447a82ac94db 0x2a16221887e91eb)) (q (w 0x267a552c5870ba5 0x6dc3344aa7836e 0x2aa62d488988cd3 0x9fc2c24ab79142) (w 0x2b4e29789629573 0x2a9627e85031549 0x1784160847f130d 0x2bae5d381dc95b7))) (q (q (w 0x6bc0db82bb1039 0x2bee59f84c295f3 0x7e40f9817104dd 0x18d2588c86709c6) (w 0x73415d4b158a1e 0x2ce60db81da965b 0x17c39d826909e5 0x2c4425187ef096e)) (q (w 0x167c13f8af884d3 0x2cfc59c881c967f 0x7740ed818f100e 0x9a62d082689673) (w 0x9a45a1c16f0ebd 0x9a45d38b3884d3 0x2cbc3f783590472 0x2c441d883b70776))))))) (q (q (q (q (q (q (w 0x2ce65d381d684d3 0xa44196820b0049 0x224c4948275154e 0x1b04254864512a6) (w 0x2d1624f818f0c8e 0x1e025abc5ed1549 0x2d5c44182f902d2 0x2e1415e4b5785b6)) (q (w 0xa441398b598576 0x24a45a2881d16ae 0x12dc1ac81f90c8e 0xedc1dd8b2f0b2e) (w 0x63c134887f0762 0x283a5abcb110fde 0x2d5c0eb8af90ae2 0x2c441ac8239031e))) (q (q (w 0xeec59785970fde 0x9a443f83b1076e 0x6dc59f881c95f3 0x21ec3728882967f) (w 0x242c2fac5f50bda 0xeec597858b167e 0x201a59fc3b1076e 0xd6411c8b3f15f2)) (q (w 0x9a443f8b110fde 0x2a0c13f8b2c84d3 0x288c5524af98b32 0x2912596c1f91106) (w 0x6dc2fa8b2d0dca 0xd6425b8af9103a 0x2c4411c87ef03f2 0x9a622182688beb)))) (q (q (q (w 0x2f822fac5f510fe 0x21fc2cc8b590ae2 0x12dc1ac81f904d2 0x2cb65a281d684d3) (w 0x63c134881d036e 0x2c4411c85f5100e 0x11245a142698fde 0x17d4278887e8beb)) (q (w 0x136c438426984d2 0x9a6224887f04d2 0x21121c5c5810715 0xeec1db83b104d2) (w 0x7e45118a6c84d3 0x5bc13443b79106 0x135c26f826c84d3 0xeee13481f903e6))) (q (q (w 0xaaa2fac8bf0581 0x1bd44e088a112b2 0x1f443c04a238dfe 0x201c17682eb1106) (w 0x2c4619583508fa3 0x12a259fc9570879 0x1d7a5a1c2070416 0x5943c0475f8892)) (q (w 0x2d9e08482b896af 0xa7415080c5062d 0x2df62b882ba862f 0x2cb60db818f1659) (w 0x2e1613b82791321 0x27040db8af11305 0x2bc637a89530dfe 0x1825b3cb671039))))) (q (q (q (q (w 0xbcc3c040618c2a 0x16ac22d85bc8c2b 0x9b42a48a448f03 0x13c40fc826903e6) (w 0xc945b387a0971f 0xa725b3c31b0656 0x1bfa5cac5690aee 0x20c419282391522)) (q (w 0x2e3c43f85a304d2 0x2cfe2cf8b3e9523 0x140c2b8827f0fa1 0xb6c134883109fa) (w 0xaec08483408a07 0x2d9c1a58503057e 0x7f40fc86ff0d0a 0x167c13488310472))) (q (q (w 0x21fc2d18a91103a 0x2e3c5424503971e 0x1d7a281c50310b6 0x7e40f9827102da) (w 0x138c03147d184d2 0x9ac3e883b10816 0x73402a826903e6 0x78428183bb03f2)) (q (w 0x78428140558a06 0x786299863480c7 0x152402a8a4510fd 0x18c0fc81f304da) (w 0x1b2c532405584d2 0x25540124063934e 0xbdc172818f171a 0x662012c507104e)))) (q (q (q (w 0x2a9c14982ad0122 0x26dc4f381bd04ea 0x27042d482ed135a 0x1c5c44a871d138e) (w 0xa5a048c3251552 0x2ab45224199830e 0x63c148865d12a6 0x9a613a84f10fde)) (q (w 0x21c2136c4f10fdd 0x207416d84db04d2 0xc2c4038b5d0b32 0x139443385ed154a) (w 0x254c36185b884d3 0x127c382870b0e1a 0x228418d8aa88763 0x7cc50b835c8777))) (q (q (w 0x1afa0f9c05503fa 0x63c281cb8d156e 0x7cc18d84f10fde 0x136c4388a450a0e) (w 0x17dc5f0858b100e 0x1e820f9c2691106 0x9b2159c2b302c2 0x216c52282b3036e)) (q (w 0x16642cb8871103a 0x9a444181f30b2a 0x7cc272886683e7 0x153c1a3889883e7) (w 0x2254370871b13ce 0x141c36689530da2 0x201a134c5a90a5e 0x18d2159c81d15f2)))))) (q (q (q (q (q (w 0x2ab22dcc50b0a12 0xd4c40e867d12a6 0x2a945b682db0b32 0x20c452282530bd6) (w 0xaca365c26d03e6 0x2b4c3f28aad0636 0x21c4365888304d2 0x291412981cf03f2)) (q (w 0x7ce13681f31062 0x7ca136c2db0695 0x7ce272886709b6 0x2aa2159c18f0521) (w 0xd3c4f346cb931e 0x1fbe53a8aa88fa3 0x219e24f818f16e9 0xaaa438c1870969))) (q (q (w 0x186c36a495584f6 0x6441ba84aa934f 0x7cc3af887e8957 0x285e18f8b288ebf) (w 0x29161ef85350aa5 0x29d632981b50c01 0x16f2548c2530695 0x18d2552c5ab089a)) (q (w 0x16a45014af98406 0x2dd6127834a96cf 0x15325c7c3c30aa9 0x225428685bd0786) (w 0x2e8e37e86e70dee 0x2e9e194831f0cad 0x2a125d5ca431131 0x5741a04a8583e6)))) (q (q (q (w 0x216c2cf80fd054a 0x1d7c0fe81f9150a 0x220c2f883b683f3 0xede0ae875e83fb) (w 0x21fc4da816d0e75 0x21ea42dc75f03e6 0xb6c536885b0bde 0x1a141db87a11116)) (q (w 0x207419285a30dfe 0x220c0f9887f03f2 0x192a0fcc1fd1062 0xedc3d081650c2a) (w 0x1bfc342875f1062 0x7cc43f81f90b46 0x1d520fcc75f02de 0x1e8439d81fd84ae))) (q (q (w 0x21fc3af815d02da 0x15621dbc83103e6 0xedc43d85ef080e 0x15427e84ff1106) (w 0x1d7c4f28b5680ab 0x201c2d186f705da 0x20c40f9887f03f2 0x1563af816f00aa)) (q (w 0xae40f9c1af0985 0xede128885283f3 0x280c27ec55b097d 0x8a425f44ff8a5e) (w 0x7441484229844a 0x27044e3834b133e 0xc31046158d0a 0xc94553400391b6))))) (q (q (q (q (w 0x1cee0c586568c43 0x11a23afc2f314b1 0x16fa234c6510d6e 0xd406546518a26) (w 0x77235bcaed15fe 0x17c430247a180be 0x16b42df48078616 0x207619285e08b5b)) (q (w 0x20c60c782eb052d 0x216e1748193052d 0x2992328c2f10ca1 0x31449641d183a2) (w 0x21fe17085ac90f7 0x220e1c281b30c69 0x249a0e0c1c10ca5 0x298a46dc4ff14e2))) (q (q (w 0x6040ff492d80aa 0xaf415f83370672 0x6c5894a6380aa 0x5740b6872294db) (w 0xf741f2854c94e3 0x2a160b7874e87cb 0x8f43294b1395da 0x6241748296847b)) (q (w 0x2b462d88ad096af 0x225a583c32d160d 0x225e0c782750312 0x2eb6230845b0d35) (w 0x76211ec2490479 0x194c11e821f00c2 0x26440eb804b0c02 0x4dc1a442498096)))) (q (q (q (w 0xb6c0cc8a92826f 0x66628d89090bde 0x2e3a5d7c15d0ecd 0x29142268469079a) (w 0x2ec64c884be971f 0x6242b1827904ee 0x60c0c082ba9767 0x62417a8296977b)) (q (w 0x92613b8248977f 0x20225ebc1b70985 0x38c55d4bd98bde 0x7fe02a81fe81c7) (w 0xc02305c0550c15 0x154525430180aa 0x265602a89949497 0x2a53bc05514ed))) (q (q (w 0x154008400b80aa 0x5602a80148023 0x2d2a33ac0550ce9 0x1541fe4abb80aa) (w 0x2d2e02a8bf487fb 0x253a12dc05504b5 0x196c11e405580aa 0x12c300806103aa)) (q (w 0x7560b0874480c3 0x2c378465b82de 0xc861908656929f 0x1aca17ec61b05f9) (w 0x1540058bdf802a 0x1cea5f6c3ff07ee 0x6bc532473b8c0e 0x54008894e97e3)))))))) (q (q (q (q (q (q (q (w 0x2c00a869c929f 0x2ff61e785d097eb 0x1d3a47dc56911f5 0x1e3a602c7f70166) (w 0x2f7a603c7450166 0x195a5efc00b0022 0x1db2606c2dd05d2 0x5fc1504c1185e6)) (q (w 0x2cc4044c138306 0x2e43a64c158ec2 0x1d624ddc9bb0e86 0x5945d74c178166) (w 0x247e07c891e975f 0x1dca60cc1610f21 0x30760b78c1b82ca 0x6862c881a1137d))) (q (q (w 0xcf619f833d03fd 0x1c8219fc5ab08a1 0x2fd2390c16502da 0xcdc0ff4bf58022) (w 0x209613f8824983f 0x1f6a610c25710a5 0x2462611c17f15fe 0x1ba62c7830b0dd2)) (q (w 0x178260fc339183d 0x8b40f44c258a6e 0x8241484c27932a 0x178429e834a9853) (w 0x30ae0b087508a7b 0x30b62fc85ef106d 0xd2a0fcc31b03f1 0x14dc2a74c2f95ce)))) (q (q (q (w 0x30ce0b487429863 0x30d63c280ad0ec5 0x30de1ff837b0749 0x9fc1088a6314ed) (w 0x309e14c8c269873 0x17bc44289410951 0x127c2ec85d50a0a 0xdcc04086a89283)) (q (w 0x282c26146a988c6 0x126c27781c89877 0x6840c3886b1282 0xafc613892d172a) (w 0x213c48f81c5141a 0x20945dc8875017e 0x22dc44489d11026 0x9fc241832b114e))) (q (q (w 0x5743d280790fae 0xd1422181650f0a 0x126e0b788348343 0x13c422187630342) (w 0x5943b741a1888a 0x110c0d088c0904b 0x22b44f341a1839e 0x247e0ae8762915b)) (q (w 0x2dca4a0c5410ab1 0x14bc52149d18bde 0x137c53788749487 0x1cfa5b9c88504ae) (w 0x30f612b8c2782da 0x30f426f893510e9 0xc8c24184ef110a 0x1e940b788351042))))) (q (q (q (q (w 0x110c222876302ba 0x3b435e41a18342 0x24d655b870481db 0xebc1e784930939) (w 0x124e42185d10756 0x226261ec15d0f39 0x13c40d04c3f9142 0x31065738c308343)) (q (w 0x2ca2621c2010a9d 0x2dae2d8827b16d6 0x311629981bb097d 0x153a58ac50d1629) (w 0x1d8a1f0c55507c2 0x107c3044c47888a 0x11ac238894e883f 0x30be1948c2e9893))) (q (q (w 0x1d6a618c2431861 0x3cc0764c4b9592 0x3ce5c48a6481db 0x18d2626ca2906d5) (w 0x1452627c46108b6 0x24a45354515934e 0x31462328742934f 0x19061c383850c81)) (q (w 0x153a4d3c9a70cd5 0x11c43e744a5894a 0xc741904c5388d6 0x315619589268643) (w 0x206262bc55f1131 0x254c1104c5996e2 0x193c32e837518b7 0x63c24f8b45052a)))) (q (q (q (w 0x63444b4c5d84ea 0x8845a38060912f 0x63c5968b4503b2 0x2062030c1b704ea) (w 0x139440b4c5f89b6 0x1afc3268c5a98c3 0x127c0c784a90d92 0x13ac5514c5b84ea)) (q (w 0x2f4c2be85d309ca 0x1d3418586e90536 0xc2c20d4aa38b0e 0x8ac5ac441b8bda) (w 0x2efc3dc4bd38576 0xa5c4a2870898c7 0x31960b0878c928b 0x213a633c4eb1011))) (q (q (w 0x19c4274c698396 0x1b44255822098d7 0x19ac33786c113aa 0x31b613a818f093e) (w 0x13fe4a988a109fd 0x1822637c91f0f49 0x277a040c13d0102 0x5d455d46098b6e)) (q (w 0x31ae0378c6a93bf 0xc94638cc6d154d 0x29ac4668aa698e7 0x256263ac275064a) (w 0x25cc1a68c779262 0xc7c4c34c79864a 0x207a2efc5e30bbe 0x1b8c2a74c7b9222)))))) (q (q (q (q (q (w 0x21cc6398c7a98fb 0x32060b2875a98ff 0x303251eca3d1719 0x9e41244c0d8c0e) (w 0x926322865d052a 0x249a14ac32b0f21 0x98a322caa7131e 0xf3c4214c83878a)) (q (w 0x321e1678314990b 0x29aa642cc850ba1 0x32263be8c5904ea 0x3224175832511a5) (w 0x782644c77d18b2 0x31dc4d841e18a62 0x24a44ac82928a63 0xd2c33e867f1142))) (q (q (w 0x322e469829298ef 0x2942646c275064a 0x3d40764a5184fe 0xd861b085b281db) (w 0x182a1c5c3630715 0xa9c39245b39826 0x1c9627a8b148c17 0x19022dcc4f50b71)) (q (w 0x13dc0f0464186c6 0x29de6098a7683c3 0x88258ac32d16d5 0xd8c4414221831e) (w 0x220e55a8b8e86c7 0x244a487caef121d 0x279255ac58f0626 0x31447d49e585f2)))) (q (q (q (w 0x1b445eb48fb8626 0x1c742b189c296d7 0x1c0e29789270e06 0x2aaa4e1cb710fbd) (w 0x12ac1244aab8c9a 0x63c38b88a10d82 0x120c62a4249893e 0x2f261b88bc8971f)) (q (w 0xc7c4a983631591 0xbac63188f90cba 0x24943a281590e86 0x14242858249171e) (w 0x18c51e81b90366 0x13ac3b0852f04a6 0x1d740c784db0eb6 0x12c21489f10e96))) (q (q (w 0x94c6444509888a 0x1fac4018c8110e6 0x5743c84c6389b6 0x6e41248b8f1913) (w 0x94c51e80630a16 0x31cc63f881b0a5e 0x2dc42f58587031e 0x263c5c7424989b6)) (q (w 0xc940ae878d113e 0x2dc412487df0fe2 0x1b4c2168b348493 0x6dc558889f8e06) (w 0x1fdc4d18809064a 0x13ac63182490fba 0x14245b8844509b6 0x142627287588493))))) (q (q (q (q (w 0x2daa59ac2eb1919 0x14bc322866f0856 0x1fa44008869154e 0x13ac272832518c6) (w 0x11141248b7118c2 0x254c4ea82208493 0x1d3c62e85088857 0x1d2c26d875b16e2)) (q (w 0x2dae222842913e2 0x2dc4630c16f101d 0x31fe0b7882c98c7 0x5bc3f04c8f98ba) (w 0x136c5b58c63191e 0x268c3394c638492 0x13ac07384830666 0x200c3c7849f036e))) (q (q (w 0x1fe40b087dd0fee 0x9245b884db18c6 0x13940b7882a98c7 0x9261248b6b18c6) (w 0x1b34158842f0981 0x227c5564b6b8cd6 0x1d8244fc325036e 0x1d6c631c89f09d6)) (q (w 0x17ac488874f09b6 0x111428484450b0e 0x13ac27281c8991f 0x323c3a8830b16da) (w 0x924222874b0bd6 0x1e441298a6e991f 0x161c62f815d18f6 0x2392537cb710bd6)))) (q (q (q (w 0x1e7454a867d0906 0x21cc129815d0696 0x19042604a95864a 0x4ec3688121024a) (w 0x1e8c1b982b10cde 0x57421384ab14aa 0x1e0c31886a70d82 0x127c44f8b6b10f2)) (q (w 0x29560db83250822 0x21a40ae87a90e05 0xc9454a81b714aa 0x11642ca8b7114de) (w 0x15cc2c384290926 0x124e2f584e516da 0x1e345c789311115 0x5744e187eb0fe2))) (q (q (w 0x13940e482db0926 0x23ec2ca85eb09d6 0x254c5eb41c996da 0x6dc51287928927) (w 0x20b43f0880f02ba 0x16545b884e50836 0x92464781c916da 0xf442e841c989e2)) (q (w 0xf46271886a8493 0x31ba381c20b0a9d 0x309a06fc0e701be 0x63c47c87a984a2) (w 0x138c195888b90d6 0x247c3c287a505d6 0x202c3f9876302ca 0x270e0b2878491f7))))))) (q (q (q (q (q (q (w 0x1e941958c7705d6 0x202c2168763123e 0x111447d888504a6 0x1e9247dc1c90fe6) (w 0xe3c3e74a2582ba 0x5ae235847102d6 0x22f42538539083d 0x19fc4a986310d82)) (q (w 0x1aa410e85050cfa 0xb6c4ca8b6f0692 0x5ac3d88605125a 0x5b424f873f04a2) (w 0x213c26b806710ea 0x128c1af80bf018e 0x1fcc3eb884d10fa 0x1e1420385ef0b1e))) (q (q (w 0xe3e195827f02ca 0x247c41087a507a2 0x11143b1841101be 0x23ec21780d30392) (w 0x12ac39d890e81bf 0x724222891e883f 0x2fc0638c68885f 0x21d42ce8c39057e)) (q (w 0x208413f89330a5e 0x10bc3d2832b01ce 0x163c06f888504a6 0x1f5c069842d11f6) (w 0x7243f984450ec6 0xbac271888a81bf 0x5943c287f31016 0x10b60e484450ec6)))) (q (q (q (w 0xe041e9892d16dd 0x19c0b583a50f62 0xe0c05f80c7109e 0x17bc3eb838f06be) (w 0x128c13f858f080e 0xd24356843082d7 0x1cfc1d282510706 0xa8416d816d0072)) (q (w 0x1fcc03780c70a02 0x5ac1e8438f84fe 0x101c208838f1026 0xcac216858f0ec6) (w 0x111448f87a50906 0x26620b5c0df0392 0x62c01f81230242 0x75c0ed84c1029e))) (q (q (w 0x12ac4ea86d10c76 0x1b0433786710a76 0x127c5b589230ce6 0x21f426b8875036e) (w 0x1e1406f87f3109a 0xcac241876302ca 0x2084222891f0f4a 0x1ea41e881c902d6)) (q (w 0x7243f984450ec6 0xcac4b4835082d7 0x2214129842f0f4a 0x1fcc405818f02d6) (w 0x120c512442d8392 0x10b42418c6e8c0b 0x107a216c1c9088a 0x48409280410ab6))))) (q (q (q (q (w 0x54421889f715a2 0x224445086c1029e 0x14dc33e867f0c72 0xcac49983510a6a) (w 0x5743c287a50906 0x213443e841110f6 0x94c06f84450ec6 0x7243f9816b110a)) (q (w 0x23944754041885a 0x5ac442825301be 0x10441083250fe6 0x11143b186050392) (w 0x134443a40418392 0xcac06fc9330a5e 0x18140e4842f0f4a 0x2214129804110d6))) (q (q (w 0x1fcc222876302d6 0x11143b1849b0392 0x14c41a640418392 0xbac2778b7282d7) (w 0x5bc3c2873f106a 0x247c3d2816502da 0x202c22287630082 0xa2c0d041c98392)) (q (w 0x4ca020c0410392 0x175c58085b7042a 0x11d44b28313028a 0x57408841338bd6) (w 0xa84108811d0356 0x2dc45b685770f7a 0x2b43b641458b0e 0xccc63841c98e96)))) (q (q (q (w 0x1d6c6038b71180a 0x1d344dd84db02b2 0xaba20fc74b0eb2 0x107a030c06101d2) (w 0x1dc2074c44502ca 0x1df2216c7f70172 0x14c6401842f8172 0x181640080b90ef5)) (q (w 0x19ce44f8c731011 0x9d4636877f00c1 0x111405c80a90176 0x13ac339893b036e) (w 0x136c2988b71085a 0x2e446040618c0a 0x107c07480610eda 0x1d42030c4450082))) (q (q (w 0x2841458aa318c6 0x161c2f589110e9e 0x1d6422284db0eb6 0x18409981450392) (w 0x10422280a10852 0x5943b1406189ca 0x2e4059878501d3 0x4ce03080411016)) (q (w 0x1840a2c165188d 0x6ac069838e8393 0x9fc150821106be 0x208458988350656) (w 0x53a1afc4830b1e 0x224c31d867d026e 0x21c1c541378ce2 0x224439f81510862)))))) (q (q (q (q (q (w 0xd2433e816d0c72 0x9ec300865305de 0x20ec0da81b70362 0x21f43d481371246) (w 0x39c24187f3109a 0x284203835f0666 0x5bc41a891f0f4a 0x16bc2dc84a6810f)) (q (w 0x1b042f18ad10ab6 0x19fc29a85371142 0xcac1a889330cfa 0x21c44282530906) (w 0x247c3d2816f106a 0x1fcc42684110846 0x2b461a813310d6 0x7243c280a7016e))) (q (q (w 0x311a043c04100c2 0x18448f40a780c2 0x21a05bc0a70226 0x94c06f40e789c6) (w 0x221424d84830656 0x29c05b87a501ce 0x18604380610fe6 0x182043c4fd1131)) (q (w 0x149c00540a789e2 0x1e1405c81a0816f 0x29c222876302ca 0x110c020c04100c2) (w 0x265456081fe80c3 0x5943da40a78b1e 0x39e0698c0e81bf 0x63c49486c11289)))) (q (q (q (w 0xa5c0ca80008267 0x24a43ec400190b6 0x30920a7cc7d026f 0x185c32b41518abe) (w 0x60c0c082be832b 0x72618d865e8303 0x192a116c22d03fd 0xbbc32b435f85b6)) (q (w 0xbd432b438b85be 0xcac0b542f585c6 0x107e13b8292871f 0x108e268813710d5) (w 0x267a216cc210e3d 0x1ca2218c3310362 0x1b5a253c25304ae 0x2d430345318cb2))) (q (q (w 0xaca17ac2f5014a 0x9d4159460591a6 0x7b40f883428c2f 0x147c10785588687) (w 0x271c5368a048c73 0x316c5c686c90c9a 0x197e0db8275031e 0xc2c2d284b30835)) (q (w 0x12ce5e082968837 0x1272339c05f0229 0x151c2ac46a987ee 0x19bc02f8b1a8d5b) (w 0x29e3d880a68daf 0x1cee194823b06a1 0xe923d4c26103fd 0x6dc27f47b180ea))))) (q (q (q (q (w 0x1f665a687ae8f7b 0x130a409c52f1249 0x31943f0483b8706 0x222e2828a4090f7) (w 0x2d920d4c0330351 0x160c2ba8a4b06ae 0x22461278a408aeb 0xfe61fc84010015)) (q (w 0x93c1748c291481 0x227e16d891c8803 0x29a3d0c2550f41 0x1f7a0fbc1fb03ee) (w 0x3f446b48c1864a 0x23ee17689b291a7 0x2bbc362870d16d1 0x243e27d84f5031e))) (q (q (w 0x1a5a48fc6f90b45 0x248e008800b002a 0x25164028b69105d 0x259627c84f7097d) (w 0x2cfc18d847b0bc9 0x136c43749698572 0x13e427b8b2a9333 0x2ffc5bf869693ef)) (q (w 0xd0252ac2cf05ae 0x72c52a815d02de 0x1c64367896510de 0xafc18d81af0bc2) (w 0x13ec13f8a61054a 0x259607e859f09ee 0xcac5ee89310bc1 0x5740b2879f0efe)))) (q (q (q (w 0x5bc41784f709f6 0x259640d8965100a 0x1d7252ac44910f9 0x17ac4884a6f8892) (w 0x10e42b78a6f10fa 0x21644b2859f071a 0x243c4174a959036 0xdbc24e88050bee)) (q (w 0x16fc2de82db08b2 0x219443c87ed0762 0x1a5c27584f110de 0x2a841fb84db09ca) (w 0x275c27b84fb09ea 0x243e440844910fa 0x243a551c56f0871 0x21644b2875d152a))) (q (q (w 0x12f4437490f9036 0xe0c27c84f70722 0x16f427cc70512a6 0x2012437c4fb09ea) (w 0x2a5616d836f05da 0x20bc54a84f915b9 0x21bc232877f02d2 0xcac4d944f99102)) (q (w 0x220427d84f5152a 0x21bc53d882e90df 0x10ec2b781090f3e 0x13e62cf84f90872) (w 0x275c27c8aa10d2d 0x21644b2875d14aa 0x11c449144f99036 0x2594537486f88d6)))))))))) (q (q (q (q (q (w 0x2ff44914a6f90b2 0x10e2491c57b082e 0x161c24e8923073e 0x21bc537887d0bd6) (w 0x206c2cf890f09f2 0x2f9443e44f990b2 0x5a43bf486f8892 0x2014582871713ca)) (q (w 0x162c488490f94fa 0x23ee19588fa9247 0x201447d890f105d 0x220427d84f51246) (w 0x5e434b490f90de 0x1dfc13f858b1226 0xb6c1798a95100a 0x1a1444a864b16d2))) (q (q (w 0x94c38e87170fda 0x20bc19589330bca 0x13d42f985f710f2 0x220448784f709f6) (w 0x1d7452a875d10de 0x13e423d848d0f3e 0x13e640d885912ca 0x24123cfc1090579)) (q (w 0x6c453a486f84a6 0x12c3008bac920b 0x244e09182cc921f 0x3ca4b2c5070a9d) (w 0x4b2079c3310376 0x54c04d82d30282 0x85404c803a94ab 0xe841b581f10432)))) (q (q (q (w 0x10e402985290736 0x17542eb85690b1a 0x7c604d815314aa 0x7c410cc39f0875) (w 0x16d41d78417114a 0x11ac24e84070fae 0x32121cdc06110be 0x29562c3840709ca)) (q (w 0x12741cd85b508d6 0x11243ab439b88d6 0xe6c030821914df 0x11ac0a9849d02ba) (w 0x29d64528a6e82a7 0x5741cd806102a6 0x29bc0f88bda82a7 0x5042eb852903de))) (q (q (w 0x210c2b4856f08ae 0xe6e2da8061075e 0x16342ea814114e9 0x101c03085b50736) (w 0xd1424e840902e6 0x4b21cdc15308d6 0x26e04d81f103f6 0x175416980990239)) (q (w 0x10f421d85690742 0xebc20b88a50136 0x127420381530b6a 0x1c521d0c46b02ca) (w 0x210e2b485d505b6 0x161418a84af0ad9 0x17542e88c8512e2 0x1ffa257c5b5075e))))) (q (q (w 0x15b6030858f10a6 0x2640968283095d 0x17544b882d3062a 0x15b422a85b5075e) (w 0xd1423585b51086 0x101c03081650ef2 0x141430883528133 0x15bc2ea85d105b6)) (w 0x217412b809908ae 0xfc42da839b0742 0x1274203806102a6 0x9988d6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177428023221085793878941840464576518),(1,421964425521710937570674693505602948218884),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,37783101291044110716018729),(21,103366240837765),(23,108312164221061),(30,10846928735012546469897),(32,16979525719),(37,548888),(38,122060220211335),(41,1108007568553951367),(42,14631444615),(43,7932847631706153353351),(48,2072663),(49,33249260523574189116170278),(57,1616859344019447902),(59,1116968032187777040),(64,386578382959305066761281567924922548912145),(66,389300641935232441916208542080267184160785),(67,115465624150921100168511526),(68,8892371093253319286929),(72,37783101291024869933637685),(74,126033542186047456325828627),(76,77380587507757086134509585),(77,191585055390796259976299013299007648356814948259815575),(83,77380587593326032837787810),(91,9335119974269313196165),(102,98966516727957),(104,1108003719121903763),(107,1396149973036507155),(110,14647012062339038109700),(111,98966315376775),(113,1396163717401862163),(115,1396198901975277621),(116,136349978918936),(118,716156463525953590),(121,4501501006575768625199),(136,963870386419851397),(148,968373436358566035),(153,1032519373351505834276999733268),(155,15385071001762416369684),(156,708130115659372115451963482134),(159,1396183508611162134),(162,136349978918999),(167,279807698323486957053413761044),(168,1720437184223666223),(169,1153060607727722655),(181,3468280653922062213140),(186,9445872508951535780027),(187,1139548159443738805),(188,968374537145360519),(189,124824616379946375282081811),(190,968382783818088601),(192,135252212474006),(194,124804368744580),(202,1211526577771626540),(203,10773132750418941878276),(204,762647537650246963435265237012),(208,11342110772),(209,99517413433477),(212,810742502202318989),(213,1026915284316102788),(214,1026919682631049348),(223,262460819745340580137078677510),(224,262474118076966323544475885574),(228,1107986123713929267),(230,1035923583082487942),(232,108202919603131817482592293),(234,106113072873496),(240,279808000370424893023302664236),(241,127008022667411),(245,307041168527758110209454997532),(248,23386847581884309079138063146851519574806780666007),(249,1612380483202375750),(251,9445872508950931792053),(252,108205613039440712989982783),(254,544997681681129489),(255,102266259734690),(264,1098977826827509908),(265,75566940623003356736667826),(268,122060220801174),(272,7261835529744121302002566739337220),(276,1612345298024652847),(277,1153027620096827559),(278,860289795288826018),(281,1139542110049312935),(286,14610298719827592028177),(288,1441187618040832017),(292,77380587633871627314897093),(294,1441187618913361937),(300,277330607695589446404865884176),(301,869296994543542434),(305,307042076661112988414421516332),(308,13245325257006199382081),(310,1441255788969967664),(320,76171588000250308236583080),(330,819741997962616886),(333,103366241058964),(338,1107989974220185750),(340,139104932602039),(345,11363649245956354228265),(348,104465886920854),(352,210015110283326),(358,126035017979635242799349786),(362,563000535318773820),(378,262463237855265752723526688774),(382,262462633392378466706752110620),(383,1612380483403702373),(384,869298644079460514),(391,1720443783440949279),(395,5111771392894694557955879068795033),(400,14905446628856175190060),(403,108210667235642776568184879),(414,860288145685758111),(415,126035128804232467466305562),(417,105015575683230),(423,1715907196317302832),(431,175934544551967),(432,3689691126247949647876),(433,17614360255194815450199064448174727207),(434,196820165517379),(435,196828688343107),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,1121499673590669445),(443,1459221259950268420),(448,125358017388676),(452,1468220762757849094),(453,14905446628856040898589),(455,3468280652822080643092),(459,999917328669024391),(462,8523395679379461947524),(464,9445872498505504448665),(468,15053020595190753755202),(470,923326993851793540),(472,115154353777909426801123369),(473,932334193106534532),(475,4464404828953300410385),(476,986377388634980484),(477,1860091657854001255),(478,119860593524899),(480,4612235513113841639501),(488,136355616063588),(496,1657386792527716400),(498,1657386792527716423),(508,132505782591621),(510,8043748802220791185540),(512,911216960371578275929870712877),(513,112713230590085),(525,77380587629368024801648808),(527,1387141674538803220),(529,1032516954687759509660983697428),(533,8621046651157975999391358970568708),(534,376377297736882738552912453656),(535,1035913683047718933),(536,1396146124611772457),(541,122060220711062),(544,14430101654),(552,126035018123768025208995866),(553,138555311235258),(564,307041169708493860410606764060),(567,1153060606586691772),(571,9445872508949925167261),(583,74961333834901890245099640),(584,2271899778577775274351287710793772),(585,15237506057472647290921),(589,136349710483520),(592,15436906723),(594,111225344864158031410495525),(595,756683909819277361),(597,1603336999258103813),(601,1607818055877165076),(610,1491011),(612,8523364151434700800150),(636,7181353014),(638,1612356293946564646),(639,1860048775423967270),(640,1098981675319574661),(641,37783101313563211451580452),(644,136899399024664),(650,277331515939669825596911108140),(651,13429788193594314162220),(652,13429788191944442740780),(660,1080994217999302828),(661,1135037413527748780),(664,277332120402588641210264829996),(670,63478060952963170955203656505872597052),(673,131957436235982),(674,131957436039342),(675,131407076245678),(691,10920936384940078211079),(698,76472343485923044944584866),(700,14094443002827449352254),(704,1842008532686258180),(726,1711436585125773371),(729,74357940741665912788271252),(732,279807395833728110513388732462),(737,1711436585126035516),(739,563012082002829357),(747,1153060608667254972),(749,1387141674538803225),(751,7748182557097831983063236356874284),(756,139104933036273),(762,68727597678654),(765,1751936540138848260),(766,1396146123605008409),(767,1769950938648330244),(768,1787965337157812228),(769,93699942342885263777652774),(770,250083535267882063511752671273),(771,1823994134176776196),(772,9334908288592877379738),(773,7932991765037983121540),(774,11843372695856515293204),(775,3514653),(777,1860038327513047078),(778,1072075721353374567144484126761),(779,11363649245956488470569),(780,3350797),(781,1751958533056086060),(782,1769972931565568044),(783,3252503),(784,11437445232199360487465),(787,3449113),(789,3514649),(790,3547417),(791,3318043),(792,3416349),(794,262470492037476332793191841836),(795,3547421),(796,77380587593335930254500013),(797,3514655),(798,3547423),(800,262474421489161483201370275844),(801,3252519),(802,34155954856764911877791785),(804,3449129),(805,175926223011871),(806,3547433),(807,30528992813381748808515604),(808,14020088513049668362285),(809,1783483730447679532),(810,14942340130748496445506),(811,1819512527466643500),(812,1842030525603495980),(813,12952256536),(815,3984960646211910934569),(816,3121461),(819,14056905428455328612372),(820,93695551328666361425813529),(822,3449143),(825,10330361342607443001361),(826,633901773896662832675353378978),(827,1711436584052072507),(828,210021687181374),(829,75264044954682815027675271),(834,3547457),(835,3187015),(836,1396149423549374502),(837,3252549),(838,3252551),(840,3318087),(841,3318105),(842,262472003526792244406432153644),(843,80273342496875),(844,12950091770787864870978),(845,14610298737421724516418),(846,756685010740740136),(847,1026900988382969956),(848,864771401797632064),(851,3416405),(852,140752388325583),(853,3514709),(854,633898146602645627224366383278),(855,9076798001592627814550),(857,1134987379439861884),(858,1080944183911415920),(859,76471679358095995268432018),(860,11806425149670295044113),(861,963850593599782998),(862,819735405523927094),(864,3416421),(865,3449189),(866,3481957),(867,262470492037476332793527459884),(869,1400688211173105726),(871,3449191),(872,3481959),(875,11474091009171993600017),(877,13540387581146570522690),(878,1035908187637710950),(879,12064648055249806393410),(882,4612194981816907989030),(883,3481969),(884,9445872497404247711892),(886,1860053722890649650),(887,684627416702812184),(888,810728206269186100),(889,657604719426961424),(892,3121529),(893,118209782243481),(896,604170053135926692917126078488),(897,13577312605485356417069),(899,1711498158918041660),(900,107605761626495690282967060),(903,15790975927630359339028),(905,1121531005711491109),(906,66524816048176),(912,10267885584),(914,309519165997544756919495245870),(915,4612231016111485132841),(920,544971292596756509),(921,15385039458423552778281),(925,175926222905385),(931,9334921796642577686697),(937,13134545706772720951337),(938,66524815949855),(943,1711436586065338397),(948,108210298332287599078989862),(954,140754200223925),(955,1134992872366907445),(960,208915598770267),(964,1720497661390233703),(965,711649014467035166),(971,689133764974657566),(975,9076766462650871070879),(976,10920981420936351916049),(980,8892168410377017901201),(982,1026940575633997924),(984,936857587298803857),(985,131956831281231),(986,98966516703367),(988,51177427936563469212387987541813526534),(990,15237519568273140015145),(991,13134590742771008118852),(993,940942028867029695485570416676),(995,981897982155816976),(997,1400686561704026167),(999,1117012568181407864),(1000,309521886228262374873621823536),(1002,1657386790648406055),(1004,134153036390452),(1010,4612194980714980483113),(1015,37783101291024319976538160),(1022,562985691106377757),(1027,9335079442971306139816),(1032,13577312605486631624745),(1033,1720437186975457367),(1038,1720442135247331383),(1042,98966314582044),(1043,4612194980714644938793),(1048,93091014645392451370721300),(1053,1612398075388420134),(1055,1724912745834758166),(1058,981897982155882520),(1059,544968543952085012),(1061,66524816064572),(1063,1116972980930379896),(1069,11363649248705133256724),(1075,107599010140683813456879657),(1079,279807698323495988993156718633),(1080,9003074083391570214949),(1085,92363272028190),(1087,1711436585125814331),(1089,911161349783839989584850452508),(1093,1657454962584379440),(1094,34156213174253781957345348),(1095,1387141674270367769),(1096,13577312604388663500845),(1097,3383607),(1098,3416445),(1099,51509734935509093791522631834990166022),(1100,1720442135448969278),(1101,14094708639879320035353),(1102,1396149973036736534),(1103,103911969529887),(1104,3383679),(1105,3137917),(1106,139102919516314),(1107,562997786539450397),(1108,968374537145335958),(1109,1261023840260243464),(1110,13614260143428863828028),(1111,37783433377478385121067088),(1112,11363464594523139842073),(1113,11363568183911840456729),(1114,34155954856766561615052848),(1115,134702322122872),(1116,141303955292224),(1117,9445872512251077689564),(1118,1612349146651205702),(1119,3137657),(1120,819747495520755752),(1121,136347495432222),(1122,3121473),(1123,140753663410396),(1124,176479804309566),(1125,10268180510),(1126,2548021),(1127,105559827677224),(1128,2398355985748044693540),(1129,1040449725516931225),(1130,968378385771675798),(1131,127008023134358),(1132,210015110414430),(1133,115465624466195064988426334),(1134,140754468937974),(1135,1108003719927292054),(1136,210015110414398),(1137,122060220317831),(1138,1860038327513047062),(1139,1720443783441031223),(1140,1396146124611698710),(1141,226503757905968),(1142,562997786539589663),(1143,549499632041312304),(1144,309521886228302928163606331430),(1145,2629943),(1146,544969643463712790),(1147,1445688469291827220),(1148,19647332235247981995261972),(1149,4612235516959917514783),(1150,175926222970928),(1151,122060220457095),(1152,1387138925356941332),(1153,1724940787072729168),(1154,2150098843603716459575852614696964),(1155,136905640345652),(1156,1139543212245614780),(1157,140754200461527),(1158,139104663568436),(1159,309517049787010548074169810948),(1160,140754200461495),(1161,1032478867289171909012273487901),(1162,968383332164452484),(1163,15503941847),(1164,9445872513898734166197),(1165,1108020212937572502),(1166,66524816048159),(1167,3121273),(1168,1107989974219931795),(1169,140754199961781),(1170,210014103625815),(1171,1720437186975481918),(1172,3416373),(1173,9445872508950931939516),(1174,76473819180408546650243222),(1175,855784546259771542),(1176,3137857),(1177,495447640419844144),(1178,1715940185089040446),(1179,34155880939183128199897108),(1180,4612194981816908349520),(1181,98966314680372),(1182,117658012532800),(1183,1108003719122149526),(1184,77380144848943670346776751),(1185,1139548161054597308),(1186,114855037223830736656498795),(1187,3449209),(1188,3088705),(1189,544971293066715167),(1190,66524816064560),(1191,981897982156111924),(1192,118210788843670),(1193,3383655),(1194,1396149973305188390),(1195,116010759012502),(1196,210013029646387),(1197,792726454290980997),(1198,116011094679716),(1199,9445872513900344877244),(1200,1153060607727632589),(1201,4612194985665198800944),(1202,13577366650333441073200),(1203,1153060608667254963),(1204,14094280846850437333102),(1205,4612194981814492184624),(1206,1391646373409366038),(1207,2287643992258964013076),(1209,292766964819312678),(1210,626473226745008739485014466695),(1211,1391681012522254396),(1212,37783433282875301464145940),(1213,175926223011895),(1214,292766964819337236),(1215,208915598639164),(1216,208915598770236),(1217,1396151622304153638),(1218,292764215704682534),(1219,33551491928950896100589612),(1220,4612194984565821653040),(1221,544971292731129894),(1222,2271904730338006202848682145497134),(1223,3137847),(1224,2150190453584585897409895756611588),(1225,14905446628855839596585),(1226,1139514621721690274),(1227,1387141674270367780),(1228,16710983782),(1229,1121496924677243028),(1230,2398355985748044693529),(1231,1396149973036736550),(1232,8412679160296561352741),(1233,1080990366486618164),(1234,210023566000190),(1235,1400655221797306397),(1236,1139511323186667653),(1237,208915598770268),(1238,1396151622304178214),(1239,8855464076159572877366),(1240,2398355985748044693524),(1241,4612235516959917588540),(1242,544997681681383441),(1243,14020088513050473668653),(1244,4612194962023282827317),(1245,98966516727829),(1246,14020088513049064480837),(1247,1098981675453816996),(1248,3547447),(1249,136349710483484),(1250,210560839303228),(1251,3547445),(1252,9003042535651304448173),(1253,114861087508179586625601596),(1254,89464680070542517336350758),(1255,124833028351988749761298454),(1256,1139548160853319900),(1257,1387137825643986969),(1258,3481897),(1259,122060220588179),(1260,68727597662268),(1261,176480005619772),(1262,563000535318757431),(1263,633901773564567400001813487778),(1264,11437274089914821238809),(1265,1711436584052031539),(1266,229256563433501),(1267,14020088513050473963580),(1268,14020088513050473963612),(1269,14020088513050473570349),(1270,1441187618913329169),(1271,7084252354570109820981),(1272,117659825012788),(1273,2398355982998929981462),(1274,1441220604597764125),(1275,66527634972710),(1276,9076766473646994022553),(1277,1603340847750209572),(1278,810733703222796349),(1279,124523971655826516107239465),(1280,702645114888167556),(1281,1720442135448969310),(1282,11363649242107862130708),(1283,1040432131183132807),(1284,74961887345310495071862920),(1285,3137895),(1286,105565935476894),(1287,136905573982401),(1288,136903627645109),(1289,3121509),(1290,1108003719927685318),(1291,210014103412795),(1292,135254628819142),(1293,20771398479259925572409333558976823340),(1294,118210789040275),(1295,9150553435095270719608),(1296,968389931113570457),(1297,1697908740726382630),(1298,136349710483486),(1299,968383331761438748),(1300,1107994922022486151),(1301,614092010897345138692159750264),(1302,13577312605488510918735),(1303,208915598376989),(1304,63777589254200074196631684),(1305,69521019978091384634785926),(1306,999917328065290393),(1307,4612194981816908087334),(1308,309521885785527021147976441885),(1309,108505151017481638055821334),(1310,34156213174254881670037540),(1311,1697924137312157775),(1312,1657386792527913008),(1313,1612356294147891270),(1314,1657386791655301168),(1315,85837127803408787481796628),(1316,9445872513900344737901),(1317,1139516821281816738),(1318,864795044384989340),(1319,1107986125592780823),(1320,1031424932129742981),(1321,1400655222267109407),(1322,9445872513900680544465),(1323,864796144500588702),(1324,1711436586065297437),(1325,9298023808193663434908),(1326,2398346975799809400854),(1327,1108016912255041711),(1328,1107986125795221654),(1329,9076667379610442629270),(1330,1612349146651205670),(1331,1040435979809603759),(1332,1040435979809628310),(1333,1387144422915194909),(1334,1333088032240345093),(1335,117657945710678),(1336,10267901968),(1337,1080943079768596521),(1339,74357940782199410422628500),(1340,8855121781692070961176),(1342,136902151168181),(1343,9298239956233342033961),(1344,85772108734599),(1345,1121500773102297223),(1346,106115086336024),(1347,1135011022027219100),(1348,8855301925678172479529),(1349,1720443782971269151),(1350,9297978754048064987190),(1351,9298194926832661831741),(1352,11806425149670295044137),(1353,77380587570812985120686244),(1355,1121499673590669476),(1356,1121500773102297238),(1357,1153054010657964239),(1358,1391679912071176228),(1359,1396214294936739862),(1360,122060220588167),(1361,1108020213407473862),(1362,1711436585126060123),(1363,11437445230550093045801),(1364,1720443784716410942),(1365,1950150451093905444),(1366,13208377720165559099433),(1367,1130538760830238870),(1368,13208364209366676987945),(1369,1441214007528095785),(1370,139100368904339),(1371,1860055373164896318),(1372,75566940623001156505231541),(1373,1085473625552068770),(1374,968380035039142047),(1375,74961333785352945877303326),(1377,115461677146725808306569278),(1378,13208332681418425950249),(1379,13208332683067693391913),(1380,1612350795918647366),(1381,108208011408953200419414117),(1382,981897982156210240),(1383,1396183508611162150),(1384,210013029621791),(1385,4612194981816908103728),(1386,11437260579116744433689),(1387,122060220391559),(1388,13134644792563942072388),(1389,63473172402018691619650015179443634207),(1390,208924121587772),(1391,1711436585461653564),(1392,1711436584052023325),(1393,1711436585461653596),(1394,13208332683068297371689),(1395,210014908588079),(1396,9076766473646994022559),(1397,544961945942654984),(1398,1139516820879220884),(1400,13909308940825890578473),(1401,9298127387684947132540),(1402,11437229051170506792998),(1403,1612345298024325127),(1404,2150158270771006118243477641109550),(1405,108207052178234428816678950),(1406,1603340847884836932),(1407,1139516820879220900),(1409,77380587498735597255950484),(1411,210013029621815),(1412,210013029670971),(1413,14020088513049668231213),(1414,175930249584699),(1415,108312969494662),(1416,175926222913567),(1418,495449840583925815),(1419,10920927381589449711621),(1420,968378385771700374),(1422,1265537886321950728),(1423,122060220710935),(1424,74356870862035935812698271),(1425,118210788769887),(1426,118207567093831),(1427,118203875909655),(1428,210014103388219),(1430,3800484172986658979881),(1431,981902380337037398),(1432,9445602263833748308143),(1433,2398355979150169522184),(1434,2398324456702026686484),(1435,118211594346631),(1436,544961945942671396),(1437,549490835948290108),(1438,9150553435095270621214),(1439,999917327058518166),(1440,122060219670551),(1441,1603336999258267693),(1442,10957829906074121445417),(1443,2941239),(1444,1616826354777866278),(1445,125908511039623),(1447,1265545583842992150),(1448,2398355985748178911254),(1449,209461327659056),(1450,127008492937366),(1451,11363487112520941248532),(1452,74357424264358147099312296),(1453,2941249),(1454,139104933036225),(1455,11437274089915626545177),(1456,1468220762757849127),(1457,1612345298024800335),(1459,1720443784716410974),(1460,14020088513050138124341),(1462,16980582646),(1463,9335178535360469500124),(1464,16980582583),(1466,11806425149670295044141),(1467,1108003719927292057),(1468,9076622340863711936647),(1469,9076798001593969991833),(1470,1108020211259728038),(1472,73752887527039391577047172),(1473,9187302805307445731481),(1474,2150190453584401461496005454520324),(1475,4501514520123564343376),(1476,197370525368382),(1477,1031423832416821381),(1478,1603340847884836900),(1480,1396151622304153622),(1481,562985691240456221),(1482,135802303979684),(1483,1441187618577842207),(1484,544994935318528068),(1485,139104395968732),(1486,66527702065219),(1487,66524816048183),(1488,103911969529911),(1489,13909408048608216727629),(1490,68723839320093),(1491,1819512527936544812),(1492,1711436584052072477),(1493,115465624150921100168577086),(1495,10267901980),(1496,487302628465916385529092530473523625476100),(1497,59485184138905807599756631675259625476),(1498,1387141674136125469),(1499,1040449725517054102),(1500,92919001432212),(1501,76473782561666368001384636),(1502,135252682399907),(1503,11363433064927097757716),(1505,11437260579116945760281),(1506,140754468937943),(1507,139104932782273),(1508,1531345382561955860),(1509,1873523836016951304),(1510,1121514518809403542),(1511,237502900961340),(1512,1441187619047546897),(1513,5192905994554511962466671706652840),(1514,1724939137335443526),(1515,13208364209364596613161),(1516,1157564204535644212),(1517,1108007568822427798),(1518,1441187619047645213),(1519,1135026966690889852),(1520,136905708437697),(1521,1396146124611641369),(1522,16980582615),(1523,1616828004045307942),(1524,1387141674270367764),(1525,11363487112521276694548),(1526,138553096544380),(1527,138003609215111),(1528,1612380483202375781),(1529,14429708423),(1530,981897982156013608),(1531,3375225),(1532,2941049),(1533,544971291791450129),(1535,968373436022988947),(1536,563016480049340445),(1537,118211392774279),(1540,936857587298803845),(1541,68723839262749),(1542,2150098845719558045365482201071620),(1543,1396151622304178198),(1544,6198808639032118452264),(1545,134152566628500),(1546,1080962876816883733),(1547,1026904284635504661),(1548,106115086336030),(1549,105563384447004),(1550,10268180508),(1551,869299743725289634),(1553,869295345544487036),(1554,1720442135448633391),(1557,87421375479832),(1558,141303418421312),(1559,14094753691269427855407),(1560,1657386792527601711),(1561,106113072857112),(1562,1116978479696379925),(1563,112713230516357),(1564,74357940741665912989597844),(1565,1724939137335214118),(1566,126454105686046),(1567,1860053723897454654),(1568,14094969864054763257903),(1569,13577312605488510509093),(1570,13208377720165357772847),(1571,136349643374679),(1572,1139532215585505332),(1573,108207347042392490075799576),(1574,74356280534697629862477956),(1575,309517049787010571166598676524),(1576,702645113142878232),(1577,1139547059999326328),(1578,14093821435703147896863),(1579,1720437186975219763),(1580,1139547610358267958),(1582,3800484172986658922516),(1584,100065826308150),(1587,136901278171188),(1589,1116976830026424440),(1591,136347495153688),(1592,3800484176835083935785),(1593,3800484178484351377449),(1594,3800322043400073584669),(1595,28412155116929533650272276),(1596,423374103127711782),(1599,126454105686080),(1600,126454374121496),(1601,307042076661112990063823175724),(1603,7084410015749225414812),(1604,100065826226206),(1605,19647332235247982129578004),(1606,2398346975800010866708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ba096c3a11279 0x11243a642d380c2 0x101c04d8218862b 0x15a421e409b893a) (w 0x5043db85d503e2 0x105c452809b02d2 0xebc04c812d05a6 0x101c03081530b6a)) (q (w 0x1c7a04cc46b093a 0xe8424e84090892 0x127420480990e6a 0x223a04cc06108d6) (w 0x24644058be3119a 0x208416d814102e6 0x10f42b4859f0baa 0x217c20b88a503e2))) (q (q (w 0x29543eb87630f4a 0x16d41d784070812 0x1840a9846b093a 0xe8442f409b8132) (w 0x18424e85b514aa 0x266235809b0132 0x208413a89a7181d 0x35406c85808137)) (q (w 0x654041412d8752 0x26624480988283 0x15d42ea41538be2 0x1843ff41958ade) (w 0x8662b48b7c83e3 0x217a020c04110bd 0x2dc43ab82d38892 0x1840a9816f0737)))) (q (q (q (w 0xe8603087c082a7 0x1aea1d7c25b06b9 0x15cc2cf809712ea 0x9bc11582bb0572) (w 0x69460f835d13be 0xd413f830b0be2 0x308c0b88aed15fe 0xe3421c40358b76)) (q (w 0x2a4c18681a8834b 0xde429183d90bae 0x1aa20d4c5f107fe 0x1b0457e426f8916) (w 0x1adc0818a6287e3 0x11562cf827f0e8e 0xaf404f83370261 0x167c14384190206))) (q (q (w 0xdac05b85d688af 0x110421e843f092a 0x17c42cf8153016f 0x11c4220800a895f) (w 0x12bc2bd8a31032a 0x5e415e8a6306ae 0x5a40b084570b3e 0x292a257c1530be2)) (q (w 0x10f22b6c357125e 0x15c42c1856d1286 0x12be2cf84af0afa 0xebe14282b5075d) (w 0x16d61ae82d904b5 0x10e42c284c70941 0x131c038836c898f 0xadc292821503d2))))) (q (q (q (q (w 0x250c2da8c1f06b2 0x5a4097859f0ba6 0xebc085815302c2 0x256c10d46118be2) (w 0x86e21c836b033a 0x17262bd84950b92 0x1f3a1d1c3a30871 0x122c1d146a98892)) (q (w 0x149c10a81e90d52 0xadc2e485d70747 0x16dc12d835d183e 0x167c0a986110af6) (w 0x149e08585f117ca 0x2f942cf81530745 0x125410d43a38ade 0xd6415b83a30bae))) (q (q (w 0x15ac2b785b5183e 0x4bc2cf83af0a4e 0x5842f8816908ae 0x86e257810b02a6) (w 0x2c1f683eb046d 0x11c424a843906d6 0xfa41e7800a8747 0x150a1d7c439093a)) (q (w 0x2c11b851d09be 0x2361d7848b011a 0x2341d983ad0d51 0xe8c4b383a317ca) (w 0x292c2ba81c30576 0x42c10d835706b6 0x11540668457095e 0x17c40b4816102e2)))) (q (q (q (w 0x1f5a046c59f02a6 0x2365f2808d0892 0xd6412d835b0c11 0x8de27e85e08437) (w 0x15f42b88943167d 0x42c0bc81c50ada 0x125c21a83a482f3 0x7a44b383af0072)) (q (w 0x15b40e183a30576 0x54c1ab8a4b0aea 0x1c40bc85f10b3e 0x15ec238819484b7) (w 0xadc22080b70016 0xd7460f819d03d2 0x5e4377807104b6 0x33422b812f0436))) (q (q (w 0x1d24615813508aa 0xd142cf808d1866 0x1841cd81530be2 0x2de030839a811b) (w 0x21ac57f81371015 0x5e62828525042a 0x76a0cac48b0349 0x221417182551322)) (q (w 0x21d410e84e30102 0x4dc21181ff10d6 0x174c16c850502f2 0x2efc31887d7109a) (w 0x874040419d9252 0x307a040c2db1496 0x2042e9819d02f2 0x18a4318817b13aa)))))) (q (q (q (q (q (w 0x17c08a86250c46 0x230c00c880b0e7e 0xdb435b812f02e2 0x15ec2b78583081e) (w 0x2a844eb80d30212 0xf6c2458441032a 0x11d46298785186a 0x54c2f8834508b2)) (q (w 0x167c153806109f2 0x2343f987d7109a 0xb0a097c0b7178e 0x14742eb896706ae) (w 0x4540d7888501a6 0x189432381d90f42 0x6a4435818f0266 0x17c2cf828b0166))) (q (q (w 0x9bc3e781710e7e 0x1fcc2f88153025e 0x5e605b8bc7011a 0x243401ac035100d) (w 0x18409781791016 0x1d8c05b8bc7011a 0x6a2097c0b7178e 0x1124097417988e2)) (q (w 0x1d34099875882f7 0x1d2c2f889bb02f2 0x163c01a419d88e2 0x5a42d186f7033a) (w 0x5ec046806108e2 0x2045244035825e 0x1bfc37b8637026e 0x6965c281d8833b)))) (q (q (q (w 0x1d24025819d0b45 0x222a0cec45907b6 0xb437e84b50dce 0x1d8453c83a50b46) (w 0x1344271837d0eb6 0x26ec3a6819d0eb2 0x5c435b87430e3e 0x15ec2b7857f06da)) (q (w 0x65455089d708ea 0x122c13783f7071a 0x1d2c32d8035108a 0x167c097817b0e92) (w 0x18427c808d016e 0xd60a982a70be2 0x27e2046c6fb0f81 0x5bc01a40b78b3e))) (q (q (w 0x4be0308b2e806b 0x166c21c857f0995 0x5ee2b488ba82a7 0x54a0cec5691545) (w 0x123408641a98a5a 0x166c46b8439042b 0x87622486ee8437 0x85421f425582de)) (q (w 0x9543e785970872 0xff40b780350766 0x18ca10ac5f10132 0x202c0408be30cda) (w 0x1e9461a87850e7e 0x13143b1882110fa 0x26ec42340818616 0x96e23a84490e9a))))) (q (q (q (q (w 0x96c16cc4490e9d 0x11d422c80350102 0x2062e9830b05b6 0x165c1d283810962) (w 0x5c40ce8bef009a 0xf6c137848b032a 0x8545f980550022 0x17c404c816f07fa)) (q (w 0x11040b0810c842b 0x20212dc00f077a 0xe941c084b109ca 0x9bc2458171009a) (w 0x2fcc02a801107b6 0x8542bd856f06da 0x5bc01a825b07fa 0x25ba026c5f10132))) (q (q (w 0x1d343ac8333031e 0x11243a7865b0e96 0x1560b480351376 0x21ac5f181330cd5) (w 0x20843d287f31016 0x26ec02a80818ec6 0xd6c0d68be503d2 0x11bc1bc830d0616)) (q (w 0x34c0248051074a 0xffc238816f006a 0xe4c2f8816902c2 0x5e45e2808080a3) (w 0x584238816f006a 0x24a444740558be2 0x2f8c237866b05b6 0x20843d2880b074a)))) (q (q (q (w 0x15427880690ec6 0xffc0b780351376 0xe4c2f8816902c2 0x2062b98aae80ab) (w 0xe4c040817700a9 0x246c2e8405588e2 0x1d320bcc08102f6 0xb6c224874f108e)) (q (w 0x235c4dd856f0baa 0xd402a85a109e6 0x2040bb816902de 0xe9403485230a3a) (w 0x17c4238817907a6 0x146028839307fe 0x274c44782070109 0x19ac33889290c76))) (q (q (w 0x2c0c378827517c6 0x5c0bf80db0666 0x1af434b878b0de6 0x32c02883ad0dde) (w 0x5840b8816908f6 0xefc23883ff093a 0xd426285f1009a 0x54005804d82de)) (q (w 0x432028c5f10132 0x1a60268055800a 0x32e17882e10d29 0x1b0436781d10951) (w 0x14bc4c487170e32 0x6b6283849f16ce 0x7462b9857b1585 0x27a103c03f0981))))))) (q (q (q (q (q (q (w 0x85620c82870206 0x96e2bb85830871 0xc361b5836d0871 0x1f421abc47b0be9) (w 0x20a21cdc3250b52 0x1b6428c43a38886 0x3d453443af8cb2 0xfa62f98922879f)) (q (w 0x2aea1f5c2f9104d 0x37c5bc43ed850a 0xaf415f822f039a 0x17cc27689110ae2) (w 0xbb41a540df8b32 0x115612987ee8847 0x244222bc097021d 0x21c414b446f8432))) (q (q (w 0xe865f283a0895f 0x13063e9852f0db9 0x60c0f7858b062d 0x1eaa0f7c1fb02fe) (w 0x14bc3f287c909ba 0xc5c27586b4862f 0x2400984e50d3e 0x17a42604317801e)) (q (w 0x3c004801309b6 0x7bc18b86f08983 0x4c35084c10fb6 0xc5e2cb800f0012) (w 0x279c3d584ed0d69 0x1c5c4e388950566 0x9d417685e10e3a 0x1af434f86f1064a)))) (q (q (q (w 0xc5c37d84e503de 0x4c35085a90b76 0x1f62260c00f0012 0x1b4c031868504da) (w 0xc9455881b704a6 0x1af434f86dd0fa6 0x1bec27284db0bd2 0x1f6c2c384f10d3a)) (q (w 0x2400986a10982 0x9b618b8597001e 0x1f4c3f284cf0f89 0x6040768340862f) (w 0x4c35e8599177a 0x7ec0fa800f0012 0x1f0403081ee81db 0x13ac3eb418184da))) (q (q (w 0x7d627887d683df 0x2704368871d010d 0x7ee0db8aa70cde 0x3b419281f50d3a) (w 0x60437886a10a5e 0x1f4c0098009001e 0x3b63a487d703de 0x1a7418b80610fb5)) (q (w 0x7bc07687c909ba 0x9b43e081810de2 0x4c35087490fae 0x1af2076c00f0012) (w 0x22fc2f04181864a 0x121a136c5a903eb 0x110c07643178d32 0x1a845d087d8890f))))) (q (q (q (q (w 0x24009800f0d7a 0x133e2328c008983 0x130400b858f0fb6 0x243d786a1018a) (w 0x25ea00bc013001e 0x1a140bf829b05b6 0x4c35085a30dfe 0x1af400b800f0012)) (q (w 0x1ebc00780090026 0x1d2437d874901da 0x4c00484870d76 0x14e418b4017801e) (w 0x13061f1863481db 0x121c046897b0d79 0x3c00480130d42 0x5943b544dd8e92))) (q (q (w 0x19fc4948a6b0a33 0x1af413a86a109ba 0x243a48487011a 0x23600b8013001e) (w 0x1d2404682eb0a31 0x3c00480130d42 0x5bc3a44017802e 0xbb43ec408d802e)) (q (w 0x2adc33e448785b6 0x14661968b2889bb 0x12f2292c6df0711 0x26aa293c4bf16c2) (w 0x198a2a1c6f7112a 0x10ae13a865d0856 0x1afc2cc83bb1779 0x1a7432f88670d7a)))) (q (q (q (w 0xe843ed850709e2 0x2400984db0dba 0x6dc51b43bb801e 0x29f414e86bd05b6) (w 0x1b741dd87af0b16 0x1a741d087db09b6 0x240c1801309e2 0x4c34f817f001e)) (q (w 0x5fe272800f0012 0x14bc2d488ad0a9d 0x13c43d541838a0e 0x162c243818304a6) (w 0x136c36e817f0d42 0x1f6c00780090026 0x228418d8b28853b 0x1c142cc8bbd037e))) (q (q (w 0x1af410f824f008e 0x28dc0c188bd13ce 0x9a429785a90122 0x136c36e87cd0f76) (w 0x5fc35087e505da 0x1bc400780090026 0x2400987db053a 0x13943e2417f801e)) (q (w 0x213a0bfc3a102fe 0x110c427429d8892 0x86e1c8821a8743 0x213c046c4490119) (w 0x4c007800902fe 0xeee12b835282ff 0x10e2243c33315a9 0x132c36e456b8b2e)))))) (q (q (q (q (q (w 0x3dc4a8456d835e 0x15d6297826c81ef 0x1b720c0c59f0301 0x94c4b585b589b6) (w 0x17a6278869c8b93 0xcac5f286b30b92 0xdb41b58ae90f16 0x15b22e4c59702fe)) (q (w 0x24cc30989270a5a 0x22840bf836b030a 0x15b619283510cfa 0x94c2b6847b0619) (w 0x172435e859702fe 0x1bca14ec29d0bd2 0x19f41a8825702da 0x34c07e86bd11ca))) (q (q (w 0x21141b6836b087e 0xee41d983ad053a 0x249a2b6c47b02fe 0x213c36e85c9917e) (w 0x11ec2b685970b36 0x270458f82ac8adb 0x168c44c86ff0abe 0x15b40bf836b117e)) (q (w 0x18242cb87ce8c13 0x167c2cd86bd0dba 0xecc1d6856d061a 0x10fa2b6c17f0772) (w 0x15b40c0832b0f2e 0xdac1dc829d108a 0x5fc1b683ad0766 0xccc35e41818852)))) (q (q (q (w 0xa7621480fd0f2e 0x1af419980f70f15 0xdb41b5843f0b3e 0x181a14ec29d02fe) (w 0x872051c0a30162 0x165c42780b1853a 0x60412a8acc8adb 0x5fc1d983ad0772)) (q (w 0x184626d8609909e 0x149a12ac255109d 0x1b3c5f846138d1a 0x2d9c086871908de) (w 0x123421f86b30d3e 0x17dc2c3858908f6 0x2b341b6836b0ad6 0x15b414e831b0302))) (q (q (w 0xecc30886dd0a5e 0x9540bf83b9075a 0xee41d98181159a 0x2b3212ac17f075a) (w 0xeb41d98181141e 0x2c43e7817f0772 0xee41d683b304aa 0x249c2da40b182fe)) (q (w 0x17a42d489ff1142 0x11ec2c486f10d3e 0x15ac5078a110d66 0x2b341b6836b006a) (w 0xeb41dc83b30302 0x20fa12ac0b102fe 0x1acc37882c104ea 0x10fc0698bc50eea))))) (q (q (q (q (w 0xdac2b585f708f6 0xecc0c08acd06da 0x2c40bf83ad0772 0x182412a86bd0b2e) (w 0x60602d83608163 0x1a843f284e50f59 0xeb41d983b902de 0x110c597425582fe)) (q (w 0xee41d683b30162 0x9543e7429d82fe 0xeb41d983b9053a 0x1114377425582fe) (w 0xecc0588b2f04aa 0x9560bf83b9075a 0x954097c12f0d65 0xee41d683b30162))) (q (q (w 0x150c2d1425582fe 0xa7427887ce86c3 0xecc1dc82550d3a 0x2cba12ac17f075a) (w 0xecc1dc80b10342 0x68612a817f075a 0x16d22a1c1b70b69 0x27a43828953155a)) (q (w 0x1a7c0d0869d0b52 0xee414e87cf09ca 0x15ae0bf83ad0766 0x166413f82810b09) (w 0x1f3c272856b0d7a 0xee41b68185053a 0x1bc40bf83ad0766 0xa762dd81a104aa)))) (q (q (q (w 0x139412a82810de1 0x5fc1dc81a10b76 0x1394372869e8503 0x94c5f08acc8ad7) (w 0x136c2a186dd0ad6 0xeb41d981a10d3a 0x150e35e817f0772 0x8fc1258b1505f9)) (q (w 0x1b9451b852f04d2 0x1b7424f81b7155a 0x1a5c35e85430b2a 0x1a7c0d0869d04aa) (w 0x2c4597841109ca 0xeb41d983b908ca 0x2ae20d0c29d02fe 0x61414081a10b32))) (q (q (w 0x954378817f06da 0xee40588b2f0742 0x4bc0bf83ad0766 0xeb41d983b90162) (w 0x162c1d0412f82fe 0xecc0588b2f025e 0x1bc40bf83b9075a 0x310431a40b184aa)) (q (w 0x119c22f82e705f6 0x6162458052825f 0x2362029c48900a5 0x279a0d0ca450a6a) (w 0x16a44d58a3f025e 0x228437b88950a0e 0x4be37e86e70dea 0x8fe05f80c70d75)))))))) (q (q (q (q (q (q (q (w 0x3e607780f90d75 0x95624f8229064d 0x2aca140cb5b1565 0xbcc14ec5c3118a) (w 0x22544f182b285cf 0x6dc47442b39252 0xc9e17688d085f7 0x279a1d0c2530845)) (q (w 0x1c3414884118abe 0x2e3436486c5138e 0xa140ff42918a0e 0xe5450a428594c6) (w 0xc6c44e44238b36 0x2ac17c82968a87 0x15b62448bda8ad7 0x16561fd85f30939))) (q (q (w 0x16d613a80ab1361 0x243c47383e70bc1 0x8c05280431142 0xc9c4d88b510cfa) (w 0x9d44b989dd069a 0xbcc19285b50b52 0xc9e26d88768047 0x2a14ec9fd0539)) (q (w 0x319a1fec3fd071a 0x2f140f845b58a92 0x160c5bb45e9901a 0x18460b6872a8c13) (w 0x17a2319cb891561 0xb522f4c80d0bd6 0x228c4f4466d8656 0x24ea34bc5a9061e)))) (q (q (q (w 0x5943b78465053a 0x13c440487dd0a0e 0x139440085e909d6 0x1a66179866c853b) (w 0xbc4627469f88ca 0x313a354c53505c2 0x135406f46b78a6a 0x13561348ac881bf)) (q (w 0x6bc1c1893f0585 0x194a364c4bf097a 0x2b3c31946138c26 0x2ac436989c1036e) (w 0x153c0d985b88c67 0x22843738a651652 0x1a0c23f848512a6 0xcac1a889330cfa))) (q (q (w 0x40418645b984a6 0x1da2080c39d020e 0xb9a36ec9c10d9e 0x139440046df88ca) (w 0x1bce0ac878e8de3 0x1a144fa876f1622 0x200c2f48b670e3a 0x25fa3a3c7dd04a6)) (q (w 0x2914286831708be 0x1a0c44a86e70a9e 0x1dbc4fe89f50cfe 0x17a440287fb0de6) (w 0x94c2a489a30852 0x25aa379c7470fba 0x94c37987478656 0x1bce3ee88030bd2))))) (q (q (q (q (w 0x67440083831179 0x1b3c2fb890b0b12 0x268c2f48aa90e32 0x2f4a367c8030a92) (w 0x200451b84f105b6 0x11bc2b88589035e 0xc6c19987f71216 0x17a42fb88030d9e)) (q (w 0x1e3a237c4db0b2e 0x6b423d846f02c2 0x1f7440186f10bd2 0x11be2da880909e2) (w 0x11be237829d13e1 0xa7614e84450e99 0x202c367c16f0629 0x29041008b8c8de3))) (q (q (w 0x2b24401476b8a16 0x24123d6c3830722 0xfb41ae47b784f6 0xcb419882fc87db) (w 0x1c7436e87188f77 0x42435746dd8bc2 0x11ba19dc33b0d5f 0x27a237c80b09b6)) (q (w 0x1d543c742898512 0x1f162cf8b7a8f83 0x2eaa3ddc3250f75 0x1f2629789531142) (w 0x17a43e6c4491015 0x2f6404c47d18b76 0x14b429347d983e2 0x16ec2f486f08ff7)))) (q (q (q (w 0x10ea41fc7f90de3 0xe0c25e484387fa 0x103c2b08439108f 0x158607b878e881f) (w 0x17a4405815d0f81 0x202430882570b76 0x11243a6883f09c6 0x18462dd85e91016)) (q (w 0xc52429c0670749 0x202c0f8843b01fa 0x2072438c5bb0bd2 0x1fdc192813f827e) (w 0x34c44988a110e2 0x202c5fb81f10876 0x1fde23d85bb0bd2 0x1fdc3d6cbf90f59))) (q (q (w 0x202c308880103e2 0x7c23fbc5bb0bd2 0x202c30888010f5a 0x15823d6c5bb0bd2) (w 0x1bd445085e50656 0x7c43fb87ad0b46 0x15862dd85e91016 0x15843d6c7d10e99)) (q (w 0x7c407b87c08ac3 0x94c2dd85e91016 0xe443d684df0fba 0x15240f885611346) (w 0xe941e982488ac3 0x20fa124c56f0866 0x312424e44338ac2 0x10cc4048bd9080e)))))) (q (q (q (q (q (w 0x12340f8838d0ac3 0x227c3fc47ad83e2 0xff428e86f10bae 0x1ebc5ec87d91892) (w 0x1e3c1c684331012 0x17a440581f10f5a 0x24743c747ad8b76 0x175c3fc848d05b6)) (q (w 0x147437884710ac2 0x10cc4048bd90756 0x16ec2f4880b03e2 0x1a443fd85588ac3) (w 0x24743aa838b0472 0x1bc62d186f512a6 0x17a4405815d0629 0x23c50443158b76))) (q (q (w 0x1cac57e83ef06e2 0x1bc45e885050aae 0x1cec18a878f0656 0x1bfc37b86850d82) (w 0x1b3c24f87f90b46 0x13bc26b87dd1006 0x122c13784750ede 0x20142b0894f07b6)) (q (w 0x1eb430888010852 0x20245ec84070fb2 0x17a440581f10866 0xe645db408f8b76) (w 0xa1c08182be83e3 0xccc2fa43158b3e 0xfc61f886e28733 0x272a219c2691179)))) (q (q (q (w 0x15122b0c6c1112a 0xfc42a74235846a 0x282c56443f18a5e 0xe2434386a28a8b) (w 0x11c1ee825707ea 0x12fc2198b871312 0x16a424f852f04d2 0xf3432a44338a0e)) (q (w 0x16fc2e08481174e 0x1c4449288d90bc2 0x16a432e89c71142 0xb3c107822c8bd3) (w 0x1d5c0558778845b 0xe0c0f98b20859f 0x42421e843b0b06 0x35406c860083e7))) (q (q (w 0x1a1e05886b48c23 0x12d20bfc17f0fa5 0x1a8e2c881a706fe 0x164460f83011391) (w 0x1b3e24189328d6b 0x8d626582350585 0xb0e06080c90d0d 0x1f9a265c0610ead)) (q (w 0x29cc54446f180c2 0x104c22d833e8e57 0xf9c226898c867f 0x178c2f082230a96) (w 0x228437f86850696 0xf342dd8add0dea 0xbb44bf85a916d2 0x27d2111c6f7112a))))) (q (q (q (q (w 0x135c343476f84a2 0x1eb62af898a8f1f 0x16fc29e83cd0db5 0x170422685a913b2) (w 0x225437f86850b52 0x168c37a88a10dee 0x14f613685f507ce 0xbc41a582050b7d)) (q (w 0xbcc4ed834a8db7 0x3f407c47af864a 0x14e20b805281f3 0x1ad23e0c59f1641) (w 0x26e404846b58672 0x106e2c3841a8123 0x4021d7c4f5075d 0x13dc29841018b36))) (q (q (w 0x88613a82208a63 0x9222cdcc131871 0x167c36442498af6 0x1d94059880c8d93) (w 0x1f4e27a89448fa3 0xfba126c2f10499 0x2c34347d987f6 0x1fde0f68a5a8fbb)) (q (w 0xdac1b680b70d79 0xdb660f82ba816f 0x75a1d1c3a31069 0xbe445841d795ea) (w 0xb2416382ac8d7b 0x7400d864e8593 0x2d144cb81d90856 0x63c24f8275036e)))) (q (q (q (w 0x2f9403088568037 0x1fee1ff849c8c9f 0x200619588c90c95 0x193c43a84491901) (w 0x1b3e19586ce8c9f 0x221a2d2c9070b49 0xe4443b480389d6 0x274c5df81d9170a)) (q (w 0x1894314892913aa 0x1fd402f8713022a 0x1e1c428888109e2 0x20340b481710e82) (w 0x6740898a110fa2 0x10f462680d30032 0x167c3ed89d7033a 0x201650785710ade))) (q (q (w 0x28a415f84c90399 0x6944e944c9886a 0x1894314892913aa 0x111443041a5822a) (w 0x20fe22287648c53 0x4fa438c4f10fe9 0x1b4c36889c10e36 0x95c47e488b864a)) (q (w 0x1f1407e8a32914b 0x18cc430847b1046 0x20dc19586cf1266 0x1e9c0e787db02de) (w 0x14bc272886d02ba 0x29fc26d8877110e 0x22b643884eb02da 0x218423d8aa11045))))))) (q (q (q (q (q (q (w 0xcac36789330c66 0x22b4297816f106e 0x1394436815d0f4e 0x29fc44384db10ee) (w 0x1b3e43884eb02da 0x1e9a456c25306a1 0x14bc31948b182ba 0x18cc272886c8c67)) (q (w 0x200c4388327064a 0x6dc29786dc9177 0x1743688220917f 0x2d1415781d90cde) (w 0x20344368275031e 0x1b3c3b28a1109ca 0x21c40db88bb106e 0x2814057822080bb))) (q (q (w 0x1b444ea866b1252 0x17431440af8cde 0x1e9a02ec6cf0eca 0x1d9402e80db02c2) (w 0xc9c45d88370d9e 0x88645c891080bb 0x1f42193c3c9075d 0xf262cc80a114ee)) (q (w 0x18a643086cf107d 0x1e9c0848a331799 0x21b433d852f0b72 0x88426d84e510ee) (w 0x16843ed8851116e 0x1744118871039e 0x7b4264467b9006 0x2cfa264c43f14c6)))) (q (q (q (w 0x1e9c0d78109091a 0x139443685b900c6 0x17441188510a5e 0x200c129867b101a) (w 0x69241fc62910e2 0x29fc02f8a3d0a16 0x10d400c84030e82 0x13245ef80d315e6)) (q (w 0x1c4c43684890916 0x1394402856f0ae2 0x203441f88370442 0x73c42888810cf6) (w 0x208c2cc86cf0eca 0x14bc438854900ba 0x200c31484db10ee 0xb44cd87d0834b))) (q (q (w 0xb6050837b074a 0x10fc2b78a0f0791 0x6942cc86cf15e6 0x1e9a1e4c05d1046) (w 0x67408482210b72 0x2f7c436848b0882 0x14bc1e4802d09ca 0x1b3c4288a1917da)) (q (w 0x69402e88230b32 0x1f42016c80310e2 0x18a21e4c1a50d9e 0x13945c0402d805a) (w 0x13262d088b704fe 0xcf43698aab0575 0x14bc436810f117a 0x61c00382530cf6))))) (q (q (q (q (w 0x88453b84e51452 0x9fc4cd82110992 0xe0c1e488b714fa 0x28426d8877005a) (w 0x208c2cc8803034a 0x21c40e786cf00ba 0x9c2016c7db0b42 0x1fdc0f4820f09de)) (q (w 0xd14063819f0536 0xb6c52982b080bb 0x67c02e829b035e 0x20dc4118323018e) (w 0x43e16d894a80bb 0x3f402e8bfb0fe9 0x1d04069844310c2 0x20dc0ae87a702da))) (q (q (w 0x18a02ec16502de 0x110c4444063836e 0x2a1c11541a5805a 0x265c17a8900841f) (w 0x3ec07886b28423 0x31c05f8c4c8443 0x7f441b422b84fe 0x1e9c0b6816f0e82)) (q (w 0x77c443805702ae 0xe4c21d807909de 0x218411080bf0d66 0x10fa02bc0c7034a) (w 0xe4c02b8b9512ba 0x31c05f82210d66 0x88202bc1a510c2 0x15c5dc829b033e)))) (q (q (q (w 0x88202bc1a510c2 0x6944308bb900ba 0x252c41b405d80f2 0xe4c305882302de) (w 0x31c11080bf0d66 0x13c4444805705b6 0x17445881a510c2 0x22a202bc4f11112)) (q (w 0xb4444405d84fe 0x9440b6874082af 0x20dc3fa87a70eaa 0x15e0ae815700ae) (w 0xc8c2d1894917a1 0x15e0b7805683bf 0x2e620feca170c25 0x2d0c4c04221893e))) (q (q (w 0x9c644a86c10a26 0x16b217ac25713e9 0xc8e170831f069e 0x12fa1a7c47b15a1) (w 0x2d421c9c5330366 0x2d621e4c2e104f6 0x99c3d444c994be 0xa7437987fe84cf)) (q (w 0x20242d0846f0ff2 0x11943d7429d8b6a 0x28e051865688df 0xa7626d84f10539) (w 0x261a299c38309a9 0x2d4c32845b58a22 0x1f32305c2f1048e 0x122c51a4629853a)))))) (q (q (q (q (q (w 0x1d32359c3950cf7 0x2092367c6291276 0xa7440586cf099e 0x23c40686290e9a) (w 0xa7651087c4811f 0xac21bbc68b06ed 0xc940db8af11682 0xff2267c6ff1382)) (q (w 0x225457043bd877a 0x270432681d68c53 0xbe45f441d78362 0xc04047468b8172) (w 0x9d41758c8a8603 0xc2c04746cf8172 0x1b4e1e389bc8617 0xc940db87ad0db9))) (q (q (w 0x1c4e22487648de7 0x614008474180ae 0xcb4166418580a6 0x2582166c5b104f6) (w 0x3094248474d8bde 0xb042f083e70c6a 0xf9c2a584908f53 0xb042f0834b16d2)) (q (w 0x271c450867f0e22 0x1a1a248c65d1252 0x290c50141f183e2 0x1eb613e87b68a97) (w 0x21723d7c1a510c1 0x1f3650887b7888a 0x9623e8c4450ec1 0x814218868900be)))) (q (q (q (w 0x2bc00d81d909ea 0x63c32f8b2d168a 0x16f200dc1b704ea 0x2bc55342598cce) (w 0x11ec2f340af84ea 0x76452781148bcf 0x198c33289d50c56 0x5bc27587d08d13)) (q (w 0x13ac3e687608fa3 0x17c34447cd82de 0x1cf42b880ab0ad6 0x5a40b88a0f0f06) (w 0x63c15488870b32 0x13c427288690fe2 0x13ac3b087d110ba 0x15c63e6808f02de))) (q (q (w 0x21a426d801b10e5 0x207c27887f109ca 0x1d843e6808f0ae2 0x6e1a2816f09d6) (w 0x15c600d84491109 0xc3e5f1898f061d 0x78c1c888530d0d 0xbe423289768d13)) (q (w 0x1f460b787608f9b 0x1f423edc1650f05 0x11243b045718ae2 0x42c08186868fa3) (w 0xae410782848fef 0x83e60f859f1632 0x2a1c18c82d116b1 0xb461f68bd2850b))))) (q (q (q (q (w 0x1d0418cc91f1301 0xa1424a83d90a0a 0x135c01482d105b6 0x10d4005837b186e) (w 0x167c203848b0912 0x5a41078c1f09de 0xa601a85f90012 0xa121eac3d50a55)) (q (w 0x156426b84c904fe 0x101c2fc803506b6 0xed423c826e850b 0xfba1f6c5470756) (w 0x1d021f7c38d0916 0x114c263859306c2 0x15b424e82b508b2 0xfbc00584170912))) (q (q (w 0xfb42ac85050a42 0xcdc60f83390116 0x14168817106b2 0x5a42fc81610b3e) (w 0x101c26b80350012 0xfb42ac42b589de 0x307c19c8355042e 0xcde20385f9006a)) (q (w 0x156414281ed07d9 0x17e42cf8407006a 0xf5401488c6850b 0xa601a85f9042e) (w 0x5a419b835b0509 0x85c2718028842f 0x135c004859f05a2 0xad2014c5f909de)))) (q (q (q (w 0x5a4014833709c6 0x1d5a014c4d70012 0x5bc22482178886 0x15c400d8029050b) (w 0xad622187788053 0x4c00786fb0439 0x28742b683fc85a3 0x4219bc59f0206)) (q (w 0x167c08580530882 0x28240b8807a80a7 0x138c26b80b706d6 0xa9c19b836909de) (w 0x1224463435580a6 0xa14168835486b3 0xd5601485710036 0x99429084d70d59))) (q (q (w 0xd40b4820f03da 0xb441d584070bf2 0x42c08183ac841f 0xd5414282d1041e) (w 0x23a014c5710052 0x82414b420f8cea 0xa1617b898104cb 0xb4619783350c69)) (q (w 0x176a1aac0570ec9 0x17ac04c435b85ba 0xdfe1bf800a87ab 0x23ea1f6c55f16d1) (w 0x11d42eb44178b52 0x3e450380b088a7 0x11e613f80c7017e 0xa4a263c2f10cb1))))))))) (q (q (q (q (q (q (q (q (w 0x2a742e243ed87da 0x14ae03087788993 0x299a2c9c15d0f45 0x1fdc0f843398672) (w 0x2c40e5895683e3 0xc7c30240b183e2 0x21820f8c27705ba 0x1f0a302c8290fca)) (q (w 0x19d628386c1112a 0xbe42b584650991 0xbac05589368993 0x2cc47b89ec8d5b) (w 0xc7618e83c88df7 0x1a1a1e4ca1315c5 0x1eb4158474181f6 0x1eb615384c5055a))) (q (q (w 0x18523e1c0611051 0x1404047461584ea 0x1d063a0839c8a03 0xe763a080f10739) (w 0x1f843a0cc110fe9 0x20a417987788ff3 0x1f7600887dc8fff 0x27ea06ec0dd0f59)) (q (w 0x22ac15681d30a16 0x74e06989f30f5a 0xab23eec0150fb9 0xc942b2855d0f96) (w 0x200e29a87248f97 0x132216ec2dd1361 0xffc3ee44c98cce 0x19fc38886da900b)))) (q (q (q (w 0x116c49489c70922 0xa9c262888f08c2 0x124619285a905da 0x16fe2df866117d1) (w 0x2962404c46515c5 0xbe452c480b912a 0x20964518ade901b 0x5943b0483f96ce)) (q (w 0x1e6c246885490a3 0xa4c21285c290a7 0x158649488950ac2 0x313c0f083e51179) (w 0x170c43f878108c2 0xf0c0f043e58a0e 0x2e9a0f0c54f0aaa 0x2e342a786910402))) (q (q (w 0x1b0c37385271552 0x1c2c3868b631142 0x127c57188af0e0a 0x16a4283852f04d2) (w 0x225420885608403 0x137432544118a0e 0x25dc35e44dd8656 0x1b2a2aac46505f2)) (q (w 0x2b8a2b0cbe30666 0x80c348c895189e 0x2b243728a370d9a 0x67410c8383035e) (w 0x121418d8335065e 0x8665b38aa908f6 0x1d2a184c309011d 0x5bc3a546bd888a))))) (q (q (q (q (w 0xe92438c4450d97 0xfdc137838d1792 0x122c207811500b2 0x169c2f387fa9153) (w 0x22a45fa84710baa 0x18ac38e888f05b6 0x270449486a70da2 0x2cc335866f0ce2)) (q (w 0xccc2d280db1786 0x1f7c2cb83d50e96 0x161c01a86f102de 0x5843c685f70fea) (w 0x1fc426d87eb0a5e 0x5a43b645a589d6 0x1fac5b3871713ca 0x13ac3f885a509b6))) (q (q (w 0x6722f3ca11011e 0x151410c439f873e 0x13940ce87e90706 0x1b2c2b087df141e) (w 0x136c3f587ed0fc6 0x5843c684eb0fe2 0x866508808f0b4a 0x86610c847b0bcd)) (q (w 0x86610c88710fcd 0x28e0dd81bd0145 0x1fca0dec4430fcd 0x1d2c10c85458892) (w 0x1e322d2c16f0ac3 0x310c25445e783e6 0x228409f46cb8a16 0xc9437f86f51382)))) (q (q (q (w 0x1bc62d187f2827f 0x1fee3f984490e95 0x1d322cac48b0b29 0x314047474d880a) (w 0x21c654c808e818b 0x23a141c283011d 0x2b9c2a9436f86de 0x66c04748a98a6e)) (q (w 0xa86150808e8337 0x23a0d1c1a3011d 0xa7c04742a5854a 0xc1e183808e853f) (w 0x23a151c2a3011d 0x324047429b8536 0x33e14580ce8193 0x23a060c0c1011d))) (q (q (w 0x31c04740bf817e 0x162e2c5808e818f 0x23a2c7c58f011d 0x67c04745918b22) (w 0x9fe13f808e833f 0x23a182c305011d 0xa6404741a7834e 0xc4e189808e8533)) (q (w 0x23a188c311011d 0x26fc04748af916e 0x22de54b808e9163 0x23a2d9c5b3011d) (w 0x29f404748bb9352 0xae015808e9193 0x23a468c995011d 0x28ac04748d794ee)))))) (q (q (q (q (q (w 0x23a6530808e91cb 0x23a47bcabf011d 0x2c6404741298252 0x240655e808e91f7) (w 0x23a119c233011d 0x246404749079506 0x5de0bb808e9217 0x23a486cbff011d)) (q (w 0x1dd4047490f9716 0x1ed614587b48eeb 0x23a066c28b0199 0xa2c526491994a2) (w 0x247e496808e9237 0x23a403c807011d 0xa2c4dd459b8b36 0x24b61458c14924b))) (q (q (w 0x23a374c6e9011d 0x106c047492f956a 0x24ee1458c868837 0x23a0fbc1f7011d) (w 0x248c04740a7814e 0xf3e1e7808e9247 0x23a1f4c3e9011d 0x1ad4047493f9422)) (q (w 0x1f4e14587d28d6b 0x23a351c6a3011d 0xa2c06f42c38586 0x17602e808e81bf) (w 0x23a02bc057011d 0x11e4047422b8456 0xd561aa808e8517 0x2ed2047c23f011d)))) (q (q (q (w 0x5bc3ab423f84ea 0x14bc29344798892 0x11fc1684945893e 0xf9c18b42d1890a) (w 0x25262d485e10582 0x1b9c37a88a10341 0x3fc35d41a18dfa 0x139442a4105820a)) (q (w 0x13c43f38c5d129f 0x215c0898169059e 0x90c4c2495189b6 0x2b9c57c495b8376) (w 0x28fc2a78aa5058e 0x1b9c37b88950632 0x228446c826d0dfa 0x16a42d18ba30dea))) (q (q (w 0x25861a2893c92bb 0x1e624b7c3b10b79 0x1834559497180c2 0x20161fb88048c1b) (w 0x157c149866107c9 0x1b8c36682910326 0x81a1f2c2ed0822 0x2bdc3218115007a)) (q (w 0x271c2ed80010ca6 0xf942df8b690e22 0x2cc28383530486 0x19fc1488193093e) (w 0xbb420886cd0c4a 0xf647989e08003 0x131a0c9c1690f09 0x3024344420785c2))))) (q (q (q (q (w 0x22541f642918722 0xe3c3d243e59252 0x5c05b86ee87db 0x15b41de843e816f) (w 0x6160ca8185021a 0x20ca1dec5a915b5 0x11c41fe44118ae2 0x117c07644c788d6)) (q (w 0xaac2b18ac481db 0x1bd44e0845f92a6 0x106403445718dfe 0x1a60b784230882) (w 0x15dc2c182830309 0x69603081a4830b 0x1c4a211c8df0f5d 0x167c08484231442))) (q (q (w 0x108e3d787a71046 0x108c01a816f05b1 0x12342cf86ae85b3 0xb643c9880f0f86) (w 0xca419a83310846 0x15fc11a42d98636 0x136c2248834846b 0x67412d82a08847)) (q (w 0xe0c25d86028b7f 0x15c60db85708977 0xaba301c2b50f09 0x7aa157c1b501ca) (w 0x27041a68c0f0592 0x18ca0f5c3250d0a 0x181442e42c9864a 0x215a319c5eb0be6)))) (q (q (q (w 0x218412884db0e8e 0x1a26275885c8c87 0x44439a8b710c86 0x4740ae816d0f32) (w 0x44627887e7127a 0xbb43bc845310c1 0x2182229c2db05d6 0x323440a8b710ffa)) (q (w 0xbac270885d04a6 0x1a22321c7790142 0x317440a8b710c0a 0x30c047864310aa) (w 0x13c43f381110142 0x136c42b893d068a 0x1d4a002c06f000a 0x275436281d9003a))) (q (q (w 0x114c30b86630856 0x760db865f0a0a 0x3e430280df10b9 0x18cc00e881516e2) (w 0x136c42b87e71342 0x13c41a28855000a 0xb24344401d90be 0x136c42b84f10fce)) (q (w 0x9a417f408f90aa 0xfa443082bf10ba 0x2dc407c859904fe 0x215c00e808f102a) (w 0x215442f800509b6 0xc6c49a8b68800b 0x6bc15f82b904fe 0x14bc2d4826914ca))))))) (q (q (q (q (q (q (w 0x2094554401d8a0e 0x1394002893c811f 0x2f9c27e400590be 0x1b4427e40df8abe) (w 0x14bc088c66f0dba 0x1b720ecc325135a 0x1e6217fc1b7064a 0x44455343e982ba)) (q (w 0x138c42e442b836e 0x1816002875504a6 0x1230bc283053d 0x18143f34633929a) (w 0x6bc59c460589d2 0x205445882b9030e 0x142c8831b064a 0x1814063879705b6))) (q (q (w 0x19c08e42b98c66 0x69c14187970d76 0x164415c829b053e 0x1cd20d3c60505b6) (w 0x1e640d3825102b6 0x13a43f341a78c0a 0x247400241a7834e 0x24f40ae8799034e)) (q (w 0xae623c8828834f 0xac4022827d01d5 0x187c0db85711306 0x1bfc4e086530a62) (w 0xbb430640eb864a 0x17a438889ea8c0b 0x27122f4c5a9138e 0x1ca2306ca8b0656)))) (q (q (q (w 0x13741dd878d02be 0x187e5b3871d0d0a 0x59c3c684a71621 0x187c3fc863382b2) (w 0x1c7434285bb0fc2 0x864378461f96ce 0x2d9c38c89470c3e 0x6fc200827e8c3f)) (q (w 0x230419280470f82 0x8943c6855f0636 0x280c2f2854b035e 0x13fc3738b0918aa) (w 0x1bf44e389531142 0x1fb42d186ff0dea 0x254c36442258a5e 0x42418d8a030ab6))) (q (q (w 0x17944608c550f1a 0x6fa200c7e70a5e 0x82c1a54047808e 0x1fca0dfc24f0a9e) (w 0x1f84112854f89ca 0x187c0d287e70b4a 0x187c27087f08c3f 0x1a262fa87f28c87)) (q (w 0x1a24195815d0f19 0x2ddc400878c8d13 0x5ec16d857b0b4e 0x146c2f7890916de) (w 0x6943fa87e70b1a 0x1fc43a586430d12 0x13843f9451b8c3e 0x146c30f87f10892))))) (q (q (q (q (w 0x187e2d287e08a37 0x13443f5451b8a36 0x7cc460451b8a36 0x14bc4a987c90636) (w 0x175416d834c8c87 0x17843fa85a70bd6 0x8643f0852f1552 0x1b8445086eb0d0a)) (q (w 0xcac2f388c08d13 0x1b844a986890636 0x8643f085970a5e 0x22a43ea84fc8bcf) (w 0x1bd445089530a5e 0x313a344c6fd0dce 0x1e342428241049a 0x16943f08159161a))) (q (q (w 0x59c39487e30fda 0x1a1428d84650eda 0x7ca126c5a30dfe 0x1e343ef81f38b3e) (w 0xcc618d83350662 0xcd643d81f31181 0x1bd44a9847b0f1a 0xea2357c31b0b46)) (q (w 0x1abc364c47f090a 0x2aa416383310cb2 0x1f8c3f6852f1746 0x1bd4450895308f6) (w 0x26ac2d485c10416 0x82e2d186f7112a 0x93410584e30fe1 0x82e26887eb0a36)))) (q (q (q (w 0x93610589090fe9 0x15ec21c83830c85 0xcc63f885d90ae6 0x1f243478b6109f9) (w 0xd1c1ef861d0bc2 0x29042a68c311122 0x1fb450b83310a0a 0x22844a9842908f6)) (q (w 0x168c37e86e70dea 0xcc63f8852f05b6 0x18742ad868f0a4d 0x13f21a3cb290bc2) (w 0x187a10fcae7043e 0x146c16d824d0662 0x1fd42c684d10fd6 0x1d2a126c78d0416))) (q (q (w 0x1f7c480829d0bb6 0x228437f89c70a32 0xc6c19a429d8dea 0x10a423d87ed068e) (w 0x168c37a88a112a6 0xa72198c52f0f1a 0x129c2f087e10636 0x15340af855b075e)) (q (w 0xf8c1ef8a45097a 0x254c23d8331074e 0x1bf437386f51142 0xa76297878d0b46) (w 0x816102871510f5 0x1b9c102889110f5 0x1782102c5a30dfa 0xf14131844f05b2)))))) (q (q (q (q (q (w 0x1a2410f83df1482 0x1f8c2978205053a 0x1b9c37a88a112a6 0x1fc2102c5a30dfa) (w 0x128c12682051736 0x13443f5851b08f6 0x30c2102c20b0fea 0x6fc1a386891906)) (q (w 0x254c37f86850656 0x1bf437386f51142 0x2e6c3f8861f0a5e 0x1fd4102847f090a) (w 0x1f8c3f685a30416 0x10a428d847b0946 0x6fe2a784d10fd6 0x1e34222815d0e95))) (q (q (w 0x6fc3f382058906 0x229c0d241bf8a36 0x267c021889c8417 0x15743c4840e8087) (w 0x59435e421f8a5e 0x22544bf87f9049b 0x6fc22c8a030e2e 0x136c3f5821900c2)) (q (w 0x69422187f30b52 0x13ac3f84205840a 0x81622187f3040a 0x6fc239846d17e9) (w 0x1d2c272854484c7 0x25fc37c86f0853b 0x1fd43fc81bf08b2 0xdf4604433189ca)))) (q (q (q (w 0xfdc22080f10d3a 0x11ac2638bf5066b 0x2d2c0df87ab08e2 0xdf610287e7053a) (w 0xe9e2d189e50ded 0xdf414e816f0661 0x98c1fe83348663 0x2d2c198847308da)) (q (w 0x6fc10287e7053a 0x13ac3f941bf8f56 0x5943a58449040b 0xa760b2856084c7) (w 0xcc63f584db0a89 0x6fc3f4847b0866 0x78219ac7f10852 0x136c2c587eb0bce))) (q (q (w 0x59c25385450fc6 0x2da443f8461066a 0x1d2c57189b70f02 0x141c14e87e102ca) (w 0x98c3f881bf0fd2 0x1a1431943358b52 0x98c3f883350e22 0xcd63fa829d0fc2)) (q (w 0xcd422c82010661 0x6fc3f487ed0fea 0x1fc40b2874b0852 0xcc614e87e104c6) (w 0x19f423d88a10801 0x1fac4028633093a 0x10a426d85eb07aa 0x98c14e87e10fe2))))) (q (q (q (q (w 0x1d2c2a2833108ea 0x28fc348426382ca 0x16a44db887f1862 0x1b9c37b88950a0e) (w 0x9343f3429d8dfa 0xb84348424d84c6 0x98e38b8243049e 0xe92102c4430409)) (q (w 0xdc403a84090a66 0x111456c87290e96 0x1c2c34286c305ea 0x1f843fc85c30e22) (w 0x1fcc26d82190fd6 0x8143f88507037a 0x10a403081a508ca 0x9343b681bf0fd2))) (q (q (w 0x6f6232820080eb 0x1db40df87e90fda 0x136c3f58075049a 0x8163f882190fc2) (w 0x1f9c1028be50fe9 0x1f34535420580ea 0x1aac21385650aba 0x13ac10242f58e1e)) (q (w 0x2fd2198c7fb040b 0x26422081d112be 0xa7a19ac0750fce 0x3f408b87df153e) (w 0x2704450833501a6 0x1bfc37a82db0b1e 0x1db42d1891d0e62 0xcac10287f3049a)))) (q (q (q (w 0x1d43f3815d0f1a 0xcc619885a50fc2 0xcc43fa87f9145d 0x1db42d186f7112a) (w 0x169410287f3049a 0x1d0423289d88663 0x9343b685ef0fea 0x187c19882050fe6)) (q (w 0x14bc1f181fc849b 0x8943b582551592 0x6fc3f487ed093e 0x9343f880750fce) (w 0x1bdc36086ff0d0a 0x1b9c37a88a112a6 0x6fe10287f30dfa 0x1e343aa816d094d))) (q (q (w 0x9343f8839101ee 0x11243a580750fce 0x1faa03ac2050fe6 0x1fcc2d18075037e) (w 0x24aa03ac61f040a 0x18423c41bf88e2 0x7f62658061000a 0x13c44a385a30ec5)) (q (w 0x19142f280750e32 0x7ec10c42058a5e 0x34c47a876309e2 0x11ec24e84c70876) (w 0x10442978749040a 0x5843a28333068a 0x5bc2f88099100a 0x131c58f41fb83fa)))))))) (q (q (q (q (q (q (w 0x11ec2af849d055a 0x270445089270bc2 0x14bc2d186ff0dea 0x344280804c840b) (w 0x10dc21a86e90afa 0xc2c2f884951286 0x8143b140d18b1e 0x1d1419981fb127e)) (q (w 0xd14208880502c2 0x7f40b780990e92 0x131c49541fb8be2 0x10e2102c09907fa) (w 0x175c2b9857b092a 0x6ac15142198ba6 0x13c0868007012e 0x6142ab844107de))) (q (q (w 0x86428f851d108a 0x31c4185858f040a 0x138c3ac84ef00ea 0x1d2415381fb080e) (w 0x196c19981610132 0x13e2f881fd02de 0xc2c069896d047d 0x25e2eb817905b6)) (q (w 0x22840d785791215 0x2bac37a8a23031e 0x1d402c8a790b46 0xf4c3ac84df074a) (w 0x11ec26b80970a46 0x21141ff8471093a 0x136c1c880690ec6 0x584199804f0eb6)))) (q (q (q (w 0x5a40b887430cb6 0xa9c0fe816f0132 0x1c03d404f8be2 0x15ec04080490436) (w 0x4dc33540498722 0x1124461886b17c6 0x1d402481770166 0x136c1c884df074a)) (q (w 0x13c0898345054e 0x148c23883ff0a0a 0x13ca024c17107a6 0x2d3c08a406997ca) (w 0x2041ae80d30636 0x150c1ae40978b96 0x161431185cd1126 0x34c21b809d022a))) (q (q (w 0xc0c098409d8832 0x15a42bb85d5013e 0x2cc04b809d087e 0x25e20c8113019a) (w 0x25c06880811215 0x1a403881e7009a 0x26402783a500b2 0x11c424e83d302c2)) (q (w 0x14742f8816907fe 0x1a629180490942 0x178a04bc4490f49 0x21ac1998acb1416) (w 0x226c3ce409d9186 0x27044a988a10a96 0x2742d186ff0dea 0x148c0b0804f0b4e))))) (q (q (q (q (w 0x11ec1a2851d0822 0x127403483830092 0x13c42f883ff08e2 0x2f8c2a5879c813b) (w 0x1bd44e089531142 0x2b2a04fc5a30dfe 0x21ac1998ad5168e 0x5dc13a809f1186)) (q (w 0x58402784f1013a 0xd1428e84110a46 0xffc238849d08f6 0x1a41c180490be2) (w 0x1cdc5df808480d3 0x4cc31d88650ef6 0x2b5433586711252 0xa9c26280db0666))) (q (q (w 0x197c3cd408584ea 0x201c05980850f3a 0x11ec024806900ea 0x148c24e816902e2) (w 0xefc1ff816108e2 0x126282804f0be2 0x79c294834306b9 0x341d2807b09de)) (q (w 0x5840b8804d0702 0xe342f8826f0b9e 0x152034c05107ee 0x12c41d24055800e) (w 0x1a400684e900f6 0x5c40b08055009a 0x1441c683f70882 0x13c08982a70092)))) (q (q (q (w 0xccc4668ad48093 0x112413a88c3111e 0xb6c1858be5009b 0xe34245819d0432) (w 0x12402785f1068a 0xc2c5ae804c80ab 0x11c42eb817b05b6 0xd14024805500a2)) (q (w 0x11e2024c04f0be2 0x136024804f088e 0x104027806112a1 0x13c420d8049009a) (w 0x1242f8804d0082 0x1365a084c28093 0x2b22027c4890f9d 0x167c50c405180e6))) (q (q (w 0x254c450808680ab 0x13443ad40698a5e 0x16a43b081f50a5e 0x1ce27287630eca) (w 0x1cc03dc5490051 0xd418d84e50ec6 0x1d0c44a880880e7 0x6c55481690e2e)) (q (w 0x6e3ac84db0eb6 0x168c042c12f1865 0x6c3b1807b0ec2 0x1cc3ac875d0096) (w 0x6e18d80350eca 0x1d12039c4d70ec1 0x1d0c1de807b82b2 0x144c17982e11142)))))) (q (q (q (q (q (w 0xd844ec86f50a22 0x12c039875b0b46 0x1ce00d87510636 0x1a141388b0d189d) (w 0x1bfc37b85390a76 0x1d6c24f85a304da 0x1d4418d875d0096 0x1d8400d807309ae)) (q (w 0x21e5e8871e80e7 0x1d8404ec4e30eb1 0xa743ac407380e6 0x168c297875b09a2) (w 0x1d74025807304da 0x1ce00d87510636 0x12fc25e8243008d 0x3460308734813f))) (q (q (w 0x94c034867d11f9 0xc9426d885710ba 0x4de1548814821b 0x5de02480351029) (w 0x168400289510ead 0x4de09b85ed0836 0x1d5c0598937129d 0x253a0bcc5a1000a)) (q (w 0x5e42298505029e 0x136c42b80b30a5e 0x20a4275885d04a6 0x16840028757026e) (w 0x248a0bcc5eb00ea 0x4320bcc1790bd6 0x20a40bc8815036e 0x136c42b8075026e)))) (q (q (q (w 0x1782086c4f109d6 0x3fc22b41379206 0x3fe48388710d0e 0x7d20bcc0b905e9) (w 0x1de20cec5590a5a 0x5b43ab41e782ca 0x2f4439a844903eb 0x1a1419584ef00ea)) (q (w 0x5dc41485a30dfe 0x5743cc810d10be 0x7f623d839883f7 0xa82102c3f90749) (w 0x185a10cc0bf0506 0x3f4474421b817e 0x3c407d884e844b 0x8fe273807481e3))) (q (q (w 0x12ca032c06500e9 0x2032126c867031e 0x209c03a426f8b52 0x78c3c7427189e2) (w 0xa761638b288507 0x2074154c3e70a61 0xbd616c8c24858f 0x215a181c3c5075d)) (q (w 0x13ac343430b89b6 0x1e9c5f280968663 0x6fa04bc7a712e2 0x102c3d841bf8bde) (w 0x7bc0468368866b 0x672046c68706d2 0x13bc03a41ef8a0a 0xd7620388048687))))) (q (q (q (q (w 0x3162082c1090209 0x13ec3e9436989b6 0xe061fb83ee86fb 0xdb219bc013066d) (w 0x5fc1ce436d84fe 0xe3627a851482ff 0x1d1a079c53b01e5 0x14dc401439984ae)) (q (w 0xf4e17683e4873b 0x30ba058c7f70161 0xbe40bc43df8b52 0xf9629785b882f3) (w 0x1d21f7c4ed00e9 0x13c403a419b8336 0xfe6269807487ef 0x1d21ffc4e900e9))) (q (q (w 0x137c03a440189b2 0x97612e80748817 0x1d203cc07900e9 0x67c03a406d80da) (w 0x70e0e18074833f 0x1d20e3c1c700e9 0x79403a407180e2 0x7160e2807483cb)) (q (w 0x73203ac1e900e9 0x73c0d541cd839e 0x7a60e7826a8357 0x1ea20e7c1cf09e5) (w 0xd0c343426b89ea 0x77c19a87c6881f 0x1a1c07b878b016e 0xee41d6836b011a)))) (q (q (q (w 0x1a8408980170766 0x103c22186bb02de 0x236198884e802f 0x5e046821d002e) (w 0x2363c28c35148d 0x1d6a0efc99910f9 0x210a10ec4db18fe 0xcc61da83ab0fae)) (q (w 0x13a0bec1c502f9 0x2c00b404f8916 0x194a005c0150022 0x565ab883106ee) (w 0xce1eb80330969 0x10ea19ac31910c1 0x34c23d855b108e 0xccc44e85c90bc2))) (w 0x22844a986ff1382 0xdae29785a30dea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,20771479608898945047775162538559602713),(1,421964425521710937570674693505602948218884),(2,117658012811350),(5,14631420108),(8,119860593524871),(10,3434459052926356048874098329712725972570243076),(11,9798992004),(13,869299743725125656),(14,609121813219240698730718732353),(17,4612163435725708501021),(18,37783101291044110716018729),(20,106115153993840),(21,103363288014900),(22,16913473660),(23,108312164221061),(25,73752924623204367513788549),(26,16980123831),(30,11843102459536431374361),(32,139104865665144),(33,1396149973036736519),(35,262464748901864310168371920935),(36,16980123703),(37,548888),(38,108207052178212438113828887),(39,1117015317564457080),(40,4501514517374651056198),(41,118211191693447),(42,120410953269431),(43,138548733771828),(46,968374536339898420),(48,2072663),(49,33249260523575288963399721),(50,84121834545192),(52,1860048775423705126),(54,84121834528808),(56,9195003944),(57,7047480478460130828312),(58,792724804889280552),(59,1116968032187777040),(60,10268778536),(61,86321863573528),(64,138003139313814),(66,7646946311375637246953599611191320),(67,96719674027922826310524952),(68,8892371093253319286929),(70,5760818392850275264668853774811167),(71,4612194981816908103740),(72,4612194981814492127285),(74,126033542186047456325828627),(75,86869740339225),(76,140754468692183),(77,74960115971417532077940758),(78,132501352513560),(79,3991987216445864939026228519325764451024863272),(81,2150190453584585946951140925186069),(83,77380587593326032367927348),(87,31133566376633007601950745),(88,72544072541014339292790897),(91,64986847011609844342243352),(95,84122639949876),(96,86321663205428),(98,86321931657268),(99,84122639835188),(100,86321663090740),(101,2535563672459985595237813312790574),(102,85772108734517),(103,702643465285042229),(104,139102583390224),(107,1396149973036507155),(110,65969227100266820102851095985805008900),(111,4538394494720771809318),(113,1396163717401862163),(115,1396198901975277621),(116,136349978918936),(117,282115123793457173736582692794464687374618974457413656),(118,170159628649101209790013394910390052438045),(120,9150553418602596302968),(121,549495786166476847),(123,118210788843673),(124,824242854582845526),(127,5050914267212664854467792319053876),(128,8523395679379462021252),(130,824246153117728854),(134,139104932773974),(135,851246854389030943),(136,11474370266435361890342),(148,968361341596360756),(150,2150158270771006118226982751887364),(151,113945870693662265891635229),(153,1032519373351505834276999733268),(155,4501514521223411400766),(156,708130115659372115451963482134),(159,1697917537020731414),(160,262466260059102798556430442500),(162,136349978918999),(167,279807698323486957053413761044),(168,1720437184223666223),(169,8781690632659889864870),(171,16912449656),(181,3468280653922062213140),(186,9445872508951535780027),(187,139102583791702),(188,4612100386980863844381),(189,1153060609405583580),(190,7932991765036909256744),(191,8855477608954727702660),(192,247610979993484076435887955972),(193,4612194981816908087344),(194,64987289895621940714078260),(201,136352394838044),(202,135254360342735),(203,10773132750418941878276),(204,762647537650246963435265237012),(205,95118829191208),(206,633898146602546530434740592702),(207,90718635196456),(208,1697925786579361840),(209,95118292983860),(210,1015895),(211,1031441972680376372),(212,8523395679381877997679),(213,1026915284114505769),(214,4612194981816908365865),(222,309519165886922851918119706653),(223,139104395829436),(224,262474118076966323544475885574),(225,100617059360808),(226,100616522227752),(227,127005875298344),(228,1107986123713929267),(230,1035923583015108649),(231,1117024664420122665),(232,1720513060794449982),(233,2182505645310865408591997754023016060245174422176710991876),(234,106113072873496),(235,15975128093302922223652),(236,4169428067157797150758),(239,8053940326),(240,61146779985817524549330004855967055916),(241,127008022667411),(242,11074084904),(243,117658012532764),(244,7084346957107567919145),(245,8782590399549848612117861386911766),(247,633898145569384717432048689214),(248,3726535069304258691113),(249,886432171444276624987261878375),(250,117657475661848),(251,9445872508950931791924),(252,108205613039440712989982783),(253,1139543211238432854),(254,1004371444500979743),(255,102266259734690),(256,309519165886922851918522531905),(258,8892312537111576248453),(259,15089999660526313381934),(261,47833118138397),(263,633901773896662832674883518516),(264,6247244621162348395399592877989894),(265,75566940623003356736667826),(266,968374535534575763),(267,117657945710616),(268,1098968479300739124),(269,1098981673440272436),(270,136896043286552),(271,115465624749957575640670291),(272,544994935452770372),(273,113945870644100677342052405),(274,9076766458802043297844),(276,1612345298024652847),(277,74356280534688833165500468),(278,105016045478050),(281,1139542110049198132),(282,40878629220683116080474544848105685142),(283,14094924821460748320806),(286,14610298719827592028177),(287,16711983144),(288,1441187618040832017),(292,633901772900421572850433499272),(294,309519165776233357734404497428),(298,13209309965288424874031),(300,309521886043794948979329105940),(301,122060220711091),(302,132503030849576),(305,63639325879209793013382106166174654513),(306,11363685274753373151252),(307,1085469776657268881),(308,13245325257006199382081),(309,519972228317351984283084773371408185507884),(310,68727597809726),(311,208915598319645),(312,9187041560789963472949),(319,12282388532),(320,1616854392995545129),(321,1040449721691324548),(322,14020912673427523215380),(324,7748474768760792842387),(325,69822218280208476723134516),(328,8855477605105967595673),(330,819741997962616886),(332,103914923008052),(333,103365100077108),(334,210014103380027),(335,1098981675118002228),(336,1098976176620339252),(337,9002857882567748780084),(338,1107989974219931700),(340,33854018585813373099032620),(343,11437229051169969790983),(345,126035128835757662777286697),(346,117658214146076),(348,117655865049152),(352,210015110283326),(353,1080950232232017972),(355,63473111530030778348448003184524640300),(356,4169428086949677555753),(358,1878034033922203674),(359,7895909108658213396501),(360,32040039443471537736613919),(361,136353803845657),(362,563000535318773820),(364,68177841610799),(366,2398355985198288879636),(371,37783101313557161721536541),(378,14093870985746221768751),(381,11437445226701668032534),(382,262462633392378466706752110620),(383,4501501006573352706089),(384,869298643609600052),(385,37480722248666069948809260),(386,139100906020916),(387,106115557072948),(388,106115556941876),(389,136903559790678),(390,74357129229031411410845828),(391,4612109387032487518233),(392,139100905906228),(393,139100905775156),(394,118209782268051),(395,262472003637517751443241058334),(396,68727597793340),(398,562985691509088278),(400,14905446628856175190060),(401,563009331411771440),(403,37480722248659472879042604),(408,9150584977888606601336),(410,9298122849997573242940),(411,118211191693459),(412,1040437629077045423),(413,9076798001592829141151),(414,860288145685758111),(415,1878069770399211546),(417,1974312),(419,63477898173746689206588640032519995436),(423,210021686665247),(426,138546787024920),(427,122603936096318),(428,1153054010523738327),(429,1387144423317872665),(430,1786065),(431,175934544551967),(432,68727597793372),(433,17614360255194815450199064448174727207),(434,196820165517379),(435,196828688343107),(436,139104931856438),(437,64984227425315542285066271),(438,74356059173765447081541684),(439,1121499673590276148),(446,1711473419906539573),(447,1031444175261311109),(448,130856313806990),(452,1468220762757849094),(453,14905446628856040898589),(454,33853944789819433645621292),(455,3468280652822080643092),(457,13208377720165357707305),(459,999917328669024391),(460,4612194981814491930641),(461,37783101282017120587538480),(462,37783101327077308130410554),(463,134705074331857),(464,96718677764131257546350633),(465,136353804714048),(467,68727597342749),(468,15053020595190753755202),(471,37480722248663321169739820),(472,115154353777909426801123369),(475,4464404828953300410385),(477,1441214007528095761),(478,7748189984737403504464144032432159),(480,4612235513113841639501),(484,1607853794032132188),(487,8523251546598998745140),(488,136355616063588),(489,15385147566805177770004),(490,139104932815063),(495,14094753692918695297071),(496,1657386792527716400),(498,34155954888292308963631135),(500,117658012532766),(501,4612194980714175078429),(502,614066016483065345995786592276),(503,16712081448),(504,4169450606049742061616),(507,2039848),(508,15504023592),(510,981902929958592674),(511,1876008),(512,16175128616),(513,112713230590085),(517,1892392),(520,16107044928),(523,563009331411722271),(527,1387141674538803220),(529,127006478434329),(533,4058747601066272399401),(534,376377297736882738552912453656),(535,1035913683047718933),(536,1396146124611772457),(541,122060220711062),(544,14430101654),(552,126035018123768025208995866),(554,37783101291024319976538153),(559,1022632168001088806074351689766),(564,307041169708493860410606764060),(567,562985691240595485),(571,9445872508949925167261),(579,1396146124410314777),(583,74961333834901890245099640),(584,309517050045332541642985873433),(585,15237506057472647290921),(589,136349710483520),(594,111225344864158031410495525),(597,1603336999258103813),(599,6247586343998958740120056403238932),(601,1607818055877165076),(605,767589927672524290240012599351),(608,2150170653798176453410861072367660),(610,1491011),(611,1139532216189640866),(612,309517654544955677175233847316),(615,113949449821378075852988457),(618,4612194981816908169281),(622,4612194981814492168223),(636,7181353014),(638,1612356293946564646),(639,1860048775423967270),(640,1098981675117879348),(641,37783101313563211451580452),(644,136899399024664),(651,13429788193594314162220),(652,210014103363639),(658,262470492332633250670230126598),(661,139102583488540),(670,2535600815799799983376625553621052),(675,131407076245678),(677,14094924823110016024646),(682,4612235486722340921369),(691,10920936384940078211079),(693,11363757328497979400217),(694,135254628819094),(696,13909308940825689251881),(698,563016481458937918),(704,1842008532686258180),(709,16712114228),(711,16980549684),(712,16443547700),(713,131951663906846),(714,1121528813132112079),(717,9076897063189559279668),(726,1711436585125773371),(729,74357940741653817556369460),(730,2535576056092209226105308012036140),(735,8191322751509583790132),(739,563012082002829357),(740,544997684231782462),(751,7748182557097831983063236356874284),(756,51343966918200530299349478621498015797),(762,68727597678654),(765,1751936540138848260),(766,1396146123605008409),(767,1769950938648330244),(768,1787965337157812228),(769,136353804419100),(770,37783101241484723471327252),(771,1823994134176776196),(772,1108003717846917273),(773,4612235513111626752041),(774,562997786539687967),(775,3514653),(776,14647012049144898576388),(777,59485184138905808780496886024922054700),(778,130868618329269356340879401),(780,3350797),(781,1751958533056086060),(782,1769972931565568044),(784,11437445232199360487465),(787,3449113),(788,1878069770264731677),(789,3514649),(790,3547417),(791,3318043),(792,3416349),(794,262470492037476332793191841836),(795,3547421),(796,77380587593335930254500013),(798,3547423),(800,262474421489161483201370275844),(804,3449129),(805,175926223011871),(806,3547433),(807,139103657238630),(808,14020088513049668362285),(809,1783483730447679532),(810,14942340130748496445506),(811,1819512527466643500),(812,1842030525603495980),(816,3121461),(819,14056905428455328612372),(820,93695551328666361425813529),(822,563000535318757407),(825,10330361342607443001361),(826,15385147569556372815908),(827,1711436584052072507),(828,210021687181374),(829,968387732627185817),(834,3547457),(837,1387177408398270493),(838,3252551),(840,69288544861295685473223286171896234028),(841,3318105),(842,262472003526792244406432153644),(843,37783101282033065653624863),(844,563000535318519837),(845,14610298737421724516418),(847,68723839066141),(849,8707894651364148551732),(851,3416405),(852,2535581008456939921856173227614254),(853,3514709),(854,34155880939179279103795225),(857,1040449725315604633),(858,8449478085502699847732),(859,2535581008456939921856172757729324),(860,11806425149670295044113),(864,3416421),(865,3449189),(866,3481957),(867,262470492037476332793527459884),(868,15053020597939398524959),(869,111234309995293603084910637),(871,2398355982999265607709),(872,3481959),(873,1711436586065436741),(875,11474091009171993600017),(877,114859759342613973703311405),(878,4501501006573151379494),(879,4612194984563271082013),(882,4612194981816907989030),(883,3481969),(886,1860053722890649650),(889,4464607518425933602857),(893,19647258416739891890298897),(896,604170053135926692917126078488),(897,13577312605485356417069),(899,1711498158918041660),(900,107605761626495690282967060),(903,15790975927630359339028),(912,10267885584),(914,309519165997544756919495245870),(915,4612231016111485132841),(917,1080969473349263401),(920,544971292596756509),(921,15385039458423552778281),(925,175926222905385),(934,139104395968717),(937,13134545706772720951337),(938,66524815949855),(943,1711436586065338397),(948,108210298332287599078989862),(949,13578406981846893895725),(951,11806479192864413949969),(954,140754200223796),(955,1134992872366907445),(964,1720497661390233703),(975,9076766462650871070879),(976,10920981420936351916049),(982,767554863178799545422083964932),(983,16913186940),(985,131956831281231),(986,85771907293237),(987,131955757547545),(988,51177427936563469212387987541813526534),(989,32038858784290777862602780),(990,15237519568273140015145),(991,13134590742771008118852),(992,7932955736241568268447),(994,999917328870596761),(996,1860048775423770686),(997,495441593105834006),(999,1117012568181407864),(1000,131951596871792),(1004,8892402622299001897102),(1005,131951663906844),(1006,131956026753228),(1010,4612194980714980483113),(1015,37783101291024319976538160),(1019,1080982120351064196),(1022,562985691106377757),(1023,7896071240446439505981),(1024,549490835948273695),(1029,1878069772278005789),(1030,1711436586065240093),(1032,13577312605486631624745),(1033,1720437186975457367),(1038,1720442135247331383),(1048,93091014645392451370721300),(1053,1612398075388420134),(1055,4612194981816908365884),(1061,66524816064572),(1064,131951932342296),(1065,1026943317298561054),(1069,11363649248705133256724),(1075,107599010140683813456879657),(1079,279807698323495988993156718633),(1080,1121500773102043188),(1087,1711436585125814331),(1089,911161349783839989584850452508),(1093,1616852743728062486),(1094,34156213174253781957345348),(1097,3383607),(1098,3416445),(1099,51509734935509093791522631834990166022),(1100,1720442135448969278),(1101,14094708639879320035353),(1103,103911969529887),(1104,3383679),(1105,3137917),(1106,1441214007528054801),(1107,562997786539450397),(1109,1261023840260243464),(1110,1441214007528112169),(1111,134698496884788),(1112,1098981675453677620),(1113,11363568183911840456729),(1114,34155954856766561615052848),(1115,1121499673590530100),(1116,141303955292224),(1117,1139511321575858228),(1118,1612349146651205702),(1119,4501514517372033490985),(1121,136347495432222),(1122,3121473),(1123,140753663410396),(1124,136902151168052),(1125,10268180510),(1127,105559827677224),(1128,1139514621251829812),(1129,1040449725516931225),(1130,968378385771675798),(1131,74357940782199408342237236),(1132,210015110414430),(1133,115465624466195064988426334),(1134,140754468937974),(1136,210015110414398),(1137,122060220317831),(1138,614092010897345122198344368180),(1139,1720443783441031223),(1140,1107986125392363572),(1141,226503757905968),(1142,562997786539589663),(1143,549499632041312304),(1144,309521886228302928163606331430),(1145,2629943),(1147,74961333785319406343454750),(1148,19647332235247981995261972),(1149,968378385771446324),(1151,122060220457095),(1154,2150098843603716459575852614696964),(1155,1121500773101920308),(1158,968358592548855860),(1159,1031422181739896884),(1160,140754200461495),(1161,1032478867289171909012273487901),(1162,968383332164452484),(1163,15503941847),(1164,1031424930250530868),(1165,864795044049289269),(1166,66524816048159),(1167,76473819180403598176731188),(1168,1107989974219931795),(1169,140754199961652),(1170,85772107948053),(1171,1720437186975481918),(1172,3416373),(1174,1080947480969256981),(1175,139098758209588),(1176,3137857),(1177,495447640419844144),(1179,34155880939183128199897108),(1180,4612194981816908349520),(1181,7084410015748688412725),(1182,117658012532800),(1183,136903627644980),(1184,77380144848943670346776751),(1185,1139548161054597308),(1186,108210888641608759284252750),(1187,3449209),(1188,7748189985644614468088869446729758),(1189,544971293066715167),(1190,66524816064560),(1193,3383655),(1194,1396149973305188390),(1195,116010759012502),(1196,210013029646387),(1197,4169428067157797126191),(1198,37783396483990237702078530),(1200,117660697436246),(1201,4612194985665198800944),(1202,13577366650333441073200),(1203,1153060608667254963),(1204,14094280846850437333102),(1205,4612194981814492184624),(1207,2535603291982257610035363467460649),(1212,37783433282875301464145940),(1214,292766964819337236),(1215,208915598639164),(1217,1396151622304153638),(1219,33551491928950896100589612),(1220,4612194984565821653040),(1224,2150190453584585897409895756611588),(1225,14905446628855839596585),(1230,2398355985748044693529),(1234,210023566000190),(1239,8855464076159572877366),(1240,2398355985748044693524),(1241,4612235516959917588540),(1242,544997681681383441),(1243,14020088513050473668653),(1248,3547447),(1249,136349710483484),(1251,3547445),(1254,89464680070542517336350758),(1255,124833028351988749761298454),(1256,1139548160853319900),(1257,1387137825643986969),(1258,3481897),(1259,122060220588179),(1260,68727597662268),(1262,563000535318757431),(1266,229256563433501),(1267,14020088513050473963580),(1269,14020088513050473570349),(1271,7084252354570109820981),(1275,66527634972710),(1280,702645114888167556),(1281,1720442135448969310),(1282,11363649242107862130708),(1286,105565935476894),(1287,136905573982401),(1291,210014103412795),(1293,20771398479259925572409333558976823340),(1294,118210789040275),(1295,9150553435095270719608),(1297,1697908740726382630),(1298,136349710483486),(1299,968383331761438748),(1302,13577312605488510918735),(1306,999917328065290393),(1307,4612194981816908087334),(1308,309521885785527021147976441885),(1309,108505151017481638055821334),(1310,34156213174254881670037540),(1311,1697924137312157775),(1312,1657386792527913008),(1323,864796144500588702),(1326,2398346975799809400854),(1327,1108016912255041711),(1329,9076667379610442629270),(1330,1612349146651205670),(1333,1387144422915194909),(1334,1333088032240345093),(1336,10267901968),(1337,1080943079768596521),(1344,85772108734599),(1346,106115086336024),(1350,9297978754048064987190),(1351,9298194926832661831741),(1352,11806425149670295044137),(1357,1153054010657964239),(1358,1391679912071176228),(1360,122060220588167),(1362,1711436585126060123),(1363,11437445230550093045801),(1364,1720443784716410942),(1366,13208377720165559099433),(1369,1441214007528095785),(1379,13208332683067693391913),(1380,1612350795918647366),(1381,108208011408953200419414117),(1383,1396183508611162150),(1385,4612194981816908103728),(1387,122060220391559),(1388,13134644792563942072388),(1391,1711436585461653564),(1392,1711436584052023325),(1393,1711436585461653596),(1394,13208332683068297371689),(1395,210014908588079),(1400,13909308940825890578473),(1405,108207052178234428816678950),(1406,1603340847884836932),(1411,210013029621815),(1413,14020088513049668231213),(1414,175930249584699),(1415,108312969494662),(1416,175926222913567),(1418,495449840583925815),(1419,10920927381589449711621),(1422,1265537886321950728),(1425,118210788769887),(1426,118207567093831),(1427,118203875909655),(1428,210014103388219),(1432,9445602263833748308143),(1433,2398355979150169522184),(1434,2398324456702026686484),(1435,118211594346631),(1437,549490835948290108),(1438,9150553435095270621214),(1439,999917327058518166),(1444,1616826354777866278),(1450,127008492937366),(1451,11363487112520941248532),(1455,11437274089915626545177),(1457,1612345298024800335),(1459,1720443784716410974),(1460,14020088513050138124341),(1462,16980582646),(1463,9335178535360469500124),(1464,16980582583),(1466,11806425149670295044141),(1473,9187302805307445731481),(1478,1603340847884836900),(1480,1396151622304153622),(1481,562985691240456221),(1483,1441187618577842207),(1485,139104395968732),(1486,66527702065219),(1487,66524816048183),(1489,13909408048608216727629),(1490,68723839320093),(1491,1819512527936544812),(1492,1711436584052072477),(1495,10267901980),(1496,487302628465916385529092530473523625476100),(1497,59485184138905807599756631675259625476),(1501,76473782561666368001384636),(1503,11363433064927097757716),(1509,1873523836016951304),(1511,237502900961340),(1512,1441187619047546897),(1514,1724939137335443526),(1515,13208364209364596613161),(1518,1441187619047645213),(1521,1396146124611641369),(1522,16980582615),(1524,1387141674270367764),(1525,11363487112521276694548),(1537,118211392774279),(1541,68723839262749),(1542,2150098845719558045365482201071620),(1547,1026904284635504661),(1548,106115086336030),(1549,105563384447004),(1550,10268180508),(1554,1720442135448633391),(1558,141303418421312),(1560,1657386792527601711),(1562,1116978479696379925),(1563,112713230516357),(1565,1724939137335214118),(1566,126454105686046),(1567,1860053723897454654),(1568,14094969864054763257903),(1570,13208377720165357772847),(1571,136349643374679),(1573,108207347042392490075799576),(1574,74356280534697629862477956),(1575,309517049787010571166598676524),(1576,702645113142878232),(1577,1139547059999326328),(1578,14093821435703147896863),(1579,1720437186975219763),(1582,3800484172986658922516),(1584,100065826308150),(1589,1116976830026424440),(1591,136347495153688),(1593,3800484178484351377449),(1594,3800322043400073584669),(1595,28412155116929533650272276),(1596,423374103127711782),(1599,126454105686080),(1604,100065826226206),(1606,2398346975800010866708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a1bbc2e916e9 0x52c2f143ab806a 0xa4c09d855f0292 0x4ae09582888293) (w 0x7320a5c8ff0399 0x9cc53542899542 0x16ac0c581e0875b 0x279c33a82e70b5a)) (q (w 0x19fc44a82530a0e 0xbcc55986830dce 0x63f2800083c3 0x254c450821f0dd9) (w 0x11ec0d78afa85cf 0x254c45088db12d2 0x71c4ab43b38a5e 0x2faa1dac0fd11a6))) (q (q (w 0x2c943e443b984e6 0x288a1ebc8a1124e 0x103e0db84cf08f6 0xa6a20dc0d31721) (w 0x23aa219c0c7033e 0x42443883b30636 0xaf411781cc886f 0x8be1438103062a)) (q (w 0x1f2221cc52f0bd1 0x7e6297895303f2 0x5a172c2e5083d 0x19403681e50432) (w 0x264c190895480cb 0x6dc0ec406d848e 0x236411484c083b3 0x127c4c385e1117a)))) (q (q (q (w 0x70c1b641e58b52 0x1da210cc3070602 0x254c37f89c1036e 0x11ac00543078dea) (w 0x122c54d432188e2 0x54c118808a86db 0x1f640b6839701ee 0x1562045c48b072a)) (q (w 0x54e2a3863903d2 0xccc2b884bb060d 0x15620f4c6ff1382 0x22c2118c4050a42) (w 0x2fc46b43078336 0x42c02e40ef81de 0xc441834395838a 0x193c3be43078b1e))) (q (q (w 0x2400780168623 0xeac3b240098026 0xb941c683d2801f 0xe361b987be8027) (w 0x8b615b822d00e9 0x1d4215bc0fd167d 0x91431a43978846 0xf4e21a84028757)) (q (w 0x1bb20f6c1ed0399 0x842201c27d082a 0x1bfc4e3827503ae 0x94c5cb41d78b46) (w 0x107e542880e8423 0x1d62211c0fd0549 0x109414b443582de 0x10d621a882a884b))))) (q (q (q (q (w 0x63c15984250e65 0xbb430a42b385da 0x1e0c175894a884b 0x248400b44478f46) (w 0xbb44f7444f8fee 0x13dc40e84f888a7 0x4243a2445789f6 0x18540218c0c88d7)) (q (w 0x10c64e08431064a 0x11aa16ec27705b9 0x36c52e446b81fa 0x63c259875288db) (w 0x11ce268886a88e3 0xd6223cc38f10a5 0xbb423c43598be6 0x39c1eb447988f6))) (q (q (w 0x2f2a073c3251126 0x1394434818f0266 0x1cf4496876100be 0x12862f5816714e6) (w 0x1242253c35d0939 0x34117449198e6 0x11e2006c59709b6 0x1bec3914479982e)) (q (w 0x11e40c788010e8a 0x56423d82ed0b52 0x2c2028167093a 0x13842ca85f306b2) (w 0x1cf223cc4590852 0x1f943b086fb02ce 0x9aa258c2ed031e 0x9ae33e850f1142)))) (q (q (q (w 0x12c43cd84dd10d1 0x1f9443944b185da 0x136c27284b110c6 0x2f94016847902b2) (w 0x9941de447982ca 0x19f433f88a11252 0xcac20b864b05ba 0xbb4424892d0f46)) (q (w 0x1e54000879a84cb 0x23a000c2ed09ba 0x43a287590656 0x99404884f9047e) (w 0x141c135400185da 0xcac20b864b05ba 0x1d6c439879d0166 0x16a40ac80011082))) (q (q (w 0xfbc17684db0852 0x116c230847902ca 0x8c2132cbe5005a 0x16dc0ff854704ce) (w 0x6fc5b7891b02a6 0x1654005851d080a 0xf542f5858709b6 0x123425342318012)) (q (w 0xb2133c3d50bd6 0xa040f9426b97ca 0x14bc3b3831b091a 0x13ac3c184dd08aa) (w 0x1df417684910ee2 0x1d0c232877f09b6 0x1dea140c26b08ca 0x1dc4084823f003a)))))) (q (q (q (q (q (w 0xfbc3c180010122 0x9ac23284610efa 0x165c26d84290502 0x7643b8400184ca) (w 0x20045d7401d8f06 0x11942d4849d08f6 0x2c0168777080a 0x16542f983590462)) (q (w 0x31da048c34508b2 0x129c23d848d052a 0xbac63a881f04a6 0xf545b8801d0172) (w 0xcac5d7401d8bd6 0x1ddc232878308aa 0x24422c801d005a 0x32341b4802c803b))) (q (q (w 0x10bc129846505d6 0x24400e88730efa 0x9c43bd401d89b6 0x1ddc23287830123) (w 0xfbc11f8be5005a 0x61328001003a 0x23e40c7837910d5 0x1cfc0a1825107b2)) (q (w 0x1474202816705b6 0x1e943e7832b08ee 0x2cc0ac809906da 0x761a185ef0ec6) (w 0x50e129888318a9 0x11cc502888312b1 0x24a4373814310ea 0x19f433f86831142)))) (q (q (q (w 0x5643d2832b1622 0x1d8c0598135109a 0x7444282530b76 0x15420a1c00108b2) (w 0x1b9c23483c3079a 0x24cc341844d090a 0x59c39f82571622 0xcac09a884d10fa)) (q (w 0x99620588748463 0x5643d282310a5e 0x116400e88850b76 0x21d20a1c1430002) (w 0x8244c3823189ae 0x228449488e1052e 0x192c16e867d0cfe 0x5643d2832b082e))) (q (q (w 0xbb43b180b3109a 0x50c444846108b6 0x228447042098002 0x192c16e867d073a) (w 0x5643d2832b082e 0xbb422d8209110a 0x2cc42681431112 0x50e0b280010ec6)) (q (w 0xfb2104ca0d1275 0xa06175847b091a 0xa563c287630156 0x2a1acc4650f09) (w 0x17bc3a6809906da 0xe76232888886f3 0x50c14a878506f2 0x20821f6c4590002))))) (q (q (q (q (w 0xe0c43a81d903f2 0x454069843b16aa 0x1a04313867d00be 0x57c39f41f99566) (w 0xfb444281f9080b 0xbac3b180ab052a 0x7e600081430f0a 0x29ac1ad81510c69)) (q (w 0xe3c226848508c6 0x21f40fc87a50656 0x2efc33e88a1109a 0x2214559867f1252) (w 0x1d8c05582eb07da 0x54600081430f0a 0x2b2401d803310d5 0xff443a837b00e2))) (q (q (w 0xa5c0c38391122a 0x19f433f89531252 0x15fc0af873f0776 0x10f42b683830ade) (w 0x167c08489d70876 0xbac066897d1042 0xa543c287630156 0xfe443540338012)) (q (w 0x226431a887510b6 0x26741ad855f184a 0x1214450892908c6 0xe3c33e867f089a) (w 0xcc3d2832b0c96 0x2ac175884d10fa 0x5440a187850ec6 0x1c600083ed110a)))) (q (q (q (w 0x23e40c784cd10d5 0x1cfc1a2825102a6 0x156411c86ce8157 0x100446a85471042) (w 0x26a0a8c51d12ce 0x2aa04dc0d301fa 0x82404d81510172 0x14740df832b1236)) (q (w 0x13c0b684970f4a 0xde42f7848b091a 0x2ae3c282eb068a 0x21d40c481c7056d) (w 0x309444c82970cae 0x121445089290caa 0xb7433e867f0abe 0xcac5ee89b102d6))) (q (q (w 0x213443e815d0f4a 0x2214175897d1042 0xa0422e846302a3 0x1e1422c80ab0172) (w 0xe7400080710286 0x600081430f0a 0x1dec3be8c5d0ee1 0x4de297813680e3)) (q (w 0x2fa417282f70c69 0x12401a88208287 0x54c1ac888882a7 0x50a0b5c001106a) (w 0x2704494871d184a 0x2f8c19984850cd6 0x20d20a1c5a9061e 0x5ac000818982d2))))))) (q (q (q (q (q (q (w 0x7e6242863482d7 0x64a104c5370d6d 0x11943b3429588ca 0xb961fb816a856f) (w 0x1e0c3bf81430ee1 0x2cc232845b08c2 0xe7c4884143898a 0x12740b082b70286)) (q (w 0x2f940168c510bee 0x1dea17bc16b08b2 0x1194208877d035a 0xadc0a189110b12) (w 0x314417b847b091a 0x2f9401685f709b6 0x5a40b5800105ca 0xade23287728287))) (q (q (w 0x13944158507029d 0x20b429781670e56 0x20cc13580b309b6 0x50c13582b70ea2) (w 0x13ac0b5800105ca 0x119460e414382d6 0x50c0b58be5005a 0x311430940018002)) (q (w 0x5c0e282be8287 0x15540c9414f943e 0x22242d4876304ea 0x123419d416b82a6) (w 0xec0a741c58b3e 0x1f408a821500b2 0x4f40a48371023e 0x61c4e384270276)))) (q (q (q (w 0x9cc2b2860f0d56 0x25e431287170e22 0x279413785550e1e 0x43c280cd05f2) (w 0x167c2d487630166 0x11042b6800a8077 0x1e940b4803a80fb 0x22240b58821038a)) (q (w 0x7fa01dc83502a6 0x2418040cd8012 0x53e00488d0823f 0xff20b5c009041d) (w 0x2448f41ff8012 0xade004833c841f 0xc32053c009014d 0x2408042e58012))) (q (q (w 0xbde00486b48203 0x8aa180c0091899 0x24263422b8012 0xc3e0048914861b) (w 0x862116c0090459 0x60408a40098012 0x1e9409e81490796 0x6344e3842702c2)) (q (w 0x25e4388856504f2 0xfac2d4826f0aaa 0x183c4f287170c4a 0x2cc17c870f0d56) (w 0x40a988890ec6 0x20d401d8193110a 0x2ec20c0c4e30293 0x1d4c24f89870042))))) (q (q (q (q (w 0x144c28882310327 0x21f400085a90b8a 0x22243c282f9109a 0x48c090886b02a6) (w 0x1c4409d813d011a 0x271c4a986c50c1e 0x15ac32e86630cca 0xbe40c0886b031e)) (q (w 0x54c44480010f0a 0x20d40b087a50076 0x5a43b180b30292 0x16a44bc403b906a) (w 0x109c1b98634811b 0x24a43538c2510b6 0x12142af85651142 0x267433e867f08fe))) (q (q (w 0xcac325838f05ba 0xcc3d241498166 0x213443e80010292 0xec3c282eb0ec6) (w 0xd0c1ff886b110a 0x841e581408067 0xd3409d813d0596 0x95c121867f0c1e)) (q (w 0x1ff40bc89e50e1e 0xbac43e88850b8e 0x167c3cf40219112 0x208418d87a504e6) (w 0x50616a866d0aaa 0x1b9c4e984a5084d 0x19fc34189290d4e 0x23bc1a8855f0aba)))) (q (q (q (w 0x14bc0b3873f04ae 0x2cc000840b10ea 0x21ac01d80330ec6 0x5643d2832b07fe) (w 0xd0c44280330076 0x192c0ac87a48067 0xbb44bf87110d0a 0xe4c43a41799112)) (q (w 0x158c1e584d1002a 0xd6c14b801f084e 0x1a9c09e88b314d6 0x19fc4a986311252) (w 0xcc43e8ab30cfa 0x2cc3c2888505d6 0x56000803b0ec6 0x221400a86ad10d5))) (q (q (w 0xec3c280330ec6 0x20a00fc4e3002b 0x17ec30c80930ce6 0x83428b86d50db2) (w 0x159c5c6837306ea 0x213426b88750ea6 0x4f40c785490166 0x1b14315860f0276)) (q (w 0x20c4331866513aa 0x42dd801f10d6 0xbac01987630166 0x5600a803b0f0a) (w 0x42d480230281 0x1e14175876310fa 0x5600a88890076 0x29040d98327084d)))))) (q (q (q (q (q (w 0x134443a8069043e 0x22844a984a304a6 0x2f8c5ab88210b3e 0x224c49486a70dce) (w 0xb7433e867f0d06 0x5643d2832b1622 0x1d8c05980010b76 0xec4428253002a)) (q (w 0x1814444401f8066 0x1d8c059803b0002 0x702011c8850066 0x7742af805b184a) (w 0x19245f18a05139a 0x1a0444988a11252 0x2c44174867d0cfe 0x1e9419583e50292))) (q (q (w 0x21ac0c7815903e2 0x22141298023003e 0xec426887d0002 0x5401987630166) (w 0xec23a801c803f 0x540bc8015003e 0x281200ac0010076 0xdfc257401d84ea)) (q (w 0x19fc43589290a46 0x15bc2bf8353126e 0xbac14087c502fe 0x1acc005888504a6) (w 0x167c00a80fd0ada 0x405c80210172 0x8624d8014803f 0x8417580b912f9)))) (q (q (q (w 0x11fc45a40238f0a 0x95c0a887a50656 0xa040b6873f02ba 0xefc1758015110a) (w 0x1f401088750172 0xce2cf801501fa 0x2084019801f0769 0x1e1400a80210046)) (q (w 0x29405a8002803f 0x724535400384ea 0x25fc38889c705aa 0x314c055402185d6) (w 0xce29f808a8047 0x49409181210325 0x2e3409d813d041a 0xdcc4a986c50c1e))) (q (q (w 0x11c432e86630cca 0xee0c780b9052e 0x7a02dc16f0029 0x5404d84410046) (w 0xd0c00f40238f0a 0x20c41883d08107 0x22244bf8711138e 0x16c41a82eb0046)) (q (w 0x1e1405c801f0002 0x3940708600803f 0x540b2801e8047 0x25fc46283a0802b) (w 0x7200fc2ed0656 0x16e0c78259153a 0x2f3a041ca17008d 0x22e19282ed084a))))) (q (q (q (q (w 0x193c3be842f1669 0x94c26d808b10ee 0x9bc330868a8117 0x2b8c17387048127) (w 0x142204dc5a9093e 0xfdc00a40a584e2 0xb445c88dc8157 0x16a05ac0150b2e)) (q (w 0x2cc27288630a0e 0x5a4415405b89b6 0x136c04984e500e2 0x16c01280b3054e) (w 0x94284405b8822 0x405a805b0eb6 0x1044055801509b6 0x141c0598258804b))) (q (q (w 0x1c6431805b831e 0x24e0c7850704b1 0x2d626d8a0f1059 0x1c626d84e500e1) (w 0x13944d7896f102d 0x298c0f682be81cb 0x25e43668bb28283 0x52617c89e50aaa)) (q (w 0x640a481690ef5 0x283c2b78b37002e 0x2cc0068093107a 0x20aa049c52f0b52) (w 0x394272809300b6 0x13e420880710a5e 0x16e13585a90852 0x3c3ac83c910cd)))) (q (q (q (w 0x16c3ad875109ca 0x136c0008411004a 0x21a2012c0ab002a 0x16e3b08873015e) (w 0x1c65b687e50059 0x16c26d81d910c6 0x165c26d84e5064a 0x22843c481f280b7)) (q (w 0x205a049c52f12a6 0x2f9400a407180e2 0x1c1418d8092815f 0x218c4bf84550f36) (w 0x1f9417685a9003e 0x139403880af005a 0x16c2cb84db0002 0x7e01280150156))) (q (q (w 0x2be30e86b10895 0x99c084830d0875 0xbac01d40b3891a 0x1e0c23a84a08077) (w 0x21cc05987a30076 0x23201dc84909b6 0x63c01d802d05da 0x207c49684e510d2)) (q (w 0x16c27c8001003e 0x10a400a80ab004a 0xa3c1468666803f 0x26c57182710a0e) (w 0x165c208821d1056 0xcac61f8704804b 0x218c3cd85a912fe 0xee17684db04e2)))))))) (q (q (q (q (q (q (q (w 0x1cac199815b0f25 0x104429780630856 0x16c5b8880e80b7 0x44c10e84e51056) (w 0x20da02dc16f07ee 0x44c272805b004a 0x139400a402582de 0x9404583f680b7)) (q (w 0x21dc1b484db10e6 0x136c43988630fca 0x19f2031c3f7004a 0x22e12983530766) (w 0x18c0ec859700e1 0x7c02d83f7004a 0xb2038c001002a 0x3f404582ed16da))) (q (q (w 0x941fb859700e2 0x5400f805b00c6 0x843c140718002 0x3f45b88165005a) (w 0x1c44348c73103e 0xfdc012859700c6 0x16c0008015003e 0x249441887428003)) (q (w 0x542758000803f 0x56222885e8003 0xf0c44640218002 0x12040284025878e) (w 0x1d8a02dc5a9070a 0xf3401240218042 0x18e0208888804b 0x1e92038c16f0041)))) (q (q (q (w 0x5943c2815d0416 0x20d4000885f0042 0x24c4470402180e2 0x54c41a40718696) (w 0x5bc417408b9112 0x120c60c408d8eba 0xb4030810c8137 0x2ce01080010157)) (q (w 0x1c92072c0050ead 0xfdc01041498902 0x141c0c784c882a3 0xb3c3ab84e510aa) (w 0x5440108001000a 0x2e41268434800b 0x14222821d09ca 0xbe4010841102a2))) (q (q (w 0x6f442a40058166 0xea0bcc85910ae 0x1114052846502ba 0xbe426d800102f2) (w 0x1d8201dc021047e 0x82c22287a302ba 0x401d80a590ba 0x1ff201dc0050166)) (q (w 0x11143ad417984a6 0x140bc80b28303 0x400280a50076 0x5bc2228742800b) (w 0x24201dc0010ef2 0x2cc176802109ca 0x143c1803b0ee6 0xee0868860800b))))) (q (q (q (q (w 0x2463c9816f0e89 0x1400081691051 0x30743a840a5888a 0x4d4052816902f3) (w 0x5943a740a5800a 0x13740ac8798831f 0x14000885705da 0x8426d80a50166)) (q (w 0x13944314193888a 0x2f520dec7e509b6 0x1a542ef818d0c82 0x2d5c14b856304f2) (w 0x14bc2d484390526 0x94c3f7831f0652 0x1a5419f418d85da 0x49c28686cd031a))) (q (q (w 0xe1c317886f097a 0x158c13c87b9174e 0xcac297829316ae 0x94c3f7831f0652) (w 0x2902093c2ed0872 0x1b9c5b388130292 0x526382870d1142 0x25fc1be8421024d)) (q (w 0x1fbc194831f0292 0x94c1768345037a 0x5440c980e50096 0x4d40108001014a) (w 0x1eda052c0b3000a 0x29442880a50002 0x601084eb000a 0x20b2002c2030e05)))) (q (q (q (w 0x1244174021872e 0x13dc27c8881103a 0x5dc41440a589f6 0x12f402384be8167) (w 0x2ce0598860824f 0x3e00780490ec9 0x4d61768b9f0001 0x167c081828714c5)) (q (w 0x1ce426887368293 0x5de01a886c82a3 0xa4a0c6c31110ed 0xc5a0c9c27705c6) (w 0x42421d412d825a 0x70615b87c0837b 0x8da0e4c4490001 0x76629d81b305b2))) (q (q (w 0x225437f89c70509 0x79441541dd8dee 0x1b4c2888afc83cb 0xd9c1688a0283db) (w 0x22544a988a113d6 0x168c37b86f51746 0x42a4852f0aea 0x77400941f18b52)) (q (w 0x4e37f89c70dee 0x7240eec3430ec1 0x40af842c83e7 0x279400787510392) (w 0x1d0c00085a30dee 0x1d6a101c1f30392 0x1d740f8820d8816 0x724101874503e6)))))) (q (q (q (q (q (w 0x3c39887508433 0x1d143a180010432 0x1f2101c1c90406 0x80a10cc1090b3e) (w 0x90438f421f82b2 0x1f24034804702ce 0x22841958a1706ee 0x1bfc37a87510d0a)) (q (w 0x7c41b585a3001e 0x1d74205875b0a5e 0x80c0f980010eae 0x7ce0e4821f0e8a) (w 0x7cc101c4430001 0x1bdc4e382b283e7 0x87e00085a30dfe 0x1d1438f832b17a1))) (q (q (w 0x271c00f815902ce 0x7cc2d186ff0d0a 0x27400081c9003f 0x7243b080290ea2) (w 0x1c9c0f9409d8002 0x7c43a242378002 0x1d64268875b0126 0x1d742d48073046e)) (q (w 0x40e485a30dea 0x1d4400f800083e3 0x72404e81f1001e 0xcac1bb83ae803f) (w 0x204450b846b078a 0x14bc0ec83b31482 0x7c3ac84d10eb6 0x7c4007875104a6)))) (q (q (q (w 0x1a144a988a10dce 0x168c37f86f50dfa 0x40e481f3013a 0x27626b875a803f) (w 0x2a9c3a8833303a9 0x168c37f89c10c42 0x7240f984d70eb6 0x10c43a841f18002)) (q (w 0x7400780a90176 0x7243ae804b046e 0x7cc2d186ff138e 0x2c9c5eb401d8002) (w 0x1d6c29787bd05f6 0x254c00e875909a2 0x168c37f86f51382 0x7c3a781f10ec2))) (q (q (w 0x85c0e4800103e6 0x218200ec1c90002 0x1cc43cc401f83f6 0x217420088568153) (w 0x1cc40018bea8177 0x271c00e81130096 0x2704192804304ea 0xe00085a30dfe)) (q (w 0xcac15e86090f39 0x10e2cf80fd0636 0x88c0c682eb1095 0x74089804b0086) (w 0x632021c0010b46 0x10c40c81350006 0x4d62058c7f0087 0xae205dc0bb003a))))) (q (q (q (q (w 0x42d4850716d2 0x3d41d682be8393 0x1bfc4e387310f32 0x79c00e80010b46) (w 0x724059859d038e 0x21542d186f7112a 0x79a07ac01d0002 0x2cc07a88150006)) (q (w 0x168c37b88950392 0x215c42a8001003a 0x102c02140bb8176 0x5bc00e40438176) (w 0x10c205882d0177 0x3d60b2801c8087 0x4d402183f910ad 0x24740004043803a))) (q (q (w 0xad20e4c2ed026b 0x740b2815d0152 0x80c15c82030002 0xd0c22340a98002) (w 0x1bd4073814701ea 0x10a402180010b46 0x10a40018baf0152 0x1dc2001c01d0152)) (q (w 0x400e873102ca 0xe001801d1912 0x10c1b583431065 0x39e00080a90852) (w 0x1e4c0f3c15d0039 0x2ec001880f01ce 0x2dc187817c8007 0xa9c08980bd0186)))) (q (q (q (w 0x2f607e8079023a 0x95c16d81bf0f05 0x1c8403e8755123a 0x167c00087730f0e) (w 0x2a400180bd01fa 0x1cc400040c3803a 0x6bc61d892681cf 0x287418a831b0706)) (q (w 0xa9c08980b7089e 0x3f403c811d0f6a 0x2f4021852f0b3e 0x2a4214801d0006) (w 0x16c41f983aa816f 0x1dac2a68a410b5e 0xe0c467850500a2 0xbc0188c3707b2))) (q (q (w 0x13e4089804b016e 0x5b4397811d054e 0xefc2b6835d00f2 0x1afc297859f00fa) (w 0x10c41983b30dc2 0x2a400e80fd0852 0x91432c40518006 0x233c282876b1482)) (q (w 0xaf41a083d9058a 0x160c0e1802f0062 0x1f1459f89d705ca 0x1b84028847b0d92) (w 0xd741df83b30d7e 0x20cc22083210e5e 0x5b42b6807d0686 0x12c06180e7106e))))))) (q (q (q (q (q (q (w 0x1ed415384f90226 0x167c07e8079023a 0x7400180bd0086 0xbe0a380a90852) (w 0x48c03f84e303c9 0x4ec09e8833024a 0x18dc4a988a10766 0x1c44382872f077e)) (q (w 0x1194406816d00fa 0x16a422981350ee6 0x13e4089804b005e 0x474050859f054e) (w 0x2f402180fd00f2 0x2a4214801d0006 0xaf44e383b8805f 0x212c2d1831b0dfe))) (q (q (w 0xbc5d788cb05d6 0x403c811d0142 0x7400180fd0b3e 0x70c1a040038152) (w 0x106418a812b057a 0xa017c59f050e 0x2f4439040038176 0x1a1400e80e70656)) (q (w 0x400185a30dfe 0xc1db80008063 0xc43b38a710087 0xc60f380f5003a) (w 0x225c2d882e31225 0xabc15681d701c2 0x44c02582750666 0x1bfc4e086f7003a)))) (q (q (q (w 0x14600080030b46 0x3d43b983a70001 0x1264124407f8062 0x2a61ae8aa1166e) (w 0x15b4601801100ce 0x1fc41b80fd0b3e 0x20aa008c01d0062 0x20cc28b81990e12)) (q (w 0x196436a86c90a96 0xe4441681d90c36 0x12c1bd8c370706 0x254c37b86c10226) (w 0x2efc0c986f51142 0xc2d186ff138e 0x1fc41b84410642 0x3f42cf807d077e))) (q (q (w 0x3d43b98051101e 0x74018882f0002 0x20cc4e8882a80cf 0x4c42a581330b6e) (w 0x20b41c1847b0932 0xa0c50e89d7042a 0x11041908067002e 0x1bd445089530dee)) (q (w 0x167c2b680030b46 0x4405c801d01fa 0x144407807f106e 0x407a87730f26) (w 0x8ba03fc031105e 0x74037801703c6 0x4403f859f0006 0x1dcc3c98051101e))))) (q (q (q (q (w 0x46018882f01ea 0x1be00880f50f69 0x19c0678283045d 0x144407859f0006) (w 0x20bc07a87730f26 0x4403780a10062 0x74008811b003a 0x740b7801d02ba)) (q (w 0xc619288ac8023 0x4443080f50a55 0x19e129875480a3 0x44068816d0039) (w 0x218415c80510086 0x4a021c0110002 0x1a141ef821f0842 0xbb44ec84610dfe))) (q (q (w 0xc2d186f51142 0x744b088290086 0x1c92009c0110002 0xc7c00982530342) (w 0x22841ef81c91292 0x118437f86f50d0a 0xcd44ec85a308b6 0x12c4b0882905da)) (q (w 0x4001801d0226 0x10c2dd801110b2 0x133a000c0010886 0x34c1eb400388f6) (w 0x14bc19286f5027e 0x418281748023 0x40d387568027 0x10e29782fe803b)))) (q (q (q (w 0x239a028c89308bd 0x16a439d8b0d058e 0x1fe44989ce80df 0xcac43881050f31) (w 0x136c42b896b0636 0xc2fa40a18002 0x103a001c3250b46 0x3ec21f40b7864a)) (q (w 0x37a05cc017061e 0x2ee2978043036e 0x157c27e85dd0555 0x30e49e8756817b) (w 0x68a067c0010541 0x414f40d18002 0x39e00082a281bf 0x2fa07ac0010535))) (q (q (w 0x406340bf8002 0x4160008196818f 0x163a095c0010b15 0x42c841338002) (w 0x4f6000827e826b 0xc4a09fc0010531 0x445741758002 0x64e00088b682fb)) (q (w 0x16ca0cbc00110e1 0x445d41998002 0x68e000836e8343 0x232208fc001023d) (w 0x401541a78002 0x53e000814e8057 0x23a20e4c00111c9 0x447b41d78002)))))) (q (q (q (q (q (w 0x4a6000812883b3 0x23ea0f1c0010549 0x40b541e58002 0x79e000823282d7) (w 0x14020f8c001120d 0x448641f38002 0x80e000890e83f7 0x246210ac0010ee9)) (q (w 0x410742178002 0x87e000859a841f 0x24ba111c00105f9 0x40fb422f8002) (w 0x29e00080a683ef 0xf3a119c0011245 0x43dd42378002 0x90e000893e8483))) (q (q (w 0x235a122c00105ed 0x435142498002 0x176000805c849b 0x8aa02bc00100ad) (w 0x4145422b8002 0x99e000835484b3 0x312060c0010181 0x418440c58002)) (q (w 0x9c600082c284df 0x612064c0010191 0x42df41858002 0x3fe00080fe84e7) (w 0x67a10dc0010435 0x40cd419f8002 0x89600082248337 0x10ca032c00100c9)))) (q (q (q (w 0x407742758002 0x9de000830681df 0xe5213cc001086d 0x4004427f8002) (w 0x600084228013 0x2212140c0b70b45 0x124419828117ca 0x99c1ff84e310ba)) (q (w 0x302c3c24283834a 0x7a2143c165050b 0x29b421341e983fa 0x194c1de86010da6) (w 0x9ec02280eb189e 0xac436d84030aca 0x225445084b91306 0x1a144e0864d0d4e))) (q (q (w 0x1bd4578853b0a72 0xc9437986ff0dee 0x110c1d185a30b52 0x1160db85a113ee) (w 0x112028c1b700a1 0x1d840b788330502 0x3ae2728884808b 0xa0c27183ff008a)) (q (w 0xbc41544045898a 0x14f42fa826d05c2 0x9ee26b882c83fb 0x2eea141cb931385) (w 0x12242f1800b0b4e 0xa2e190813508f6 0x21ca011c0230f59 0x11602284e309a2))))) (q (q (q (q (w 0xc9432588f30cd1 0x2704036834a851b 0xa344a4871d0d0a 0x14e432a83a9040e) (w 0x116c19281b70a76 0x1124022406d88c2 0x3260648016808b 0x178c1588b270ae1)) (q (w 0x27040db80bd1142 0x2f637a89530dfe 0x81e3d380490f25 0xa3e33981710e7d) (w 0x116271804501d5 0x11602284e3103d 0x15d2075c449083d 0x1b9c0024293864a))) (q (q (w 0x11b44ad83470cde 0x249c2af848516be 0x36c44583251132 0x106c1eb42978a5e) (w 0x101214cc3251126 0xa6e0248835114a 0x19c41680bd0b45 0x1241ff80450666)) (q (w 0x57c0a8429f84ce 0x1e7437f868517a2 0x128c19282810b46 0x1bd20a8c29f07fe) (w 0x3dc2d183830926 0x1d4441682070a5e 0xffc022829f02a2 0x54622482670092)))) (q (q (q (w 0x2ec14fc4e510e9 0xa860a883ff008a 0x6dc19981110cd1 0x157c5a484fc8223) (w 0x139441a42a38dba 0xa840ab8049054b 0x48c166415182a2 0x30942af89828247)) (q (w 0x228444983250362 0x54626881508363 0x194c4828acf05e9 0xccc3d6802301c2) (w 0x104c092845081c3 0x4962d7847f08ba 0xffc12983251299 0x16a4021829f008a))) (q (q (w 0x13441ff804502a2 0xa86224875a853f 0xccc2ba882d02de 0x5460a88045053e) (w 0x6dc297883b01ed 0xaa60b7882d0f26 0x14bc246804d00fd 0x254c3ad8745036e)) (q (w 0x254c0a882a90892 0xffc14f85a30dea 0xa92026c4d1008a 0x90c3a8407f82de) (w 0x1fe03f81518ec6 0xa96416824310e9 0x14bc08881610f49 0x11441a83ff00fe))))))))) (q (q (q (q (q (q (q (q (w 0x1fe272829f009a 0xa7c03f84d10549 0x112400e404d809a 0x180a03fc04d0886) (w 0x5bc0b288351726 0x69411f876318de 0x44603f804d01ca 0x1063d780ab0081)) (q (w 0x1fc02680150221 0xc2c42f4111847e 0x11bc0a28602847f 0x16a4021823f04a6) (w 0x134088807f0082 0x5940c04145808a 0x11bc0a284db0efa 0x16a4021823f04a6))) (q (q (w 0x1fc02281110082 0x5bc6234041809a 0x13403f885f0746 0x842020c4e50082) (w 0x19c644403d807a 0x107c02284e51042 0x11602083ff0e9e 0x13612987551041)) (q (w 0xe6454681630e59 0x2f94297882300e2 0xcac02684db1032 0x13620f82530e9e) (w 0x14bc3e4808300d1 0x139441040719142 0x10602280410892 0x1d3a022c2531621)))) (q (q (q (w 0x138c442407f82ba 0xaf41958b3c8107 0x2040b541118636 0x3e407782250602) (w 0x10a409e8135042e 0x17bc00980410b3e 0x290400283028027 0x2acc39d8a170aa6)) (q (w 0x1bf434288a10dce 0x94c25186ff0dea 0x672002c52f07fe 0x300c14540f98b4e) (w 0xc6c00b814f146a 0x407782250602 0xd1409e8135042e 0xc3a0a2c0410b3e))) (q (q (w 0x275c291857f049a 0x167c10c843d0876 0x58e24680410212 0x1bd445081450fa1) (w 0x20c27188870b46 0xc6c00082a0828b 0x1bfc002868506a2 0x1042cf84d10b46)) (q (w 0x1492002c3ff04a6 0x6e45208553078a 0x121403487c90dce 0x24cc33e86830b5e) (w 0x94c1958b1111de 0x58c3d240698a5e 0x213443a888900d2 0x10a427c84d1000a))))) (q (q (q (q (w 0xffc0a28041054e 0x85c1808a34800b 0x516020859f027a 0x5120b1c4e30ec1) (w 0x4077831b06ae 0x5ae020859f026a 0x1d6a0b1c34502c6 0x1bd43a280730126)) (q (w 0x94c2d1875502d6 0x104268834502c6 0x1422485a907fe 0x24e5d2878480e7) (w 0x1e7a041c0730105 0x1a44b587a50636 0xffc09e808304a6 0xa9c21484f90b3e))) (q (q (w 0x1cc43a884d000a 0x16272804109a2 0x1ce00281a50039 0x180c16d80c501bd) (w 0x4f409a820b0c1a 0x1400e84430ec6 0x1ce27280730082 0x1114039800505a5)) (q (w 0x138442e408380e6 0x1cc2228083000a 0x25ac476823e80e7 0xcac03982530156) (w 0x20c2d083ff000a 0x14169801c80e7 0x20e2218762800b 0x1cc3b184431449)))) (q (q (q (w 0x1422280050886 0x5ac41b400589ca 0x5bc41988350026 0xa43b14013800a) (w 0x10400280130ea2 0x51423d85c88027 0x3bc41688350636 0x134409a816f0002)) (q (w 0x1ce020859f000a 0x2e8c28782d109fd 0x16a44ae86f5035e 0x14bc2d182bb0aea) (w 0x1d143b18245001e 0x4c03987510eb6 0xa9c00e84f90b3e 0x1402084d1027a))) (q (q (w 0x5bc1d1400f8096 0x4e00284290106 0x85c077830101ed 0x167c00781c50ea2) (w 0x4f409a8013003a 0x2ca2007c0050082 0x5345544013865e 0x18dc45084ff0276)) (q (w 0x22142e087110e0a 0x30d43c2846509c6 0x16a40e4820305b6 0x22240858a1f035e) (w 0x54c2cf81e30576 0x21d442f87a5048a 0x4f409a8449106a 0x44c002804109a2)))))) (q (q (q (q (q (w 0x112400a401d801e 0x56007801d0852 0x217a00ec449001d 0x104153883503b2) (w 0x7400a8147000a 0x14222800e800b 0x31c00b400589ca 0x3f403c811d017e)) (q (w 0x66c066400f84fe 0x2fc0fd80f505ae 0x17200ac275002e 0x167c1128b550512) (w 0x924115843a803b 0xada020c1330b3e 0x4a415e801701a2 0x9fc2cf813d0212))) (q (q (w 0x8bc0d0801680e7 0x167c09e811080f3 0x5c0cf80f48107 0x52400b40ab84e2) (w 0x2fe13f819b033e 0x52060c0c10191 0x9fc0008225029e 0x32607e821e818b)) (q (w 0x3360eb8a810399 0x96c08380c101cd 0x144407640d18876 0x277414682a318f2) (w 0xc942d482f31366 0xb243ad40ed836e 0x41e00287510eb2 0x22fc372824b0481)))) (q (q (q (w 0xec456f85a9036e 0x140a088c52f0a0e 0x2ea43a141358636 0x20ac14083428277) (w 0x21a442a80050092 0x13ac4354145800a 0x1443481450293 0x53626b8862828b)) (q (w 0x5160028869028a 0x31c0df8053002d 0x3bc11280c9029e 0x8cc43584490eb2) (w 0x142cf85ef0266 0x8ac33d832080a7 0x4cc11280c9014e 0x14a077c59f0bde))) (q (q (w 0x21540a2881702ee 0x184002886910da 0xd0a029c00510da 0x13ac43580530006) (w 0x1421a885510d2 0x11240028869029a 0x18600288690292 0x3f400783570039)) (q (w 0x5162cf80010636 0x21a43ac84eb10d6 0x2154030881700a6 0x21a40a48449000a) (w 0x21a40a48443000a 0x7c3ab4053800a 0x2c6018016803f 0x4cc0df82750436))))) (q (q (q (q (w 0x238a030c5ef0132 0x5c07d81d11286 0x252c16d82750436 0x1bd445083250266) (w 0xd0c3d140fb8b46 0x99c0ee815d01f6 0x7e00f885c81f7 0x6fa0a4c16d0e71)) (q (w 0x524019800b021e 0x43e2f7809917a2 0x1a1408784d71879 0x19e2087c5a30dfe) (w 0x64255817f0ab6 0x8ec01186528293 0x252c3aa82ef05be 0x168c37f89c1064a))) (q (q (w 0x8c0ad87a28047 0x1e0c5e8873d0292 0x2dc087887302ca 0x1b0437f8685064a) (w 0x168c37a88a10dee 0x156c0f7410f80a6 0xdd42558191095a 0x1d0c3aa80230472)) (q (w 0x2f4438f8167081a 0x1bfc34283250096 0x17bc2d186f70d82 0x2c04480868047) (w 0x2dc04c874d0eb6 0x17bc37f8685064a 0x1d840118745091a 0x1bd445080a5021e)))) (q (q (q (w 0x14c02580fb0b46 0x1e42011c01f04ce 0x5740778061113e 0x207c2cf80c4810f) (w 0xcdc00b4087810e 0x4f409981bf03e6 0x2de23581d68113 0x22416d814f123a)) (q (w 0x1d843a7827f0b3e 0x5b43964087810e 0x1a141958bd10113 0x322407785a30dfe) (w 0x53c4a140c581de 0x32411580410102 0x1062cf80fd044a 0x4cc1a280c5103e))) (q (q (w 0x4cc07c85d28103 0x88404e40c58bde 0x2c1ed863506e6 0x14142f7804b0132) (w 0x1d0c09282df018a 0xb6c0b3840d037e 0x247438f8239048e 0x1bdc1958bd10eaa)) (q (w 0x168c37f86850e76 0x10ec1868378813b 0x2743a2846b091a 0x21c04087610e9e) (w 0x99c00f802309f2 0x7b431a401f80a6 0x2b9c1f3847f03fa 0xcac3aa826d0bea))))))) (q (q (q (q (q (q (w 0x2c3437a88a10d82 0x225432886ff0d0a 0x14c2d485a30dee 0x1f6a040c3e90047) (w 0x21e0ae87a31726 0x2174043800f103d 0x1ba04ec01f0686 0x194437f86850006)) (q (w 0x7c2d486f7112a 0x14c2d186f51142 0x11ec25b814a8007 0xafc18d85f503fa) (w 0x3f439d8001044a 0x1bfc342813d0b3e 0x8c644406f8b46 0x7c025800300de))) (q (q (w 0x168c37a88a108ae 0x228422b8081013a 0x7c02585a30dea 0x1be628813a8007) (w 0x1d74025802300f5 0x168c37b889500de 0x2502001c01f0006 0x17bc19085cf07f6)) (q (w 0x3c408e401f829e 0x79c03a819f027e 0x125c28e855900ca 0x97400f8379009e) (w 0x22142f78061029e 0xe4067402397ca 0x3c408b8119040a 0xc84186833104b6)))) (q (q (q (w 0x17bc275809906f2 0x1441c18c3680cb 0x7ec33e80b918d6 0x5ec09883490af6) (w 0x14740fb82db0ba2 0x1940278495037e 0x2640b284d710ea 0x5b439f82510bde)) (q (w 0x45c21d405189d6 0xc94028406584e6 0x3bc3d28821028e 0x8c5f2888502ba) (w 0x1e12011c26702fa 0x5740b287a50d3e 0xa0a028c02307ee 0x8c2758a2509d6))) (q (q (w 0x24a037c023010e 0x1d6410808302ca 0x207c07e84990039 0x1bc03a84eb042a) (w 0x7a00ec02300a2 0x1d8a011c14f04c2 0x39400e876109d6 0x169c5b740038006)) (q (w 0x11ec00585e30a3a 0x228400f837906da 0x168c0a786f504ba 0x7604c813300c2) (w 0x147423d89a516dd 0xcc190800b06f2 0x1bd405e88a1105a 0x1e4c199801d0b46))))) (q (q (q (q (w 0x3bc0ae809918c2 0x5bc1338c2d0266 0x2c0f4827a8017 0x5bc41983430b46) (w 0x9ea00ec0030186 0x1e4c07b8383158e 0x168c37a8953003a 0x20cc06180530686)) (q (w 0x203a00ec00302de 0x20cc005801d028a 0x2e00180c302de 0xccc26b80bd0eb5) (w 0x2c3b083430b46 0x1d440ea80030186 0x107a00ec00b0006 0x2c3a8801d0052))) (q (q (w 0x13ac41a400b8006 0x5440b78833003b 0xe00180c30016 0x84a005c74d0431) (w 0x40c18a820f038e 0x9dc0f980170832 0x4cc09e859f04fe 0x70c0a7401f800a)) (q (w 0x9dc04b801f0382 0x11240014029827a 0x11dc0278b9a8067 0x1462f7847502ea) (w 0x37c0f98a010875 0x6fc027818503fe 0x13ac02885ef0132 0x2992030c15702fa)))) (q (q (q (w 0x15640db852d1476 0x13c26b851d10ea 0x8c1308b9b08f6 0x1440b98061029e) (w 0xa9c2f784eb080e 0x51c06d81570092 0x18608983250686 0x5540a785410701)) (q (w 0x123c220825b03e6 0x231c3a68321061a 0x5f427587a5091a 0x14c03081570bde) (w 0x12400e80330006 0x29a030c03302ae 0x17bc220832103ae 0xdc073406f8b3e))) (q (q (w 0x6fc0ff83a50072 0xe62f78099080e 0x8c5cd83d3009d 0x1bc50f806b0072) (w 0x5f4275805102e6 0x2a011c13d02ae 0x13ac4108023091a 0x2e089834502ae)) (q (w 0x2c00e824302a5 0xcc0ab800300c2 0x2c086885e8017 0xef2005c03302ae) (w 0x228400ec5bd0a22 0x16a43128623112a 0x225438e801c8047 0xbfc33589c100da)))))) (q (q (q (q (q (w 0xa9c26285a90cd2 0xc74118801d864a 0x16a43d280db0c16 0xa140ac834310fa) (w 0x19c4315828e8073 0x44c0b48c350cd2 0x13e0b087a501b6 0xd0c02784d70549)) (q (w 0x20d40b087a50666 0xc01980530072 0xc7400e40398016 0xe200ec60b01b6) (w 0xbc00b403989d6 0xbe13f80c1143e 0x116433b85b50b79 0xb0423d847f093a))) (q (q (w 0x19f433f88a1112a 0x1cfc1288bd111de 0x16a4305884d02ce 0x1084339404f8656) (w 0x1a043138461025a 0x286c2de405197a2 0xb0423f80510cee 0x6cc29c88a1112a)) (q (w 0x2ccc477867d0cfe 0x1cfc02f825117a2 0x275c00b801902ce 0x16a4305884d1542) (w 0x62402784990656 0x6620384d710ea 0x264c59982271265 0x36430886070ca6)))) (q (q (q (w 0x641a1404f8656 0x13e4005800300a6 0xcc3d280391042 0x264411e81da8033) (w 0x12ac57080d50c22 0x19343608895022a 0x119438e87170c5a 0x8a030c05f093e)) (q (w 0x34c33986250c52 0xb0423d8aa10282 0x1c1a011c59f027a 0x18942ac82db112a) (w 0x19cc12f8b3114be 0xaec069810b039a 0x184011831b03ca 0x135c203859f027a))) (q (q (w 0x11941a18a390bf2 0x5c439f849f0b52 0x30d42328699106a 0x213408984d710ea) (w 0x20843d280190f0a 0x2c019800300a6 0x66275803909f2 0xbcc232808305a9)) (q (w 0x76441a81590f0a 0x19fa011c1471042 0x1dc4396876f1016 0x5640af880f151a) (w 0x90c2f983ef0466 0xcc01c80190046 0x2e00585a90b76 0x2c01984eb10bd))))) (q (q (q (q (w 0xcc1fb88848017 0x1b5c33440198016 0x207c395873d036e 0x90c2f5823302ce) (w 0x72011c4db10e6 0x12ac028401d8b52 0x19fc17086c11676 0x23bc58887b3130e)) (q (w 0x21e4424872b0e7a 0x182c26d8873093e 0x118422d80530b52 0xcac00c8023005a) (w 0xc42e82431066 0x59c019800b110a 0x6ac50681968073 0xb6c0d181930fee))) (q (q (w 0x7440f80390cda 0x21e40298023005a 0xcac00184db10e6 0xcc44282431066) (w 0x2c3d1801910ba 0x48404a401d800a 0x1a3c2ff827d082a 0x2b1c455803f0712)) (q (w 0x1b4431584ab15ca 0x19bc33880ad0d82 0x207c06d86690cd6 0x127c42485eb0466) (w 0xb2011c4db10e6 0x743c180230d3e 0x14c3d1832b0032 0x217412188330006)))) (q (q (q (w 0x760058033110a 0x2c74455402382b2 0x1cf4220805f01a6 0x12740af83210e56) (w 0x8cc40f835d036e 0x136c43985eb07aa 0xe642e848d0486 0x4240cc80cd057d)) (q (w 0xb4076881f027a 0x8c3c180190072 0xc0898053003a 0x165c09588791092) (w 0x90c41984db10e6 0x2c42e8033110a 0x89452b80148007 0x5bc13f859f0002))) (q (q (w 0x5622180028017 0x20d43d2820b1385 0x574001876302de 0xa00ac0150ec6) (w 0x18a00ac015088a 0x5bc3b940198852 0x13ac00a401d8e86 0x20d40b78762802b)) (q (w 0x69445387da8047 0x1d842c98003002a 0x10440018445002a 0x102c0c64003802a) (w 0x1d8c3a785a30022 0x5600181650eae 0xce001804d1029 0x1d8a01cc0bb0005)))))))) (q (q (q (q (q (w 0x5412981650eaa 0x19c20540158006 0x1dc42d18011031a 0xc00a87790f0a) (w 0x62c28584ac802b 0xe2c349844a807f 0x13409180ae809b 0x1cd2026c371007e)) (q (w 0x168c4da801103ea 0x157c14c40518006 0x95c5cb88ef0cfa 0x3943b1816d0e7e) (w 0xc297832b00a2 0x21d44da873880a3 0xcac001840b02da 0x26d40444053841a))) (q (q (w 0x14c02888210e9e 0xa42028c32b0006 0x21d448b835d009a 0x168c43580e50ec6) (w 0x6c43608947014a 0x19f433f86811142 0x94c0198b970072 0xc2a4801500a2)) (q (w 0x22b42054015800a 0x168c37f8685064a 0x168c008879d0006 0xc3cc87a50f22) (w 0x1360ae8015802a 0x2a4412d82db03e5 0x1a1420583910202 0x168c00886ff0eb6)))) (q (q (q (w 0x1343ab8763091a 0x5413381330006 0x4600a807f064a 0x22b40b2840b0ef9) (w 0xa4c2d186ff0d0a 0x564e183250006 0x54179884b050d 0x1a4200ac011064a)) (q (w 0x1bdc026c2e105e2 0x168c18c85370a6a 0x20844d7805192ba 0xc2a484f9102e) (w 0x14dc0264061800a 0x257418c86f7147e 0x1d8c283804d8b46 0x18400a87590eba))) (q (q (w 0x442d4804b0006 0x14dc3544011800a 0x96405481cc802b 0x46c02e807d0ada) (w 0x3f4112800f0192 0x3e09980030b3e 0x14c3b5825500e1 0x13e40ae87990656)) (q (w 0x1bfc3428011054e 0x1bd44a986f70d82 0xc2d186fd0dce 0xfa2029c00510aa) (w 0x3c02982530eaa 0x102007c0110006 0x3c07240418266 0x3e00883450082))))) (q (q (q (q (w 0xb6c0a7864b016d 0x312a029c59f003e 0xc21d83830722 0x123400287590eae) (w 0x94c3aa846b0e8a 0x1bd4342895300a6 0x1d5c3b185a30dfe 0x3e0088003001e)) (q (w 0x14d437b86910ef5 0xbcc17082f10a6e 0x1d4425826d0b46 0x167c00081650636) (w 0x14e00282a70006 0xcd41b0801512b9 0xc42a80e50a0e 0x4415384f90096))) (q (q (w 0x56002800f04ce 0x1d643b1850700a1 0x3c133801500a6 0xc00882a709f2) (w 0x218a007c0050096 0x4600288170072 0x94c01c8a8f0735 0xcc3c840158006)) (q (w 0x5740b28011002a 0x2f9402b84db07ee 0x5600785a101ca 0x543a7810707ed) (w 0x3c26d8003068a 0x12640d58064802b 0x31c115800b141a 0x4ac00080c902ba)))) (q (q (q (w 0x600282330b2e 0xc6c0858701011d 0x29940d782bb057e 0x1d643ad852f04d2) (w 0x4f45b6802d0002 0x4ac0728597002a 0xc00784db0b42 0x1d7a000c005068a)) (q (w 0x218c1928aa91146 0x16a400188170ef6 0x1124000400b800a 0x121409c8426801f) (w 0xe940a180a306e2 0x2c5431e81eb0d4e 0x1f2c38e87171596 0xa5c204824f1116))) (q (w 0x1dc5cb80db0c96 0xa6c45287a50e7e 0x127c0ab887d0002 0x14bc15181bb10d6) (w 0x560028003064a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5771894808),(1,112),(2,229),(4,1107991623890296872),(5,8486322014808871567425),(6,1121514516997365801),(7,8120877121),(8,1035927976564760617),(9,210014103363615),(10,435602640087695675811606436052281619570728),(11,9798992004),(12,136347764326487),(13,869299743725125656),(14,85766202163224),(15,1139528915842687016),(16,105563317649472),(17,136347495432216),(18,4169459612149284053069),(20,76472491014803894621683737),(21,12617588869),(23,5030569953957698540145364670808104),(24,1441214007528054825),(26,16980123831),(28,56629211357225),(29,136903559970902),(30,34154552728563378471297049),(31,13134590742768994590761),(32,1139528916111122585),(33,4501514517372234817577),(34,1441214007527940127),(35,262464748901864310168371920935),(36,16980123703),(37,548888),(38,2535603294400219929730713341411393),(39,9683496572186908793469279119189889110849926266884),(42,120410953269431),(45,4612194981816908308559),(52,279806489213132354840699412511),(57,968374535870193704),(60,139100503122054),(65,9150553435093189795903),(66,7646946311375637246953599611191320),(69,136347764326464),(70,7181172760),(71,4612194981816908103740),(72,86865713807384),(77,869294790016688182),(79,3991987216445864939026228519325764451024863272),(80,5050849884959306829137348059996208),(82,210015043280982),(85,8855283918431992201256),(88,72544072541014339292790897),(89,117656066375744),(90,1121530462063083584),(95,968380035039010856),(96,10537312390),(101,2535563672459985595237813312790574),(103,134152365310100),(104,604181842487245953856395534493),(107,1396149973036507155),(110,65969227100266820102851095985805008900),(111,134153036513428),(112,34896808375581240277096386598228345158683802722308),(113,1396163717401862163),(115,1098981675118133396),(116,136349978918936),(117,100063678824502),(121,549495786166476847),(122,12617810068),(127,616566683009358502742650429572),(130,1315075283132653572),(136,309519165886922851916039135260),(143,12953559214),(146,229254281551901),(147,59485184138905808780370772040410824744),(148,118208171581587),(149,2040053),(151,113945870693662265891635229),(154,57730820081583108913930276),(155,4501514520123564228670),(158,1499315),(161,487303127007551872439725255637095915380780),(164,63477857930829675181682047103856353285),(167,16980091054),(171,16912449656),(186,16980091037),(187,1026926830194491492),(188,105557411463192),(190,16442687608),(193,4612194981816908087344),(199,100066094661656),(201,136901815623844),(202,135254360342735),(207,11074052136),(209,136901815623813),(210,1015895),(211,16711688375),(212,8523395679381877997679),(214,4612194981816908365865),(222,999917328065290399),(225,100617059360808),(230,1035923583015108649),(231,1117024664420122665),(233,2182505645310865408591997754023016060245174422176710991876),(235,135252212572310),(236,9150553440590747844638),(239,8053940326),(240,309519165776233361033744687133),(248,136901949841543),(249,134153036513413),(252,2150170653798176430888464083681311),(256,309519165886922851918522531905),(259,711636915140878366),(260,309519166071403799054708588588),(261,47833118138397),(270,136896043286552),(273,32038895677780574146494492),(276,1612345298024652847),(278,57733181580107307199561768),(282,40878629220683116080474544848105685142),(283,1040435979809448089),(287,117655798071382),(289,16711868609),(298,13209309965288424874031),(305,63639325879209793013382106166174654513),(306,136347495743528),(307,16912449560),(308,13245325257006199382081),(309,16711868540),(311,12953559197),(316,616559126079148128665671835696),(319,118209782013992),(322,9150287690829337731127),(328,8855477605105967595673),(330,1116998818849554525),(332,124829523484125544499830834),(334,210014103380027),(338,1035946119849099328),(348,117655865049152),(356,4169428086949677555753),(396,68727597793340),(401,563009331411771440),(412,1040437629077045423),(423,210021686665247),(430,1786065),(431,175934544551967),(433,17614360255194815450199064448174727207),(434,196820165517379),(454,1603343596529664077),(457,13208377720165357707305),(461,37783101282017120587538480),(468,15053020595190753755202),(472,115154353777909426801123369),(480,4612235513113841639501),(496,1657386792527716400),(504,4169450606049742061616),(507,2039848),(517,1892392),(527,100059853537304),(538,125351036977176),(541,122060220711062),(544,14430101654),(579,1396146124410314777),(610,1491011),(618,4612194981816908169281),(636,7181353014),(652,210014103363639),(704,1842008532686258180),(740,544997684231782462),(766,1396146123605008409),(767,1769950938648330244),(769,136353804419100),(773,4612235513111626752041),(781,1751958533056086060),(787,3449113),(804,3449129),(809,1783483730447679532),(825,10330361342607443001361),(834,3547457),(838,3252551),(840,69288544861295685473223286171896234028),(842,262472003526792244406432153644),(843,37783101282033065653624863),(845,14610298737421724516418),(860,11806425149670295044113),(864,3416421),(865,3449189),(867,262470492037476332793527459884),(869,111234309995293603084910637),(872,3481959),(873,1711436586065436741),(879,4612194984563271082013),(882,4612194981816907989030),(883,3481969),(949,13578406981846893895725),(976,10920981420936351916049),(982,767554863178799545422083964932),(1006,131956026753228),(1023,7896071240446439505981),(1038,1720442135247331383),(1055,4612194981816908365884),(1087,1711436585125814331),(1097,3383607),(1098,3416445),(1101,14094708639879320035353),(1104,3383679),(1106,1441214007528054801),(1109,1261023840260243464),(1119,4501514517372033490985),(1121,136347495432222),(1136,210015110414398),(1142,562997786539589663),(1144,309521886228302928163606331430),(1163,15503941847),(1180,4612194981816908349520),(1186,108210888641608759284252750),(1193,3383655),(1198,37783396483990237702078530),(1201,4612194985665198800944),(1202,13577366650333441073200),(1205,4612194981814492184624),(1220,4612194984565821653040),(1241,4612235516959917588540),(1242,544997681681383441),(1243,14020088513050473668653),(1248,3547447),(1281,1720442135448969310),(1291,210014103412795),(1294,118210789040275),(1295,9150553435095270719608),(1299,968383331761438748),(1302,13577312605488510918735),(1307,4612194981816908087334),(1310,34156213174254881670037540),(1330,1612349146651205670),(1336,10267901968),(1350,9297978754048064987190),(1351,9298194926832661831741),(1360,122060220588167),(1362,1711436585126060123),(1364,1720443784716410942),(1366,13208377720165559099433),(1381,108208011408953200419414117),(1385,4612194981816908103728),(1387,122060220391559),(1388,13134644792563942072388),(1391,1711436585461653564),(1393,1711436585461653596),(1411,210013029621815),(1413,14020088513049668231213),(1415,108312969494662),(1418,495449840583925815),(1419,10920927381589449711621),(1425,118210788769887),(1435,118211594346631),(1457,1612345298024800335),(1459,1720443784716410974),(1473,9187302805307445731481),(1478,1603340847884836900),(1486,66527702065219),(1522,16980582615),(1549,105563384447004),(1560,1657386792527601711),(1562,1116978479696379925),(1563,112713230516357),(1568,14094969864054763257903),(1570,13208377720165357772847),(1571,136349643374679),(1575,309517049787010571166598676524),(1579,1720437186975219763),(1591,136347495153688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x19f44508c570531 0x9941928003002a 0x560078821098a 0xea2016c0310005) (w 0x121423f8581071a 0x121c44d81b50ac6 0x1e12018c003007a 0x12340ac843b03a6)) (q (w 0x35c58b80310f4a 0x228436086490c4e 0x19f433f86811126 0x21ac2628391005a) (w 0x21d4129832510fa 0x1441080030072 0x56000800f002a 0x229439f81670509))) (q (q (w 0x21fc104402d8006 0x225447089b715c6 0x16a433e867f1142 0xb4018c0030a0e) (w 0x21ac43e8821064a 0x142628015001e 0x7c1af8028802b 0x1dac50b81268053)) (q (w 0x1b04297849f04aa 0x1bd445089530dee 0xc2d186fd0dce 0x10ec1c881ce805b) (w 0x42424680030a92 0xa402287a5000a 0x55c00a80010006 0x1641164029801e)))) (q (q (q (w 0x34c50f88ab033e 0x1e140e181d70576 0x9fc00f8079029e 0x8d200fc59f027a) (w 0x42c59b81cb0882 0x167c09e80030a92 0x61c3d0873e8067 0xc06080e702ce)) (q (w 0x354591804e807b 0x13e02f867301a6 0x10ea01ec1750079 0x62c069804f069e) (w 0x94c58b87a10ce6 0xdc067404f8006 0x4f403583a5161e 0xcc00b805506ba))) (q (q (w 0x13c39f4037943a 0xcc01e8c35006e 0x4f4089806910ea 0x5f442682a709f2) (w 0x21ac56586491142 0x189c00f867d12a6 0x40ab80290d02 0x1400a800f0006)) (q (w 0x1e9424681bc803f 0x254c4358acb003e 0x5400780290cfa 0x2aa00fc0050006) (w 0x1e14039802f000e 0x20c4d982db05e6 0x16a41a2854904fe 0x14001886b0a0e))))) (q (q (q (q (w 0x30c41f08c4e800f 0x1a0c44a86e715c6 0x5643d280450cfe 0x182c42686df0f0a) (w 0x1c12983230b52 0x14001886b0a0e 0xa9c27c801f001e 0x561fb8007802a)) (q (w 0x36c3058b170f59 0x77c43188930c92 0x25ac33e86811032 0x94c2d4832b008a) (w 0x218a00fc0050006 0x1400188170086 0x191c58b80dc8053 0x14d432986910cd6))) (q (q (w 0x258c0ef82f10a6e 0xc8c19280390736 0xbe00182530a0e 0xe0c16d818701a1) (w 0x60c2468a3d0ee2 0x1e4429781e109aa 0xa4283802f1032 0x131400a8253003e)) (q (w 0x4ac2d084db0006 0x4003826b0b52 0x1a413c879a8003 0x94c26d883d10c6) (w 0x415384f907ee 0x560028003000e 0x1b9c571820912c9 0x19fc3418841112a)))) (q (q (q (w 0xc8c195804515a6 0x7e00182530a0e 0x8041c983e3189d 0x135413481ad06ca) (w 0x94c2838323093e 0x542d480030c16 0x415384f907ee 0x10ea014c00704d6)) (q (w 0x4240ac86df144e 0x7c014879d091a 0xfdc00a85070c16 0x16a400082a709f2) (w 0xc00384db04d6 0xec007885e8003 0x59c3ff40078002 0x217c4da83190e6a))) (q (q (w 0x1c2838325068a 0x1400088550006 0xb841ee8142802b 0x2b4c0478137049e) (w 0x14bc24f84d504d2 0x141c00a84db10ae 0x215400180070b52 0x14192800110b2)) (q (w 0x215a00ac001102a 0x1bfc342802d0816 0x215401d885f0b46 0x54153800110b2) (w 0x20e4026401f800a 0x7c28385a910b2 0x1400088550006 0xb84178809e8053)))))) (q (q (q (q (q (w 0xaec18d89b315a6 0x127c1348a65035e 0x217c11f85990a5e 0x7c2d485070052) (w 0x442c88550006 0x1400a813d054e 0x60c16d81a2803f 0x3c42f823f0142)) (q (w 0x5400f8253000e 0x14001800110aa 0x4c1c681f88003 0x127c622876b0b92) (w 0x254c37b86c10a5e 0x1bf437386f51142 0x1e19980030b46 0x494003840b1059))) (q (q (w 0x5740b28793003a 0x23402580490ea2 0x10d42d186f704ce 0x1043a84007800a) (w 0x1c20f800f806a 0x205a003c2670046 0x21b441581770092 0x2f940034013800a)) (q (w 0x4059844904ce 0x186c31f8104800f 0x4003808a802b 0x1e00080b304d6) (w 0x1bd44a98aad01d5 0x4c00180070b46 0x2c8c583401d8002 0xfc3d680e101a6)))) (q (q (q (w 0xe441ae829106e2 0x1bfc4e08549122e 0x1bd445086f70d82 0x52419980030b46) (w 0x1bdc36085490666 0xc2d186f51142 0x57410340138026 0x1243a8882d0026)) (q (w 0x2cc22484c504ce 0x168c37a88a1014a 0x3ac00e8001000e 0x2f9404540078002) (w 0x2cc003801382ae 0x3c13340078002 0x1c00080b30892 0x30dc0ca87dc800f))) (q (q (w 0x2c40f9802b0ade 0x152448b8391143a 0x3e2cf813d0006 0x405980070025) (w 0x5bc2248758800f 0x4bc22481788027 0x4415882f0b46 0x1400384c50006)) (q (w 0x9bc09480aa803b 0x14009801c803f 0x5bc04680848027 0xa622480030b46) (w 0x740098001098a 0x112421a4013800e 0x20aa00ec0050002 0xae002886b0486))))) (q (q (q (q (w 0x4016c3f71069 0x1b2c28c8142805f 0x1e9456b801e8067 0x2aa45b3833308f6) (w 0x7e12180030a92 0x2b7c20e8b150445 0x22543738ad90d96 0x7c38b871b0d82)) (q (w 0x14bc43e84650f0a 0xc01580f3093e 0xca00fc2430b52 0x228436186e716c6) (w 0x1c14385870d12a6 0x21f400f8ae31272 0xac24f852f0486 0xa9200fc0030002))) (q (q (w 0x90c410801f0816 0x1c0008013005e 0x119c51686c6803f 0x2c2c111802f8dc2) (w 0x1b94552895315c6 0x3cc1d8832d11e2 0x22fc0db81ad155a 0x203c26d82a50a5e)) (q (w 0x13142d4882f106a 0xce001802b0a0e 0x254c5718b0b005d 0x4441d886e5154a) (w 0x22fc0db81ad155a 0xc28385a90a5e 0xd61218294805f 0x17f447081af0351)))) (q (q (q (w 0x1a5c46140378666 0x230a01cc0030056 0x228401c847b006e 0x2b8c38887051382) (w 0xa940018391006a 0x8c43e8821005e 0x131401580330486 0x1c0008013003e)) (q (w 0xa460d80208027 0x4bc0018507173a 0x2e744ae85a30a5e 0x1c000801d0a0e) (w 0x4c15384f90006 0xdd43658014803b 0x14bc24f832f0452 0x21d45548ad9171a))) (q (q (w 0x254c45086c30dce 0x1c14385870d001e 0x3043c2846515c6 0x76405f800901ea) (w 0x167c13f802d0486 0xac28382a709f2 0x5a004c0030002 0x2b7c55082db0346)) (q (w 0x14bc0d683b108f6 0x20d4095800d016a 0xc000802b0a0e 0xa74627400d8012) (w 0x1b8438d86cb1882 0x1b344a986d10d82 0x14bc28385a9128a 0x4015849f0006))))))) (q (q (q (q (q (w 0x2b8c012869b0d1a 0xec4552848515be 0x13e4297849f035a 0xac00180090a0e) (w 0x213415381d90002 0x1c009800d0486 0x47c0074009803a 0x3400482a50672)) (q (w 0x4009813d003a 0x415c4009800e 0x69c40a400d8012 0x217c11f83f7005e) (w 0x215442c8829001a 0x400380091072 0x1e0d28001800a 0x42004c4430001))) (q (q (w 0x14004886b09b6 0x1a9401385fe801b 0xfd40718ad90952 0x95c1e089c10d82) (w 0x2b4c09b871d0e2e 0x141c2d48325103a 0xe1c24f852f00b6 0x3e000800309aa)) (q (w 0xec41c986d30195 0x9a41f881ad0306 0x206c40c852f093e 0x4e00480e88023) (w 0x4c301820b18dd 0x4e00480010852 0x5600281650eb1 0x540b2800f0eb5)))) (q (q (q (w 0x13140c784db000e 0x29c43ad40158026 0x2a3c018820b0d72 0xc9400781df0efa) (w 0x16ec00480030002 0x11a007c4db000e 0x28dc194831f049e 0x2a3426a808f0306)) (q (w 0x2c007881b1032 0x16ec00984db002a 0x2e2628003000e 0x2c007c4450001) (w 0x4e01883508017 0x131443e8821064a 0x400481a504a6 0x56005800d0006))) (q (q (w 0x16a412984c50021 0xc00081a50a0e 0x5426d800b001a 0xb240ef80128023) (w 0x340d28011064a 0x4001800b04a6 0x8a005c4c50012 0x24000800d888a)) (q (w 0x561fb80118016 0x2b8c58580250d29 0x3cc1d886e5065a 0x6dc0d688bf093e) (w 0x23410e85070a5e 0x2c2628001086a 0xc00385a9002a 0x3e00780050022))))) (q (q (q (q (w 0x20640d2809b0359 0x2084407881709b6 0xc0058015001e 0x2e00280090002) (w 0x3e00480190001 0x280c4c482630045 0x21f42418445107e 0x16c28385a9109a)) (q (w 0x24435800f0002 0x31ba008c0050006 0x40048011088a 0x23b2008c00904ca) (w 0x3c000800304a6 0x24000800d0022 0x11f41b98362802b 0x6b426a86e507e2))) (q (q (w 0x16a4305887d0002 0x141c00882530646 0x24435800f0006 0x21f40094017800a) (w 0x24007886b109a 0x14001801104a6 0xc6c11b8c46801f 0x2c00b8875001e)) (q (w 0x2400a87a50002 0x260048001001a 0x2e0c3cd400d87ee 0x6bc0e686e50eb2) (w 0x25ac18d81f10576 0x242cc84db027a 0x34001825311da 0x1400580070002)))) (q (q (q (w 0x1e740ae875a801f 0x23b400484db001e 0x4006800304a6 0x3e0008445000e) (w 0x37c3a8801b01fd 0x24416d815d0346 0x6b41d8848315be 0x10a42a484350a0e)) (q (w 0x24095813d0002 0x3c00680070016 0x4600280030a5e 0x4e00581a70011) (w 0x37c0c3813501fd 0x2b7c16d81930346 0x14bc00881130762 0x4f400084290a92))) (q (w 0x3400580090256 0x3c009882b0a0e 0x20b400280070006 0x2426d800f0026) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h28 h42 h44 h58 h59 h63 h64 h80 h92 h100 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4042,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1077 21),(R u100 Z2049 100),Z3321⟩,⟨⟨Z262,Z4158,Z262,Z262⟩,(R u121 Z1268 121),(R u63 Z2399 63),Z3616⟩,⟨Z551,Z1527,(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1763 u106 106),(R u121 Z2943 121),Z3956⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1131 21),(R u44 (R u42 Z2130 42) 44),Z3427⟩,⟨Z459,(R Z1338 u92 92),Z2537,Z3670⟩,⟨Z619,Z1558,Z2795,Z3896⟩,⟨Z924,(R u100 Z1851 100),Z3052,Z3976⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4089,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1190,(R Z2221 u108 108),Z3495⟩,⟨Z491,(R Z1392 u92 92),(R (R Z2618 u52 52) u59 59),Z3776⟩,⟨(R u80 Z700 80),(R Z1603 u127 127),Z2842,Z3916⟩,⟨Z962,(R u37 Z1906 37),(R (R Z3181 u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4131,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1218,(R u42 Z2346 42),Z3566⟩,⟨Z524,Z1504,(R u116 Z2684 116),Z3826⟩,⟨(R u112 (R u80 Z813 80) 112),(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),Z3936⟩,⟨(R u116 Z1022 116),(R u37 Z1961 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R u112 (R u100 Z2055 100) 112),Z3327⟩,⟨⟨Z335,Z4165,Z335,Z335⟩,(R u121 Z1280 121),(R u112 Z2409 112),Z3632⟩,⟨Z557,Z1538,Z2765,Z3875⟩,⟨Z894,(R Z1787 u36 36),(R u121 Z2974 121),Z3961⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4069,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),Z2170,Z3436⟩,⟨(R u42 Z469 42),(R Z1362 u28 28),(R (R Z2563 u52 52) u58 58),Z3710⟩,⟨Z645,(R u63 Z1562 63),Z2802,Z3900⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3106 57) 63),Z3981⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u44 (R u42 Z2239 42) 44),Z3510⟩,⟨Z502,(R u21 Z1452 21),(R u116 Z2630 116),Z3783⟩,⟨Z736,(R (R Z1627 u16 16) u28 28),Z2859,Z3921⟩,⟨Z980,(R u37 Z1911 37),Z3192,Z4004⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4144,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1228,(R Z2353 u48 48),Z3572⟩,⟨Z532,Z1511,(R u116 (R u100 Z2689 100) 116),Z3830⟩,⟨(R u112 (R u80 Z819 80) 112),(R u101 (R u65 Z1692 65) 101),(R u121 Z2930 121),Z3941⟩,⟨(R Z1036 u92 92),(R u101 Z1985 101),Z3301,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u57 (R u42 Z2067 42) 57),Z3339⟩,⟨(R u1 Z408 1),(R (R Z1310 u28 28) u58 58),Z2426,Z3645⟩,⟨Z564,Z1544,Z2770,Z3879⟩,⟨Z899,(R u100 Z1799 100),(R u121 Z2981 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1167 85),(R Z2196 u59 59),Z3452⟩,⟨(R u42 Z474 42),(R (R Z1366 u28 28) u59 59),(R u116 Z2579 116),Z3726⟩,⟨(R Z668 u69 69),(R u63 Z1571 63),Z2812,Z3904⟩,⟨Z941,(R u101 Z1892 101),(R u63 (R u57 Z3118 57) 63),Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,Z2299,Z3519⟩,⟨(R Z511 u106 106),(R u85 Z1478 85),(R u116 (R u100 Z2676 100) 116),Z3789⟩,⟨(R Z749 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2883 u64 64),Z3925⟩,⟨Z990,(R u101 Z1936 101),Z3205,Z4009⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4149,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1232,(R u112 Z2369 112),Z3578⟩,⟨Z542,Z1515,(R u116 (R u100 Z2693 100) 116),Z3841⟩,⟨(R u112 (R u80 Z823 80) 112),Z1712,(R u121 Z2934 121),Z3945⟩,⟨(R u85 Z1062 85),Z2011,(R u112 Z3306 112),Z4030⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,(R u85 Z1112 85),(R u121 Z2106 121),Z3380⟩,⟨(R u65 Z437 65),Z1331,(R u112 (R u80 Z2471 80) 112),Z3663⟩,⟨(R u80 Z596 80),Z1551,Z2778,Z3883⟩,⟨Z906,Z1811,(R u121 Z3029 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R Z2217 u108 108),Z3460⟩,⟨(R u42 Z478 42),(R Z1388 u92 92),Z2606,Z3752⟩,⟨Z681,Z1584,(R u63 Z2823 63),Z3911⟩,⟨Z946,(R u101 Z1898 101),(R Z3155 u127 127),Z3990⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,Z1206,Z2329,Z3525⟩,⟨Z517,Z1496,(R u116 Z2680 116),Z3817⟩,⟨(R u112 (R u80 Z807 80) 112),(R u80 Z1640 80),Z2909,Z3932⟩,⟨(R (R Z1013 u28 28) u52 52),Z1957,Z3209,Z4013⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4154,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1245 57),(R Z2380 u106 106),Z3602⟩,⟨Z546,Z1519,(R u37 (R u21 Z2719 21) 37),Z3860⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1750 100),(R u121 Z2939 121),Z3951⟩,⟨(R u85 Z1068 85),(R u100 Z2043 100),(R u112 Z3310 112),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R u100 Z2050 100),Z3322⟩,⟨⟨(R Z270 u5 5),Z4159,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),(R u63 Z2401 63),Z3617⟩,⟨Z554,Z1530,(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R u121 Z2944 121),Z3957⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u44 (R u42 Z2132 42) 44),Z3432⟩,⟨(R u42 Z463 42),Z1339,Z2541,Z3689⟩,⟨Z621,Z1559,Z2796,Z3897⟩,⟨Z926,(R u116 (R u100 Z1854 100) 116),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3977⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1191,(R u44 (R u42 Z2226 42) 44),Z3501⟩,⟨Z496,Z1393,(R (R Z2619 u52 52) u59 59),Z3778⟩,⟨(R u80 Z711 80),(R Z1605 u127 127),(R Z2853 u127 127),Z3918⟩,⟨Z967,(R u37 Z1907 37),(R Z3182 u64 64),Z4001⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4141,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1219,(R u42 Z2347 42),Z3568⟩,⟨Z528,Z1506,(R u116 (R u100 Z2685 100) 116),Z3827⟩,⟨(R u80 Z814 80),(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z3937⟩,⟨(R u116 Z1028 116),(R u37 Z1969 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u100 Z2056 100),Z3328⟩,⟨(R Z347 u69 69),Z1288,(R u112 Z2413 112),Z3635⟩,⟨Z558,Z1539,Z2766,Z3876⟩,⟨Z896,(R Z1788 u36 36),(R u121 Z2976 121),Z3962⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4071,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R u44 Z2175 44),Z3437⟩,⟨Z471,(R (R Z1363 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3713⟩,⟨Z650,(R u63 Z1563 63),Z2804,Z3901⟩,⟨Z932,(R u101 Z1889 101),(R u57 Z3111 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1195,(R (R u44 (R Z2248 u36 36) 44) u48 48),Z3512⟩,⟨(R Z507 u106 106),(R u21 Z1461 21),Z2646,Z3784⟩,⟨Z737,(R (R Z1628 u28 28) u64 64),Z2863,Z3922⟩,⟨Z982,(R u37 Z1912 37),Z3193,Z4006⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4145,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1229,(R u112 Z2358 112),Z3574⟩,⟨Z534,Z1512,(R u116 (R u100 Z2690 100) 116),Z3832⟩,⟨(R u80 Z820 80),(R u101 (R u65 Z1698 65) 101),(R u121 Z2931 121),Z3942⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u112 Z3302 112),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R u57 (R u42 Z2070 42) 57),Z3341⟩,⟨(R u1 Z417 1),(R (R Z1311 u28 28) u58 58),(R Z2434 u127 127),Z3649⟩,⟨Z565,Z1545,Z2771,Z3880⟩,⟨Z901,(R u100 Z1800 100),(R Z2998 u106 106),Z3966⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),Z2207,Z3454⟩,⟨(R u42 Z475 42),(R Z1367 u59 59),(R u116 Z2580 116),Z3730⟩,⟨(R Z670 u69 69),(R u63 Z1572 63),Z2813,Z3905⟩,⟨Z943,(R u101 Z1894 101),(R u57 Z3124 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,(R u101 Z2310 101),Z3521⟩,⟨Z512,(R u85 Z1481 85),(R u116 Z2677 116),Z3792⟩,⟨(R u80 Z751 80),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2884 u52 52) u64 64),Z3926⟩,⟨Z992,(R u101 Z1937 101),Z3206,Z4010⟩⟩,⟨⟨⟨Z184,Z4150,Z184,Z184⟩,Z1235,(R u112 Z2370 112),Z3579⟩,⟨Z543,Z1516,(R u116 Z2695 116),Z3854⟩,⟨(R u80 Z824 80),(R u42 Z1729 42),(R u121 Z2935 121),Z3946⟩,⟨(R u85 Z1064 85),Z2021,(R u112 Z3307 112),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4059,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R u44 (R u42 Z2118 42) 44),Z3401⟩,⟨(R u65 Z443 65),(R Z1335 u92 92),(R u112 (R u80 Z2477 80) 112),Z3665⟩,⟨(R u80 Z602 80),Z1553,Z2790,Z3884⟩,⟨Z920,(R u100 Z1845 100),(R u121 Z3039 121),Z3973⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,Z1187,(R Z2218 u108 108),Z3465⟩,⟨(R u42 Z479 42),(R Z1389 u92 92),Z2613,Z3756⟩,⟨(R Z694 u16 16),Z1585,(R u63 Z2824 63),Z3913⟩,⟨Z954,(R u101 Z1901 101),Z3158,Z3991⟩⟩,⟨⟨⟨Z149,Z4128,Z149,Z149⟩,Z1213,(R u42 Z2335 42),Z3545⟩,⟨Z518,Z1500,(R u116 (R u100 Z2681 100) 116),Z3820⟩,⟨(R u80 Z808 80),(R u80 Z1646 80),(R u57 Z2923 57),Z3933⟩,⟨(R (R Z1014 u28 28) u52 52),Z1958,Z3210,Z4014⟩⟩,⟨⟨⟨Z188,Z4155,Z188,Z188⟩,(R u57 Z1248 57),Z2382,Z3613⟩,⟨Z547,Z1520,(R u37 (R u21 Z2720 21) 37),Z3861⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1751 100),(R u121 Z2940 121),Z3953⟩,⟨(R u85 Z1069 85),(R u112 Z2045 112),Z3317,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u112 Z2051 112),Z3323⟩,⟨⟨Z308,Z4162,Z308,Z308⟩,(R u121 Z1274 121),(R u63 Z2402 63),Z3619⟩,⟨Z555,Z1533,Z2753,Z3873⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R u121 Z2945 121),Z3958⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4065,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u42 Z2135 42),Z3433⟩,⟨Z465,(R Z1340 u92 92),Z2560,Z3690⟩,⟨Z622,(R u63 Z1560 63),Z2797,Z3898⟩,⟨Z927,(R (R u100 Z1866 100) u108 108),(R (R Z3101 u92 92) u108 108),Z3978⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4092,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,(R u44 (R u42 Z2227 42) 44),Z3508⟩,⟨Z497,Z1447,(R Z2620 u59 59),Z3780⟩,⟨Z722,Z1606,(R Z2856 u127 127),Z3919⟩,⟨Z970,(R u37 Z1908 37),(R Z3183 u58 58),Z4002⟩⟩,⟨⟨⟨Z175,Z4142,Z175,Z175⟩,Z1223,(R u42 Z2348 42),Z3569⟩,⟨Z529,Z1507,(R u116 (R u100 Z2687 100) 116),Z3828⟩,⟨(R u112 (R u80 Z816 80) 112),(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),Z3938⟩,⟨(R u116 Z1031 116),(R u37 Z1970 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1086 21),(R u112 Z2057 112),Z3331⟩,⟨(R Z348 u69 69),Z1293,(R u112 Z2415 112),Z3642⟩,⟨Z559,Z1541,Z2767,Z3877⟩,⟨Z897,(R u100 Z1796 100),(R u121 Z2977 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u44 Z2177 44),Z3439⟩,⟨(R u42 Z472 42),(R (R Z1364 u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3716⟩,⟨(R Z665 u69 69),(R u63 Z1566 63),Z2806,Z3902⟩,⟨Z934,(R u101 Z1890 101),(R u57 Z3112 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4097,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,(R u37 Z2278 37),Z3515⟩,⟨(R Z508 u106 106),Z1470,(R u116 Z2674 116),Z3786⟩,⟨Z740,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2880 u52 52) u64 64),Z3923⟩,⟨Z985,(R u37 Z1913 37),Z3202,Z4007⟩⟩,⟨⟨⟨Z181,Z4146,Z181,Z181⟩,Z1230,(R u112 Z2359 112),Z3575⟩,⟨Z539,Z1513,(R u116 Z2691 116),Z3833⟩,⟨(R u112 (R u80 Z821 80) 112),(R u101 (R u65 Z1703 65) 101),(R u121 Z2932 121),Z3943⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),Z3303,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u57 (R u42 Z2074 42) 57),Z3351⟩,⟨Z429,(R (R Z1312 u28 28) u58 58),(R u112 (R u80 Z2465 80) 112),Z3651⟩,⟨(R (R Z586 u16 16) u28 28),Z1547,Z2776,Z3881⟩,⟨Z903,Z1808,(R u121 Z3027 121),Z3967⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),Z2214,Z3456⟩,⟨Z476,Z1379,Z2592,Z3735⟩,⟨Z671,(R u63 Z1573 63),(R u63 Z2814 63),Z3908⟩,⟨Z944,(R u101 Z1895 101),(R u121 Z3137 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,(R u101 Z2320 101),Z3522⟩,⟨Z513,(R u85 Z1482 85),(R u116 Z2678 116),Z3810⟩,⟨(R u80 Z755 80),Z1634,(R (R Z2885 u52 52) u64 64),Z3927⟩,⟨Z995,(R u101 Z1939 101),Z3207,Z4011⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4151,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u57 Z1239 57),(R u112 Z2371 112),Z3591⟩,⟨Z544,Z1517,(R u37 (R u21 Z2710 21) 37),Z3858⟩,⟨Z830,(R u42 Z1732 42),(R u121 Z2937 121),Z3947⟩,⟨(R u85 Z1065 85),(R (R Z2033 u36 36) u48 48),Z3308,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u42 Z2122 42),Z3403⟩,⟨(R u65 Z446 65),(R Z1336 u92 92),(R u112 (R Z2482 u108 108) 112),Z3666⟩,⟨(R (R Z615 u92 92) u108 108),Z1554,Z2793,Z3886⟩,⟨Z921,(R u100 Z1848 100),(R u121 Z3040 121),Z3974⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4087,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1188,(R Z2219 u108 108),Z3467⟩,⟨Z486,(R Z1390 u92 92),(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨(R Z697 u16 16),Z1591,Z2829,Z3914⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨Z155,Z4129,Z155,Z155⟩,Z1215,(R u42 Z2336 42),Z3563⟩,⟨Z520,Z1501,(R u116 Z2682 116),Z3823⟩,⟨(R u112 (R u80 Z810 80) 112),(R Z1654 u92 92),(R u57 Z2924 57),Z3934⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),(R u63 Z3226 63),Z4017⟩⟩,⟨⟨⟨Z247,Z4156,Z247,Z247⟩,(R u57 Z1251 57),(R u63 Z2394 63),Z3614⟩,⟨Z548,Z1521,(R u101 (R u85 Z2736 85) 101),Z3862⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1754 100),(R u121 Z2941 121),Z3954⟩,⟨(R u85 Z1073 85),Z2047,Z3318,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u112 (R u100 Z2054 100) 112),Z3325⟩,⟨⟨Z309,Z4163,Z309,Z309⟩,(R u121 Z1277 121),(R Z2404 u48 48),Z3620⟩,⟨Z556,Z1537,Z2764,Z3874⟩,⟨Z883,Z1785,(R u121 Z2973 121),Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R (R u42 Z2142 42) u58 58),Z3434⟩,⟨(R u42 Z466 42),Z1341,(R (R Z2562 u52 52) u58 58),Z3708⟩,⟨(R Z639 u5 5),Z1561,Z2799,Z3899⟩,⟨Z929,(R u37 Z1873 37),Z3105,Z3979⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,(R u44 Z2233 44),Z3509⟩,⟨Z499,(R u21 Z1449 21),(R u116 Z2623 116),Z3782⟩,⟨Z724,Z1608,(R Z2858 u127 127),Z3920⟩,⟨Z971,(R u37 Z1910 37),(R (R Z3184 u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4143,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1224,Z2349,Z3570⟩,⟨Z531,Z1510,(R u116 Z2688 116),Z3829⟩,⟨(R u112 (R u80 Z818 80) 112),(R u37 (R u1 Z1678 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3940⟩,⟨(R u116 Z1034 116),(R u37 Z1972 37),(R u63 (R Z3237 u59 59) 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),Z2064,Z3337⟩,⟨(R u80 Z384 80),Z1294,Z2421,Z3644⟩,⟨Z560,Z1543,Z2768,Z3878⟩,⟨Z898,(R u100 Z1798 100),(R u121 Z2979 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R u44 Z2179 44),Z3447⟩,⟨Z473,(R (R Z1365 u28 28) u59 59),Z2574,Z3721⟩,⟨(R Z666 u69 69),(R u63 Z1569 63),(R u63 Z2811 63),Z3903⟩,⟨Z936,(R u101 Z1891 101),(R u63 (R u57 Z3117 57) 63),Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,(R u37 Z2290 37),Z3517⟩,⟨(R Z510 u106 106),(R u85 Z1475 85),(R u116 Z2675 116),Z3787⟩,⟨(R Z747 u16 16),(R (R Z1630 u16 16) u64 64),(R (R Z2881 u52 52) u64 64),Z3924⟩,⟨Z989,(R u101 Z1934 101),Z3204,Z4008⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4148,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1231,Z2365,Z3577⟩,⟨Z541,Z1514,(R u116 (R u100 Z2692 100) 116),Z3835⟩,⟨(R u112 (R u80 Z822 80) 112),(R u101 (R u65 Z1704 65) 101),(R u121 Z2933 121),Z3944⟩,⟨(R u85 Z1061 85),Z2009,(R u112 Z3304 112),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4057,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u121 Z2102 121),Z3378⟩,⟨(R u65 Z434 65),(R (R Z1314 u28 28) u58 58),(R u112 (R u80 Z2470 80) 112),Z3661⟩,⟨(R u80 Z592 80),Z1550,Z2777,Z3882⟩,⟨Z904,Z1809,(R u121 Z3028 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4077,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,Z2215,Z3458⟩,⟨(R u42 Z477 42),Z1384,Z2594,Z3746⟩,⟨Z677,Z1580,(R u63 Z2815 63),Z3910⟩,⟨Z945,(R u101 Z1896 101),(R u121 Z3138 121),Z3988⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,Z1202,Z2325,Z3524⟩,⟨Z515,(R u85 Z1487 85),(R u116 (R u100 Z2679 100) 116),Z3816⟩,⟨(R u80 Z759 80),(R u80 Z1635 80),(R u116 Z2886 116),Z3930⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1941 101),Z3208,Z4012⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4152,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1242 57),Z2375,Z3598⟩,⟨Z545,Z1518,(R u37 (R u21 Z2716 21) 37),Z3859⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1735 u36 36),(R u121 Z2938 121),Z3948⟩,⟨(R u85 Z1066 85),(R u112 (R u100 Z2042 100) 112),(R u112 Z3309 112),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4061,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1130 21),(R u44 (R u42 Z2128 42) 44),Z3425⟩,⟨Z455,(R Z1337 u92 92),(R u57 Z2490 57),Z3668⟩,⟨Z618,(R u63 Z1557 63),Z2794,Z3895⟩,⟨Z923,(R u116 (R u100 Z1850 100) 116),(R u121 Z3041 121),Z3975⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,(R Z2220 u108 108),Z3488⟩,⟨Z488,(R Z1391 u92 92),(R (R Z2616 u52 52) u59 59),Z3775⟩,⟨(R u80 Z698 80),Z1596,Z2838,Z3915⟩,⟨Z957,Z1905,(R (R Z3180 u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨Z158,Z4130,Z158,Z158⟩,Z1217,Z2339,Z3564⟩,⟨Z522,Z1503,(R u116 (R u100 Z2683 100) 116),Z3825⟩,⟨(R u112 (R u80 Z812 80) 112),Z1659,(R u57 Z2925 57),Z3935⟩,⟨(R u116 Z1019 116),(R u37 Z1960 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4018⟩⟩,⟨⟨⟨Z261,Z4157,Z261,Z261⟩,(R u121 Z1265 121),(R u63 Z2398 63),Z3615⟩,⟨Z550,Z1525,(R u101 (R u85 Z2742 85) 101),Z3864⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,(R u121 Z2942 121),Z3955⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u112 (R u100 Z2048 100) 112),Z3319,Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
