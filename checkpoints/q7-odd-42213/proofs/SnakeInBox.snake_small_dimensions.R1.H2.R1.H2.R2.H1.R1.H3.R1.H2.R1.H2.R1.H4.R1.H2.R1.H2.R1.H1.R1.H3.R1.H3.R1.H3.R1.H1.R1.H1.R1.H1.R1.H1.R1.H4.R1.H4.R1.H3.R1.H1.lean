import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2720434 : Store4 := (node (node (node (node (node (lf 155653) (lf 1695823) (lf 3211615) (lf 155653)) (node (lf 4093911061) (lf 4501428942933745877018) (lf 4093911061) (lf 4093911061)) (node (lf 4362477585) (lf 7248314404) (lf 4362477585) (lf 4362477585)) (node (lf 864795044787683500) (lf 68727664902204) (lf 864795044787683500) (lf 864795044787683500))) (node (node (lf 11208417415) (lf 12396644407632502292496) (lf 2064508) (lf 11208417415)) (node (lf 3557138469) (lf 8389369933) (lf 3557138469) (lf 3557138469)) (node (lf 12148170899) (lf 1040495) (lf 12148170899) (lf 12148170899)) (node (lf 17114341567) (lf 9445881521099734106334) (lf 17114341567) (lf 17114341567))) (node (node (lf 3422724115) (lf 51132995510293) (lf 139652204838996) (lf 3422724115)) (node (lf 1532079) (lf 69825364451415) (lf 1532079) (lf 1532079)) (node (lf 105015642742935) (lf 8187953202) (lf 105015642742935) (lf 105015642742935)) (node (lf 1153027620231151776) (lf 3260675) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 98966046916740) (lf 51682885648406) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228259887) (lf 17114587351) (lf 4228259887) (lf 4228259887)) (node (lf 35738221977645) (lf 17114783927) (lf 35738221977645) (lf 35738221977645)) (node (lf 1712327) (lf 3195179) (lf 1712327) (lf 1712327)))) (node (node (node (lf 4630683653) (lf 6375989319) (lf 3187075) (lf 4630683653)) (node (lf 12819112087) (lf 68725718605909) (lf 12819112087) (lf 12819112087)) (node (lf 106114751783057) (lf 573478) (lf 106114751783057) (lf 106114751783057)) (node (lf 69823350956091) (lf 9445872513900345131196) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 9731907719) (lf 14027432081) (lf 105565330604086) (lf 9731907719)) (node (lf 12148056197) (lf 123709890928845) (lf 12148056197) (lf 12148056197)) (node (lf 29140413874196) (lf 8523735087) (lf 29140413874196) (lf 29140413874196)) (node (lf 12819292335) (lf 9445881518900173848766) (lf 12819292335) (lf 12819292335))) (node (node (lf 10403094675) (lf 50583239688212) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 140202833862875) (lf 4094042157) (lf 4094042157)) (node (lf 1107986125593821334) (lf 2007219) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1613893) (lf 3211529) (lf 1613893) (lf 1613893))) (node (node (lf 47832446984199) (lf 9076798002144061571222) (lf 47832446984199) (lf 47832446984199)) (node (lf 7449468967) (lf 53332622934048) (lf 7449468967) (lf 7449468967)) (node (lf 68723839311917) (lf 8389615707) (lf 68723839311917) (lf 68723839311917)) (node (lf 1794255) (lf 3309875) (lf 1794255) (lf 1794255)))) (node (node (node (lf 13221601413) (lf 16040730831) (lf 116557896908816) (lf 13221601413)) (node (lf 4362346513) (lf 68725987057749) (lf 4362346513) (lf 4362346513)) (node (lf 3691421747) (lf 893005) (lf 3691421747) (lf 3691421747)) (node (lf 69823216705591) (lf 9445872510601273245884) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1216014783430647814) (lf 6107603027) (lf 138550679928886) (lf 1216014783430647814)) (node (lf 1324087980348203014) (lf 1008927827197329612) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1098981675319574676) (lf 7449747505) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1581121) (lf 141304358772929) (lf 1581121) (lf 1581121))) (node (node (lf 5704425491) (lf 9003002018649834406036) (lf 5704425491) (lf 5704425491)) (node (lf 7315365933) (lf 15101321431) (lf 7315365933) (lf 7315365933)) (node (lf 8254890043) (lf 2056403) (lf 8254890043) (lf 8254890043)) (node (lf 14295867589) (lf 3277079) (lf 14295867589) (lf 14295867589))) (node (node (lf 14429642899) (lf 14564384981) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 8302034753247350751392) (lf 12819243183) (lf 12819243183)) (node (lf 8389107757) (lf 13946306041455445753914) (lf 8389107757) (lf 8389107757)) (node (lf 7315529805) (lf 3227975) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 4764917767) (lf 1712209) (lf 1572928) (lf 4764917767)) (node (lf 12953329809) (lf 8389402717) (lf 12953329809) (lf 12953329809)) (node (lf 3691405331) (lf 8389501005) (lf 3691405331) (lf 3691405331)) (node (lf 106115691372719) (lf 69827176546398) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 6493974569610265067656) (lf 14295916691) (lf 138551351017536) (lf 6493974569610265067656)) (node (lf 100067236438150) (lf 69825498701915) (lf 100067236438150) (lf 100067236438150)) (node (lf 34088551858214) (lf 7248412720) (lf 34088551858214) (lf 34088551858214)) (node (lf 35738289045536) (lf 3187075) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 5704687637) (lf 1761367) (lf 5704687637) (lf 5704687637)) (node (lf 12684992677) (lf 140202699612375) (lf 12684992677) (lf 12684992677)) (node (lf 4362575931) (lf 16980549845) (lf 4362575931) (lf 4362575931)) (node (lf 5839052807) (lf 3227943) (lf 5839052807) (lf 5839052807))) (node (node (lf 14429905047) (lf 6376104027) (lf 14429905047) (lf 14429905047)) (node (lf 16040583343) (lf 7315431461) (lf 16040583343) (lf 16040583343)) (node (lf 106115557138605) (lf 17114816731) (lf 106115557138605) (lf 106115557138605)) (node (lf 14832771277) (lf 3244363) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 141838207991812) (lf 5436465223) (lf 3318163) (lf 141838207991812)) (node (lf 4093812749) (lf 9224371956933029675162) (lf 4093812749) (lf 4093812749)) (node (lf 11215908654132681342992) (lf 7449665575) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1135012671898730668) (lf 68727664771132) (lf 1135012671898730668) (lf 1135012671898730668))) (node (node (lf 13355901063) (lf 15101206735) (lf 2080894) (lf 13355901063)) (node (lf 3557072901) (lf 123709890978005) (lf 3557072901) (lf 3557072901)) (node (lf 12282388627) (lf 909391) (lf 12282388627) (lf 12282388627)) (node (lf 12819325111) (lf 9445881521099734106302) (lf 12819325111) (lf 12819325111))) (node (node (lf 3422740499) (lf 50583239802948) (lf 123159664394326) (lf 3422740499)) (node (lf 12483674284) (lf 69825364418639) (lf 12483674284) (lf 12483674284)) (node (lf 855784546461073558) (lf 2023669) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9445602264933595480224) (lf 3293443) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 116558232961156) (lf 47834259308566) (lf 116558232961156) (lf 116558232961156)) (node (lf 7449485359) (lf 1843297) (lf 7449485359) (lf 7449485359)) (node (lf 4362575925) (lf 16577650871) (lf 4362575925) (lf 4362575925)) (node (lf 972891882010476680) (lf 3244331) (lf 972891882010476680) (lf 972891882010476680)))) (node (node (node (lf 4630814725) (lf 7449731143) (lf 3219847) (lf 4630814725)) (node (lf 14966595735) (lf 6241869909) (lf 14966595735) (lf 14966595735)) (node (lf 12953460909) (lf 7382548518) (lf 12953460909) (lf 12953460909)) (node (lf 35738356211759) (lf 9445872513900345000124) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1122439) (lf 15101206673) (lf 116560447045686) (lf 1122439)) (node (lf 1368103) (lf 139103322218709) (lf 1368103) (lf 1368103)) (node (lf 32988905898004) (lf 8523735119) (lf 32988905898004) (lf 32988905898004)) (node (lf 140200551833775) (lf 9408965512754617893054) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 10403111059) (lf 121510330671253) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 15101321435) (lf 7315267629) (lf 7315267629)) (node (lf 1107989974220062870) (lf 2056439) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5704884293) (lf 3244303) (lf 5704884293) (lf 5704884293))) (node (node (lf 1252030384766599174) (lf 9076770979996205891734) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4228243471) (lf 53332622835744) (lf 4228243471) (lf 4228243471)) (node (lf 8389140541) (lf 8389615675) (lf 8389140541) (lf 8389140541)) (node (lf 14631420108) (lf 3350935) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 11074183301) (lf 16040714439) (lf 117657408552976) (lf 11074183301)) (node (lf 6509830161) (lf 6510321749) (lf 6509830161) (lf 6509830161)) (node (lf 3959857203) (lf 892973) (lf 3959857203) (lf 3959857203)) (node (lf 69823216672815) (lf 2089087) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 11745239183) (lf 5704933395) (lf 116561118134336) (lf 11745239183)) (node (lf 12282355879) (lf 1135030266232520908) (lf 12282355879) (lf 12282355879)) (node (lf 1098977826827436180) (lf 7382859856) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 35738289143856) (lf 141304224555201) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 46732801122323) (lf 9002984002601856041108) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 140202833862863) (lf 11879686309) (lf 11879686309)) (node (lf 4228341811) (lf 2056371) (lf 4228341811) (lf 4228341811)) (node (lf 14295801989) (lf 3178789) (lf 14295801989) (lf 14295801989))) (node (node (lf 118209782145171) (lf 15101272279) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 9445746397716005191840) (lf 16040468655) (lf 16040468655)) (node (lf 106115557187765) (lf 17114833147) (lf 106115557187765) (lf 106115557187765)) (node (lf 6241755205) (lf 3293511) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 4765048839) (lf 6510223439) (lf 1736788) (lf 4765048839)) (node (lf 15100813457) (lf 68725718556749) (lf 15100813457) (lf 15100813457)) (node (lf 11289668611578937106450) (lf 16913375404) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 12953575607) (lf 69827176546366) (lf 12953575607) (lf 12953575607))) (node (node (lf 7674638256168252850312) (lf 14698602707) (lf 139650862661696) (lf 7674638256168252850312)) (node (lf 96768164659336) (lf 53332690001999) (lf 96768164659336) (lf 96768164659336)) (node (lf 34088551858198) (lf 1007699) (lf 34088551858198) (lf 34088551858198)) (node (lf 35738154827808) (lf 3195139) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 46732801122309) (lf 52232641470535) (lf 46732801122309) (lf 46732801122309)) (node (lf 15906349229) (lf 14967070935) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311931) (lf 16980549813) (lf 68723839311931) (lf 68723839311931)) (node (lf 1468220762757849094) (lf 3309863) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 118209782145159) (lf 8255152219) (lf 118209782145159) (lf 118209782145159)) (node (lf 16040452239) (lf 884804) (lf 16040452239) (lf 16040452239)) (node (lf 139101174472885) (lf 17114816699) (lf 139101174472885) (lf 139101174472885)) (node (lf 13758931085) (lf 3293515) (lf 13758931085) (lf 13758931085))))) (node (node (node (node (lf 1204359) (lf 6376005711) (lf 3285391) (lf 1204359)) (node (lf 414364153214615564) (lf 1810525) (lf 414364153214615564) (lf 414364153214615564)) (node (lf 12953460911) (lf 901190) (lf 12953460911) (lf 12953460911)) (node (lf 1564735) (lf 68726725247036) (lf 1564735) (lf 1564735))) (node (node (lf 7305658333200028598407) (lf 14027448465) (lf 116560312827956) (lf 7305658333200028598407)) (node (lf 1315079681447600132) (lf 139103322218715) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1482805) (lf 909359) (lf 1482805) (lf 1482805)) (node (lf 140200551866551) (lf 9445881521099733975230) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 3025491222364862709779) (lf 50583239802900) (lf 138552827412566) (lf 3025491222364862709779)) (node (lf 1417261) (lf 12913288357932669026382) (lf 1417261) (lf 1417261)) (node (lf 1107989974220161190) (lf 2056437) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153027620231053472) (lf 3326211) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 1237015) (lf 9076798002144061571270) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 53332690051153) (lf 4228243495) (lf 4228243495)) (node (lf 68723839311925) (lf 2056315) (lf 68723839311925) (lf 68723839311925)) (node (lf 181425459019852) (lf 3309867) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 10000343173) (lf 7449862223) (lf 3342715) (lf 10000343173)) (node (lf 999903581619536014) (lf 8389369947) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 106114751766673) (lf 1941613) (lf 106114751766673) (lf 106114751766673)) (node (lf 69823350956087) (lf 9445872513899808129212) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1187977) (lf 1728595) (lf 117659958689846) (lf 1187977)) (node (lf 3691372583) (lf 139103322218701) (lf 3691372583) (lf 3691372583)) (node (lf 846776247694688404) (lf 8523735087) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17114325175) (lf 141304359002337) (lf 17114325175) (lf 17114325175))) (node (node (lf 1220629) (lf 9003002018649834406084) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 123710025162959) (lf 4094009381) (lf 4094009381)) (node (lf 9076653868811560468630) (lf 2023635) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704818693) (lf 3211543) (lf 5704818693) (lf 5704818693))) (node (node (lf 1252047976952643590) (lf 9076798002144061472918) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 7449600047) (lf 53332488618016) (lf 7449600047) (lf 7449600047)) (node (lf 4094074925) (lf 8523833435) (lf 4094074925) (lf 4094074925)) (node (lf 5436448837) (lf 3178821) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 13221666949) (lf 16040845519) (lf 1474612) (lf 13221666949)) (node (lf 6510092321) (lf 68725987057741) (lf 6510092321) (lf 6510092321)) (node (lf 3557187603) (lf 8389501005) (lf 3557187603) (lf 3557187603)) (node (lf 106115691405495) (lf 69827243532351) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 11745222791) (lf 14430150867) (lf 117660629778496) (lf 11745222791)) (node (lf 11745419399) (lf 1826911) (lf 11745419399) (lf 11745419399)) (node (lf 1098981675319459988) (lf 7382859824) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 35738289143840) (lf 141304157438144) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 3556941829) (lf 9003002017000365523092) (lf 3556941829) (lf 3556941829)) (node (lf 12685025453) (lf 15101321423) (lf 12685025453) (lf 12685025453)) (node (lf 12819341499) (lf 1728691) (lf 12819341499) (lf 12819341499)) (node (lf 1630279) (lf 3227941) (lf 1630279) (lf 1630279))) (node (node (lf 12282159239) (lf 15101272277) (lf 12282159239) (lf 12282159239)) (node (lf 12819226791) (lf 9445746397715736690848) (lf 12819226791) (lf 12819226791)) (node (lf 139101174472891) (lf 16980599003) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315497029) (lf 3162443) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 10134560903) (lf 6510223437) (lf 1753174) (lf 10134560903)) (node (lf 15101075617) (lf 6241820749) (lf 15101075617) (lf 15101075617)) (node (lf 12282405043) (lf 15906472108) (lf 12282405043) (lf 12282405043)) (node (lf 140200686117047) (lf 69827176415294) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1204243) (lf 14430134419) (lf 123159530176596) (lf 1204243)) (node (lf 163831125229612) (lf 69825498701911) (lf 163831125229612) (lf 163831125229612)) (node (lf 30239925518358) (lf 1007667) (lf 30239925518358) (lf 30239925518358)) (node (lf 869299194305052832) (lf 3227907) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 117110136283283) (lf 52232641372183) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 140202699579599) (lf 1433647) (lf 1433647)) (node (lf 4094124085) (lf 16443416757) (lf 4094124085) (lf 4094124085)) (node (lf 14430101703) (lf 3326247) (lf 14430101703) (lf 14430101703))) (node (node (lf 4093861909) (lf 8255168603) (lf 4093861909) (lf 4093861909)) (node (lf 4362477615) (lf 884772) (lf 4362477615) (lf 4362477615)) (node (lf 139101174472877) (lf 2072701) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906611405) (lf 3342667) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 9798992004) (lf 7449747535) (lf 3252619) (lf 9798992004)) (node (lf 10805797015) (lf 6510321755) (lf 10805797015) (lf 10805797015)) (node (lf 11879702673) (lf 901158) (lf 11879702673) (lf 11879702673)) (node (lf 35738356244535) (lf 9445872513900345131228) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 145136138895364) (lf 15101206733) (lf 117659824472116) (lf 145136138895364)) (node (lf 12148121765) (lf 139103053766869) (lf 12148121765) (lf 12148121765)) (node (lf 32988906012692) (lf 8523735119) (lf 32988906012692) (lf 32988906012692)) (node (lf 17114325179) (lf 9445881521099197104318) (lf 17114325179) (lf 17114325179))) (node (node (lf 10134659219) (lf 46734747664404) (lf 138553498501216) (lf 10134659219)) (node (lf 3288703013) (lf 123710025195735) (lf 3288703013) (lf 3288703013)) (node (lf 1107989974220161174) (lf 2007251) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153027620096835744) (lf 3350935) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 47832446984211) (lf 8191327264458147414166) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154436111) (lf 53332622934096) (lf 3154436111) (lf 3154436111)) (node (lf 4362575917) (lf 8523849851) (lf 4362575917) (lf 4362575917)) (node (lf 1695949) (lf 3211569) (lf 1695949) (lf 1695949)))) (node (node (node (lf 10000375941) (lf 14027448519) (lf 1179664) (lf 10000375941)) (node (lf 1318945) (lf 53332555767885) (lf 1318945) (lf 1318945)) (node (lf 12953460881) (lf 1024109) (lf 12953460881) (lf 12953460881)) (node (lf 69823350956079) (lf 9335178535360133824700) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 112161729912964) (lf 5839167571) (lf 123157516910646) (lf 112161729912964)) (node (lf 3691307015) (lf 139103053717709) (lf 3691307015) (lf 3691307015)) (node (lf 1098981675319574692) (lf 16040706222) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17114325167) (lf 141304359002305) (lf 17114325167) (lf 17114325167))) (node (node (lf 3556941843) (lf 8117540287063797563540) (lf 3556941843) (lf 3556941843)) (node (lf 3020201997) (lf 140202833862871) (lf 3020201997) (lf 3020201997)) (node (lf 4228358203) (lf 2023603) (lf 4228358203) (lf 4228358203)) (node (lf 1459212463857246212) (lf 3227927) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 12282159251) (lf 123709622509781) (lf 12282159251) (lf 12282159251)) (node (lf 4058562945784431820814) (lf 9445746397716005191888) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 8389107765) (lf 8523833403) (lf 8389107765) (lf 8389107765)) (node (lf 6241787981) (lf 3211591) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 2617434119) (lf 16040714383) (lf 1490998) (lf 2617434119)) (node (lf 53330676293649) (lf 6510321741) (lf 53330676293649) (lf 53330676293649)) (node (lf 3959873587) (lf 8389500973) (lf 3959873587) (lf 3959873587)) (node (lf 12953575611) (lf 69826438225983) (lf 12953575611) (lf 12953575611))) (node (node (lf 1771031555610981269512) (lf 14698586323) (lf 123158187999296) (lf 1771031555610981269512)) (node (lf 12282290311) (lf 53332690034775) (lf 12282290311) (lf 12282290311)) (node (lf 34638307581975) (lf 7382630448) (lf 34638307581975) (lf 34638307581975)) (node (lf 292768064666468384) (lf 3162371) (lf 292768064666468384) (lf 292768064666468384))) (node (node (lf 5704425477) (lf 9003002018649834291348) (lf 5704425477) (lf 5704425477)) (node (lf 15906250925) (lf 17114603743) (lf 15906250925) (lf 15906250925)) (node (lf 1548349) (lf 1126035163149123762) (lf 1548349) (lf 1548349)) (node (lf 5839118407) (lf 3309861) (lf 5839118407) (lf 5839118407))) (node (node (lf 14429642887) (lf 123159866687700) (lf 14429642887) (lf 14429642887)) (node (lf 16040452263) (lf 9445746396616225063072) (lf 16040452263) (lf 16040452263)) (node (lf 139100906021045) (lf 16980598971) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315628109) (lf 3195211) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 13355786375) (lf 6510223377) (lf 1835104) (lf 13355786375)) (node (lf 1351717) (lf 8389369941) (lf 1351717) (lf 1351717)) (node (lf 12550840499) (lf 1957999) (lf 12550840499) (lf 12550840499)) (node (lf 12953575599) (lf 69826371108926) (lf 12953575599) (lf 12953575599))) (node (node (lf 1543675923) (lf 1744981) (lf 138552693194836) (lf 1543675923)) (node (lf 1433773) (lf 69825498701903) (lf 1433773) (lf 1433773)) (node (lf 34088551759894) (lf 679987) (lf 34088551759894) (lf 34088551759894)) (node (lf 1153027620231151792) (lf 3252619) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 117110136283269) (lf 51682885648454) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288719399) (lf 14967038159) (lf 3288719399) (lf 3288719399)) (node (lf 8389107771) (lf 17114783959) (lf 8389107771) (lf 8389107771)) (node (lf 14430036103) (lf 3162411) (lf 14430036103) (lf 14430036103))) (node (node (lf 6241624091) (lf 6376087579) (lf 6241624091) (lf 6241624091)) (node (lf 4362477613) (lf 557092) (lf 4362477613) (lf 4362477613)) (node (lf 139100905971885) (lf 68727664902236) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707854109071898083468) (lf 3244369) (lf 8707854109071898083468) (lf 8707854109071898083468))))))
set_option maxRecDepth 65536 in
private def p2720434 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e0a1834f0295 0x4b609683490269 0xe7209ac11d028d 0x8bc130414b86ce) (w 0xd3e19d839c8693 0xe361c883450719 0xe461af82dd04c9 0xe82224c3210735)) (q (w 0x4ea225c34d06a2 0xd1c127444d867a 0x44409d424f84ae 0xd641b9838684af) (w 0x11461178244889f 0x99e133834d04d9 0x94a136c2cd03ba 0x113a229c05f03a6))) (q (q (w 0x108420d8419075e 0x67c06144558846 0xebc1c54197832e 0x8bc12f419f86e6) (w 0x11661b9838a88af 0x116e0bd835b033d 0xeb41b9817f0715 0xd840d6814688bb)) (q (w 0x11861b3839888bf 0xe62231c1110251 0x74412644658676 0x11a6117824688cf) (w 0xe22235c3670735 0x47422f446d86e6 0x11c60ef826688df 0x30a22cc3ad08b1)))) (q (q (q (w 0x39c09c410b8216 0x74412740e781d6 0x11d60c281b888e7 0x10961ad83590849) (w 0x7941f2840307f5 0x2dc0a44477817a 0x174090813088f3 0x11f60ef800688f7)) (q (w 0x30a23fc1a10119 0x101c1e7448186ee 0x120e190839e879f 0x50a242c11d0261) (w 0x69406144878166 0x12260cd8146834b 0x522245c36d0739 0xa0a1a6c34d06aa))) (q (q (w 0xf9405e435586ea 0x1236190830487cb 0x11fe04e82d708fd 0xeaa247c3450749) (w 0xd9c1c1449186a2 0x125619f81268927 0xef224bc3730741 0x126600183e3080e)) (q (w 0x5de0bb817f0185 0x4e224dc2bd04bd 0xf1c1e2449d8222 0xf1e1b3837e878b) (w 0xa4c24fc0590489 0x128e1bd80c28943 0xbaa252c3170701 0xef400144a7843e))))) (q (q (q (q (w 0x5941c143bd877e 0x12a60fa837e877f 0x2f2255c11d025d 0xf8c05e44998932) (w 0xfe61fc81e487c7 0xe0a256c1730185 0x36409844af8676 0x12c619e839c81b3)) (q (w 0xede1dc83b70005 0xba21dcc2930489 0xdcc1d144b38526 0x12de187837e896b) (w 0xe0a25cc1ad0755 0xd5a25dc127067a 0x9a2091c2390246 0x5e425644bd846a))) (q (q (w 0x12b616882f082f3 0xe0a25fc23d06ad 0xa7c22844c1853e 0x4ba262c0590987) (w 0x35c1c4835301a6 0x131e019803a81a7 0x912264c3210731 0xb3c1d244cb853e)) (q (w 0x4b2266c363033a 0xc84183409f813e 0xbde11382f6899f 0xc3c1c044d1855a) (w 0x13560ca80c289a7 0x135e1b0819d0289 0x133225ec26f0979 0x27c18044cd8762)))) (q (q (q (w 0xf161e280028603 0xe120d2c1ab0349 0x3dc0a241ab853e 0x4d407a814881ef) (w 0xddc06180f5823a 0x36409944d98696 0x2ac0c2814281b3 0x1376190833489b7)) (q (w 0x4d204fc157013d 0x128a26fc19d06c2 0x5d406140f381e6 0x16426544e182fa) (w 0xe9c1a583a88997 0x9b6139826c874f 0x34a1d4c35b08b9 0xf0c00140d382fe))) (q (q (w 0xeee1dd80028787 0x2f2001c3c10005 0xf8405e43c187be 0x46e1f4811a817b) (w 0x7921efc3f503c9 0xfec0f243e187ee 0x7961fe81e487d3 0xf021b8c40d06e1)) (q (w 0x10241ef43c18812 0xeee20583ba87bf 0xf8205ec40b0179 0x101c1ea43e18816) (w 0xf6620383d887ab 0xa1f8c40707e1 0x100c1f94003880a 0xf0e20183c287e7)))))) (q (q (q (q (q (w 0xf721f4c40307d1 0xd6c06943dd87d6 0xfae0b181ba81a7 0xc7406dc0db0715) (w 0x3640c1813087eb 0x49a0c1c35306f6 0x4040dc437b8222 0xfee054813287ef)) (q (w 0x60a1fec35b023a 0x2dc0034183868a 0xfd41c3434d869a 0xe9c06a80f287eb) (w 0x6840e281c1074a 0x1352079c35f05c2 0x71c0e08109021a 0x10160cc81c48807))) (q (q (w 0x73a097c013025d 0x35c240440787da 0xe921c6c38d0716 0x424061440986e6) (w 0xae42454109821a 0x86c10e81e4821b 0x46608c813a8573 0xd8c08e80790911)) (q (w 0x10361af84088817 0x11761d782e10342 0x942017c1fb005d 0x7741c841fb84e2) (w 0x122615784668903 0xcca245c3af0811 0x66c0de44d5861a 0x139610e82ec89c7)))) (q (q (q (w 0xbea03bc07708e1 0xc3c17e4471861e 0x13a61b5838289cf 0xd7c1d544eb82be) (w 0x114e1ae845289db 0x13be07080e30735 0x9a2278c3af08d9 0x1022279c23504e2)) (q (w 0x37c09f44f5835a 0x3241c244f781c2 0x13a60ad84e889f3 0xc1a27dc0190611) (w 0xc1227ec0e301be 0x13ea104c209041a 0x8d40fd44fb802e 0x6241b7839c83f7))) (q (q (w 0x13e606584f889ff 0x532280c05f000d 0xad4133414d80f2 0xdbc1cd450383aa) (w 0x141e0b484988a0b 0xe9a03ec07d0501 0x5ac1c142818342 0x117e03c845e8a13)) (q (w 0xba2285c29105d1 0x7740f5450d8532 0x14460f682fa8a1f 0x94a229c23508a5) (w 0x4bc098451380ba 0x145607c832e825f 0x78a206c40d092e 0xd9c2244517803a))))) (q (q (q (q (w 0x117e08e845e8a33 0xbaa27ec4fd0371 0x6c0ed451b8412 0x62c056813883b7) (w 0x147e057813c8a3b 0x80e10382030609 0x2cc0a2451b8a36 0xc1e8806a8a43)) (q (w 0x149604a84b28a47 0xb54293c22305e9 0x14a6190846085ab 0x952295c30d05f5) (w 0x55c2494237846e 0x3de07c80f684ab 0x128a07cc23504d5 0x6941d383a501ee))) (q (q (w 0x5a427c81ba8947 0x93400a825089f3 0xe9c07d808c8a5b 0x11a602c84688a5f) (w 0x14c602c8163024d 0x8c13445338222 0x14541d2402384ca 0xd6424443a18742)) (q (w 0x1da244c23504e2 0x9cc03b451585be 0x5ac1bd453585a2 0xd5616383548a6f) (w 0x4ea252c1690949 0x90a29cc111031a 0x8ec134453b8522 0x12e61b084b88a7b)))) (q (q (q (w 0x14fe15583ad089d 0x98a085c1050215 0x9e40f24541845e 0x64c23b41f783ee) (w 0x3a405845438322 0x3ca2a2c3050612 0xf12079c3b1013a 0xd522a3c05300b6)) (q (w 0x7aa1aac2a50476 0x2ea111c223044e 0x148a009c013001a 0x4ac08881150016) (w 0x119a08ac241024e 0x85c19744678552 0x6c13140fb81f6 0x148200dc069027a))) (q (q (w 0x17c1fd413d8332 0x1ec23c419986ba 0x85e138845280f7 0xe221fdc46504c1) (w 0xe3a1c4c2ad063a 0xa14229c30d02ae 0x25c17683390376 0x114204bc101043e)) (q (w 0xa3c27244658522 0x41e08384c6851f 0x60a03dc36300f5 0xd7c206418386e6) (w 0x11e61b084a2881b 0x125a051c0a30251 0xd8427a4497875a 0x38e07183068947))))))) (q (q (q (q (q (q (w 0x131e1b9836106ad 0xb161f084010589 0x100614d84a90485 0x90c1c180090a0d) (w 0x24c17644a9848a 0x37c074833689cb 0x4e400b806c81bf 0x7c133406d8276)) (q (w 0xc4c23b401f803a 0xbfe17f82fd03ea 0x13d61b682c10731 0x11da1cdc44d0735) (w 0x128a226c2c10586 0x7bc17444a3875a 0x194130450785d6 0x151e2a381e48a93))) (q (q (w 0x2c21ebc3c307ad 0x7922a5c3e307b2 0x254286454d878a 0x6fc06b831c8a1b) (w 0xd6c27881fd075e 0x6fe0d0845b02f6 0xc9c1cc82050665 0x2fc0608180863b)) (q (w 0xaec15b83f88183 0xa7c02c84ba8a9f 0xeae0d283aa8977 0x1a2a8c31708ed) (w 0x4e200ac0150092 0x16c05140498962 0x33406882fc8aa7 0x56c0b4847681a3)))) (q (q (q (w 0x155e0ec83088aab 0x156605283d507c5 0x9122adc3670701 0xcac1cc455d845a) (w 0xd640fd432b857e 0x157e0c4850483f7 0xdfa256c2730959 0x11da2b0c36904f2)) (q (w 0x3fc0d940c98192 0xa5c176416982d2 0x7bc199421d843a 0x12f20f7c31506fe) (w 0xf9214bc36300f2 0x15021bfc18f0312 0x8bc200454189f6 0x158e1ee80b08803))) (q (q (w 0xc1a057c0af0aad 0xf422abc0e501da 0x1282001c06d0006 0x128a1e8c531067e) (w 0x5ac26044a385ae 0x15961d684088983 0xe0a2a0c1d90a81 0x10ea2b3c28906d2)) (q (w 0x10de21b84290946 0xe020a9c1530235 0x7b4176443b86d6 0x584050812a8ad3) (w 0x128e251841682c3 0x71a0adc15b0875 0x108a21dc17b0766 0x6fe20a8421037e))))) (q (q (q (q (w 0x136e26784db0905 0x15c145829d0a99 0x82c1b681e48ad7 0xfa22b6c39f073a) (w 0x12c41cc81530416 0x53c1ce4153867a 0xa241fc436f86de 0x5441b8429b8536)) (q (w 0x3ac018415184f6 0x159c1b4807c8063 0x122a03ec29f045e 0x112075c361033a) (w 0x1442b5404580ce 0x466033811884f7 0xf1404a856903c9 0xfc291439d8012))) (q (q (w 0x12c604e841e8917 0xf922b3c0750285 0x27c1c245698316 0x128c211409f85fa) (w 0xeac07b81768947 0x2921d5c0d90262 0xc3c2738385019a 0x7340e583f907aa)) (q (w 0xadc09284210a76 0xb121eac22f0576 0x8bc12181cb0412 0x7040b9810a8ad7) (w 0x12c40d083b1038a 0x5ce20c8423083e 0x6c2a343d587aa 0x14ec23281110396)))) (q (q (q (w 0x14ee1178421082a 0x8bc21084cb0829 0xc3c04f43d587aa 0x6e088801a813f) (w 0x6fa2a3c0590829 0xf54228805906fa 0xe341bb838887ab 0x10ec08280d30216)) (q (w 0x42a069c35b02f6 0x4160e381c1032a 0x5d4270810b0809 0xf5420c4105820a) (w 0xef403484f6832b 0x7060c581190372 0xed20e3c4f907c9 0x105a1bbc2e30362))) (q (q (w 0xe2615b82bb0a76 0x7060e084e9038d 0x98c01f80690739 0xdde1bb8194838f) (w 0x108420b80950381 0xadc15d854f07d2 0x70611782430012 0x11e40d6848f01b1)) (q (w 0x72c0e0811d06c2 0x8bc121804d056a 0x7061bb819508a2 0xefc21043898712) (w 0x6b41d28365082a 0xad40e0838906c2 0x15ac2118377032a 0x9f428481948383)))))) (q (q (q (q (q (w 0x27a0e0c4210382 0x25c207409f809a 0xbb410c81e3005a 0xdcc1ad81d5012a) (w 0x9dc0e381c90846 0x96417182bb056e 0xf9406e8176812f 0xd6c186831308da)) (q (w 0xce40488220838f 0x33c06680c7010a 0xf4c0e382fd014a 0xedc1e1811707fe) (w 0x4942a08341077a 0x14412181cb0012 0x9f413f822f048a 0x107c1d68209058a))) (q (q (w 0x108c0e0823f012e 0x65412181cb048a 0xeaa042c417045e 0xdcc1b08451009a) (w 0x21408e835b0846 0xda042c1c1056a 0x40401881bb0106 0x3ec046403187ee)) (q (w 0xde06181a7074e 0x912041c1af0a5d 0x21611780850a8e 0x103a01bc083006d) (w 0x1142046c2ed043e 0xa4c04240918a8e 0x21414f8420812f 0xeb426a8386819f)))) (q (q (q (w 0xb14102820d083e 0x21413c8285053a 0x25c067835b06e6 0x45e0d28520819f) (w 0x107a067c0cf0829 0x128c2104097812e 0x11fc07d83a6832b 0x10a40d083ad034f)) (q (w 0xec40d341af8862 0x10da0d3c439035a 0xb8c0d781a701d6 0xa7c0ca8096834f) (w 0xdc41a04097810a 0x57403f8045078a 0x118c09382470016 0x6c0888059053e))) (q (q (w 0x9e411780cf012e 0x68c0614045810a 0x114211407f8352 0x2160df8418808b) (w 0x122a04bc0190a45 0x27c23240cf80b6 0x128420a80850522 0x27e0228525045e)) (q (w 0x28c1e281510681 0x640674151824e 0x5cc20a41a384be 0x11bc20b4173813e) (w 0x1054022834900ca 0x6ec080840e8353 0xdc0ab808f0136 0xd6c16b83a908b2))))) (q (q (q (q (w 0x70614281af875a 0xe140fa81d707f1 0x15c0b5807d077a 0x8bc12f82450486) (w 0xd240348067053e 0x1f602281730352 0x23c04d8031081d 0x29418682fc8063)) (q (w 0xdc0bb80c508da 0x80401380310106 0x6bc15282ad03d6 0xedc1e583c907a6) (w 0x91402b83bd0776 0x10541ad82d7045e 0x1f421081c1075a 0x1a40338065082a))) (q (q (w 0x6a420f81730692 0x107a013c09f008a 0xbe41c04031813e 0x49c0958247067a) (w 0x5441224037845e 0x20e262802680fb 0x20c03282d7034d 0x20e01880450692)) (q (w 0x19c2a384cb00f9 0x20c088801b0692 0x9c0928045045e 0x594067803680fb) (w 0x65401840378032 0x1141a4825f006e 0xc6013807d045e 0xc4013853300f9)))) (q (q (q (w 0x62c27e40278846 0xde08083ea8063 0xa4428580810925 0x23c2534045857a) (w 0x9401481bd081e 0x1c0cb8035016a 0x29c054810b0186 0x4c4096811f0242)) (q (w 0x114210835b02f6 0x19402684150832 0x126c0ea82bd0692 0x8bc1dc822f004e) (w 0x55c1208300804b 0x13418784d3096e 0x1054261802706ce 0x10841d980d28053))) (q (q (w 0x9401484b1083e 0xa605b8566804b 0x9620a80250831 0xd609d83950681) (w 0x412022c0ab099d 0x130a03ec3b3013a 0xc0c09f4081809a 0x63411782630736)) (q (w 0xc0c0244083804e 0x8bc12f818d073e 0x10408d4049804e 0xd9c12084e90682) (w 0xa7c121404187d2 0xb0c160822f0082 0xd9c01284010986 0x1bc0034041804e)))))))) (q (q (q (q (q (q (q (w 0x1fc0148487013f 0xff424280d902ee 0x2d608e842106b6 0x1512020c041082e) (w 0x72c0f240c589f6 0x90a067c009078a 0xb0411780cf04f6 0x1a40c681190586)) (q (w 0x1040128083004e 0x34e0e683c4819f 0x114412381f303ca 0x4640418069019e) (w 0x941178041031a 0x10601382c30582 0x5dc06e80b1099d 0xf1401e8063025e))) (q (q (w 0x7941ad8417023a 0x76401ec3e907b6 0x8fc13182c30582 0x312031c1cd045e) (w 0xf6c210806304ba 0x9c16182c107d2 0x91c22881f30102 0x34a031c22f009a)) (q (w 0x634041811900d2 0x91c0f981e500c6 0x8bc020804d08a2 0x9c16182c1004a) (w 0xf3c14d84a88083 0xd9c0a5806b031e 0x8bc12f801909fe 0x91c01f80270692)))) (q (q (q (w 0x11841058349045e 0x18e013822f04be 0x8bc123804d0169 0x940208063082e) (w 0xfc12084a880c7 0xd040218152807f 0x63c01f84510512 0x13fc1b3814b0802)) (q (w 0xd24117825f0032 0x122a01fc027004a 0x8bc12f80190012 0x1a602080630692) (w 0x734117809704bd 0x1ae03180410692 0x75c1a0836d0079 0x10c20b8421016a))) (q (q (w 0x6411f806b0002 0xfc1a4822f04be 0x1a422881f30082 0x1040248063004e) (w 0x11a4000c415004a 0x108403e8418804b 0x113427781b2807b 0x201fc16106fe)) (q (w 0xca419a4041898a 0xcf4089803e8087 0x90400081630a62 0xb0416181f307d2) (w 0xf420f403f804e 0x9401382bd007e 0x49404840258082 0x9620b8001004a))))) (q (q (q (q (w 0x8bc1a481a3048d 0x136a01ec0250002 0xf641fc403f80ca 0xa2c2ab80418162) (w 0x640eb8483099e 0x9c117834904be 0x6601e81f3004a 0x91401281a30691)) (q (w 0x660008019045e 0x1532012c25d0069 0x91c09481f30016 0xf8c0c9856c806b) (w 0x2c06683c5077a 0x7cc08a812906de 0x151c01a403d8482 0xb0c012826300ce))) (q (q (w 0x44409280270582 0x400c822f0036 0x19c01e8468804b 0x44401284570692) (w 0x4013822f0036 0x4117849f0032 0x47409e81788003 0x4e05c80128033)) (q (w 0x30a00dc4ef0085 0x4c4096811f014e 0x9e0568306804b 0xc542a84035864a) (w 0x10e08081ba807b 0x1260ec81d70a99 0x982031c1870ad1 0x854204403f807e)))) (q (q (q (w 0x422033c3730746 0x26420181c502ea 0xcbc25a40698336 0x5540c0406780ce) (w 0x46008802e80d7 0x38a017c11d0331 0x644282407d815a 0x20e0b784ba8103)) (q (w 0x92048c3d70149 0xb2c179402582ee 0xd6c0124097854a 0xaf40758422804b) (w 0x24c20740a5856a 0x113a034c0690127 0x2d61ac837301b6 0xf9205cc0f10185))) (q (q (w 0x7aa061c15902ce 0xb5404b80c589a2 0x25e1d982e30962 0x33615382af03d5) (w 0x28a067c037081d 0x22c24340a380aa 0xd8408280eb00ce 0xcbc1d3408b8342)) (q (w 0x182035c0c100d6 0x89c1774061808e 0xcec01f40d384ea 0x3fc031403f8992) (w 0xc12031c1bb036a 0xfea06cc32303ae 0xa1c17440db826e 0xc406140e3856e)))))) (q (q (q (q (q (w 0x18a078c3e900c6 0xebc14040638186 0x41610e80f08187 0x264016810709c1) (w 0xa1420c840f033e 0xbac1748219043e 0xa1418684548213 0xea085c2ed0666)) (q (w 0x103c04c810f005a 0x3ec0858219043e 0x42415a80c3063e 0xd64000837d0832) (w 0xa9c11b403b8726 0x89401c81eb0022 0x41c019804d0452 0x55c0be84e106f6))) (q (q (w 0x684087802d0386 0xd6420c8093075e 0xdf4042803b011e 0x38c08240118726) (w 0x44175821b005b 0xcc15d802c8067 0x4600880950022 0x133c19080db0905)) (q (w 0x460088423057a 0xb620c83af0115 0x108c20c80a5007d 0xb60088417005a) (w 0x13c02a80490609 0x3f41f28113024e 0x58c1f4833101fe 0x141c10d80e307d6)))) (q (q (q (w 0xd32019c02d05d6 0x48c263822d0a92 0x105c1b0837306b2 0x45c0bb40398022) (w 0xee1b0811d02fe 0x105c08e802f0071 0x17400340398022 0x50c24380b7004a)) (q (w 0xa404f4025805e 0x108a012c02f004a 0xcc20a8039007e 0xc12014c011082e) (w 0x158c0fb403384b6 0xe6176833301be 0x2c407e80e50371 0xe601c82b907ba))) (q (q (w 0xadc15d81d9060e 0xc2c00b8038807f 0xb4019803f04c6 0x12e418f82b70576) (w 0x4420b82b506e6 0x25401482bd0846 0x25a008c41f005a 0xa6008841904ea)) (q (w 0xccc06f83110081 0xce12e839a805b 0xe6246825d0905 0xc8424680330905) (w 0xfd40f3806a8067 0xeb422c80b505ae 0xfe155835906e6 0x108c0c680390a71))))) (q (q (q (q (w 0xfe0d88125007e 0xeb416b80d307e9 0xd640c6842306e6 0x2c04840418556) (w 0xbf417d81b3018e 0x14fc22c830d02ae 0x108a024c2ab06b2 0x10408c80490066)) (q (w 0xa400880af007e 0x19c01d80c08067 0xd8422c80b5034a 0xd6420b8423075a) (w 0x4415580290362 0x28420a403b8066 0x63c012854b05fe 0x9620b81850312))) (q (q (w 0x4040db845309b9 0xbc4047809b081e 0x11242418365056a 0x7640168219004a) (w 0x123406c830709ea 0x9d419082ab06b2 0x4401480330076 0xb3c13982648023)) (q (w 0xd8c2668351004b 0x8d413782648053 0xce1a38264805b 0x103201dc4950489) (w 0x784133403f875a 0xe2c0ab81ba8083 0x1241f584248093 0x4421984110202)))) (q (q (q (w 0x12615283750002 0x10e21a80430825 0x26c04780490082 0x274043815705de) (w 0xdd4152838b05e6 0x1041aa80428083 0x1241ba838b02ae 0xbcc04d808f013a)) (q (w 0xdc2134041854a 0x21c13484350826 0xd0c1a3835b0506 0x27404d80490082) (w 0xa94179808f06ea 0x9cc0ee8264806f 0xb342934041859a 0xd7c24b404384e6))) (q (q (w 0x13e16380368093 0x92019c3430065 0x14d4003402586be 0xd7c167856480ab) (w 0x10b4000842a80cf 0xe0c1b4803c80d7 0x10f2042c29909d6 0x7aa045c0010022)) (q (w 0x122048c2dd05b2 0x6341cd4049859e 0x93c1428384812f 0xa04fc1c905f2) (w 0xe088805300b6 0x1b202dc04d06f5 0x8cc12240a58466 0xbda029c053015f))))))) (q (q (q (q (q (q (w 0x12bc12240b18552 0x2f41f38102816b 0xc1c0ed83048183 0x34e14c83848187) (w 0x12b205ac29f0169 0xfc406140db8456 0x38e1ae824c81bf 0x57c0b8801b08ed)) (q (w 0x8a00dc2a1051a 0xb1c01140e5859a 0xde1d6803681f7 0x47426f802109ad) (w 0xc7400d84d28043 0x6e1878367078e 0x3f6109821504cd 0x3fe11c835d0a25))) (q (q (w 0x4060b883170709 0x942081c2c70a79 0x4161ae823900ba 0x22607e808905e9) (w 0x9aa06fc0df07c5 0x122427982db0a1e 0xbf207ec079046a 0x31e18984dd018e)) (q (w 0x844107844b0721 0x42627d851e820f 0x156201fc2cf007d 0x5414140d181a2) (w 0xd141414015849a 0x44e1bc83a08217 0x2e60aa80d50171 0x106c06ac0010839)))) (q (q (q (w 0x45e02e8500822b 0xe1407081f108ed 0x13e427481bb036a 0x4661ae847a81c3) (w 0xda08dc2d1052d 0x9d423340378592 0x3ee11d80fa823f 0x41a04dc09b01b5)) (q (w 0xd8c0a640db85ba 0x4a6000843e820f 0x13ca095c3df080d 0x4c61b0807905c2) (w 0xa640b580e105d9 0x29619f80a481c3 0x4de10d82bb05cd 0x44a070c09501c1))) (q (q (w 0x32c060411383d2 0xbc2060c333066e 0x14424c40cb83c2 0x5b4103854280a3) (w 0x7b41bd834f0732 0x1284124833b0462 0x4f614982e700b2 0x105209fc1790829)) (q (w 0x44210414382f6 0x3ec07281ea829b 0x3ee0c1841481cb 0x44a094c1290889) (w 0x1f4077411385b2 0x64c073832d015a 0x2b6154847280fb 0xbb2073c07104d9))))) (q (q (q (q (w 0xad425940ef840a 0x3f613880fc82a3 0x2b20a9c16f0ab5 0x102c20a40ad84ea) (w 0x11140a6812882ab 0x3600680068253 0x3f2045c08b0885 0xb6c0f540fd86c6)) (q (w 0x4e400b8002829b 0x139a001c1110276 0x27e18782fb013e 0x22201ec3270079) (w 0xb3c01f804901b6 0xd6400a82508093 0x1052044c375054e 0xd4412940db825e))) (q (q (w 0xc3c0a9412f868a 0x1c603882668273 0xcda090c1210829 0x105209dc32909de) (w 0x4cc20a40a7814e 0x4d609a84148267 0x1052096c12d0829 0x17c20a405d80ba)) (q (w 0x54e1ad841480bf 0x10520acc35d0829 0x47420a40a98152 0x57e0bf8414823b) (w 0x10520b0c4ab0829 0x3d420a416782ee 0x5c622d841481eb 0x10520b9c45f0829)))) (q (q (q (w 0xbc20a4175842e 0x5de26c8414805f 0x151a00cc0190829 0x4940304179824a) (w 0x416082841480c3 0x1052071c0e30829 0x46420a40ff81fe 0x8601084148233)) (q (w 0x30a08bc1170829 0x13bc06441258642 0xc7419a8561029e 0x7bc230846b0ab6) (w 0x9cc02440c986ce 0xcba024c067075a 0x59425d406781ee 0x8d4138848081ef))) (q (q (w 0x59616884bc829f 0x3e60ef851701f1 0xc6c05f80d70025 0x11c003800f03fe) (w 0x3e405684890236 0x74411a811f0686 0xd0c0b28273044e 0x7aa007c235023e)) (q (w 0x184043852d0216 0x8d41398041097a 0x540f54013801e 0xd2c296806104da) (w 0x3c11a82730686 0x4e00980ca802b 0x7ac16380150a79 0x14082804704da)))))) (q (q (q (q (q (w 0x1a002c00f04e6 0x8d413983430a5a 0x45a002c0050a6a 0x1401680130a6a) (w 0x1a002c27305a2 0xd0c072824f03a6 0x3c11a800504a2 0x12c141401384e6)) (q (w 0x4c0f582c70a7a 0x9441a183450082 0x8d4139800f000a 0xa8c07381ea800b) (w 0x32007c0050552 0x3612581e3003e 0x3412981d300a9 0x88c28782cd0066))) (q (q (w 0xa8c11a827303d6 0x1600780050552 0x11c4275800b0ab1 0x1272006c30f05fa) (w 0xe02007c0e901da 0x7e41594013867a 0x7e10f84e4802b 0x1432016c12106ad)) (q (w 0xda417680e1040a 0xbba019c2990706 0x5c12b40478446 0x150c0524017893a) (w 0x12e11883e1079a 0x1561b2852b071d 0xb3c1d68037008d 0x4408a403784e6)))) (q (q (q (w 0x312030c41d008f 0x12c4139804f0086 0x10e1d982e300c2 0x12fa027c1790835) (w 0x36c053800702ee 0x1ec0a9816702c2 0x1861b180f5023a 0x7bc2af818f0899)) (q (w 0x129419085190a52 0x108420c842306ce 0x1462023c259008e 0x6b42114087830a) (w 0x7f42784087810e 0x2960a9814302e2 0x14608084eb00a1 0xa641c281370109))) (q (q (w 0x2b60b780d2810b 0x8d424480890a1d 0xbc20d408983be 0x1bc20e80070002) (w 0x6b409a807900ea 0x25420f402f86c2 0x1d608e807a80df 0x582023c0470839)) (q (w 0x184210407b814e 0xd8c03c8135010e 0xbe01781b1008e 0x11e216801100d5) (w 0x2c2030c35f0225 0xca401e406b84ea 0x3e0078026807b 0xafc172813b08ed))))) (q (q (q (q (w 0x106a013c367052a 0x1232058c4210022 0x118a05fc4830a06 0x22a004c00b0012) (w 0xa4c01d40c588ba 0xef400783e28197 0x28401d80af02ba 0x16408884630aa6)) (q (w 0xee0218432801f 0xbd417982a30445 0xb240f5405984ea 0x166035805905a6) (w 0x13341d3835300cd 0x19e1af82cf033a 0x1ae0a9815f00f5 0xcf428e810900a1))) (q (q (w 0x314223405180ae 0x1ee22e842080af 0x1062050c45d088d 0x1572057c41f07a2) (w 0xdc020828502f2 0x108201bc35f007e 0xde057803701ee 0x2bc02480830871)) (q (w 0x106c06a841b006e 0xdc0b98416806f 0xcc423a84ec807f 0xbb41f980c3063e) (w 0xc4000829300c6 0xdcc170806f0a36 0xc620f8421007e 0x11c4005803501a1)))) (q (q (q (w 0x56c17e81ab0083 0xfc01b8031061e 0xe141b580408063 0xfe273830f096e) (w 0xc606a80310831 0x75418f84910049 0x5140558309060e 0xd7c20b811d010e)) (q (w 0x2d2012c421059e 0xa7c260816b00a2 0xc40248421004a 0x106c06a8419006e) (w 0xc6150812a804b 0xde0a080b90175 0x4441498109001d 0x3c04180a0801f))) (q (q (w 0x3e06a8025082e 0x124020c0830841 0x3e0078001083a 0xebc075806902a1) (w 0x20c02b40418082 0x10600780250082 0xec401481dd00cd 0x35400780250082)) (q (w 0xa6049808c801f 0x2940b880610561 0xa4401f4041875e 0x3c1c981bf082e) (w 0x404006403f804a 0x10bc2238035053e 0x940078041007e 0x3cc012800f02aa))))))))) (q (q (q (q (q (q (w 0x2b2007c0d5004a 0x3c20d4025861e 0x149407780f0801f 0x99201fc28f0526) (w 0xd7c24480910112 0x45a020c271046a 0xe84097804d0a6e 0xb8411a835f0046)) (q (w 0x8e00784170842 0x11f4003802b03c5 0x5d407180ff002a 0x7ac0e88271046a) (w 0x7441388022802b 0x1041da806103d6 0x4c420c800f029e 0x5ac0194023801e))) (q (q (w 0x8c012807a8057 0x1420f800f000a 0xde40164023801e 0x5640ba801508fa) (w 0x53c02082650046 0x8d41af800504e2 0x2540154015801e 0x5617080148047)) (q (w 0xeea015c4890841 0xc1e682490012 0x14c088801700da 0x2601a80de8007) (w 0x9cc136810303d5 0xec404e8058802f 0xce0218434805b 0x111201dc03b087d)))) (q (q (q (w 0x4c09340338066 0x10602184208027 0x110a023c0470861 0x144419940338066) (w 0x1fc08340498622 0x4008803a80a3 0xf1a019c08b0066 0x52c086803d004e)) (q (w 0x3c220402788d6 0x106c02780ca8077 0x26c04780ce807b 0x5c1568227095a) (w 0x10420c807906c6 0xdec20b80830842 0x16002841b009e 0x107400a81390845))) (q (q (w 0x14540388006802f 0x3340e9850f05be 0x9c40fd8253054e 0x16c029c359046a) (w 0x108401580fd082e 0x1420f803d002e 0x33402a4005883a 0x4940e782010656)) (q (w 0xd6411f80a30092 0x2f41f683ef0642 0x105c088807d0782 0x107400a842301fa) (w 0x1064020841f0842 0x12c1cb8048802f 0x138c20b8003027a 0x103c195810f0132))))) (q (q (q (q (w 0xa4c1dc801f0676 0x107c00b841b009e 0x58c0b684190082 0x140ab816f02ba) (w 0xe20e80150846 0xc3c04f804d0025 0x96408a827502de 0x107c00180010162)) (q (w 0x40584005804a 0xe00180050027 0x2fa002c48900a5 0xc840c6809700ca) (w 0x4fc06e8084802f 0x68404c81bd02ae 0x107414c8029021e 0xf1a012c003002a))) (q (q (w 0x25401f40298542 0xf600181328057 0x17201fc0030259 0xc02f40418006) (w 0x12e00181528093 0x472026c00302b1 0xc0b0404f8006 0x156001816680a7)) (q (w 0x36a02bc00301f5 0xc0ba40598006 0x176001817680b7 0x8202fc0030231) (w 0xc08b40218006 0x18e001815480c3 0x2a2006c0030019 0xc01740658006)))) (q (q (q (w 0x19e00180a6805f 0x1d2034c00300d5 0xc00c406b8006 0x9c403b80068007) (w 0x14540a6401980b6 0x122402080610032 0xf2002c00504e2 0xf6026804900ca)) (q (w 0xc3c0b4815b004d 0x1060028420804f 0x106c20b818d004e 0x10e2013c41f083a) (w 0x10cc21a80050036 0x1140a44027804e 0x9c027836300f2 0x1140178434808b))) (q (q (w 0x4340154027804e 0x107c20b8027031a 0x1a403f40278832 0x8c03c8421028e) (w 0x107c0138363009e 0xfa011c41d0832 0x17c030800700ca 0x6415a8528804f)) (q (w 0x10414c825500be 0x6c22340198836 0x1600c843d000a 0x20400482030181) (w 0xc8401a80c7003e 0x8c00281b10526 0x140318416800b 0x1620e841f0046)))))) (q (q (q (q (w 0x12004c0110871 0x46c002c01b0026 0x7e18c80288033 0x8f4039805d06ad) (w 0x1ac0348059000e 0x8e025804f06c6 0x8c02880b300a9 0x4a2011c04f00d2)) (q (w 0xa612c82e30066 0x1072015c2730839 0x105c002802b002e 0x5c011841c802f) (w 0xca419385548047 0x3242ad841b0512 0xc3c00f8019078e 0x5c0118421083a))) (q (q (w 0x140218418802f 0x5e00d80170842 0x5c04b818d0071 0x5c00280290642) (w 0x6401780468033 0x14014801704b2 0x9a002c01b002e 0x5421140038006)) (q (w 0x4c00bc005083a 0x2c1b480308027 0x36417e84d3070a 0x40b58471061e) (w 0x48a000c0170026 0x134030800700ae 0xdc029400786c2 0x51400e81a500ce)))) (q (q (q (w 0xf400380b70292 0x1e1b0804f009a 0x1062009c0050845 0x9409440198002) (w 0x6400b80150022 0x46002803b0026 0xc2006c1010019 0xbf4005800d051a)) (q (w 0xc3c06c8471006a 0x421a84290012 0x1400980150076 0xb4008841e8003) (w 0x14009803b0002 0x1c01080028003 0x4c01d800106c2 0x8fc0074001800a))) (w 0x130002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720434 : (runProg 5 (evenMask 217) (s2720434,get4 s2720434 0) p2720434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h12 h14 h20 h28 h44 h58 h59 h64 h76 h79 h92 h100 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u50 := (R (R (R Z3932 u12 12) u76 76) u114 114)
  have u51 := (R (R (R Z3933 u12 12) u76 76) u115 115)
  have u56 := (R (R (R Z3936 u12 12) u76 76) u120 120)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2720434 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1958,Z3752,(R u1 Z5 1)⟩,⟨(R u14 Z683 14),(R Z2299 u173 173),(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u56 Z1202 56),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z1547 u78 78),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩,⟨⟨(R u65 Z128 65),(R Z2033 u36 36),(R (R Z3938 u12 12) u76 76),(R u65 Z128 65)⟩,⟨(R u50 Z901 50),(R u14 Z2349 14),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u121 Z1271 121),(R u56 (R u51 Z2811 51) 56),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u79 Z1589 79),Z3258,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R u1 Z414 1),Z2135,Z4123,(R u1 Z414 1)⟩,⟨(R u85 Z1066 85),Z2394,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1384,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z1384,Z1384⟩,⟨(R Z1655 u92 92),Z3323,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u21 Z1131 21),(R u79 Z2427 79),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1511,(R u121 Z3038 121),Z1511,Z1511⟩,⟨(R u116 (R u100 Z1850 100) 116),Z3519,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1969 37),Z3866,(R u1 Z44 1)⟩,⟨(R u79 Z756 79),Z2335,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1216,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z1216,Z1216⟩,⟨Z1557,Z3206,Z1557,Z1557⟩⟩,⟨⟨(R u84 Z173 84),(R u100 Z2050 100),Z4050,(R u84 Z173 84)⟩,⟨(R u84 Z923 84),Z2366,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u56 Z2815 56),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1596 79),Z3262,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1078 21),Z2411,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1391 u92 92),(R u121 Z2934 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1712,Z3352,Z1712,Z1712⟩⟩,⟨⟨Z532,Z2219,Z532,Z532⟩,⟨(R u21 Z1142 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1515,(R u57 Z3111 57),Z1515,Z1515⟩,⟨(R u101 Z1895 101),Z3560,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1987 101),Z3907,(R u65 Z68 65)⟩,⟨(R u14 Z791 14),Z2341,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R u57 Z1239 57),(R u56 (R u50 Z2765 50) 56),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1566,Z3210,Z1566,Z1566⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u57 Z2070 57),Z4063,(R (R Z326 u5 5) u15 15)⟩,⟨(R (R Z957 u17 17) u20 20),(R Z2377 u78 78),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1337 u92 92),(R u56 Z2869 56),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z1606,Z3300,Z1606,Z1606⟩⟩,⟨⟨(R u14 Z466 14),Z2166,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u21 Z1085 21),(R u79 Z2415 79),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u21 Z1456 21),(R u121 Z2940 121),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u100 Z1749 100),Z3427,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u79 Z551 79),(R u100 Z2251 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u85 Z1157 85),Z2483,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u14 Z1520 14),(R Z3129 u53 53),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u37 Z1908 37),Z3645,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2011,(R (R Z3925 u12 12) u76 76),(R u1 Z103 1)⟩,⟨(R u79 Z811 79),(R u14 Z2345 14),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u57 Z1251 57),(R u50 Z2770 50),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1584,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1584,Z1584⟩⟩,⟨⟨Z400,(R u121 Z2100 121),Z4077,Z400⟩,⟨(R (R Z988 u81 81) u115 115),Z2385,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3318,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z478 14),Z2170,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u85 Z1107 85),Z2420,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u14 Z1503 14),(R u121 Z2978 121),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u51 Z1785 51),Z3501,(R u51 Z1785 51),(R u51 Z1785 51)⟩⟩,⟨⟨(R u79 Z557 79),(R u37 Z2278 37),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u85 Z1170 85),(R u50 Z2560 50),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1537,(R u121 Z3143 121),Z1537,Z1537⟩,⟨(R u101 Z1933 101),Z3665,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1959 37),Z3756,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z688 14),Z2325,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1203 u20 20),(R u51 Z2613 51),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1550 u78 78),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1550 u78 78),(R Z1550 u78 78)⟩⟩,⟨⟨(R u65 Z129 65),(R u100 Z2042 100),(R (R Z3939 u12 12) u76 76),(R u65 Z129 65)⟩,⟨(R u50 Z903 50),Z2356,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u121 Z1277 121),(R u56 (R u51 Z2812 51) 56),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u79 Z1591 79),Z3259,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z4124,(R u1 Z420 1)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2399,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1388 u92 92),(R u121 Z2930 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1656,Z3325,Z1656,Z1656⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u21 Z1133 21),Z2435,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u14 Z1512 14),(R u121 Z3041 121),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u100 Z1866 100),Z3521,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1970 37),Z3868,(R u1 Z45 1)⟩,⟨(R u79 Z757 79),(R u14 Z2336 14),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u84 Z1219 84),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1558,Z3207,Z1558,Z1558⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u100 Z2055 100),Z4054,(R u100 (R u84 Z177 84) 100)⟩,⟨Z936,Z2367,Z936,Z936⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u51 Z2823 51),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1597,Z3263,Z1597,Z1597⟩⟩,⟨⟨(R u65 Z443 65),Z2161,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1080 21),(R u79 Z2412 79),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1392 u92 92),(R u121 Z2935 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u50 Z1729 50),Z3385,(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z2220,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u21 Z1143 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u14 Z1516 14),(R u57 Z3112 57),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3613,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1996 101),Z3908,(R u65 Z69 65)⟩,⟨(R u14 Z792 14),(R u14 Z2342 14),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u57 Z1242 57),(R u56 (R u50 Z2766 50) 56),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1571,Z3211,Z1571,Z1571⟩⟩,⟨⟨(R u79 Z334 79),(R u57 Z2074 57),Z4068,(R u79 Z334 79)⟩,⟨(R u84 Z967 84),(R Z2379 u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1338 u92 92),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3306,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z469,Z2167,Z469,Z469⟩,⟨(R u85 Z1103 85),Z2416,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u21 Z1458 21),(R u121 Z2941 121),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u100 Z1753 100),Z3488,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨Z554,(R u100 Z2254 100),Z554,Z554⟩,⟨(R u85 Z1159 85),Z2484,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1527,(R u121 Z3132 121),Z1527,Z1527⟩,⟨(R u37 Z1910 37),Z3649,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u56 Z2019 56),(R (R Z3929 u12 12) u76 76),(R u1 Z104 1)⟩,⟨(R u79 Z812 79),Z2346,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R Z1256 u17 17),(R (R (R Z2801 u114 114) u117 117) u120 120),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u79 Z1585 79),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨Z404,(R u121 Z2102 121),Z4078,Z404⟩,⟨(R (R u84 Z1036 84) u92 92),Z2387,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2924 57),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3319,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z479,Z2181,Z479,Z479⟩,⟨(R u85 Z1111 85),(R u79 Z2421 79),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1504,(R u121 Z2979 121),Z1504,Z1504⟩,⟨(R (R Z1787 u33 33) u36 36),Z3505,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨Z558,(R u37 Z2284 37),Z558,Z558⟩,⟨(R u85 Z1171 85),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1539,(R u121 Z3144 121),Z1539,Z1539⟩,⟨(R u101 Z1938 101),Z3668,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u37 Z1960 37),Z3823,(R u65 Z25 65)⟩,⟨(R (R u14 Z695 14) u142 142),Z2329,(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,⟨(R u84 Z1213 84),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1553,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1553,Z1553⟩⟩,⟨⟨Z139,(R u100 Z2044 100),Z4039,Z139⟩,⟨(R (R Z904 u17 17) u20 20),Z2358,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1288,(R u56 (R u51 Z2813 51) 56),Z1288,Z1288⟩,⟨Z1592,Z3260,Z1592,Z1592⟩⟩,⟨⟨(R Z429 u137 137),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4131,(R Z429 u137 137)⟩,⟨Z1076,(R Z2406 u15 15),Z1076,Z1076⟩,⟨(R Z1389 u92 92),(R u121 Z2931 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z1657 u92 92),Z3327,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z512,Z2217,Z512,Z512⟩,⟨(R u21 Z1140 21),Z2437,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1513,Z3105,Z1513,Z1513⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3524,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1972 37),Z3872,(R u65 Z63 65)⟩,⟨(R u79 Z775 79),(R u14 Z2339 14),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨Z1222,Z2753,Z1222,Z1222⟩,⟨Z1560,Z3208,Z1560,Z1560⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z2064,Z4055,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u51 Z954 51),Z2369,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1335 u92 92),(R u51 Z2824 51),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u79 Z1598 79),Z3293,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨Z459,Z2164,Z459,Z459⟩,⟨(R u21 Z1081 21),Z2413,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1393,(R u121 Z2937 121),Z1393,Z1393⟩,⟨(R u50 Z1732 50),Z3424,(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z2221,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1144 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u14 Z1517 14),(R u57 Z3117 57),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u37 Z1906 37),Z3632,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1998 101),(R (R Z3923 u12 12) u76 76),(R u65 Z70 65)⟩,⟨(R u14 Z793 14),Z2343,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u57 Z1245 57),(R u56 Z2767 56),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1580,Z3227,Z1580,Z1580⟩⟩,⟨⟨(R u79 Z343 79),(R u121 Z2093 121),Z4069,(R u79 Z343 79)⟩,⟨(R u84 Z968 84),Z2382,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1340 u92 92),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3316 u120 120) u124 124),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z476 14),Z2168,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u85 Z1104 85),(R u79 Z2417 79),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2944 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1765,Z3491,Z1765,Z1765⟩⟩,⟨⟨(R u79 Z555 79),(R u100 Z2260 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u85 Z1166 85),Z2486,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1530,(R u121 Z3137 121),Z1530,Z1530⟩,⟨(R u37 Z1911 37),Z3661,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u56 Z2025 56),(R (R Z3930 u12 12) u76 76),(R u65 Z116 65)⟩,⟨(R u79 Z813 79),(R u14 Z2347 14),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u121 Z1265 121),(R (R (R Z2802 u114 114) u117 117) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1586,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1586,Z1586⟩⟩,⟨⟨Z406,(R u121 Z2106 121),Z4115,Z406⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2388,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2925 57),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R Z1653 u92 92),Z3321,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨Z495,Z2188,Z495,Z495⟩,⟨Z1129,Z2425,Z1129,Z1129⟩,⟨(R u14 Z1506 14),(R u121 Z2982 121),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u100 Z1796 100),Z3506,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u14 Z677 14),(R u37 Z2290 37),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u56 Z1191 56),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1541,Z3158,Z1541,Z1541⟩,⟨(R u101 Z1939 101),Z3670,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1961 37),Z3854,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z751 79),(R u14 Z2333 14),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u84 Z1214 84),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1554,Z3205,Z1554,Z1554⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R u100 Z2048 100),Z4040,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z920 84),Z2361,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u56 Z2814 56),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1595 79),Z3261,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4139,(R u65 Z434 65)⟩,⟨(R u21 Z1077 21),Z2409,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1390 u92 92),(R u121 Z2933 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z1658 u92 92),Z3328,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨Z528,Z2218,Z528,Z528⟩,⟨(R u21 Z1141 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u14 Z1514 14),(R u57 Z3106 57),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u101 Z1889 101),Z3546,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u101 Z1985 101),(R (R Z3895 u12 12) u76 76),(R u65 Z66 65)⟩,⟨Z777,Z2340,Z777,Z777⟩,⟨(R u84 Z1225 84),(R u56 (R u50 Z2764 50) 56),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1562,Z3209,Z1562,Z1562⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u57 Z2067 57),Z4056,(R (R Z298 u69 69) u78 78)⟩,⟨(R u51 Z956 51),Z2372,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1336 u92 92),(R (R (R Z2855 u115 115) u117 117) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u79 Z1599 79),Z3294,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u14 Z465 14),Z2165,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u21 Z1082 21),Z2414,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u21 Z1449 21),(R u121 Z2938 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3425,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨(R u79 Z550 79),Z2250,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1154 u151 151),Z2482,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u14 Z1519 14),(R u57 Z3118 57),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u37 Z1907 37),Z3644,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z2000 101),(R (R Z3924 u12 12) u76 76),(R u1 Z102 1)⟩,⟨Z797,(R u14 Z2344 14),Z797,Z797⟩,⟨(R u57 Z1248 57),(R u56 Z2768 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u79 Z1582 79),Z3231,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R Z374 u136 136),(R u121 Z2096 121),Z4070,(R Z374 u136 136)⟩,⟨(R u84 Z970 84),Z2383,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1358,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z1358,Z1358⟩,⟨(R (R Z1630 u64 64) u160 160),Z3317,(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨(R u14 Z477 14),Z2169,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u85 Z1106 85),(R u79 Z2418 79),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1500,(R u121 (R Z2945 u113 113) 121),Z1500,Z1500⟩,⟨(R u51 Z1782 51),Z3495,(R u51 Z1782 51),(R u51 Z1782 51)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2272 u76 76) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u85 Z1168 85),Z2487,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1533,(R u121 Z3138 121),Z1533,Z1533⟩,⟨(R u37 Z1913 37),Z3663,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u56 Z2031 56),(R (R Z3931 u12 12) u76 76),(R u65 Z118 65)⟩,⟨Z883,(R u14 Z2348 14),Z883,Z883⟩,⟨(R u121 Z1268 121),Z2806,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u79 Z1587 79),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u1 Z408 1),Z2117,Z4122,(R u1 Z408 1)⟩,⟨(R u85 Z1060 85),Z2390,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2928 57),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R Z1654 u92 92),Z3322,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨Z505,(R (R (R Z2191 u44 44) u59 59) u171 171),Z505,Z505⟩,⟨(R u21 Z1130 21),(R u79 Z2426 79),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u14 Z1510 14),(R u121 Z3037 121),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u100 Z1800 100),Z3517,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨(R u14 Z681 14),(R u37 Z2291 37),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u56 Z1197 56),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1544,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1544,Z1544⟩,⟨Z1957,Z3691,Z1957,Z1957⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720434 ok2720434)
