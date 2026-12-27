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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 7315365933) (lf 1925327) (lf 2040049)) (node (node (lf 1216014781417381894) (lf 14228455508) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 92484965266054652776169490) (lf 102157552558725185994768402) (lf 17248952559)) (node (node (lf 118209782145171) (lf 1925187) (lf 118209782145171) (lf 118209782145171)) (lf 8389107757) (lf 6376087635) (lf 68727664902204)) (node (node (lf 811043) (lf 139654889193596) (lf 811043) (lf 811043)) (lf 680003) (lf 140202699579599) (lf 3178765))) (node (node (node (lf 1089541) (lf 117657408552976) (lf 1089541) (lf 1089541)) (lf 3154436111) (lf 15906480325) (lf 62129722662989)) (node (node (lf 7674638256168252850312) (lf 117659824472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098981675319574676) (lf 9003002018649834406084) (lf 2007219)) (node (node (lf 118757994430600) (lf 15772319828) (lf 118757994430600) (lf 118757994430600)) (lf 69823350956079) (lf 6241869909) (lf 69827243532351)) (node (lf 125906229436549) (lf 14295801989) (lf 141302345474257) (lf 3309863))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14966972615) (lf 139104127393965)) (node (node (lf 3556941843) (lf 125356540198966) (lf 3556941843) (lf 3556941843)) (lf 1107989974220161190) (lf 122609976631495) (lf 16980549861)) (node (node (lf 10805797015) (lf 15033262176) (lf 10805797015) (lf 10805797015)) (lf 140200551866551) (lf 139103322218709) (lf 141304359002305)) (node (lf 127005875298439) (lf 15503777927) (lf 55531981545509) (lf 3178821))) (node (node (node (lf 11342520455) (lf 876579) (lf 11342520455) (lf 11342520455)) (lf 132503030833321) (lf 123709085573265) (lf 140203773452495)) (node (node (lf 1237015) (lf 15772155968) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 1777879) (lf 1153058410315284696)) (node (node (lf 6510092321) (lf 136354877866086) (lf 6510092321) (lf 6510092321)) (lf 106115691421857) (lf 69825364418639) (lf 9482770506747171700960)) (node (lf 1433773) (lf 647245) (lf 56631426072614) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3277179) (lf 286739) (lf 286739)) (lf 15906250925) (lf 1679437) (lf 1117024664420122792)) (node (node (lf 13892722831) (lf 15436415078) (lf 13892722831) (lf 13892722831)) (lf 12550856883) (lf 14698602707) (lf 9445818464107209818288)) (node (node (lf 118209782145159) (lf 16107724912) (lf 118209782145159) (lf 118209782145159)) (lf 106115557138605) (lf 14832853203) (lf 141304224653501)) (node (lf 1859747) (lf 1728707) (lf 9371954918371161194702) (lf 3211543))) (node (node (node (lf 9463472261) (lf 9664552976) (lf 9463472261) (lf 9463472261)) (lf 4058562945784431820814) (lf 8707854109071898083468) (lf 62129722466349)) (node (node (lf 5570207763) (lf 12080472116) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 9003002017000365523092) (lf 2023603)) (node (node (lf 14698111123) (lf 139652204838996) (lf 14698111123) (lf 14698111123)) (lf 11732696719620923932718) (lf 6510321749) (lf 69827176415294)) (node (lf 56628540203047) (lf 125908377182341) (lf 9445746397716005191888) (lf 3244331))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 1712209) (lf 69826572574823)) (node (node (lf 5704425477) (lf 131953610063926) (lf 5704425477) (lf 5704425477)) (lf 9076653868811560468630) (lf 9076798002144061571222) (lf 16443547829)) (node (node (lf 14966841505) (lf 138553498501216) (lf 14966841505) (lf 14966841505)) (lf 17114325175) (lf 1008927827197329612) (lf 141304358904033)) (node (lf 11342766245) (lf 127008023044231) (lf 55531914428452) (lf 3342661))) (node (node (node (lf 11342520453) (lf 16107044899) (lf 11342520453) (lf 11342520453)) (lf 132504104607913) (lf 123709085556881) (lf 8855513644349823500462)) (node (node (lf 1252047976952643590) (lf 139650862661696) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 4094124085) (lf 15101272277) (lf 8389615675)) (node (node (lf 1843361) (lf 16108052592) (lf 1843361) (lf 1843361)) (lf 106115557105825) (lf 123710025195735) (lf 9482770504547611443392)) (node (lf 1433763) (lf 647235) (lf 131407143297191) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (lf 12684992653) (lf 6241755205) (lf 876643)) (node (node (lf 927837190414786694) (lf 16644374648) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 1744981) (lf 811091)) (node (node (lf 10805764233) (lf 16913031292) (lf 10805764233) (lf 10805764233)) (lf 864795044787683500) (lf 14698569883) (lf 9445872513900345131196)) (node (lf 55528894275589) (lf 46734412128261) (lf 53332689952801) (lf 3326231))) (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 7449747535) (lf 110016824881924623630434348)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 34088551858214) (lf 47834326425623) (lf 1859795)) (node (node (lf 6241624091) (lf 14362173526) (lf 6241624091) (lf 6241624091)) (lf 140200686117051) (lf 68725718556749) (lf 9445881521099734106302)) (node (lf 100617059377319) (lf 56630151012359) (lf 9445746397715736690848) (lf 3211569))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 11216124826914795126800) (lf 62127843418129) (lf 69826572574767)) (node (node (lf 12147925139) (lf 12885450816) (lf 12147925139) (lf 12147925139)) (lf 8254890043) (lf 123709622509781) (lf 16712130743)) (node (node (lf 999887088542466190) (lf 15772450916) (lf 999887088542466190) (lf 999887088542466190)) (lf 35738356260913) (lf 1135030266232471756) (lf 141304224751809)) (node (lf 11879653541) (lf 1630405) (lf 9003074083391570215076) (lf 3342663))) (node (node (node (lf 11342585993) (lf 16912769148) (lf 11342585993) (lf 11342585993)) (lf 8855234388183685070992) (lf 132506252353681) (lf 62129856716849)) (node (node (lf 1237127) (lf 14362894422) (lf 1237127) (lf 1237127)) (lf 4362575925) (lf 16711950553) (lf 17114833147)) (node (node (lf 12953329809) (lf 16913358972) (lf 12953329809) (lf 12953329809)) (lf 1153027620231151792) (lf 140202833862871) (lf 3195139)) (node (lf 1925307) (lf 876635) (lf 1974503) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 105562780467216) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 14027432133) (lf 1925347)) (node (node (lf 6493974569610265067656) (lf 105565196386356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32988905898004) (lf 46734747664404) (lf 2023669)) (node (node (lf 972865490509791368) (lf 123159530176596) (lf 972865490509791368) (lf 972865490509791368)) (lf 35738356244535) (lf 53332555817045) (lf 9445872510601273245884)) (node (lf 99517145063557) (lf 14295867589) (lf 53332488618016) (lf 3309861))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 14027448519) (lf 139104396091565)) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (lf 279253416822489110) (lf 47834259308566) (lf 16980582645)) (node (node (lf 6241624085) (lf 138552827412566) (lf 6241624085) (lf 6241624085)) (lf 12953575599) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 127005875314855) (lf 14430101703) (lf 8634112179769926238370) (lf 3277119))) (node (node (node (lf 7305658333200028598407) (lf 15301640227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 15101206735) (lf 110621361578709332567638062)) (node (node (lf 14295408773) (lf 123158187999296) (lf 14295408773) (lf 14295408773)) (lf 12819341499) (lf 15101272279) (lf 16577781975)) (node (node (lf 999903581216882830) (lf 139653278580836) (lf 999903581216882830) (lf 999903581216882830)) (lf 292768064666468384) (lf 53332690001999) (lf 141303956250849)) (node (lf 385069) (lf 14564237449) (lf 56631493189671) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 12215189558) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959857203) (lf 6107603027) (lf 508967238280806448)) (node (node (lf 14429642887) (lf 15302418532) (lf 14429642887) (lf 14429642887)) (lf 8389140541) (lf 1794139) (lf 17114816699)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 1153027620096835744) (lf 17114603743) (lf 3293443)) (node (lf 4094042157) (lf 1794253) (lf 1974501) (lf 3211631))))) (node (node (node (node (node (lf 548869) (lf 3162491) (lf 548869) (lf 548869)) (lf 11879686309) (lf 1794243) (lf 16712081577)) (node (node (lf 9731956871) (lf 14362673238) (lf 9731956871) (lf 9731956871)) (lf 12282405043) (lf 14430150867) (lf 16175194321)) (node (node (lf 12282159239) (lf 1597547) (lf 12282159239) (lf 12282159239)) (lf 106115557187765) (lf 8255168603) (lf 68727664771132)) (node (lf 1351843) (lf 811075) (lf 14967038159) (lf 3326221))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 15906611405) (lf 62129722662957)) (node (node (lf 7674638256168252833928) (lf 123157382692916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098977826827436180) (lf 8117540287063797563540) (lf 2056439)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 8389369947) (lf 69826438225983)) (node (lf 6641602578041397330052) (lf 15369543813) (lf 123709890896033) (lf 3326247))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 5704425491) (lf 126456051843126) (lf 5704425491) (lf 5704425491)) (lf 1107989974220161174) (lf 118211661586583) (lf 16980549845)) (node (node (lf 12819112091) (lf 15772418144) (lf 12819112091) (lf 12819112091)) (lf 17114325179) (lf 139103322218701) (lf 141304358969585)) (node (lf 6715398561535624495238) (lf 127008023109831) (lf 59930162274341) (lf 3195205))) (node (node (node (lf 1122439) (lf 1925155) (lf 1122439) (lf 1122439)) (lf 106114751766673) (lf 15101206733) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 131954281152576) (lf 47832446984211) (lf 47832446984211)) (lf 35738222026805) (lf 16711885015) (lf 2056315)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 141300197744829) (lf 12913153249393756520526) (lf 9482770506747171700928)) (node (lf 1417379) (lf 630851) (lf 60480052314150) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3309947) (lf 548883) (lf 548883)) (lf 12684992677) (lf 5436448837) (lf 1925227)) (node (node (lf 113811198713999) (lf 1376363) (lf 113811198713999) (lf 113811198713999)) (lf 12282388627) (lf 14430134419) (lf 1007715)) (node (node (lf 10805764245) (lf 16643981379) (lf 10805764245) (lf 10805764245)) (lf 139101174472885) (lf 16846135515) (lf 141304224522429)) (node (lf 1351717) (lf 1859779) (lf 1843297) (lf 3227927))) (node (node (node (lf 10000343173) (lf 15771762704) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 1695823) (lf 68726792429645)) (node (node (lf 3422740499) (lf 15772057652) (lf 3422740499) (lf 3422740499)) (lf 34638307680279) (lf 9003002018649834291348) (lf 2056419)) (node (node (lf 14698373275) (lf 123159664394326) (lf 14698373275) (lf 14698373275)) (lf 11732696719070832541742) (lf 68725987057741) (lf 69826371108926)) (node (lf 56628540137479) (lf 8412670172895966150788) (lf 8302034753247350751392) (lf 3260715))) (node (node (node (lf 13355786375) (lf 1597603) (lf 13355786375) (lf 13355786375)) (lf 62126769446957) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 5704687637) (lf 136351656640566) (lf 5704687637) (lf 5704687637)) (lf 1531963) (lf 9076770979996205891734) (lf 16443416757)) (node (node (lf 12819030159) (lf 139653010145376) (lf 12819030159) (lf 12819030159)) (lf 17114325167) (lf 1135030266232520916) (lf 141304358904001)) (node (lf 97318121824393) (lf 8486466157489704943750) (lf 59380406452260) (lf 3211591))) (node (node (node (lf 1122437) (lf 16107462768) (lf 1122437) (lf 1122437)) (lf 132503030800529) (lf 16175079633) (lf 9372022478413690945710)) (node (node (lf 1237139) (lf 14227767363) (lf 1237139) (lf 1237139)) (lf 68723570860085) (lf 16711885013) (lf 8523833435)) (node (node (lf 12953329809) (lf 16643981419) (lf 12953329809) (lf 12953329809)) (lf 141300197728433) (lf 140202833862875) (lf 9482761497348356702400)) (node (lf 1532079) (lf 745551) (lf 9076870067985174806694) (lf 3293535)))) (node (node (node (node (lf 1597573) (lf 11275468816) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 7315497029) (lf 1007723)) (node (node (lf 1187857) (lf 16912810108) (lf 1187857) (lf 1187857)) (lf 32988906012708) (lf 51132995510293) (lf 811059)) (node (node (lf 14563860617) (lf 17046683715) (lf 14563860617) (lf 14563860617)) (lf 1135012671898730668) (lf 16846119067) (lf 9445872513900345000124)) (node (lf 10773132750418740527108) (lf 55531042021381) (lf 53332622934096) (lf 3326235))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 6375989319) (lf 110016824868412175078228012)) (node (node (lf 14161191059) (lf 139650057355316) (lf 14161191059) (lf 14161191059)) (lf 34088551858198) (lf 52232641372183) (lf 1859763)) (node (node (lf 4093911061) (lf 15772336214) (lf 4093911061) (lf 4093911061)) (lf 106115691372719) (lf 6241820749) (lf 9445881521099733975230)) (node (lf 96218610196615) (lf 56630687883271) (lf 9445746396616225063072) (lf 3326257))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 62128917192721) (lf 69826438291535)) (node (node (lf 14295408787) (lf 13087801408) (lf 14295408787) (lf 14295408787)) (lf 4228341811) (lf 14564384981) (lf 17114783975)) (node (node (lf 999903581619568790) (lf 131956697071716) (lf 999903581619568790) (lf 999903581619568790)) (lf 35738356260897) (lf 1826911) (lf 141304224686305)) (node (lf 11342749833) (lf 1712327) (lf 1892455) (lf 3162443))) (node (node (node (lf 1384585) (lf 17046683683) (lf 1384585) (lf 1384585)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 1499287) (lf 15033172035) (lf 1499287) (lf 1499287)) (lf 68723839311925) (lf 1843417) (lf 16980599003)) (node (node (lf 15100813457) (lf 17046683755) (lf 15100813457) (lf 15100813457)) (lf 1153027620231151776) (lf 15101321431) (lf 3227907)) (node (lf 1053944579064430754) (lf 12175328519692063703106) (lf 16175128745) (lf 3178861)))) (node (node (node (node (lf 1335443) (lf 9664225296) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 14832771277) (lf 2056427)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103915996881045) (lf 50583239688212) (lf 2056437)) (node (node (lf 118757994446996) (lf 125358553464916) (lf 118757994446996) (lf 118757994446996)) (lf 69823350956091) (lf 68725987057755) (lf 2089087)) (node (lf 125906229469349) (lf 15369609413) (lf 123710025212065) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 12080930868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 14966989007) (lf 132507057627309)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 51682885550102) (lf 16712114405)) (node (node (lf 270233571573268492) (lf 139652339056726) (lf 270233571573268492) (lf 270233571573268492)) (lf 140200686117039) (lf 139103322218715) (lf 141304359002361)) (node (lf 100617059360903) (lf 13893165191) (lf 1876069) (lf 3309887))) (node (node (node (lf 9731907719) (lf 15302156388) (lf 9731907719) (lf 9731907719)) (lf 132504104607919) (lf 16174948559) (lf 140203907735783)) (node (node (lf 14295670933) (lf 125357211287616) (lf 14295670933) (lf 14295670933)) (lf 12685107355) (lf 136904298930391) (lf 16577781943)) (node (node (lf 1318945) (lf 15435915366) (lf 1318945) (lf 1318945)) (lf 35738289045536) (lf 69825498701911) (lf 141303956250817)) (node (lf 385059) (lf 1613961) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 95117487743109) (lf 12886278208) (lf 95117487743109) (lf 95117487743109)) (lf 3557187603) (lf 5704933395) (lf 62129789599792)) (node (node (lf 14429905047) (lf 15435874371) (lf 14429905047) (lf 14429905047)) (lf 4094074925) (lf 6376104027) (lf 2072701)) (node (node (lf 303139) (lf 139654083887216) (lf 303139) (lf 303139)) (lf 1597507) (lf 140202699612375) (lf 3318163)) (node (lf 7315267629) (lf 1925325) (lf 16175112361) (lf 3244399))))) (node (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (lf 12685025453) (lf 1925339) (lf 1974441)) (node (node (lf 113809185431687) (lf 15033761888) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 14698586323) (lf 16175177937)) (node (node (lf 14429642887) (lf 1925315) (lf 14429642887) (lf 14429642887)) (lf 139101174472891) (lf 4501428942933745877018) (lf 68726725247036)) (node (lf 1368227) (lf 1614019) (lf 17114587351) (lf 3211535))) (node (node (node (lf 4630683653) (lf 125353990062096) (lf 4630683653) (lf 4630683653)) (lf 4228243471) (lf 14832738445) (lf 68727060930637)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 9002857884217955877012) (lf 9003002018649834406036) (lf 2023651)) (node (node (lf 1270064576834265106) (lf 136353669906516) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 69823216672815) (lf 53332555767885) (lf 69827176546398)) (node (lf 8412490009117514285188) (lf 125908377247941) (lf 141302345474209) (lf 3162411))) (node (node (node (lf 9597689991) (lf 548899) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 46732801122323) (lf 12214689846) (lf 46732801122323) (lf 46732801122323)) (lf 1107986125593821334) (lf 9076798002144061571270) (lf 16980549813)) (node (node (lf 12819112087) (lf 131956428636256) (lf 12819112087) (lf 12819112087)) (lf 12819292335) (lf 139103053717709) (lf 141304358969569)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 59380406698052) (lf 3227973))) (node (node (node (lf 9731907717) (lf 1335403) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 14027432081) (lf 131407143362735)) (node (node (lf 47832446984199) (lf 136352327729216) (lf 47832446984199) (lf 47832446984199)) (lf 4362575931) (lf 15101272277) (lf 8523849851)) (node (node (lf 1319057) (lf 139653412798566) (lf 1319057) (lf 1319057)) (lf 106115691323553) (lf 12913288357932669026382) (lf 9482770506747171569856)) (node (lf 1532077) (lf 745549) (lf 495452590436827174) (lf 3277139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 6241787981) (lf 893035)) (node (node (lf 11745222791) (lf 1925288) (lf 11745222791) (lf 11745222791)) (lf 12550824083) (lf 14698569875) (lf 1007699)) (node (node (lf 10134659209) (lf 16644595832) (lf 10134659209) (lf 10134659209)) (lf 139101174472877) (lf 14832853147) (lf 139104664395965)) (node (lf 29140078338053) (lf 1613893) (lf 53332690051153) (lf 3277079))) (node (node (node (lf 11074084997) (lf 131951059927056) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 5436465223) (lf 68726792429613)) (node (node (lf 3025491222364862709779) (lf 131953475846196) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 30239992635415) (lf 1761367) (lf 2056403)) (node (node (lf 119859250946194) (lf 125358687682646) (lf 119859250946194) (lf 119859250946194)) (lf 106115691405495) (lf 6510321741) (lf 141304358887647)) (node (lf 10846928735012479320070) (lf 1630279) (lf 9445746397716005191840) (lf 3309867))) (node (node (node (lf 10134610055) (lf 14227767331) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 46732801122309) (lf 138550679928886) (lf 46732801122309) (lf 46732801122309)) (lf 4228358203) (lf 9076798002144061472918) (lf 17114800375)) (node (node (lf 14966841495) (lf 126459138850916) (lf 14966841495) (lf 14966841495)) (lf 9371810785588751548590) (lf 1135030266232520908) (lf 141304358772929)) (node (lf 11879653543) (lf 14027382981) (lf 15906676933) (lf 3227975))) (node (node (node (lf 11342585993) (lf 16644333688) (lf 11342585993) (lf 11342585993)) (lf 132504104607889) (lf 15101206673) (lf 1974385)) (node (node (lf 12282159251) (lf 14228676692) (lf 12282159251) (lf 12282159251)) (lf 8389107771) (lf 1777877) (lf 8523833403)) (node (node (lf 15100813457) (lf 16644923512) (lf 15100813457) (lf 15100813457)) (lf 141300197728417) (lf 15101321435) (lf 3162371)) (node (lf 1925295) (lf 876623) (lf 1892581) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 7315628109) (lf 1941739)) (node (node (lf 44533509398541) (lf 17047027838) (lf 44533509398541) (lf 44533509398541)) (lf 32988906012692) (lf 50583239802948) (lf 679987)) (node (node (lf 14563844233) (lf 17047249022) (lf 14563844233) (lf 14563844233)) (lf 1135011022429913260) (lf 9224371956933029675162) (lf 9445872513899808129212)) (node (lf 10773348923200854310916) (lf 11953868503918561476612) (lf 53332622934048) (lf 3178789))) (node (node (node (lf 11074183301) (lf 1376291) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 7449731143) (lf 139104396091621)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 30239925518358) (lf 51682885648454) (lf 1728691)) (node (node (lf 6241394709) (lf 131955757547606) (lf 6241394709) (lf 6241394709)) (lf 12953575607) (lf 8389369941) (lf 9445881521099197104318)) (node (lf 127005338443943) (lf 12027664488512300269574) (lf 6913040483) (lf 3309875))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 12396644407632502292496) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 116561118134336) (lf 117110136283283) (lf 117110136283283)) (lf 4228341787) (lf 136903762043093) (lf 17114783959)) (node (node (lf 999903581619568782) (lf 136354743648356) (lf 999903581619568782) (lf 999903581619568782)) (lf 35738289143856) (lf 53332690034775) (lf 141304224686273)) (node (lf 11879653513) (lf 1777863) (lf 61029808365639) (lf 3195211))) (node (node (node (lf 1140957189) (lf 17046986878) (lf 1140957189) (lf 1140957189)) (lf 1466419) (lf 1728595) (lf 62129789829200)) (node (node (lf 1761431) (lf 15033983072) (lf 1761431) (lf 1761431)) (lf 4362575917) (lf 16711950553) (lf 16980598971)) (node (node (lf 15101075617) (lf 17047576702) (lf 15101075617) (lf 15101075617)) (lf 9445602264933595480224) (lf 140202833862863) (lf 3252619)) (node (lf 1417261) (lf 1695949) (lf 2040039) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 15906513101) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846776247694688404) (lf 121510330785941) (lf 2007267)) (node (node (lf 118757323341960) (lf 126458065109076) (lf 118757323341960) (lf 118757323341960)) (lf 35738356211759) (lf 6510321755) (lf 69827243663455)) (node (lf 99517413499013) (lf 13758931077) (lf 141302345490593) (lf 3211559))) (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 16040730831) (lf 139104127590605)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642742935) (lf 122610110881991) (lf 16712114389)) (node (node (lf 414364153214615564) (lf 125359358771296) (lf 414364153214615564) (lf 414364153214615564)) (lf 17114341567) (lf 139103053766869) (lf 141304359002353)) (node (lf 127005875364007) (lf 15503909063) (lf 59930162520133) (lf 3326271))) (node (node (node (lf 92918464454791) (lf 15435874339) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766697) (lf 14027448465) (lf 140203907735759)) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (lf 12819325083) (lf 15101272279) (lf 16577650871)) (node (node (lf 4362346513) (lf 15772467302) (lf 4362346513) (lf 4362346513)) (lf 35738154827808) (lf 69825498701903) (lf 141303956119745)) (node (lf 876591) (lf 1777873) (lf 60480052543558) (lf 3342667))) (node (node (node (lf 112161729937549) (lf 1376323) (lf 112161729937549) (lf 112161729937549)) (lf 3959873587) (lf 6107619411) (lf 62129655382064)) (node (node (lf 12282159251) (lf 15436636262) (lf 12282159251) (lf 12282159251)) (lf 68723570810925) (lf 6241869907) (lf 68727732019293)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 565315) (lf 14967070935) (lf 3326211)) (node (lf 4094009381) (lf 1695939) (lf 2040037) (lf 3285391))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (lf 11879686285) (lf 1053962173398220994) (lf 2039977)) (node (node (lf 11745239183) (lf 15302197348) (lf 11745239183) (lf 11745239183)) (lf 12148170899) (lf 14295916691) (lf 17248952497)) (node (node (lf 14429905047) (lf 16107044931) (lf 14429905047) (lf 14429905047)) (lf 139100906021045) (lf 14967087323) (lf 141304224768221)) (node (lf 1466531) (lf 1630403) (lf 17114587343) (lf 3178773))) (node (node (node (lf 4630814725) (lf 126453501706256) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 15906480269) (lf 68727060930605)) (node (node (lf 3422724115) (lf 126455917625396) (lf 3422724115) (lf 3422724115)) (lf 1098981675319459988) (lf 9002984002601856041108) (lf 2023635)) (node (node (lf 12550627475) (lf 138552693194836) (lf 12550627475) (lf 12550627475)) (lf 11732417495893935570990) (lf 68725987057749) (lf 69827176546366)) (node (lf 1368103) (lf 125907840311429) (lf 141302345441489) (lf 3195179))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 16040714383) (lf 1957999)) (node (node (lf 3556941829) (lf 15772074038) (lf 3556941829) (lf 3556941829)) (lf 1107989974220062870) (lf 8191327264458147414166) (lf 16443547861)) (node (node (lf 14966595735) (lf 136354475212896) (lf 14966595735) (lf 14966595735)) (lf 140200551833775) (lf 9298167940976811344076) (lf 141304358969537)) (node (lf 8486322024707295297670) (lf 127007486173319) (lf 59380406698020) (lf 3293509))) (node (node (node (lf 9731907717) (lf 1925283) (lf 9731907717) (lf 9731907717)) (lf 106114751733905) (lf 132506252353741) (lf 140203773255855)) (node (node (lf 1252030384766599174) (lf 138551351017536) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 68723839311931) (lf 136904298930389) (lf 8389615707)) (node (node (lf 1581217) (lf 16107044971) (lf 1581217) (lf 1581217)) (lf 141300197744817) (lf 12913288357382577635406) (lf 9482770506746634698944)) (node (lf 1925293) (lf 876621) (lf 16040911015) (lf 3162463)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 7315529805) (lf 909419)) (node (node (lf 13892706439) (lf 16107503728) (lf 13892706439) (lf 13892706439)) (lf 1482805) (lf 8043744303020015894674) (lf 1007667)) (node (node (lf 14563860629) (lf 16912449603) (lf 14563860629) (lf 14563860629)) (lf 139100905971885) (lf 14967070875) (lf 9445872513900345131228)) (node (lf 55528894341157) (lf 55531042086981) (lf 53332690051105) (lf 3293463))) (node (node (node (lf 13221568645) (lf 136349106503696) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 52232641470535) (lf 2056371)) (node (node (lf 4093911067) (lf 126458199326806) (lf 4093911067) (lf 4093911067)) (lf 12953575611) (lf 8389402717) (lf 9445881521099734106334)) (node (lf 10847144907794593103878) (lf 56630687948871) (lf 9445746397716005126304) (lf 3326251))) (node (node (node (lf 11208351879) (lf 14228414548) (lf 11208351879) (lf 11208351879)) (lf 11215908654132681342992) (lf 53331750395921) (lf 69826572574799)) (node (node (lf 10182981059645083369476) (lf 139650191573046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4094124083) (lf 9076798001593970114710) (lf 16712130775)) (node (node (lf 855771900466610318) (lf 15301697636) (lf 855771900466610318) (lf 855771900466610318)) (lf 1581121) (lf 1135028616763703500) (lf 141304224751841)) (node (lf 97318121808009) (lf 14564253893) (lf 15369543845) (lf 3293511))) (node (node (node (lf 1187977) (lf 16912449571) (lf 1187977) (lf 1187977)) (lf 8855301943827497320616) (lf 16174948497) (lf 62129856946257)) (node (node (lf 14429642899) (lf 14362001475) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 16711885013) (lf 114248139091603012690067514)) (node (node (lf 15101075617) (lf 16912449643) (lf 15101075617) (lf 15101075617)) (lf 869299194305052832) (lf 123710025162959) (lf 3187075)) (node (lf 1532067) (lf 745539) (lf 15504023721) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 7315496973) (lf 1958123)) (node (node (lf 114908697059465) (lf 100067638165556) (lf 114908697059465) (lf 114908697059465)) (lf 29140413874196) (lf 50583239802900) (lf 67076786634802)) (node (node (lf 87970997764232) (lf 117661971955796) (lf 87970997764232) (lf 87970997764232)) (lf 1564735) (lf 1810525) (lf 9335178535360133824700)) (node (lf 99517413531813) (lf 11953940561512599404548) (lf 53332622835744) (lf 3227941))) (node (node (node (lf 13221666949) (lf 1376419) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 7449862223) (lf 139104396091597)) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (lf 34088551759894) (lf 51682885648406) (lf 9224480056518695862450)) (node (node (lf 6241624097) (lf 136353804124246) (lf 6241624097) (lf 6241624097)) (lf 140200686117047) (lf 8389369933) (lf 9445881518900173848766)) (node (lf 100616656707719) (lf 12027736546106338197510) (lf 106993846205060452603936802) (lf 3211583))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 12396716465226540220432) (lf 110620845065368920025317422)) (node (node (lf 12147925125) (lf 117660629778496) (lf 12147925125) (lf 12147925125)) (lf 8254906427) (lf 14564384981) (lf 17114783927)) (node (node (lf 999903581619536014) (lf 138553766936676) (lf 999903581619536014) (lf 999903581619536014)) (lf 35738289143840) (lf 69825498701915) (lf 141304224555201)) (node (lf 792726454291169416) (lf 14027366537) (lf 61029808365607) (lf 3244363))) (node (node (node (lf 3020038157) (lf 12080971828) (lf 3020038157) (lf 3020038157)) (lf 3691421747) (lf 5839167571) (lf 62129789829168)) (node (node (lf 12282159239) (lf 15301640259) (lf 12282159239) (lf 12282159239)) (lf 68723839311917) (lf 2040025) (lf 17114816731)) (node (node (lf 123708011454609) (lf 136355548954736) (lf 123708011454609) (lf 123708011454609)) (lf 1153027620231053472) (lf 15101321423) (lf 3260675)) (node (lf 3288703013) (lf 1679555) (lf 1892521) (lf 3342701)))) (node (node (node (node (lf 873787397950718084) (lf 116557896908816) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 14832738501) (lf 68727060930661)) (node (node (lf 7674638256168252850316) (lf 116560312827956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675319574692) (lf 121510330671253) (lf 2007251)) (node (node (lf 118757994446984) (lf 14227955796) (lf 118757994446984) (lf 118757994446984)) (lf 69823350956087) (lf 68725718605909) (lf 69827243663423)) (node (lf 125906229502117) (lf 15369674949) (lf 123709890961617) (lf 3227943))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 14027448463) (lf 139104127590573)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 855784546461073558) (lf 135804250415303) (lf 16712114357)) (node (node (lf 414364153214566412) (lf 126458870415456) (lf 414364153214566412) (lf 414364153214566412)) (lf 12819325111) (lf 123709890928845) (lf 141304359002337)) (node (lf 127005338427527) (lf 14430036103) (lf 59930162520101) (lf 3350935))) (node (node (node (lf 9731907719) (lf 15436374118) (lf 9731907719) (lf 9731907719)) (lf 97318390276241) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 954862087049461892) (lf 12885778496) (lf 954862087049461892) (lf 954862087049461892)) (lf 9224227824150620029082) (lf 16711885015) (lf 2039929)) (node (node (lf 6509830161) (lf 131956831289446) (lf 6509830161) (lf 6509830161)) (lf 106115691421873) (lf 69825364451415) (lf 141303419248833)) (node (lf 10994736881380318609442) (lf 972891882010476680) (lf 60480052543526) (lf 3178833))) (node (node (node (lf 112161729912964) (lf 1597608) (lf 112161729912964) (lf 112161729912964)) (lf 3691405331) (lf 5839151123) (lf 16175194349)) (node (node (lf 14429642899) (lf 876611) (lf 14429642899) (lf 14429642899)) (lf 8389107765) (lf 8255152219) (lf 68727664902236)) (node (node (lf 417827) (lf 139654620758136) (lf 417827) (lf 417827)) (lf 581699) (lf 17114587355) (lf 3350935)) (node (lf 7315234853) (lf 1794255) (lf 1876137) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12d2377c6130ddd 0xb1a4c1c3af0ab2 0xa9a15fc2bf0d52 0xb0a14ec29d0d42) (w 0x1b9439442c78506 0x261e23b84b6930b 0x262637f868d0929 0xcc6198833b03e5)) (q (w 0x16ca4c5c68d0e51 0x1a6c38a498d8e9a 0x160426247158e32 0x1e540ca47198daa) (w 0x263e006876d0ede 0x1c9a4c8c23d0121 0x1ab439749938c92 0x1a3c15949958d4e))) (q (q (w 0x15dc2b68406932f 0x266e34a84b69333 0x128e255869f0945 0x1b0c38786ad0949) (w 0x267613b82b28957 0x267e36186f10e1d 0x13224d0c477092d 0x269607a89a38daa)) (q (w 0x269e07580f1003d 0x131e26386a70999 0xa824d4c56f0772 0xe8425349ab8d32) (w 0x17724d7c0dd135b 0x25f24d8c4b50d22 0x239a4d9c6bf0d8a 0x47a4dac94902de)))) (q (q (q (w 0xce40f949b782d2 0x59c08f432f865e 0x26ee2da85dc9373 0x26f627b84ed1249) (w 0x26fe27b84f3128d 0x227a4e0c9b91131 0x1d0438949c389da 0x36c25249c58de2)) (q (w 0x272623b84b4938f 0x272e4a3816f11c9 0x22124e6c8070fa9 0x274644089cf89d2) (w 0x27124e9c6f10e25 0x16b24eac30b0d8a 0x5bc2bc89d78e9a 0x276e30388ae93b3))) (q (q (w 0xc3c38949dd90ee 0x24624efc73f0de2 0x268a4f0c4f309da 0x227c45984830b0a) (w 0x138449549e39142 0x26e446c49e589e6 0x233a4f3c11f02d2 0xafa4f4c33d066a)) (q (w 0xd2416149eb8692 0x17fc46d49ed8dae 0x13b446a49ef90f6 0x27ce36e82c293e3) (w 0x27d643d85f711b9 0x1c924fbc3bd0995 0x9dc14b49f98dca 0x27f635c86e093f7))))) (q (q (q (q (w 0x1c924ffc5730991 0xe642504a018d1a 0x281623b84989407 0x252a503c4f311b1) (w 0x1b943934a0989e6 0x283637887109417 0x1b542c283bf0999 0x271e36589c6899b)) (q (w 0x65c0cd895103e5 0xefc2634a0f8306 0x284e27688ba9423 0x1b9450ac31f0e51) (w 0x22143038946942f 0x286e2b88a109433 0xb7a50ec73f13a5 0x1e240734a1f8dea))) (q (q (w 0x288e35482a09443 0xac2512c25d03e5 0x128a110c2250442 0x9a41bc42258732) (w 0x28a623585b2944f 0x2204515c0db10ed 0x225c06d88ba945b 0x22bc06d8924945f)) (q (w 0x28ce31a87149463 0x24923bdc77b0f1d 0x227a3c7c6b90d86 0x36c4944a358d86) (w 0x1b1451a4a379166 0x22b406d8922946b 0x28ee324867a9473 0xfcc3d687ed0fb5)))) (q (q (q (w 0x197c0f94a3d83be 0x28fe182830d0c2e 0x1b82520c1b70589 0xa1c1504a438da2) (w 0x9a41b84a4581aa 0x29261df801e948f 0xb0a525c6c30e25 0xcf41bb4a4d862e)) (q (w 0x1dfc3d74a4f82ce 0x120c25247af83be 0x294e36b82c294a3 0xcd452ac1b7057d) (w 0x65c198837094af 0xa2c1614a598616 0x297637a81f294b7 0x1e2a4d2c5851349))) (q (q (w 0x1924395478b9002 0x298614182a094bf 0x39c3c8c77f0f21 0x299610181f294c7) (w 0x2436436890d003d 0x299e27084f7126d 0xafa534c3bf0995 0xd040f94a6b8362)) (q (w 0x29b630e867c8683 0x29be45181751131 0x235a524c3871491 0x132a538c92b02ea) (w 0x15a45084a738d6a 0x29de0ba887a94eb 0xefc53cc573098d 0x29f607089b694f7)))))) (q (q (q (q (q (w 0xb1253fc6eb0e51 0x1452540c6a70d6a 0x59c08b4a838de6 0x2a1e2a185a8950b) (w 0x77a544c6d70589 0x1b3437047ad8f5a 0x5a42bc85b09517 0x16d432485dc951b)) (q (w 0x2a461348376951f 0x269a549c98b096d 0x269e07a885311e2 0x61c41f86dd0589) (w 0x3b400f4a95830a 0x2a5e48a88cf01ee 0x2a6629782ff0e05 0x1ada54dc61f0e09))) (q (q (w 0x1bc08c4a9d8a16 0x2a86037811e953f 0x1c0a551c5170e05 0xc7c1584aa58dca) (w 0x2aa62878588954f 0x77c3c088050f49 0x1a5414a478180f2 0xfcc4e687f89557)) (q (w 0x2ab6378872e8ff3 0x343d488010ee5 0xc1c18781f2955f 0x2ace13b82929563) (w 0x171a55ac8010fad 0xa0c1514ab78d16 0x2aee2ad84b49573 0xac255ec6930561)))) (q (q (q (w 0xb741a64abf84ee 0x1df2560c15702a2 0xa1c05e477d8efe 0x125434885c48eff) (w 0xcfc10581f29587 0xa0c16382a30542 0xc5c3718728958b 0x2b2614481f2958f)) (q (w 0x2afa565c6e50dfd 0x1bcc35b4acd863e 0x2b460658496959f 0xd243984ad38a52) (w 0x2b5e37c81f295ab 0x165a56cc6270e01 0x1dcc0064adb88a6 0x8ac1b847738eea))) (q (q (w 0x1a5424b47758466 0xb843814add852e 0x2b863d787fe95bf 0xd6a571c4130dfd) (w 0x2b241614ae58482 0xa7a573c185037a 0x2abc0ef4ae98506 0x2bae3478294955f)) (q (w 0x1bfa3d4c7a903bd 0x1712576c4970d1a 0x1f5c1f94aef8d16 0x2bc618181f28faf) (w 0x1ce2579c68d0e05 0x14a424d4af58aa6 0x2be610582a095ef 0x1ca257dc68f1429))))) (q (q (q (q (w 0x1db40064afd8d1e 0x14a424b476d8ede 0x2e605c86b68edf 0x1cc257fc5290b29) (w 0x156c4e44b01866e 0x2c1607084ba9607 0xdba56bc61b15ad 0x19c42cc4b0782d6)) (q (w 0x1bc43984b0986b6 0x2fc28b84a49617 0x2c3e3a8887a961b 0x1ce2588c61f0dfd) (w 0x1a3c3814b138692 0x9d41614b15852a 0x2c6605f84a8962f 0x2c6e441855b1129))) (q (q (w 0x2c76243828b0d6d 0x32c58fc5291341 0x2c8e07081169643 0x1bc592c165023d) (w 0xbfc0658294964f 0x2cae05f84969653 0x1c02596c4830991 0x1fa2597c62705fa)) (q (w 0x159c4e6c3f3139a 0x2cc611a80908acf 0x12e2599c0730241 0x1a3425a4b3581c2) (w 0x2bc61848af0966f 0x2212105c20b0625 0x15cc2d54b398372 0x2cf607982c29677)))) (q (q (q (w 0x268259fc5350e05 0x2d0e0658b418a6a 0xddc1b9825915e1 0x1abc101829e968b) (w 0x26aa5a3c2090e22 0x1a641418ae9006a 0x2d2604380a09357 0x125a5a5c6490e49)) (q (w 0x11ac3044b4d8a6a 0x1b825a7c4d907be 0x7ca5a8c6bd09ce 0x15bc2624b538cc6) (w 0x12242b484c496ab 0x2d6624584ca96af 0xa725adc6dd0202 0x1cca101c3790406))) (q (q (w 0x2d7636e83370ae2 0x2d7e185897115e1 0x1cca5b0c0bf0541 0x16d42ef4b638af2) (w 0x1f0e40387c296cb 0xa7a59fc6e5167d 0x2d9e0f28285034a 0x2da602a80570589)) (q (w 0x28f25b5c18b0539 0x17825b6c6530caa 0x8cc0e24b6f8d22 0x1ad454082c316e3) (w 0x2dd6024811e96e7 0xb141618b6916e1 0xa8a5b4c0fb0996 0x2dc606b8121005a))))))) (q (q (q (q (q (q (w 0x17725bbc25b06ed 0x118c2d94b798d16 0x26625bec54316f7 0xcba4ccc89d1156) (w 0x2dfe1b9837904ca 0x2a525c0c5730b61 0x2da65b48b8381f6 0x2e1622f856f0b61)) (q (w 0x17aa5c3c61f0e01 0xac08d4b89875a 0x145c2514b8b823e 0xa8416c820a971b) (w 0x8ac1bb420b8546 0x2e3e1848af1065e 0xdcc1bc8263065d 0x964043823e9723))) (q (q (w 0xc245788b8f065e 0x9940f9423f9722 0xdcc1bc832d0666 0x2dbe5b784b8971f) (w 0x2e4e36b83370581 0x2d725cac4d11659 0x14c0e14b5d8e9a 0x1c420e1c233057a)) (q (w 0x192448e4b978c6a 0x8b45324b999246 0x2e6e05f8b4c94cb 0xa84153828514c9) (w 0x36c25342a786f2 0x2e7e1b58b48973b 0x2e8634e86b30545 0x2e8e36584831739)))) (q (q (q (w 0x131a3bec77d0019 0x15c42634ba58ad2 0x2ea612d8af0974f 0x2eae34d86991601) (w 0x2bc25d6c1c10589 0x2ebe1bc83770666 0xc4a1a0c3470681 0x14d43824bb183d6)) (q (w 0x1b240d082a29767 0x2ede3238730976b 0x1cc45dcc2370581 0x2eee36b86f1068e) (w 0xa0c16382330589 0x2ef636d82c68467 0x268a57ccaf90545 0xc5c15f4bbf8ae2))) (q (q (w 0x2f0e3958bc1834e 0x2daa5e2c6490ced 0x191c39c4b6b85c2 0x8d40ab4bc7862e) (w 0xafa5e4c345057e 0xd041634bcb8456 0x2f3e2da85e0979b 0x2f4630e86e30e2d)) (q (w 0x2f32119c2331589 0xb8459f4ac58dae 0xcdc36b82c6979b 0xa0c5dd8ab097a7) (w 0x2f5656b87309777 0xa8c253839f0349 0x5bc197837697af 0x2e0e1548b8297b3))))) (q (q (q (q (w 0x2b5a5edc5410949 0xc140f94bdd8462 0x32c5a64bdf861a 0x7840f5831497c3) (w 0x2f7c1188b0a97c7 0xccc5e5837697cb 0x2f9e01784a69797 0x2b5a5f4c335057d)) (q (w 0x2fae39b87330cbe 0x1b8c15983170e65 0x2ad43e24bed8d1e 0x2fbe1cb8ab587e6) (w 0x27b25f8c61f0c4a 0x2e3a5f9c28301e6 0xde25d4cbaf1752 0x17425d7c30904ca))) (q (q (w 0x2fde3878bf58d56 0x2b5c0f983430e65 0x1abc30a871097f3 0xc2c1b982a1054e) (w 0x1cd43518736854f 0x1cde22389908e6b 0x70a4c8c04f1661 0x185c33541c3830a)) (q (w 0xf2e1c383ca8cd7 0x16e2334c6170cd1 0xe2424745b98716 0xeae1c283aa891f) (w 0x71a4d4c4d91351 0x6140e241c7830a 0x190e30a8642838b 0x692322c6150c89)))) (q (q (q (w 0x60c0d141a58306 0x2ae635f8ab88347 0x2992598c4d71745 0x18343194a658306) (w 0x18c630686308c67 0x6b2317c60d0c5d 0x5f40d741ad82fa 0xa060bf8280835f)) (q (w 0xe5a240c3810901 0xdfc1da439786fa 0xede1bf83b6876b 0x19620c9c17b0325) (w 0xdf41ca46598c1e 0x195e3078656872b 0x6522dbc6110b6d 0x1b144ef419582f6))) (q (q (w 0x286e26c8a1a93bf 0x133252bc10314ad 0x21d454b44cd820a 0x2e8e3688b3c952f) (w 0x2fda5cec6cb1739 0xc3c5a34bf78d82 0x2b9e36d8ae6968f 0x2e425b3c1ef16cd)) (q (w 0x1a9c5b94b9182d6 0xdae1b58be496e7 0x2db25f2c60d17e1 0x5ac11f4b6d8c1e) (w 0x29660c18a58847f 0x263a5b4c2a916d1 0x1de4006498f82f6 0x1dc63b8800c8ef3)))))) (q (q (q (q (q (w 0x77a006c7770019 0x1e9c0ef47778f4a 0x77e3d581de8f4b 0xfca140c7b50501) (w 0x1f541f947a78fa6 0x1ed63ec83f28f57 0xfca3e9c7db07e5 0x1f9424043f38fba)) (q (w 0x16de3f885b68903 0x1bba3eac8090ddd 0x202c37747d9901a 0x1bbe40186ee8fb7) (w 0x1dda3eec8050fcd 0x20143d34777900a 0x1bbe40286ee8f4f 0x1e923b8c8070ee1))) (q (q (w 0x201c3d547a5900e 0x1e5e40087968f57 0x1f123cfc8010f3d 0x20043e647c59002) (w 0x363fe800c8f9b 0x1ed20efc7fd03bd 0x1fb43e347b58ffa 0x1f3e3f687ce8f8f)) (q (w 0x1faa3f1c7ed0fc5 0x1fb43bc47e58fda 0x1f4e3f687d28ef3 0x1e6a3dec7bf0f79) (w 0x1efc3c9479b8f7e 0x1e8e3df87a28f27 0x1eca3c1c7bf0f05 0x241400f47b38f7e)))) (q (q (q (w 0xff61fe801e8f7f 0x7a1c4c389003d 0x211c00f4385870a 0x1fae481801e8fcf) (w 0x7a1bdc37b003d 0xe2c00f4387870e 0xfde1fb801e8717 0x7a201c403003d)) (q (w 0x23e400f47ed90fe 0x1ff6476801e8fe3 0x7a400c8d3003d 0x245400f48039222) (w 0x201e484801e900b 0x7a404c8f1003d 0x23f400f480b9172 0x211e47a801e901b))) (q (q (w 0x7a43fc89d003d 0x74203401f903a 0x20764258406803b 0x101a009c013080d) (w 0x219c40e40198032 0x1efe43387be880f 0x1f9a2dcc1890b71 0x21943f547e782f2)) (q (w 0xdee424837a8fd7 0x16da1c5c1890715 0x20dc3f645b78302 0x1fc642d87f08fdb) (w 0x20023fec84f0ff9 0x21c440148019086 0x201643a88049007 0x2022403c86b100d))))) (q (q (q (q (w 0x20fc405480990a6 0x203642f880c9017 0x21fa40ec857108d 0x204400f48479076) (w 0x20463628b46803f 0xdaa425cae7057d 0xdf45f2436b86be 0x227636e8b6890ff)) (q (w 0x22e607b80ed1001 0x234e382861d0ba1 0x128c25385170d62 0xe841c448ed8d8e) (w 0x150425284a3090e 0x9e455748f18d86 0xb40d248f584f6 0x243247cc2a315f2))) (q (q (w 0x25b40098019003a 0x3dc076838491fb 0x2416178835c9207 0x62484c20b0581) (w 0x2d92488c56b0aea 0x1c4a48ac6491786 0x2b9e321896d8426 0x129425184210d5a)) (q (w 0x12ae2a084ab0d86 0x1be457c83130541 0x9dc14a4b478d5e 0x2f0e1a08a5296d3) (w 0x11d45f2c38d094d 0x2fee065849897e3 0x2ff606980d90fd9 0x18340fd84131479)))) (q (q (q (w 0x229a5ffc5c70b92 0xd6a600c8ad0c92 0x6641514c03849a 0x301e3628283180b) (w 0xe225a3c69b168d 0x1c3a604ca81036e 0x121c1c24ae795ce 0x2b9a605c4a3138e)) (q (w 0x267c37884a10842 0x4fa606c5410d86 0x3b43f6407580ea 0x3b44234c0f81ee) (w 0x8145ee4c1181ee 0xcec1bb4bdd8e6a 0xdda1b5cbdf06d6 0xdac1b94c138666))) (q (q (w 0x305601a829e86d7 0x7cc5b3cb67050a 0xde41b98811045a 0x1f041ca4c17854e) (w 0x171c34586fe9833 0x307610786429837 0x1c44389829f0846 0x297260fc6a30d52)) (q (w 0x297638a87130412 0x305a610c6f10e65 0xa8260bc30b0d8a 0x7ca5b3c28516ce) (w 0xdba131c26304b2 0x155c53f4c23862e 0x112c22683f294ff 0x309e35684ca984b)))))))) (q (q (q (q (q (q (q (w 0x30a6306860f0ced 0x30ae3e987f50c65 0x1262616c27f0565 0x155c2ca4c2f817e) (w 0x3082619c5191863 0x308261ac6d50b0a 0x16f434b4c378daa 0x30ee044809e9873)) (q (w 0x1d042c2833d186d 0x30c628e8c30987b 0xd722e5c38d0b95 0x134c2524c3f85ea) (w 0x35406e837a9883 0x31161dd83de9887 0x1c62623c4230e25 0x15145014c498772))) (q (q (w 0x6400e88009897 0x2f443924c4d8026 0x313e34782b097a3 0x3082628c0670145) (w 0x145c24b4c538e82 0x315e30e867498ab 0xdba62cc33d06e9 0x11342cc4c5b866a)) (q (w 0x1834307867498bb 0x6042e3885898bf 0x10dc33a4c6182f6 0x31960828a1098c7) (w 0x243c633c61f0b89 0x31a61be838311ee 0x1834309870112dd 0x31b63728b8698d7)))) (q (q (q (w 0x31be30f85271835 0x1ee2638c6e71849 0x31ce166832903be 0x1bfa63ac0bf0949) (w 0x19cc2cc4c778c26 0x31e60828a688ce7 0x131a63dc27d0d2d 0x1ba43814c7d8b06)) (q (w 0x1ce2640c2ed18ff 0x1b2c4d74c838daa 0x86c10e8726935f 0xe041be8494990b) (w 0x8646278c84990f 0x1d2c62c4c4f8436 0x322e3d387de9913 0xef42624c8d88ae))) (q (q (w 0x7ec3184c8f8db2 0xe543be87c88c63 0x13223e4c37d004a 0x2ab2648c48309a6) (w 0xd246104c938e7a 0x325e30885c6992b 0x61430b82371561 0xdc41848bea9933)) (q (w 0xada64dc74b066e 0x31da64ec21b0432 0x16d434b4c778c1a 0x32860fc8704993f) (w 0x328e315838f1585 0x178263fc2e718fd 0x8645b24ca58082 0x16d42e34ca7843a))))) (q (q (q (q (w 0x10cc21b85dc9953 0x1b141858a609957 0x329601f8ca4995b 0xd2436a85850e65) (w 0x102c1ca4caf8de2 0x32ce2da85c49963 0x32d6362830b15d1 0xfae1f583e508ad)) (q (w 0x233445a87551191 0x31062418c40996f 0x183431887af0fed 0x184c30787248c63) (w 0xc6c37687289973 0x237c4ea89729977 0x1d044714cbd92de 0x1d544bd4cbf8e7a))) (q (q (w 0x1f22660ccbf11d2 0x1d2c4c04cc38926 0x3306660897911ce 0x3292662c4150b89) (w 0x10c43924cc78b6a 0x325a664c55d0b2e 0xc6c1ab4c978c1a 0x16fe2df86969997)) (q (w 0x2bbc3804ccd8dfa 0x334601c8384999f 0x1fc2669c6390349 0x3356009801d0032) (w 0x328266bc41307e5 0x196c39c4ca183f6 0x120c26989f699b3 0xc2c4388b5e99b7)))) (q (q (q (w 0x33460c18cd096bf 0x131a66ec1070591 0x1e409e4cdf8aa6 0x31364708c4c99c3) (w 0x2b0e205840f1585 0x171266fc3ad19bd 0x1c9a671c60d0c22 0x32444754ce58dda)) (q (w 0x129c20f854c99cf 0xc3c31c8a0c99d3 0x1cf44e94ceb8d8a 0xb22677c6c519db) (w 0x741c34cf1834e 0x102c207898899e7 0x1f4c3fa862e9313 0x1ffe3ff865699eb))) (q (q (w 0x332a67bc2f7155d 0x1cf46754ccb85ce 0x326c1328bea99d7 0x326e3a586d7066e) (w 0x7400980191011 0xcd41b84cf99266 0xcae3dc832a99f7 0xa1c06a8af917ad)) (q (w 0x132a3dcc9af0d96 0x2f5e36e83bf0212 0xaca67eccbb1479 0xcc45f54afb95f6) (w 0xcc45ea4beb8e96 0x33fe3a5826504b6 0x323e2698483191d 0x1c42680c3ad098d)))))) (q (q (q (q (q (w 0x18e43884d038dea 0x1c0a682c1f31562 0x34262978d0785f2 0x342e2ae85570fa5) (w 0x34362ae85570fad 0x1292687c5851251 0x244a688c48309aa 0x160c6264d138b0a)) (q (w 0x1cec5064d158afa 0x2d1411d8af09a2f 0x8fe0b58b91047e 0x16625a2c5270b29) (w 0x165268cc525089e 0x96c0f94d1b8a5e 0x1cbc4ba4d1d84ca 0x60c14f4d1f8c36))) (q (q (w 0x185c68f4d21830e 0xee41df8cf29a3f 0x7400c880699e7 0x3541c34d2392d2) (w 0x349e24189ae9a4b 0x1312694c6e70dfd 0x101a695c3b90b06 0xe2c1c38187159e)) (q (w 0x2b3e18f8afa8717 0x2dca2dcc6190b71 0x130e15484c3152a 0x19a254acc150541) (w 0x30dc5568afb8476 0x311e6238d16982b 0xf7a696c04707bd 0xe76033839d08ca)))) (q (q (q (w 0x131a697c6e51325 0xe22698c3bf0212 0x15144cf4d338916 0x21c04f4d358c6e) (w 0x197c1a587309a6f 0x2a54669829e9a73 0x334e35186a90e22 0x196269dc42f0acd)) (q (w 0xd6a69ec1a915c2 0x321c4754ca7994e 0x35062c287389a7f 0xed2655ccab0b2d) (w 0x1f1c3fa4d438086 0x1daa3fac62f072e 0x6a41584d458c0a 0x6ac15a4d47863a))) (q (q (w 0x10c421685dc9a93 0x27a655ccab1a97 0xb026a6c0a10052 0x6ac2f04d4f8362) (w 0x181443d43b18762 0x1ce432385de9aa3 0x354e38186e30d16 0x1b826aac2f30e01)) (q (w 0x152a6abc6cf09c6 0xa822a5c55107f2 0x1e3407345518616 0xa403f4d59801a) (w 0x2bfa014c09f0142 0x38415f4d5b82c2 0x357e22c85b09abb 0x8e40484d618aee))))) (q (q (q (q (w 0x27e211cc15302a2 0x19a43984d638c92 0x27f63a789fc9acb 0x81c018842500fd) (w 0x129a212c09b0142 0x187c33b4d678d7a 0x34403187ec9ad3 0x4826b5c11b023e)) (q (w 0x80a6b6c06b01ae 0x80e3a683310612 0x2c2a153c6c5054d 0x3c43f64d6f8dae) (w 0x1d4c3874d7181d6 0x35d62a984b49ae7 0x35de27a86d113f9 0x1c3a6bcc5410945))) (q (q (w 0x1b5c1b54d7b8c6a 0x3474609436b866e 0x2e3e5c7830517be 0x333a5d6c6db1759) (w 0x196c67f4d7d8c3e 0x3d44ff4cff8da6 0x1d1c54549ff89ba 0xb14024811c9517)) (q (w 0x35f61798d7c9aff 0x13226c0c2f31535 0x6ec15f4d8381f6 0x36163a0836a8377) (w 0x15c11b85e90389 0x36263a08b0a9b0f 0x4825c7c755171d 0x1d443704d8b80ca)))) (q (q (q (w 0x2a042654d8d8d72 0x114c33e4d8f81f6 0x364e03183889b23 0x22526cac4530b31) (w 0x1943f64d978d9a 0x46c09080eb01e2 0x366e078811e9b33 0x1fb26cec05b02ca)) (q (w 0x154c6324d9f81d6 0x2ebc19883729b43 0x307e6698c1e9b47 0x173e01c85cf0349) (w 0x334e08d80470241 0x36963b687c1072d 0x6926d3c7370e71 0x1b6c0e24da995f2))) (q (q (w 0x1abc6d34235846a 0x36ae36582a09b4f 0x2ee26d6c2e11549 0x120c2654bb98476) (w 0x1cec5dd87129b5f 0x19a25ddc6bf0de2 0x14c0e24db1888a 0x36d612086769b67)) (q (w 0x15226dbc64f0e49 0x120c2504db987ea 0x36f63668c209b77 0x1cd43998bb915ad) (w 0x2be42e74dbf8682 0x5ac131836e8b9f 0x1d1e3a387329b83 0x370e272839f0941))))))) (q (q (q (q (q (q (w 0x1c526e2c22b0389 0x93433d4dc78a82 0x146c2aa85949b93 0xbdc650835c9b97) (w 0x373623585b09943 0xe4424d4dcf89b2 0x13ec28084968723 0x5f40bf82b09ba3)) (q (w 0x244c372890e9ba7 0x16b46eac74d0eae 0x376618f89129baf 0x376e25080370949) (w 0x321a6eec2f9167d 0xa1c6684ddf8a4e 0x21f2668c29d0542 0x2c41bd4de18c0e))) (q (q (w 0x37966ef88ea9bc7 0xe046f3c2770d2d 0x2aec4894de98706 0x37b617c8aa49bd7) (w 0x321a6f7c55b1ab5 0x197c39a4df18a6a 0x1cd411e81569be7 0x244c19d81671beb)) (q (w 0x23bc25c8abb01c2 0xa5405f84a509ae 0x37de13b838106fe 0x37aa6f1c0d91bc5) (w 0x135c6fb88ef0e82 0x2b4c4758de3094a 0x21241bf82e117be 0x23ba6f5c3811202)))) (q (q (q (w 0x378c25284d71576 0x23aa6fbc38106fe 0x27144898df715a6 0x143c28883811bd6) (w 0x190a6f5c90f0a1a 0xa1c107837b0342 0xdea6fcc2a1053a 0x1d546fc80d101ae)) (q (w 0x226c18587130e2e 0x143428983f91bd6 0xe0424c4deb921e 0x37ee0658df986fa) (w 0x1b146fec8eb1136 0x243c6f58dff8d86 0x1d2c37289129bd7 0xe0463489070d2e))) (q (q (w 0x23ac36386fb0706 0x3792700c2771bbe 0x380444d8e038d96 0x196c2ee88fa9c03) (w 0x244c39786471c0b 0x31a448386970dca 0x1bec1c1838106fe 0x377c47586c71c0f)) (q (w 0x3804701889b04ee 0xbc08b4e018d32 0x384094816706f6 0x12a426b88ef0972) (w 0x377c4758de3094a 0x37ac700838106fe 0x144c288850f0a1a 0xe046eb86969bd7))))) (q (q (q (q (w 0x32c5024e018706 0x23bc475837d1c07 0x9dc70084dd09d2 0x14346f588f302ea) (w 0x16b2700c8b70a1e 0x14342878e0989e6 0x13a44e34e0b82ea 0x383e6f888ea9c1b)) (q (w 0x382c3ab890f1c1a 0x37ac4798e011136 0x37ae45b850d0a22 0x380623584d90b51) (w 0x1b144758ad31135 0x382e48783810d86 0x23ac708c5291a7d 0x385627684a49c27))) (q (q (w 0x14342888e131bc6 0xbc414a4e0b9c16 0x226c70cc2771c2f 0x310e05f8c431c37) (w 0x7dc70ec1df0fa9 0xd7418e831f0632 0xbc40b083570526 0x9dc1f788ff108a)) (q (w 0x37666ec83569c3f 0x1712621cc431c29 0x23dc710c38306fa 0x1c3c30e86351c47) (w 0x389628685130ea6 0x1c3c170873f1bb1 0x159425a4dd98e2e 0x1ebc61b87ef11de)))) (q (q (q (w 0xc7c18c824b1226 0xd5c1ae8317063a 0xfa41bf82e10e12 0xfbc47f88450702) (w 0xc42d381189c4f 0x21c1bd80990142 0x38403681730252 0x2661c0837f0972)) (q (w 0x1364094c16d0b55 0x7cc04c88ef08da 0x93443e812b1036 0x244c18f835b0482) (w 0x18fc7138a1d0e26 0x376430e8e2111ee 0x143c28989011092 0x23cc71289070a1a))) (q (q (w 0x126204cc90f1c16 0x13a44758c87026a 0x57440d846d0b56 0x1434287837d0702) (w 0x11b42d545a782b6 0x14446f184a49bb3 0x169c04c4e258a1a 0x382204cce0b11e6)) (q (w 0x37fc04c45a782d2 0x37ac46888b7121e 0x37fe30f8e208133 0x382e3638b2911d5) (w 0x1a6428785131c0e 0x31a2713c8b704ee 0x389c3a489071c16 0x9dc34b86e51226)))))) (q (q (q (q (q (w 0x1bec45b83830702 0x1b2c7074e0b8132 0x382e04c8e0b1136 0x26470784e91c49) (w 0x2543c04e0b9c16 0xd5c1ae831d0f03 0x166409e8c7f1942 0x23cc0b0852f05f2)) (q (w 0x37ac46880991c16 0xf8c00188ff108a 0xd7204cc123116e 0x166409e8ca10f02) (w 0x2114297816105f2 0xf8e1f1800311fe 0x179447d86d319b1 0xfa41bf89070cb2))) (q (q (w 0x4622f2c9130706 0xf8a3c0c06509da 0x336618c831d0246 0x1bc439c86a71c29) (w 0xdfc59a4deb8d86 0xbd409d4e0b8702 0x1e1c0ef80cf00ee 0x1a5c70f86ef0faa)) (q (w 0xe041bf84b90556 0x2c00188ff108a 0x48c001c3ef0706 0x33e18c831f063a) (w 0xc6418f831d0005 0x92457085e48007 0x4ee47f8845049a 0x33a2f2c6c31885)))) (q (q (q (w 0x15142f240cf99b2 0x179648080bb003a 0x2242f2878106f5 0x33c40d816502ae) (w 0x33644878e0b062e 0x35d40b088eb1bc6 0x3842067c38106fe 0x33e06785e58922)) (q (w 0xa8414282870259 0xd5c17082f11136 0xa72377c6c31bc6 0x196c39747818336) (w 0xdfc55d47878da6 0x1bbc7094ae18702 0x2644688161019e 0x5841ab4c43916e))) (q (q (w 0xd5a707c2f319b3 0x310c487816105f2 0x234445b8099019e 0x21f43c088f6819f) (w 0x1b1438b861d1c42 0x86470e4c438de2 0x9dc55f82e30d2e 0x145c05f8c431136)) (q (w 0x1bbc4758d3f0932 0x23fc42283810e36 0xb841f7838306fa 0x243c1ad835703f2) (w 0x3a43c587a88ddf 0x23fc422899d05c6 0x37da70ac00b000e 0x145c29488eb0906))))) (q (q (q (q (w 0x34fc6f182a09bef 0x3a415982751bee 0x23fc42281df0f1a 0xb84477800b000e) (w 0x313c70a889b0d8a 0x243c1ab835b03f2 0xe041688c7a800f 0xbe4003400b8706)) (q (w 0x2692003c3570016 0x23ac005c48309ae 0x244c3778ddf18f7 0x339a003c8ef000e) (w 0x344c36a80f50bca 0x584003831f1226 0x33c47788d111e6 0x1e04c88b711e6))) (q (q (w 0x4a067c4490b55 0x15cc4d485ab08c6 0x24041bd84dd01ea 0x339e039887c8ddf) (w 0x1bbc05880b50232 0x12e2377c16909ba 0x23aa6fbc38106fe 0x46405f80d9140a)) (q (w 0x38561be84f300d6 0x385270ec06910f9 0x23bc0b48df701c2 0x385604c80070dde) (w 0x159434b87e50fb5 0xd5c18f83190556 0x34fc6f88139026a 0xdf41c083e9140a)))) (q (q (q (w 0x12d447583ef0706 0x162c1c0837f07df 0x1f6c274811a8fb7 0x38470a837b0162) (w 0x5a437788ef1bee 0x22dc04c88d1000e 0x145c2748d3e8ddf 0x19742ba87348fb7)) (q (w 0x74009837a8fcb 0x240420d845f1be3 0x38963a48a8c9c2b 0x145c2a08ded121d) (w 0x1f6c70a8e251226 0x234404c80070dde 0x389e0658e169c2b 0x145c6434e2984ee))) (q (q (w 0x3854716c8eb1c57 0xb40904e158dde 0x191435885d1005b 0x4b41d481e5094e) (w 0x1b1c04c837b02d2 0x19161cf84a68133 0x23dc36380990176 0x150429f890f1bfe)) (q (w 0x1bbc3ed8e2b11d6 0x1e70a8907000e 0x23ac06b8e291135 0x1c0588de306f6) (w 0x4b2003c8b711a2 0x13b408d409985b6 0x2a1205dc0b502ce 0xe041bf8b351c3a))))))))) (q (q (q (q (q (q (q (q (w 0x38b46f180bb06f6 0x387409046ef800e 0x59c37788ef09ae 0x38b46f180bb06f6) (w 0x1b9434b40bb800e 0x1f6e1cf88ec8ddf 0x34fc279852911e5 0x9a45274a8591d6)) (q (w 0x2a1269fc74b166b 0x59c08d4a8589da 0x38ae0b381209c2b 0x3852716c0730239) (w 0x128c1d0837b016a 0x38aa6f1ca851bc6 0x38444794e2f80e6 0xdea708c8eb02ea))) (q (q (w 0x46c09080b51c3a 0x27de36c89f69c3b 0x38726ebc5711bad 0x2ec6f18e11150a) (w 0x378c4758c2f000e 0x2ec003837d0702 0x106421d8df0800f 0x13a42d985ad0946)) (q (w 0x21f205dc90102ea 0x38764838de38c0a 0x1cd2718cbcf11f5 0x161c39a4e338af2) (w 0x388271bc65d1c6b 0xc343884e398c3a 0x38ee31f86c10de2 0xe0c1c086e30d2d)))) (q (q (q (w 0x38fe3cb81949c7b 0x16aa720c2ff0529 0x1b0c5ed4e4388d6 0x391e3788d389c8b) (w 0x132a724c16706e5 0x1322220c4c90882 0x2a7a725c6cf09aa 0xd2c0ab4e4d82ca)) (q (w 0x59403681169c9f 0x36f639d8dbc9ca3 0x394e252841f094d 0x942674cce90949) (w 0xbcc1ab4e558f62 0x396632385dc9caf 0xdda72dcce70239 0x16aa72ec241062e))) (q (q (w 0x23ba72fc4490a2e 0x1542644e618ae6 0x10843214e63898a 0x399e1e284c69ccb) (w 0x1b3c24184d51cc5 0x39ae21d80189cd3 0x55a736c5770b51 0x1cca737c16901e2)) (q (w 0x285a397c72f15f6 0x2fc4764e718ab6 0x23b614982950316 0x26e2739c0bf0529) (w 0x23ac2768df701c2 0x1d0448780631bbe 0x39d64688ae11226 0x128c35a870b0541))))) (q (q (q (q (w 0x39de27680db173a 0xd741ad82f90005 0x14bc64083e28007 0x90c483873d121e) (w 0x56c40d8003049a 0x2b8448981191c9a 0x13b42488df701c2 0x2fc06d8e1a87c7)) (q (w 0x39d40918e1307c6 0x1c03188b7000e 0x1916363864487c7 0x129428b8da10b29) (w 0x626d0c4d30906 0x1b0c6254e1b8b06 0x39d624184d31897 0x144e37a85130259))) (q (q (w 0xbc444d80db1b41 0x1b0c475831f06ae 0x58447785e511d6 0x162c1a787651b43) (w 0x30bc08c4e799226 0x18c0b3837d0702 0x386a73dc0f909c2 0xefc73a84c70a1e)) (q (w 0x39ec47584d71c37 0x39ee46880f91202 0x39f626b80db1c29 0x379273fc32f06dd) (w 0x1b946f4889b1cfa 0x39e44688e7b121e 0x379648988ef01f2 0x131a70dc0f91c35)))) (q (q (q (w 0x3e41df84e11a26 0xf8c4778de50e36 0xf8e45b8de1000e 0x243a63dc5e518f5) (w 0x226c6f486e51c36 0x3e448084d71cfa 0x46263dcc7b1226 0x384405f8a8500c6)) (q (w 0xe0463d88eb0932 0x6263dc0f906fa 0x271c1e28e530a1a 0x226c26380db0d96) (w 0x1b9450b8de90aa6 0x135c24180f91202 0xf146d0890e878b 0x2c48943c5895a))) (q (q (w 0x384c63d88d1078a 0x21f21e2c8b7000e 0x23c00c4c7b80c2 0x1c4c0ab850d0a8a) (w 0x243c46886c3067a 0x1b8c17082ff05e2 0x226c13b8de9052a 0x240408c80bf01b6)) (q (w 0x38144834d1381e2 0x206c3238003049a 0x50c0b288d10e6a 0xe0c689815b02ce) (w 0x244c63d88eb0246 0xdfc25a85531576 0x143425240038702 0x13b400141238a22)))))) (q (q (q (q (q (w 0xf1447785e511d6 0xe1f188b7000e 0x38321e2c58318c9 0x84c09683110a22) (w 0x144c389870f05b6 0xf8e1a786c30a82 0x934288c15d06b5 0x16ac236881b0bcb)) (q (w 0xe041bf84b50aa6 0x241c18f84e902d2 0xf8c39f87531226 0x150445b8007002a) (w 0x55a1f1c00311e6 0x234287816f1c16 0xb6c5ef812d0672 0xf8c46887570e26))) (q (q (w 0x240442485410d86 0x54289800311e6 0x1b046bd43e3800e 0x5d43ab8e088a27) (w 0xb740478e6e9a27 0x14342a1812d0032 0xdfc4e485531a26 0x37da689c0151202)) (q (w 0x23441c0837f07de 0xf8c47988eb1a26 0xf8e00188b7000e 0xdfc5428d750b59) (w 0x108473543ef8702 0x344e38785b30b5a 0x16b26bac6ad0e25 0x29ea6bdc75702ea)))) (q (q (q (w 0x23bc53dc4dd01f2 0xc479800707c6 0x368617c8b6887c7 0x281447580db1136) (w 0x29ec477837d017e 0x378407881189bc3 0x243c0b4806309e6 0x1c00188f307c6)) (q (w 0x37dc47743e3916e 0x379607080f91bc3 0x1374477837d1409 0x45a502c4e911d6) (w 0x281405f8e0581e2 0x3902502cc7b02ea 0x379408f4e1184ee 0x28160ba8c7b140a))) (q (q (w 0xe6e231839b07bd 0x23cc1f18a0511a1 0xa8a001c0070006 0xe7c25140078336) (w 0x2f2502c0db07c7 0x3bc06882870916 0x26a453a801898f7 0x379600c8df094eb)) (q (w 0x340a6f8c15d06b9 0x24046f24d038c6a 0x386e07c8e669bcb 0x3e41df839b14e9) (w 0x17fc43e439b80c6 0x399e243864494eb 0x5a4735c5770b55 0x23c41cc801908b2))))) (q (q (q (q (w 0x37fc48785411af2 0x241c4808849090a 0x37fc4874e6f91ee 0x23dc4838e6f17b6) (w 0x15a45414e6f8d96 0x13cc06d8e6e9507 0x23aa6f1cde314ea 0x378e05f8de31bf2)) (q (w 0x13cc0b48ce70241 0x3846f04de39bc6 0x1b045cb4de181ea 0x37e66f18dfc972f) (w 0x23aa6fec31f06a9 0x12d47304e6f9bf6 0x10f439a4e618aa6 0x375c4774e798876))) (q (q (w 0x2ea1f7c17507de 0x2f6c24281751a26 0xb8414a80bf0946 0x1b9448786c30e26) (w 0x9dc48083ef1226 0x15b46f240bb8dc6 0x10640b485ad0aee 0xbc414a80bf0946)) (q (w 0x37a413b80bb11a2 0xfbe0b485b28177 0xdfc73040bb8176 0x25c11c4d138702) (w 0x54408c8045087e 0x5a468985ab1bc2 0x23441788295017e 0x13cc00180bb1baa)))) (q (q (q (w 0x226c6f48df904ee 0x31a205dc8b71bc6 0x16c43a489070fb6 0x62c2ba816908b2) (w 0xa541498913017e 0x243c6f282ff0dca 0x2ec2a085390a7e 0x9dc2798df91bd2)) (q (w 0x2ee6f1889b116e 0x8e61c183810ddd 0x107425086ad0e1d 0xf7a21fc6c30832) (w 0xbdc56c46ef80d6 0x9dc18f82b295b3 0x375e069837a9bab 0x27da6f1c2f30525))) (q (q (w 0x3646eb4df98916 0x398607082b29baf 0x391a73dc07311f1 0x1b646954e478e7a) (w 0x244c1bf8a8f11f6 0x29d447b4e7d9892 0x120c26b8e7d1d03 0x3a0e0b089049cfb)) (q (w 0x14f46f28e7d1c39 0x33644684e7d8a8a 0x1cd2742c317067a 0xb847428159088e) (w 0x2ec47980030e22 0x10947264e878de2 0x206c03781650112 0x5842cc844908a6))))))) (q (q (q (q (q (q (w 0x1874743874111a2 0x38453a88f71c42 0x12d46fb89130aa6 0x23bc70e84ed1576) (w 0x23cc1c0837f1cfa 0x379436185170176 0xf7a710c5450a7a 0x3e426380630876)) (q (w 0x3e4077837a9cfb 0x2f41df837a9d0f 0x3a260018e870996 0x2f3c2ee818f1a79) (w 0x8e434b85c90dd2 0x21141c083e906fe 0x37fc1c1837d11fe 0x234211cc8b704ee))) (q (q (w 0x1d2c18b83e99c1e 0x23cc2a98e070e72 0x16ec37182770176 0x8e447d865b0da6) (w 0x1b944898dff120e 0x23ba69ec8b71bd2 0xdfc69e84b50016 0x37a437289130702)) (q (w 0x34f6710890f116e 0x23cc18b833d07d1 0x34f474043e98176 0x381e07a81189a7b) (w 0x381c017806306f5 0x56c26b8c7b1662 0xdfc25a859511de 0x2ec47980030702)))) (q (q (q (w 0x28441bd4e0f81b6 0x120c63d89af1d0e 0x31ee70785530006 0x1b8c18e82af0275) (w 0x1c0c742835706ba 0x206c4688c8105f2 0x37dc0ad816502ce 0x2ec4798abb1226)) (q (w 0x4ee45b838106fe 0x1ac1bd84870efd 0x4ec0a88119008a 0x31ec4778df701c2) (w 0x383c2a980db0006 0x145c69e889b09da 0x23aa022ce21121e 0xe0428b8045092a))) (q (q (w 0x13b4502404586fa 0x1252502c0451037 0x377c4794c7b8a4e 0x13b44e34d3d8176) (w 0x36c02282a30d6a 0xe0c2e4818b0d96 0x23ac50288f706fa 0x3a22502c90f1a7a)) (q (w 0x128c25283a10d42 0x23aa69ec483008a 0x23cc4878ddf09da 0x29a41bd4e0f8176) (w 0x34f406c80d31d0e 0x377c47584831c1e 0x29a605d88f3121e 0x23ec1cf823911ed))))) (q (q (q (q (w 0x29a434c86d90942 0x377c47580450906 0x23cc4878a051136 0x4ea11cce0f0176) (w 0x154c1f481530a5e 0x244c6fb84b501c2 0x8e44778de90dca 0xdfc4878a051136)) (q (w 0x2ec47980030702 0x59c0a9413b916e 0x154c70f88d1067a 0x37dc25a891301c2) (w 0xe041bf8de91576 0x4ec37d88b70006 0x310a11cc0bb11e6 0x36c6f5823d1562))) (q (q (w 0x11409d89011092 0x56405d88f31c26 0x18fc71140038006 0x2ac40f987170c3a) (w 0x154c001834b0686 0x2404424837f096a 0x226c36280450702 0x382c09d86f10472)) (q (w 0xc57089128007 0x2942001c0bb11e6 0x2fc56988eb0d86 0x23cc1c082e116d2) (w 0xc477813b0176 0x8e645b8045150a 0x8e438b86c31cdd 0x4ec13b8e3d008a)))) (q (q (q (w 0x310211cce39116e 0x1b1470983e981b6 0x23cc47b82391136 0x23bc09d80450176) (w 0xe7c6dd40038006 0xe53a8002808b 0x2ee244857d0991 0xd5a09dc4890991)) (q (w 0x34c733423985e2 0x2346031811e916f 0x3dc6bf4a0581ee 0x29a636b8b1294a3) (w 0x2a1635c873b0dc1 0x38c2589c3490581 0x21f4621c1a70372 0x12e448980e113d6))) (q (q (w 0xc1c0837f1576 0x227269eca7511ee 0x129c08e86a100e6 0x3ec5eb89f71bae) (w 0x23bc24184d70006 0xcdc15f4d7f9a7a 0x126405f8e5a9b77 0xc07d837d0702)) (q (w 0x23bc6bf84e111d6 0x1cc4db4d3d9a7a 0x375e35a82c29aff 0x29d447b8dff1c39) (w 0x150c320870e9bbf 0x2ab41a084431bca 0x2404424873f186e 0x1a7c35680030dba)))))) (q (q (q (q (q (w 0x16a261bc4c10912 0x1a7c356870f083a 0x23ec0dc8a809bd3 0x1d4c483887d151e) (w 0x23dc001837f1bd2 0x23cc6ef890f14ea 0x26a46f24de99a7a 0xc07d8de91bd7)) (q (w 0x30dc48984c10912 0x34f44798ddf121e 0x23cc2a18dea986f 0x3ec6ef890f1a7a) (w 0x2e2a6f4c4890006 0x1874604870f0b3a 0xdf442485c510fa 0x34f447980030706))) (q (q (w 0x377c4878a7511ee 0x30dc263869f0d5a 0xc07d848b1bd2 0x1b7469e88f313fe) (w 0x1b0c250459d8006 0x339c4db4a758a82 0x23bc7058d3d11e6 0x34f447984f30b3a)) (q (w 0x30de0dc82c48b3b 0x339e06d86cb0545 0x47269ec1690235 0x363a6efc02f006e) (w 0x363e36e80490096 0x31a26f4c39f0b39 0x310a6f4cde90df6 0x3872621c00306fe)))) (q (q (q (w 0x1b745964de99bd2 0x37ae13a8294965b 0x5a42d583d7023d 0x344c2a084ed0b3a) (w 0xafa689cde9121e 0xe7c47b887d1886 0xc1a4859d0006 0x160c1cc8de491ef)) (q (w 0x1b7424184c90afa 0x23dc4898abb11de 0x1674001838106fe 0x23de2768d1311e6) (w 0x240a621c0db1959 0x212400188f70742 0x145c38b48f78b3a 0x344e36482a2995b))) (q (q (w 0xf6408b4de58506 0x384a1ecc59d0236 0x344151459d91ee 0x47a6f4c6c90336) (w 0x37fe2798df780e6 0x4721ecc16907b1 0xf644794e0b9cf6 0xe046178de10b3a)) (q (w 0xf6647b88eb06fa 0x68a2cec0f3022d 0x66c6f2420d841a 0x30be4cd82b491ef) (w 0x64009801d0ff9 0x35c3fe4de19242 0xf246994de581a2 0xf2636c84c70992))))) (q (q (q (q (w 0xad418c80a5155d 0xa7a557c2b11a8e 0x2c0a699c19b050a 0x94c5124e0f875e) (w 0x384e36d82c0944b 0xeaa70ec4770971 0xfca1d5c037093e 0x336a20ac41509f6)) (q (w 0xc9451e4cdb8db2 0x88c0d64e1f8646 0x1df2710c5dd0bc2 0x1dfa711c0c5019a) (w 0x2a0a3bfc48701aa 0x4b2541c53b0912 0x118c00c42dd85ba 0xd046b74e3188b2))) (q (q (w 0x84c16c81f29adf 0x348a71cc7130e1e 0xafa691c9690026 0x23d414a4e3d81e6) (w 0x116363804491eb 0x2a6216ec2dd02a1 0xbf43814e5b8dca 0x39be27681209ccf)) (q (w 0x1bc08b4e7b80e6 0x9ec0138d589d03 0x124c14a829904ee 0x3a1629f8a029ab3) (w 0x1c1271fce3f0f51 0x111c3344e8783fe 0x3a1c149423d847a 0x10c25c444785fa)))) (q (q (q (w 0xeda743c0e5056a 0x156c5494e89885a 0x56c08c4a93863e 0x934037880e9d17) (w 0x3a3e1d684ba9d1b 0x353a748c20503ad 0x2fc4d04d4f8666 0x3a5607d84ca9d27)) (q (w 0x177a74bc6051069 0x3a6e42e8e998c92 0x301274ec5171549 0x290274fc6cb01ba) (w 0xd041604a418212 0x5e41518af90392 0x72636b828310c6 0x3182693c4d31a4d))) (q (q (w 0x181442c88690c3e 0x3a6a750c8350bfe 0x21cc0c0817d0bee 0x3a8e08382c49d37) (w 0x3a960db80f70589 0x72406880d70fce 0x21bc36282830dae 0x18144348e9b1d42)) (q (w 0x35c60341c9906a 0x34406b87e69d37 0x3aa630f8c1a9d4f 0x12da755c4ed135d) (w 0x1fea756c7390aa6 0x5cc05047fb8f9a 0x280425b4eaf88e2 0x3ac635a82a29403)))))))) (q (q (q (q (q (q (q (w 0x3ace0bf817d0569 0x20d40398a7d0569 0x72441e817f02fa 0x150c321871094fb) (w 0x29f62798a7c9d6b 0xde41b98811065d 0xc2c431817902ce 0x120c26986449d6f)) (q (w 0x5fc0be8aa69d73 0x2a9c75b8840954f 0xd7275bc1c9107a 0x21040b086738ce6) (w 0x1c3c170830b0a2e 0x5ec2e3861d141a 0x3a5c43486c50302 0x21cc3788a7d10aa))) (q (q (w 0x3a9c7284ebb9d6e 0x9340eb880f0366 0x5841ae82411d1a 0x218c0bc82e11562) (w 0x3a5c4348a7d10aa 0x5fc0be82b501c2 0x20d475d88590336 0x2132746c1c9107a)) (q (w 0x2fc06d85171342 0x214474687810e26 0x20d418b86c5186a 0x374c75b88730de2) (w 0x3aec42c81c9107a 0xdc46998a24986b 0x216461a88410616 0x374c18b88351d76)))) (q (q (q (w 0x20f4362886302f2 0x1e446124c358392 0x26840b080e90b32 0x2134294849708f2) (w 0x2400280bf01b6 0x29f442a8861108a 0x20f4759873d10d2 0x30d43a088410392)) (q (w 0x187417087168013 0x19f41ae85171d1b 0x93422981630b32 0x3840048e509d2f) (w 0x3a5c40788351d66 0x1cf443481c9107a 0x30d437887411082 0x263628a7d10aa))) (q (q (w 0x5f43aa8e9910d1 0x2a9c420480f8302 0x57c56d480f901e 0x29f63da848090d3) (w 0x2174553c5f71069 0x20f40048873101e 0x355a004cc350392 0x154c5a541c98d7e)) (q (w 0x5fc23b8696901f 0x156c3924c358302 0x149c4d04e998dca 0x3ace26c84c89d4f) (w 0x3ade27080f513ed 0x3aee0ba80db1cf5 0x39fa3dcc4870f71 0xc0c6994e7f82ce))))) (q (q (q (q (w 0x17fc41a4d338d92 0x2bc41988b769d7b 0x1a5a5bbcda3175e 0x1f2c3d586e708f2) (w 0x12b4598884d076a 0x2184422800502fe 0x17241c68c610c56 0x10d4004886f02f6)) (q (w 0x21640c085e10bbe 0x5f4553885d1d7a 0x1b9c3fc8658800b 0x218442281db0dca) (w 0x21bc630861f0c56 0x17842ef84350012 0x217475e88590302 0x2e72004c17d154e))) (q (q (w 0x30d423a884d09da 0x1442880090d2e 0x3af442c85c9071a 0x160c0817b02fe) (w 0x45a004c3371521 0x19d20c0c0f700c2 0x13cc51441db8c8e 0x196617882928bc3)) (q (w 0x145c56847f99082 0x5ec0658296908b 0x2166002883902fe 0x217621382150c85) (w 0x45a430c4f31665 0x149462e4a2980e6 0x5ec0bf8296954f 0x2f7a599c0051072)))) (q (q (q (w 0x49c05e4c358cbe 0x28943f3828d090e 0x45c1b7806900c2 0x20d40b3886302f2) (w 0x2ccc05f829305c2 0x2164426817b02fe 0x2d22146c0051072 0x1cc08c4b4984aa)) (q (w 0x38414687f898bb 0x5f46e982b5062e 0x1441c817b02fe 0x15046ba8bda851b) (w 0x20e25edc6c309d2 0xdaa630c00505e2 0x16542ad887302ce 0x318442081390266))) (q (q (w 0x3a84437886302f2 0x5ec0bf8293052e 0xa3441e80051072 0xa3621d85b282f3) (w 0x210400c81751af6 0x1f9c53a82f10842 0x36406986ad0de6 0xb845ed8dc70e26)) (q (w 0x1b0c002883910c6 0x2154149854109d2 0x21bc0bd817f02f2 0x20e442c884d1d42) (w 0x1d5c3fc4179800a 0x3a84437817b02fe 0xdae0bc80051072 0x5ec00286591071)))))) (q (q (q (q (q (w 0x156c2ca465982fe 0x4e409988730fcf 0x3a8443788410e82 0x215459982930cb2) (w 0x5ec0bf817906d6 0x16ca002c0051072 0x2aea0bcc46b09ca 0x5ee664842d0d1a)) (q (w 0xdae36b83371b11 0x37e232cc0690241 0xad441e47f981de 0x5fc0be80e101f6) (w 0x26b20bec00510a2 0x13844fb417f8906 0x20f618b8c209073 0x1600284e110a1))) (q (q (w 0x2fc002817d1c59 0x16da002c8351666 0x107c1d5417d8706 0xeae35c8d168707) (w 0x392a2dbc6bd1a21 0x1d0471d48358906 0x213606d8de49083 0x112428c6cd1509)) (q (w 0x13b445b404589a6 0xfa636583e890ab 0x370a3fcc4e10ff1 0x106c21f48598d8e) (w 0x1d1e3668746887f 0x2902431c6c11a05 0x183420a486f8dba 0x21ce27288f0882b)))) (q (q (q (w 0x1ee245bc6f1168d 0x14c465147b98036 0x29063788c4691e3 0x29621cdc4e10735) (w 0x1cfc6064a598e82 0x2cce06d8c0a950b 0x30525a3c60d1855 0x1a6460f4bdb8daa)) (q (w 0x2dde3a58b769817 0x1d2606c6cb1ced 0x1b1468240758192 0x307e36b8dbe982b) (w 0x2902615c2871bd1 0x10345614a418e76 0x262629889889587 0x32d25acc0af16b1))) (q (q (w 0x14941f94c47832e 0x64414b4c618a32 0x33260028da49947 0x339a681c73f1559) (w 0x1a9c3548b9d0b9e 0x173e27780db0dc2 0x177a64ac6d71929 0x2af610e821b157a)) (q (w 0x16a266ac95119a9 0x2602682c46b09ca 0x344645888cd17e6 0x345e00a800f01bd) (w 0x35d63d587e90ac9 0x34926d1c6210b89 0xf3c2524d2581ba 0x5621e7cd250952))))) (q (q (q (q (w 0x9fc15a4159825a 0x2b8c24a4d2581c6 0x9467b4ae38a62 0x1424b84950e06) (w 0x362e06b8d8a99ef 0x369607780d10235 0x36c3658da919cd 0x13a40ba81209b53)) (q (w 0x370e0af85989b7f 0x3aaa6e3c52f1549 0x12a26e9ce9f0d6a 0xfdc20183850a9a) (w 0x37a630f8ca89bcb 0x75a6fcc6630e71 0x2adc5c34e3b8366 0x3ac40e4ab78c3e))) (q (q (w 0x59c73d4e4b81e2 0x74e0e98e2a9cef 0x1845128e3b03e5 0xa1c6748de5080a) (w 0xc2c18181870d6a 0x1b2c14e82a30612 0x74c2768dd301b6 0x2d4a0e9c0db09da)) (q (w 0x2d4e36985eb0c2e 0x64009801d003d 0xa342d64dd39056 0x379639d8aac851b) (w 0x38ee10c82230cf5 0x2d8a750c68d1b6d 0x7ec5a34b63867a 0x3a275ec6750cf6)))) (q (q (q (w 0x3a615982b1007e 0x12e023804b098d 0x171c20986231479 0x2d5a75fc0050b92) (w 0x1c92760c6d9077a 0x1c9a761c6eb0abe 0x1f441db4ec5932e 0x315662a85aa9d8f)) (q (w 0x142af85611479 0x3b2e39f8c949d93 0x3b362cb840d0b29 0x2ffa5b6c00516d9) (w 0x143b64bff800a 0x36002800c8edb 0x1df23b8c0050ee1 0x143b9477d800a))) (q (q (w 0x1de600287788ee7 0x1eba3d6c0050f59 0x143d447af800a 0x1dde00287768f53) (w 0x77a3d2c0050f49 0x1467e41df800a 0x28f60028a3c99fb 0x1f22661c0051985)) (q (w 0x1431847c9800a 0x31ce0028c728c63 0x387a557c005155d 0x146ac4e1f800a) (w 0x23d600288f49ab3 0x38fa711c0051c45 0x188433e4005800a 0x3b3e07084b69c7f))))))) (q (q (q (q (q (q (w 0x3b463bc87a1035d 0x652769c7790f59 0x92451e4ed58f2a 0x3b3476ccc8d1daf) (w 0x1b40eb4edb8b2e 0x3b7e71183f29dbb 0x3b863d4879f0359 0x1caa6f2c6cd1bc9)) (q (w 0x18408f4ee38ab6 0x4c00c881c9dcb 0xfca773c943003a 0x58468d4ee98efa) (w 0x1b7408084c89dd7 0x30d46c44eed8916 0x1b9c3158a3c986b 0x3bbe38187050dd2))) (q (q (w 0x1ad435380fb0585 0x2cb607d8b2c9de3 0xa4c14a8023131d 0x1b9414a88b29de7) (w 0x19d277ac7030d1e 0x3bde3278725085e 0xc42510c7711441 0x2a7a77cc1e103d6)) (q (w 0x15543eb4a9f89c2 0x6c45644efb8ab2 0x2c52564c2bf1786 0x2ed277ec5350196) (w 0xd0439c4eff81ae 0x30de36d8c369e03 0x364781c4ed0945 0xac1ef4f058742)))) (q (q (q (w 0x24ca783c3a10946 0x3842a98573130e 0x17aa784c14f02aa 0x17dc4464f0b8372) (w 0x3c3e19e89749e1b 0x1c42788c2671119 0x3c4e30a861b0d82 0x145c293871512e1)) (q (w 0x156c4c24f158c2a 0x3c5e18b833d12ea 0x185430d86c30e21 0x3c6e35a8b9c9e33) (w 0x36c66982a119a2 0x7344464cd18d96 0x1f5c3e683b69e3b 0x154c2ad8d1e9e3f))) (q (q (w 0xfec2798ee7130e 0x223268fc4050802 0x3c8606b829d0332 0x185430d86c50e21) (w 0x283e507888c9e47 0x2fc06d8b411241 0x1a5c2da8a0e9e4b 0x3c3c0f881ed0dca)) (q (w 0xa8413a829d08ee 0x24cc786895d1e4a 0xd9c791897109c2 0x13b44904a0f86be) (w 0x73c5914a0f941e 0x3c9414e81a51a3e 0x1a6436586c91242 0x79c2708933141e))))) (q (q (q (q (w 0x3c8c4b883651e42 0x692507c36706be 0x3c9414e8121039e 0x3c8c4b88f2103ce) (w 0xd941af8a0f06ce 0xa8405b87be834b 0x1b247928cd30236 0x3c8c4b88f21034a)) (q (w 0xd941af8a0f06ce 0x47c030888c834b 0x36943df80f91647 0x3c8450781a519f2) (w 0xd94202840107f6 0x267446341a586be 0x47c0578120941f 0x7560ea888c9a3f))) (q (q (w 0x47c68f80f10f7d 0x1efa0eac36503aa 0xaca790c0ed01ee 0xd945c580e1062e) (w 0x694455827703aa 0x3b9a0eac335118e 0x13a44b889331e2e 0x10041fd8f1909ae)) (q (w 0xecc76f4365880a 0xe3c7878b0314fe 0x3c4c24a898319aa 0x182c78b89a112e2) (w 0x3c5423b83171202 0x10141fd84011dce 0xd961b2892109e6 0xfec1b284e119f1)))) (q (q (q (w 0xd7c1b384050802 0x6944558f0d12ba 0x19246b441a583aa 0xd7e294859883ab) (w 0xfec2008ee702be 0x1efa1b2c921080a 0x335668f811f01f2 0x15842078c8b08a9)) (q (w 0x280433d8ec30ab6 0x24043058649178a 0x340668085e29917 0x1efa6b4c6271479) (w 0x36cc1614edf81a6 0x3646df4db38582 0x1d347194dbf80d6 0x187c33e84531286))) (q (q (w 0x39ec4904f0d8c2e 0x2482787c0bf0196 0x3c3c5b44f138a82 0x231c17083691e1f) (w 0x362434c86d70e22 0x69444686150e82 0x25c278ac61b0c2e 0x374c1208f151e1a)) (q (w 0xfec202840104ce 0x694446826912d2 0x1d346c88ee69e1b 0x10041338dd30482) (w 0x25a430f83fb080a 0xd9278ac88d04d2 0xfec77381d308a6 0x1cd42bc84050802)))))) (q (q (q (q (q (w 0x10041338dd31e2a 0x9a44b483fb080a 0x22ac30b81a5111a 0x1d0479143659e1a) (w 0x3c560f6897116be 0xd9678688ab06ca 0x2234786c5ff12a1 0x114c33d436586ca)) (q (w 0x16ca78bc7571dce 0x5d427983730e1a 0x19ec22484531286 0x3c6606c81208e1b) (w 0x47c5b480f3118d 0x13cc4308073017e 0x22ac33d84531286 0x1c44170836916be))) (q (q (w 0x7b430d82410e1a 0x99c6e981a50c2a 0x19241fd84050802 0x2234134896912e2) (w 0x90478b836512ea 0x101420082671ba6 0xd944ba864907f6 0x25c4446826912d2)) (q (w 0x2f1430f8f0c834b 0x1c3606d886086d3 0x25d26e9cebb03a5 0x9a44b4836506d2) (w 0x6960d28241111a 0x79c2fb85f104e1 0x6944ae8f1103da 0x9c63be8ec6834b)))) (q (q (q (w 0x17ac16483ad1609 0x2d7c79143658db6 0x296a1b4c97103da 0x12da52dc7bf1e42) (w 0x1b4c6c44b0581c6 0x34406b87be9b13 0x15402881589d77 0x13c0ac4ec7802a)) (q (w 0x4b2786c01500a6 0x5c408f4f1181a2 0x1b142a487169e2f 0x186c4b883690eae) (w 0xfee30a840507f6 0x9ba5bac05316e9 0x7b40f385f10bee 0x34c08e4f27834a))) (q (q (w 0x3ec08f4f2981de 0x1540288ac09e57 0xdc05883869e5b 0x36a61418da8806f) (w 0x185430d86c30e1d 0x3cc657e82b09e5f 0xc7c4ba86d30e71 0x3cce30b861b062e)) (q (w 0x132279ac2f11155 0x1b6c7854f379502 0x3b7a785c6190c2e 0x3cc4db4edf81b2) (w 0x3cee03984f31e73 0x8046a58d471479 0x1a3c34586eb081e 0x264c5e2867b19ca))))) (q (q (q (q (w 0x904480860b0c92 0x238418f8f2712ba 0x5744154f3d834a 0xd6c79e896904d6) (w 0x2384120831f1bfa 0x12cc6454f3d834a 0x264c395868b0bba 0x20ac13589690c92)) (q (w 0x9ae793895d0482 0x3c9c4ae82411915 0x15942c78eee9917 0x1a5c1d785030faa) (w 0x1dcc23f84b9096e 0x16d448082b50356 0x1e943f481df0f52 0xabc5574f3f8c16))) (q (q (w 0x63c0c88f3f01ca 0xd7414982950632 0x904480860b06aa 0x3c9c4ae82771a8e) (w 0x238417881a511c2 0x3bc3df4aaf834a 0x35044ba4f3f81f2 0x1ad47594d41863e)) (q (w 0xc7c71e88c69d67 0x3d0618b81a511c2 0x25d47a1c5790e71 0x185c30d83171e82) (w 0x3d0417883549e83 0x3d060d288e10482 0x3ac7a2c1990f7d 0x186c18b8d409e8f)))) (q (q (q (w 0x8042e34d418c2e 0x1b544ba4f4983fa 0x19f26a0cd41063e 0x89c51e4f4b8b1a) (w 0x3d3e08382be9e9b 0x7c40f38313053d 0xecc0728b6e9ea3 0xc5c0b0835a96df)) (q (w 0x3d4e0d288e10482 0xa7c170816106b9 0x24cc4638aaf1156 0x1a6435486d50dae) (w 0x17fc4a88f530e62 0x1c6c12086170c36 0x694470888d03a2 0x69457288e0955f))) (q (q (w 0x3d4e0b088e095cb 0x145c3548af50b29 0x1b141708717053e 0x1dac48288ab06ba) (w 0x3d4c57283170c0e 0x2abc343826f03a2 0x185c30d81e70b16 0x2384120861503da)) (q (w 0x1e5c3d441d1834a 0x147c37f4aaf8326 0x1eac6588ae58dce 0x352c22a87e10f86) (w 0x171433e80270816 0x904480860b0b8e 0x187c793895d0b6a 0x25c404985ff12a2)))))))))) (q (q (q (q (q (w 0x1cfc4b4827304de 0x6940f681e70d0e 0x38ca343c1d11286 0xd523e1c617062e) (w 0x23843e1824105f2 0x7444a18687034a 0x1a647a088aa95eb 0xd5417087111e46)) (q (w 0x1f0c12086150c36 0x250c34381a511c2 0x74657a897103a2 0x231a343c6071119) (w 0x2bd618b831f1e9e 0x25d26a5c0f5098d 0xa7a719c1d11e7a 0x2232793c6990d52))) (q (q (w 0xa0c79a4e339c66 0xd5475181a511c2 0x694470824115ea 0x231c36e81d112ea) (w 0x9ac4994af59c66 0x9cc049826f15ea 0x25d40d281e703da 0x1814446426b83a2)) (q (w 0x322c6ae88c69c67 0x9ac0498317063e 0x79c719896904e6 0x25d40d288e103da) (w 0x24e57a893303a2 0x69602481cb0389 0x28f2049cf1d0125 0x1b9438041cb8c9a)))) (q (q (q (w 0x9ae10f8a3c83a3 0x2db2139c31f0e55 0x62c14c4af58a36 0x1efc02d8cd49917) (w 0x33560b88da51b16 0x20aa6aec55b0b25 0x1c2c4e34ea380da 0x28f2385c29d0d6a)) (q (w 0x2e324e3c6230c42 0x1b5c5804b8d871a 0xdda580c6170c36 0x62c2e84f1d866a) (w 0x3cf601a81a29e6b 0x371a7a0c2e10529 0x194c3924dc785c2 0x13442d54f538aba))) (q (q (w 0x331c3bc4f558ae6 0x1fce3bb87f29eaf 0x1ec2620c6c31881 0x18144b44f598ee2) (w 0x3d7618d8ce49eb7 0x12d259dc4d91675 0x3d0a750c42d1d42 0x13ec37f4f438692)) (q (w 0xbac3804f5f8dce 0x17dc4ae42eb8dd2 0xeb47854f618c92 0x1cfc3e14f0b92ba) (w 0x3cbe2a08f2e9ec7 0xa5428b82e10e29 0x3d843954f65892e 0x3d9e0fc8a3c9ec3))))) (q (q (q (q (w 0x1b5c30b861b1e85 0xbdc12583549e87 0x3dae0fd86749ed3 0x2b52580c7411601) (w 0x25d436b86170c36 0x3db61228ec895ab 0xfea7b7c31f06ad 0x14b42cc43fb96be)) (q (w 0xc5c1ab4f71889a 0x3dd618a836e9ee7 0x189437f840d0ce9 0x3dde29a86fe881b) (w 0x41c5ca4f798c3e 0xc6c3d64f7b8dba 0x3aec08d4f7d8642 0x5a47bfc4f3140a))) (q (q (w 0x2de44c94f8181e6 0x3e160ae83569f07 0x1d5c1b44f879056 0x2684789436992e2) (w 0xb8409981370e2e 0x185430d835b06aa 0x4b40418f089e27 0x13a40688ebb1242)) (q (w 0x10140f889b71ca2 0x3012784c06d02d2 0xacc75d87bf04ea 0x3c2407080eb01e2) (w 0x3c4c126888d1056 0xda447089710d8a 0x1c6c0f681f1069a 0x23847c088c7063e)))) (q (q (w 0xb847c34c0586d2 0x1d4c3448f2308e2 0x185430b8c0512d2 0x3e04463831f0126) (w 0x30161b488e112e2 0x3cb40688a9f0121 0x2b040a984c7025a 0x100407a81690ae6)) (w 0x7b40f8834d080a 0x301449984dd06d2 0x96c71b1f02 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,32040223829836485148057604),(3,9003042531802678108308),(4,77380661380287484403196064),(5,17114521813),(6,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(20,62871669684270893737582734),(22,972868239959949445),(27,7342691439533838475398),(34,125908847091925),(37,999917878961578119),(58,3394583748518380445701),(73,1925297),(76,119859452272786),(92,75566940623001154357485715),(93,1108005919353659542),(103,8302034753247350358097),(116,10256777048639016419346),(145,9002997515050206584980),(148,8302034753247350751377),(150,1058469619637936252),(157,9076798003793396162710),(172,67103426624814250410000526),(188,9445818456959310536864),(189,4685909891720273322016),(190,222108194734179),(191,9002984003701568602245),(192,824251651279978631),(201,1315079681447600132),(202,1315106069726666756),(209,810742502202318980),(210,1035925232752582793),(214,1324087980348203014),(215,1324114368627269638),(221,855784546259615879),(225,105014636109975),(226,1035923583082487942),(227,1035927981531652230),(228,140754200223925),(229,18777597050402363529304283675741339692),(232,69827377856572),(233,1008923427472842921),(234,4686036006804967432240),(237,131399223705680),(239,1806001728584532012),(257,5172593872878760172897590335242388),(261,76171329511625752231428244),(262,810740302977540228),(272,30239925592079),(274,990910679573176468),(281,609140252437304072374580330644),(282,9113515823514512384134),(284,35738289086496),(286,131957436235919),(287,9445786914167115235473),(305,8633945523490613641361),(309,2150158270771006118244577152696359),(312,30830486412040401280090116),(313,572017632124346423),(320,14905230450026009223186),(326,9445746396616225054880),(334,103366241058964),(339,77380587377131808972079252),(351,104465886920854),(355,1107989974220185750),(366,67103426629303556386209934),(373,68726724976693),(405,14757962747159199006766),(407,1053948428495978658),(408,9408893426020367302818),(416,9408893424920318804130),(431,53332018855968),(434,4827785482278566801817606686490711),(437,1148557009173881015),(445,80273342496835),(449,125359158239381),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,42041825443638678169279933591151755396),(456,414377900129812485),(458,1459212463857246212),(459,1459221259950268420),(461,1053968221987332231),(462,972890232742617221),(469,1148557009912430780),(472,463924642990972935),(474,1468220762757849094),(475,1468229558850871302),(482,118761685901447),(484,69823657410009289765077124),(485,1035945575865442438),(487,604181237950603219490953248902),(492,67),(497,1031445275444158612),(500,120960709206197),(501,1513271053555212304),(503,1153045214430691536),(505,15053020595190753755202),(507,923326993851793540),(509,8670924583879512014972),(510,932334193106534532),(513,986377388634980484),(515,119860593524899),(518,563017031214809165),(522,15053034108739421585474),(530,66800826099900788803485832),(543,9445872495206566863053),(544,9076770979996205965462),(547,563000534513369133),(576,14757800630218742456338),(583,981902380739747986),(593,990910679573102740),(597,633901773527669425848832401556),(609,69521167678161807717236870),(611,999917878962077846),(614,140202229817479),(648,35738289045521),(649,9445872513900143747292),(677,138553499295956),(680,9335151485721131761812),(691,311992929939422362203222278210),(718,100616052572296),(723,140752589668572),(731,1121517267924459668),(732,15436906723),(735,4501496501875354517541),(741,108309143920676),(743,9445854496201219940520),(752,1153054010859290784),(754,62126769553425),(791,13429734148748914294828),(792,307042983687456031321362907180),(793,13429788191944442740780),(801,1080994217999302828),(802,1031443076219551892),(811,13503521126143398363182),(812,972870438983204997),(820,1080995317645164718),(821,1144045712428351662),(825,34156176231221088620085280),(835,2040043),(887,972891882010476677),(901,636377652720728892674422374548),(902,1013427026294808736),(906,1153060608667254972),(908,9408812373322977894598),(919,633902378359595187678180262094),(922,1153061708313116862),(923,131401304367238),(931,9408965514402811355326),(950,1751936540138848260),(951,53332018872340),(952,1769950938648330244),(953,1787965337157812228),(954,1153027620096827559),(955,1751958533056086060),(956,1823994134176776196),(957,3318039),(958,1842008532686258180),(959,959366236768223379),(960,1031427680908943508),(961,3350797),(963,9445881521099398504670),(965,3252503),(967,139104663568468),(968,3350807),(969,3350811),(971,3252517),(973,3350821),(975,3252519),(977,3350823),(978,1769972931565568044),(979,14352044320389790793794),(980,1783483730447679532),(981,14499618272979467206722),(982,1819512527466643500),(983,1842030525603495980),(985,3350833),(986,14794766178158820032578),(988,972894629648466067),(990,3350847),(991,129202415255684),(993,1153061708111814719),(994,3252549),(995,3318085),(996,3099395315889445421062),(998,3252551),(999,3318087),(1001,14942340130748496445506),(1002,14757962780698666025018),(1003,14610298737421724516418),(1004,15053110685878018850874),(1005,69218973125734253294755900),(1006,3187039),(1009,3318097),(1010,9445881516150522241214),(1011,572010485164728352),(1013,80273342496875),(1014,92368775725188),(1016,1026900988382969956),(1017,1643872141999194156),(1018,33853944789819434383802372),(1020,15503909011),(1021,3006791),(1022,954843394345042004),(1023,15053047628335000698926),(1024,864771401797632064),(1025,1134987379439861884),(1026,1143994578694602878),(1027,1080944183911415920),(1028,963850593599782998),(1029,819735405523927094),(1030,1035908187637710950),(1031,1004372544080191591),(1032,1153060604975915181),(1037,125908847075509),(1038,1008886589873487968),(1050,1121518367436087446),(1052,127008023134358),(1054,9445881522749001416767),(1056,1148557008569901229),(1058,121501739794485),(1059,810728206269186100),(1061,8634116662475879710870),(1062,99515802632276),(1064,140204713124056),(1066,15369674899),(1068,1031448024491663570),(1070,131957302001805),(1072,123706400833684),(1073,9445872508951535780027),(1076,62128917299217),(1079,968374537145360519),(1081,9335065928322052685958),(1087,37783101318059662709923844),(1102,69521204589670400959856808),(1115,1148555906575147156),(1116,864791743903596608),(1128,118757994446983),(1129,604183958513249628683049336892),(1142,567041827846159105529970335794),(1144,68726255427661),(1146,2150098844208105591415719610859524),(1147,1031424932129874068),(1148,73752887527039391577047177),(1150,1117012568181407864),(1153,887309742778802308),(1154,35737685065760),(1156,5111776360371108724404891375943828),(1158,1116972980930379896),(1160,9408893443614701092999),(1162,55313890842610679604355166),(1206,77380587633871627382128813),(1217,463924093772251215),(1218,69827377741886),(1219,51682885672982),(1220,68725181653069),(1221,69825297276990),(1222,77077323026176458423279776),(1223,30225580658762184805892100),(1224,113260906021007),(1225,572024230469492798),(1226,1153061708313116883),(1227,67624126308374),(1228,1013432525396541492),(1229,51682885394454),(1230,34088551882774),(1231,9445881522748330311893),(1232,50583374045204),(1233,9408839395470833500310),(1234,140202229817554),(1235,10134519894),(1236,123709488226454),(1237,1112492474335928453),(1238,9002984002601855647877),(1239,972894631594729605),(1240,495452590168531014),(1241,134702322122872),(1242,1134995625105686592),(1243,123709554868360),(1244,118760209039496),(1245,60480052568134),(1246,14563606612),(1247,14563606624),(1248,7969804170247952400436),(1249,119309091897396),(1250,9408979022452780179644),(1251,2292182188181463838263381710028846),(1252,51682885673030),(1253,1116981226327769152),(1254,12950091770787864870978),(1255,119311307178080),(1256,119308286689364),(1257,9445881522748867182780),(1258,1148557007965921461),(1259,77077323035185857238147232),(1260,1148541614803321025),(1261,98967388880948),(1262,12080578612),(1263,9408979012007419617453),(1264,14563410004),(1265,65288635762665729982890036),(1266,14563410006),(1267,972859992011702336),(1268,106115690905654),(1269,140200014823574),(1270,140200014921878),(1271,12885721152),(1272,119309897203776),(1273,968378385771675798),(1274,12885737536),(1275,1040450275608510614),(1276,69827377872990),(1277,30240126828564),(1278,1139547611433017560),(1279,135255031472338),(1280,572017632124526614),(1281,9003002018649834406093),(1282,118759538032775),(1283,119309897302080),(1284,139652540383328),(1285,69827377872958),(1286,9445881522748867313852),(1287,1058445972151377942),(1288,999917878961684615),(1289,119309226115126),(1290,572024229194113079),(1291,572025878461554743),(1292,15033368672),(1293,1148541614467235975),(1294,9408979022453115945148),(1295,9334908288592877338778),(1296,2435213424755130548228),(1297,1112523260997050516),(1298,8633945523490613698722),(1299,9445818439364976648352),(1300,92919471194260),(1301,117109263867956),(1302,92368976642100),(1303,819737051435286580),(1304,1116974629257904180),(1305,9445872508951536042172),(1306,139104663273524),(1307,1143996227424780340),(1308,1080945831702069300),(1309,572019281995890736),(1310,262470492037476332793191841836),(1311,77078356138432821710004386),(1312,9408979025203169960124),(1313,1153058410180837559),(1314,1098995419684708499),(1315,9445818439365111021737),(1316,968383332164452484),(1317,9445872513898734330044),(1318,1107986125593690175),(1319,140754602696880),(1320,9076770962401871954055),(1321,1148522370866495638),(1322,855784545856962695),(1323,106115154387079),(1324,631425893227580086235621040293),(1325,9076856534643418120324),(1326,5192923329947815094563755007525026),(1327,572019281996005438),(1328,1098981675453816980),(1329,1842001935952134150),(1330,1053947328648847525),(1331,14563606614),(1332,1148555359906676919),(1333,855784546259771542),(1334,130299711848496),(1335,810736450055700532),(1336,963858837386477632),(1337,9076770979995400429718),(1338,9335065929974743187652),(1339,123706333732928),(1340,1013428677844189334),(1341,15101255815),(1342,2150158273189152981948456065581074),(1343,69825498669118),(1344,116010759012502),(1345,1139534415481462938),(1346,631425893449098665299034153170),(1347,77380587521269540660576461),(1348,1148518522240155798),(1349,1148554810553467073),(1350,1153061707440652496),(1351,572019281996062790),(1352,9445818439365110866080),(1353,4685909891719199383574),(1354,1098981675319574661),(1355,1143997327339405366),(1356,68727664812085),(1357,563012082607030332),(1358,74357940935342691024781490),(1360,118757994446993),(1361,121504424476732),(1362,69827377725500),(1363,508960089911697440),(1364,9371954918370892693659),(1365,45633759518740),(1366,9445881522749001547998),(1367,32038674276312695781498884),(1368,9335106447525834768546),(1369,32989040255012),(1370,11990861078954968186946),(1371,563012082606768164),(1372,1121496924677243028),(1373,572010484829143110),(1374,463901001477644326),(1375,34088551882790),(1376,628940642424331266672850813070),(1377,55531042119757),(1378,77077654900917355112841366),(1379,138001528119390),(1380,631420149206578397316054794390),(1381,69827377856604),(1382,571992890495377446),(1383,572008834085085206),(1384,50583239802933),(1385,53332018872373),(1386,140753260437630),(1387,1148555905367113890),(1388,563017031214440493),(1389,508960090515308561),(1390,414377898519330836),(1391,103912238432348),(1392,69825498636355),(1393,563017029335531597),(1394,68726725238869),(1395,633901773896676373164203933900),(1396,1098981675453816996),(1397,67623992074260),(1398,563009333223923732),(1399,67627213692996),(1400,8633945525140149616802),(1401,68725651431484),(1402,21104030009139818081447655068085469228),(1403,53332018757652),(1404,1098977826827509908),(1405,1080995317645164735),(1406,69825297104947),(1407,53332622876704),(1408,1148557008972554423),(1409,572010484829167686),(1410,423386199232012307),(1411,869299194305052817),(1412,34156250018197383458308128),(1413,9445881522749001547966),(1414,9002984002601855197205),(1415,1157564209166614592),(1416,563017031214735452),(1417,1148553157192073382),(1418,563000534983155732),(1419,1107989974219931699),(1420,9003002017000365522965),(1421,1144031964371361887),(1422,75566940623001156706558099),(1423,53332153114644),(1424,53332153114677),(1425,1058464670426513543),(1426,118757323317384),(1427,14496743569),(1428,68725181423666),(1429,81919790981202),(1430,999917878962200759),(1431,563017031214342189),(1432,118211795779765),(1433,66498890031610684440100996),(1434,1153061708514205865),(1435,67626274054214),(1436,1040454671507185760),(1437,1013430876867526816),(1438,135252682399922),(1439,69827377668156),(1440,68725315903508),(1441,68725315903541),(1442,563003286044188704),(1443,307042076661112988414421516332),(1444,7674633757517434462344),(1445,572024230469492830),(1446,68725181661204),(1447,5030607103040759261315188863074440),(1448,1153058410315129045),(1449,631419243840446821342454792354),(1450,74357239914028594649227462),(1451,9076811514592278274246),(1452,9076770979995400183955),(1453,972895730301067411),(1454,9408965501208202059959),(1455,869298644079460476),(1456,1098981675319574549),(1457,9445881521099733999809),(1458,60480052568102),(1459,9003038032051945513128),(1460,32989040254996),(1461,99515734925349),(1462,314470321470415540720478142508),(1463,463918594066268167),(1464,9002983985007522218117),(1465,69521019978091384634785926),(1466,118758464290951),(1467,77077913385024565716205728),(1468,67627347927110),(1469,9445746396616225038496),(1470,9445872500154570481824),(1471,77380144839928223479644320),(1472,9445746394417134698656),(1473,14429905059),(1474,77380144799408473029337248),(1475,563017031214735420),(1476,9076870067985174544455),(1477,118757994446981),(1478,972894627433259077),(1479,76473450475217251263070368),(1480,9445786914167584997521),(1481,1148524020133937318),(1482,9076811516241478590614),(1483,9445872513900143747260),(1484,8855473099851636269140),(1485,81922005573714),(1486,972894631594852533),(1487,636364051456599911014700556424),(1488,124806717800596),(1489,136901949841586),(1490,8302021240249378193558),(1491,9408852906269715513494),(1492,633898146528692003997742284960),(1493,9445881518350417797303),(1494,1040432131183132807),(1495,9445818439364506919072),(1496,1135012671898640556),(1497,68726725189692),(1498,1031423832416747653),(1499,9445881521099733713007),(1500,1108016912255041711),(1501,631425893781167077472576381090),(1502,1040435979809628310),(1503,9408852906269715611798),(1504,100615380787239),(1505,77077654900915705845399702),(1506,572019282331623472),(1507,9408965512753543241791),(1508,999899734335553686),(1509,9445602261084432236694),(1510,103912372674645),(1511,56631627399206),(1512,626471412470813050467133530206),(1513,1148524020133961878),(1514,633902378211985178799935684770),(1515,972895731106373767),(1516,77379886544978794094362786),(1517,633902378470248625024578281678),(1518,633902378396380561943999946914),(1519,9335106449725394895010),(1520,68725181661237),(1521,138551150149807),(1522,9002984002601855647813),(1523,73752444949314401467441285),(1524,106115154362518),(1525,631423777865834847792350462114),(1526,77380661402821421431185430),(1527,262473514794756239832709087236),(1528,9002984002597694365765),(1529,17114259637),(1530,9261364533069014925476),(1531,77380587570812985120686244),(1532,633902378211967181993612247202),(1533,46734747664437),(1534,117109263868038),(1535,2048766033420227578026672261546020),(1536,8855473082259450224692),(1537,508942496181780497),(1539,9334876759545986842757),(1540,63777589254200074196631684),(1541,77380587620352029118341288),(1542,1157564206750924981),(1543,100616589467780),(1544,824257697989820468),(1545,9445602261084499468448),(1546,5192923331761462141452026243301538),(1547,5192923326925279062997258722361504),(1548,1747442840008957956),(1549,563009333827960868),(1550,1080994217999302821),(1551,633902377769191259588846256290),(1552,9445881522749001416894),(1553,869298093987987519),(1554,123314603042287727034376258),(1555,9261373529272213880982),(1556,7584178224),(1557,125906229469331),(1558,34088551628819),(1559,423386197419933718),(1560,69825498669088),(1561,572010485097603104),(1562,5172640920948884651417298712109218),(1563,1040432131183288470),(1564,4501496501875354673202),(1565,7674777876553801015436),(1566,140204712845505),(1567,35737349496864),(1568,1139531666433941652),(1569,1139527816666603701),(1570,7969930302377627287687),(1571,9334921796642577686697),(1572,1148536666665402575),(1573,1139529467276443853),(1574,981897982156210240),(1575,69822679752751),(1576,7674638256168252833925),(1577,9408979023552426025150),(1578,557140121031340012155456602132),(1579,130299712094288),(1580,9445881489759759892640),(1581,869298094457880736),(1582,972870438983221396),(1583,7584178256),(1584,123314344747336099095494722),(1585,508966137896763471),(1586,122060287959175),(1587,563012082607079492),(1588,138553766846531),(1589,16912310332),(1590,572025879736918076),(1591,4612194980717128228900),(1592,1010196855527141268650463993922),(1593,38085074315869460290191404),(1594,9003002018649834405909),(1595,8389484636),(1596,1108004270019068039),(1597,563003285440184388),(1598,972895730905170070),(1599,68725651284027),(1600,8389361723),(1601,9408965508355497582782),(1602,69827176046639),(1603,6174711875),(1604,9408924951217557602464),(1605,90713736257556),(1606,277330608654923736974124138512),(1607,127008492937429),(1608,1108007568553975958),(1609,9408979023553701462238),(1610,1153061709319749815),(1611,7181475876),(1612,1139542110049312935),(1613,77077913330981370322133154),(1614,30239858483222),(1615,549495786166698034),(1616,563000535318634528),(1617,454892702778163205),(1618,56631425687559),(1619,3800484178484821090336),(1620,59380540940324),(1621,463924644199129120),(1622,9335178535360133562461),(1623,1153061709319692471),(1624,1459212464192790532),(1625,59380540940356),(1626,1139516820879220900),(1627,9482446177196128600118),(1628,8523702366),(1629,69825297129531),(1630,8117382613242311696448),(1631,1157565308946219072),(1632,1157494381789184064),(1633,3431436709216217350150),(1634,454917444675936324),(1635,56631627014151),(1636,30225949706249592599789572),(1637,572025876515348512),(1638,37782953708079925550268453),(1639,563009333827764284),(1640,972894630118334624),(1641,118757994430599),(1642,8670942610373454766225),(1643,123314455468331288261861442),(1644,53330676531260),(1645,127008023158934),(1646,9076766462650871070886),(1647,972895727079120967),(1648,5435913577717680563731221784428548),(1649,7181475908),(1650,69826370846779),(1651,117110136520868),(1652,623995532539951399431013286036),(1653,1148557009375109293),(1654,9408979022454189686972),(1655,9408979020803512697013),(1656,9076653868811560337447),(1657,70730204196258027511496836),(1658,2271899778577775274351287710793772),(1659,1393962650317358500624415881583126218140696582),(1660,981902380337037398),(1661,1153027620096893104),(1662,21103644601263457654040081686669410348),(1663,77077913385045457242562722),(1664,67103352950408152362049574),(1665,9408979023553500029150),(1666,9445818456959444811989),(1667,68727664771137),(1668,68727664812097),(1669,122408425186410819356295234),(1670,119688342092277903713206338),(1671,1004420928631717972),(1672,1134976383651856436),(1673,1031423832416878740),(1674,1004420928095387712),(1675,116560313360519),(1676,436895898266763281),(1677,68725987065888),(1678,8892384591956164354210),(1679,118757994422408),(1680,134153036538019),(1681,1080983771162443888),(1682,47832447107091),(1683,118211795656837),(1684,68726725247067),(1685,1108004270019068111),(1686,7969930297429825085575),(1687,572025879736934462),(1688,999917878961954951),(1689,1031430430090764457),(1690,9445881522748665798861),(1691,7674638264415596716172),(1692,9445881521099734130863),(1693,311992929939422362203423604802),(1694,123709554868372),(1695,140203907358889),(1696,1058464114294644791),(1697,1468220762757849127),(1698,9482761497347282698409),(1699,463906499438460975),(1700,463901001544548359),(1701,122060287959238),(1702,7674638256168252850309),(1703,9076667379610442653865),(1704,16174809152),(1705,5172623582532897679568312717508646),(1706,563017030878896181),(1707,140754200461527),(1708,230282539526695494737429979142),(1709,53332622876737),(1710,572010485164728400),(1711,9445746397715736682656),(1712,1153045214162182304),(1713,572025879736934494),(1714,5192928283521803777459651633201326),(1715,9187451443338951557268),(1716,20771479616327491572077834781940203566),(1717,7969808683744795738244),(1718,118759403815045),(1719,633902378470239620021729198242),(1720,11275526276),(1721,76473782561672966145056988),(1722,311992929976338370547801489474),(1723,139104932864183),(1724,9335065929974743072916),(1725,9335065933273747882177),(1726,4612194980715181908021),(1727,123709555024022),(1728,4612194980716792520757),(1729,9076798002144061571255),(1730,77078356106882334879662240),(1731,131404995559591),(1732,9408979019154983493822),(1733,972877036052947077),(1734,1139547611432943809),(1735,972895729294057607),(1736,508966138030718993),(1737,950348591616041092),(1738,508960090381090833),(1739,136905774923902),(1740,972869889227391121),(1741,118757994332295),(1742,14496702599),(1743,92369111269508),(1744,562985691240636436),(1745,508962289807368260),(1746,972895729160028307),(1747,631423777164660390964994629766),(1748,8412674664949647474820),(1749,959370086871089300),(1750,103912372674652),(1751,9076770979996407218326),(1752,1080995317645303982),(1753,74357424264358147099312296),(1754,97314363261036),(1755,572024230469419087),(1756,1008927827197329615),(1757,1148524020133838998),(1758,1148557009912316094),(1759,123709353894021),(1760,70729281746455554384216209),(1761,53332488618001),(1762,1035925232349929606),(1763,103912372674657),(1764,508967236401635345),(1765,563003285842878496),(1766,9445818456959444779168),(1767,9445818456959444770976),(1768,52232909922324),(1769,117110941851817),(1770,571992890495377430),(1771,1108001519562055830),(1772,8302034753247350358161),(1773,9003002018649834406021),(1774,69827377668161),(1775,118760477474949),(1776,981901280825409620),(1777,562985691106394148),(1778,1148557009912447198),(1779,549493036112338997),(1780,563012082741321764),(1781,98410317651988),(1782,69827377725505),(1783,572010484829167681),(1784,35738154827793),(1785,9445881516150320775343),(1786,77380661294717441678770326),(1787,118758598508694),(1788,77078245480481981489201327),(1789,5704802357),(1790,571992890830938160),(1791,123706400833686),(1792,9445818456959444811991),(1793,47834460618805),(1794,87970863448199),(1795,972895727750643848),(1796,1153045214564941984),(1797,73752887684667028473561236),(1798,1013430876733325493),(1799,4685936918815998386255),(1800,68723168157716),(1801,1040435979809603750),(1802,118760209039508),(1803,35737685082132),(1804,35737819324436),(1805,999917878962151559),(1806,47834460635158),(1807,2576128490155799620174094440783916),(1808,10847149439983603335174),(1809,15089819494550180372486),(1810,1148550411231887568),(1811,46733606690866),(1812,46733606707253),(1813,118760209023112),(1814,118758598426772),(1815,118760209195156),(1816,1053966022494265479),(1817,1974507),(1818,1153061708312993982),(1819,1153061708514320574),(1820,5192923331761572821935160869372066),(1821,62127776063527),(1822,12752183462),(1823,508962288599408688),(1824,68723033915412),(1825,8892344075504718643360),(1826,9335065929974743187604),(1827,1148557009711145135),(1828,140750441922748),(1829,123155436830816),(1830,118757323341969),(1831,9408839372927153651854),(1832,92918800089233),(1833,9002984002601856114836),(1834,14462751783887676211216),(1835,562985691710398496),(1836,131398552535110),(1837,69827377766453),(1838,1153027618216861745),(1839,8302034751044568457297),(1840,83017289097266),(1841,9076798002144061571207),(1842,1080994217999245484),(1843,563017029805056045),(1844,1121518367436087431),(1845,8302025743848535875744),(1846,9445746396616225063119),(1847,117108726988936),(1848,4686035998007800373303),(1849,81917643235378),(1850,139102651064525),(1851,117110941753492),(1852,1153061706366836926),(1853,117109331067028),(1854,7969961827575153590407),(1855,8633945524590058242210),(1856,87970997764241),(1857,53330676457520),(1858,9003024536647971258573),(1859,391858251249369095),(1860,1468229559052197894),(1861,972859992817336353),(1862,9335178535359059173437),(1863,109407715909654),(1864,6973648475517619568776),(1865,81919790997589),(1866,9076770979996205891767),(1867,76473782561602588071436305),(1868,572025879535558743),(1869,1139511323186765957),(1870,121504558719036),(1871,959366238378991749),(1872,4685981953163004616783),(1873,129203958784016),(1874,1107986125593845895),(1875,563003285574426644),(1876,563012082607030308),(1877,117112082702469),(1878,631424986976139899957829845014),(1879,8892344050210917433480),(1880,1098994319703179412),(1881,9076811516241478312086),(1882,42540427933790804778689814218281549996),(1883,15503909074),(1884,125908511531156),(1885,129204764188806),(1886,2515298598550835422096582739853378),(1887,18777495625973433720823837405930176548),(1888,1040455223679320279),(1889,69826371084375),(1890,572017629976780822),(1891,8191336262859966857351),(1892,2576128491667288936085707345477676),(1893,1148557008301703351),(1894,53332622811168),(1895,83019436843090),(1896,30830043577577798159613956),(1897,262463237744553761983627837444),(1898,1747451633954234372),(1899,17614096554156082120668583234478915601),(1900,152464114477142015958780054190553332850734),(1901,1248986026960085592082140470194289306891567136),(1902,792726454291169425),(1903,129206911672454),(1904,32038674285319895036256262),(1905,572017632325853246),(1906,972870438983221383),(1907,1008926177124515936),(1908,262470492037476332790507159556),(1909,68725987065921),(1910,999917878961954963),(1911,2535563674273558801107693089439788),(1912,118211661512887),(1913,247607957346947703477347958790),(1914,9371756706103030153236),(1915,572024230469533775),(1916,105565801316527),(1917,119687567288493311217205314),(1918,68725181481013),(1919,125906229543045),(1920,5172633493308538258687149508755618),(1921,120960574849172),(1922,14765695109),(1923,8117540287063663362181),(1925,1058446529088241735),(1926,8191336257911895941255),(1927,8670730910945472077877),(1928,981886985496125589),(1930,1148547110549233788),(1931,972883632451625096),(1932,972894628238917765),(1933,972894630655205555),(1934,1153027619761291424),(1935,262474119257666047147430658054),(1936,129204898422916),(1938,1058445428234625111),(1939,135802303979684),(1940,972895731307405448),(1941,972895729294246024),(1943,1153060608600187093),(1944,572008833883758630),(1945,8671010168207565119543),(1946,9003074083391570214949),(1947,74357129233564150579642518),(1948,123709555138696),(1949,15100993705),(1950,810742502202318997),(1951,129207045906564),(1952,103907406004244),(1953,140203504967863),(1954,8670784959095850025094),(1955,8670784959095850066054),(1956,55531914371117),(1957,4169450602750804729904),(1958,2251609936497372893390938420232236),(1959,118210252169382),(1960,76171329705281085964173476),(1961,572024229798355023),(1962,8302025743299115614368),(1963,122407539720160235898421252),(1964,1373634171439726596),(1965,15771967600),(1966,69826370871355),(1967,68726725271643),(1968,8670730892807087308862),(1969,1148557008972816447),(1970,633901773379451379886420541460),(1971,2150158270771006118243477641109550),(1972,563012080190865453),(1973,508967236401504301),(1974,172882219891447854267581133031406009983020),(1975,571992890830938144),(1976,62128917159968),(1977,105007723020320),(1978,623980117481228580915017777312),(1979,68727664902229),(1980,563017031214735445),(1981,1013431976379195575),(1982,14905541226988472623148),(1983,8670983125177109577878),(1984,129207717257397),(1985,4685981961960171290686),(1986,35738289143825),(1987,1058425081631850556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264475d8e510389 0xafc0ab86db1e1a 0x10040f881ed058e 0x38721b4c0f3080a) (w 0x11dc5714991998e 0x45c0308090953f 0x3c4420081ed1ca2 0xd342028ac102a6)) (q (w 0x75a048c1ed03e2 0x1efc0d380690332 0x38407580f1056e 0x24c0b4888d0122) (w 0x285c2a9831f0e36 0x4b44708f81118e 0x30160ba8f7e9583 0x25a45c38eff12a1))) (q (q (w 0x30143af82e11e42 0x24c19a837706de 0x301614181750dca 0x189c70f8ec91b6d) (w 0x1c0c38085230c4a 0xdbc3af82e112d2 0xc5c191832506ee 0x1b9404989010c16)) (q (w 0x13cc08d4db782ea 0x3c2679281751dff 0x182c75f8b6b170d 0x11ac3444f0d9202) (w 0x3c344b4875f1e23 0x9f41118bb512a2 0xadc3df82750d26 0x38407580f10566)))) (q (q (q (w 0x10dc2af8f251e12 0x185c6db89850e4e 0x231c37280930c2a 0x4b60968ac1180a) (w 0x47c5c5804b0f7d 0x36942b980f5180b 0x5d4096893309ba 0xc44656412d9582)) (q (w 0x186c0f380bf1342 0x2bf2560c61503e2 0xc5c0c783551eda 0x1b042998a5b12a2) (w 0x268414c82790d32 0x24841788e271582 0x46c3df80bf01a6 0x240430584f31716))) (q (q (w 0x2b0609688ab11c2 0x185c656c7531e21 0x36de4b880930c2a 0x3cc56084f31645) (w 0x250c6db896912e2 0x2c8e27989429583 0x2fc1268ea30231 0xacc0708b691bfa)) (q (w 0x3a8e1788277063e 0x36dc4b481691646 0x22344a1812d1156 0x23840b48ac1118e) (w 0x2cc4ff4ac19286 0x2e2c08d8d8f0f7e 0x1b7426e8169023e 0x137475140b381f6))))) (q (q (q (q (w 0x22340b4812d1156 0x2ce05988c711c2 0x24cc0598cad12d1 0x185430b89711582) (w 0x2482059c9430126 0x2b063df80d31dfa 0x47c5c5811b00c2 0x3cc0b4888d1646)) (q (w 0x2cc45588e105e6 0xd5a656c943025a 0x231c18f8b69026a 0x2cc1798aa5195a) (w 0x250c09688ab11c2 0x5d40498f1c8167 0x11dc7b24cad8eae 0x22aa6c7c2770c2a))) (q (q (w 0x27fa6dbc12d16d2 0xb8438886990d3e 0x32c6c789331b6e 0x3cbc4908cad118e) (w 0x22ac30a861b0eae 0x2dd45604cad825a 0x2b0615f8b8b0236 0xdbc17084f301e6)) (q (w 0x25c40ba8093066a 0x2dd609688ab195a 0x48407580690f7d 0x13cc4468e1519a6) (w 0x22ac0ba8b69017e 0xbfc5ba88c7025a 0x4b44558cad12e2 0x6b2059c9430166)))) (q (q (q (w 0x69c2f1412d8f46 0x20ac2f289688f47 0x3d8c546846d08d6 0x22325bac8e10e7e) (w 0x25c4792816910c2 0x25d44a184f316ea 0x1d345274b758166 0x250c0498b75195b)) (q (w 0x363a5bac0b312ea 0x1cfc79789210196 0x7dc72f867c9b1f 0x2e1a6dbc1ff088e) (w 0x36dc77987a90dd2 0x397e14989010c16 0x25c4751c2f31df9 0x22ac47088c71b1e))) (q (q (w 0x2cc4ba8b751e86 0x1dcc72f4f099286 0x2afc1598219007e 0x8c0b4890106aa) (w 0xbcc5b482770526 0x1a9c5f28d7c9cbf 0xc7439c80050d32 0x36dc72f83170632)) (q (w 0x2fc30586170c36 0x2da4149802302d2 0x363c4b8857905e6 0x1f0c7c34be584ee) (w 0x25a43a4868908e2 0x3c2449080c117ca 0x363c4b882f316d2 0x185c4708f43118e)))))) (q (q (q (q (q (w 0x25d44a180930c2a 0x2c8c5ba88ab0166 0x25d44a18093195a 0x122c60244718166) (w 0x137407a8169134a 0x25d423889330ae2 0x308a059c9430166 0x2cc04989851b8e)) (q (w 0x3a5c0b2882a88e3 0x25c418b83690d8a 0x2cc30d8d6314be 0x3cc61b895d1eb6) (w 0x10042c585890506 0x25d42ad84ad080a 0x20aa1b4c88d0166 0x10d4766835b1dae))) (q (q (w 0x88c55d815b02ca 0x262c3958a7f0122 0x2b3c18f80e11e62 0xd3c65d8369118e) (w 0x162c2c489010c16 0x156c25684050802 0x24644680b312ea 0x156c238815b1689)) (q (w 0x74c49083fb0166 0x7b4446809111c2 0x24605989750b16 0x2d2c1b4c68b0bbd) (w 0x69c4ae83fb8c92 0x2cc2ad8e3d0bee 0x297c7858aba8803 0x156c20083171316)))) (q (q (q (w 0x11c67ad84018166 0x1dc4177818d0525 0x176c0d7879d0f4a 0x262c3958abb0446) (w 0x2b3418f80e301ca 0x24043058277159e 0x1626059855b1976 0x22342c48471118d)) (q (w 0x11c604888ab12ea 0x13b47828f211581 0x2a9428b85271242 0xddc170875512e2) (w 0x1626059809306de 0x25a23e1c75512e1 0x59c19a84010b12 0xdbc1708f0e8803))) (q (q (w 0xc5c7b045898126 0x59c7ad89750b12 0x25d42ad8401118e 0x223404888ab0166) (w 0x2ca048c47111c2 0x2fc70b44019d06 0x3a5c4158e5108e3 0x250e28d8a3c8b13)) (q (w 0x16224bacbf30121 0x3cc4f682750d42 0x25d4455888d0c36 0x2b5439e896911c2) (w 0x351404880b30e36 0x1c6c56a8687111a 0x1626059858b0122 0x2c045f981671ee9))))) (q (q (q (q (w 0x7c40f38589066e 0x2d4a2c4c0910126 0x79c0d382af1d1e 0x79e30c81f110ce) (w 0x28f230cc1610165 0x165c2ca844b0a3a 0x2cc7b889010c16 0x15642aa8a3c90cf)) (q (w 0x86c125831910ce 0x2404305835d06ae 0x2cc2c488c71ee2 0x39447a3829c90cf) (w 0x112405080831d76 0xb8438b85170b32 0x594036861910ce 0x1b1474b888d1056))) (q (q (w 0x22ac04986150c36 0x3d147a848678166 0x1a6435480eb01e2 0xc5c41587311ca2) (w 0x186c1ae8357049a 0x25c479280910c2e 0x223430c82f911c2 0x25a443389710ed6)) (q (w 0x1a1c47088ab0b16 0x21fa433ce330166 0x1c1425b86e70ab2 0xb8407089690e06) (w 0x293c1b78a290e96 0x1254049833d02ce 0x74c490852708ee 0x940598f150b16)))) (q (q (q (w 0x11dc29389a1092a 0x3c9444681d31242 0x162c45588671e2a 0x1dca433c0910166) (w 0x3494617897581ca 0x2b5629780b29583 0x2b542c98c710e05 0x349461780e50efa)) (q (w 0x2b5605989010c16 0x1de44a8818f0f59 0x257423f83b30bfe 0xabc0f384b70976) (w 0x223404889010c16 0x9dc14a82930046 0x79e4338589118e 0x2b043d4824b0801))) (q (q (w 0x182c18c831d03ce 0xa5414980231202 0x219c2c488c704ee 0x22347ad80b319b2) (w 0x293a0f3c86705e2 0x24c56a89710e82 0x69c03981d68803 0x238404880930802)) (q (w 0x8c0c5888d03ce 0x231c13b82950526 0x293a200c8670b12 0xbfc2004ac18126) (w 0x1d2c3a0896912e2 0x2440f388e11582 0x327c0ca41e790ce 0x1de43cb87d508fe))))))) (q (q (q (q (q (q (w 0x182c3d687a903be 0x164433e44019202 0x2b0612581ff06ba 0x100456ac1ab16dd) (w 0x1cd44ae876b0df6 0xc5c18c831d1e66 0x24438d858b0c2e 0xa5401185550aa6)) (q (w 0x9dc14989691582 0x1a1c43381e711c2 0x33640598589118e 0x652200c0b311c2) (w 0x1ea429587971dde 0x2cc480860b147a 0x111c2c7835c8c17 0x1cf44b8860b03ee))) (q (q (w 0xc5c18c831d0e6a 0x2cc2a982770c2e 0x38c7ac82508b1f 0x8640fb816301ca) (w 0xd541ab8abf0566 0x8c200866d0b1e 0x24448082950526 0x219c2c488c704ee)) (q (w 0x23840f385550ab2 0x219c47082f10166 0x6543cd841484a3 0x24045c387010e06) (w 0x87c11385de8803 0x1a2c374860b0b1f 0x25a42aa85590802 0x1cd43a089710e96)))) (q (q (q (w 0x154c39c86d312ba 0xa4c01186170c36 0x59c1b782e1052a 0x24419e809303ce) (w 0x231c13b80b304a2 0x111a343c8670b12 0x1e6e0ff81f71e96 0x1ba415881a90c15)) (q (w 0x8c3cd84010d0e 0x25c44ae82950526 0x1d0436982e112d2 0x1cd439c836f0e96) (w 0x1554128833d02ce 0x9dc0f385530ab2 0x2442c488c710ce 0x2cc04986170c36))) (q (q (w 0x79e30c83568123 0x1b7407d82c7062e 0x33c2128c0911266 0x138408e42c784ea) (w 0x1efc05f80690803 0x9d414581b7052a 0x3ec44682c3057e 0x22ac04889330dba)) (q (w 0x472128c31704a2 0x944470458981b2 0x1e32128c8e103ce 0x8c305c0e9001a) (w 0x2afc149803f014a 0x186613b8b69133a 0x2444998d4103cd 0x79e4708251118e))))) (q (q (q (q (w 0x1f0a128c15f0165 0x25a449086890a4e 0x145c224845307d2 0x185c12885950b2e) (w 0x94605980930c2a 0x94441584e119a9 0x79c128c0911266 0x1654294892087d3)) (q (w 0x4740ad84d70c2b 0x1a414a80bf022e 0xb0c0db827514b6 0x2cc07d86dd057e) (w 0x22340488933062e 0x38b230bc3e91156 0x1a1e05f861b89c2 0x1efc0d3806903ad))) (q (q (w 0x38407c80ef056a 0xa4c0c586870126 0x185c463827716d2 0x22ac44680911266) (w 0xeb45e7461787d2 0x13842ff84cb12a2 0x1e6e0ad8afe8d0f 0x1a1c4ae47c38166)) (q (w 0xafc77881a70372 0x231a343c3350dba 0x24cc48086870c32 0xfa445586170122) (w 0x283a0f3c1e7111a 0x24cc0f380e101f6 0xfa445586170122 0xfa60c581d683cf)))) (q (q (q (w 0x2cc06d81610c29 0x66479f861a8c2b 0x2444998615053a 0x22ac44681e705c2) (w 0x185e30287688c2b 0x238430a82f103cd 0x37da128c2510c2b 0x24cc3e1861989c2)) (q (w 0x26e2343c88d0122 0x1a1c49084d700e6 0x185444680911266 0xc5c3e1836e8d0f) (w 0x79c17080930566 0x231c13b80e10c2a 0x244499868701f6 0x26b2049c2511156))) (q (q (w 0x3b7c17f89710d86 0x24c490848309ae 0x1a1c07c80ef0f7e 0x24cc0f382511156) (w 0x1a5456940938122 0x138462e41e79c4e 0x13841df83de84a3 0x3aec24d8061071a)) (q (w 0x186c0488933017e 0x24449985990892 0x14a44708161111a 0x79c45546158166) (w 0x2ce05988e10c2a 0x223404886191265 0x129a059c0b302ce 0x135c2418edf07a2)))))) (q (q (q (q (q (w 0x3b1c4dc834c87a3 0x268c34c83d100c2 0x135c59684c70992 0x223405989210906) (w 0x24cc20281f103da 0x3d404985530122 0x19ea048c0911266 0x3b2a049c437085e)) (q (w 0x4cc1aa40b38af2 0x3943be41ed86b6 0xd3639f8c2083e3 0x12521e8c3b30971) (w 0x2642202c38f198a 0x3a2425a46158766 0x1efe2f888888d0f 0x1f0e28f86e70e05))) (q (q (w 0x165421685190fad 0x11dc2cb84b51d9a 0x219e56185989057 0x1252446c62d0e01) (w 0x22ae63083f3071e 0x236445a80b311d1 0x23861698280918f 0x1c92480cb411125)) (q (w 0x1c02490c7170dc6 0xc2c62d49338dd2 0x257633a896692a3 0x1ce24b4c31f0e4d) (w 0x17b444441db83b6 0x21f466483b312e3 0x102c2cc4991910e 0x1b6c36b8964941f)))) (q (q (q (w 0x2cc4594a5b858a 0x63c14c4ac19146 0x1ef41934b0185de 0x2232591c22707e6) (w 0x1d4c2f0488d85ee 0x2ac64f83b6965b 0xfcc3eb877d0f9a 0x1044fc86e5086a)) (q (w 0xb9e173893296a7 0x2dd6185875706f1 0x5d45ba8cad1301 0x30165f988c897cb) (w 0x2fbc3c8800101cd 0x146420883d918c2 0x308e19b82c28003 0x297a617c6e31695))) (q (q (w 0xdca5e0c3fb1782 0x7ca563c713158e 0xb141968333030a 0x3ba2638c0910586) (w 0x327e06485210a66 0x32b630986110d2d 0x331621684350ce9 0x1ca421a86eb07e5)) (q (w 0x19443954cd58e56 0x3496041805899e3 0xf646a0c0c91441 0x10d43e94d45814a) (w 0x1a3c57e872511c2 0xb3439448e19972 0x1b5c6114d8f8dda 0x36de36b82c89847))))) (q (q (q (q (w 0x2c2c6b783371085 0xd026b7c0910dae 0x38ce04883371086 0x397e298851f0fad) (w 0x1f62741ceaf1029 0x2522168c4ff05a2 0x13fe4a588a313aa 0xb5e15882d70d2d)) (q (w 0xa7265eccbd1151 0x1cf44a24e8f96be 0x13c0e24eaf8e7e 0x1abc32f865b1b6e) (w 0x36de36b87330e6a 0x28cc1708c8b17ed 0x13cc6e64c8b8c6a 0xd246db81569b9b))) (q (q (w 0x325445f4db781e6 0x5a43a98dcc9d77 0x1d4c3aa88d89b9b 0x3aee75d894a9d8f) (w 0xce2e880330419 0x83636b833718a5 0xb02629c7571295 0x2362765c187030a)) (q (w 0x23a276bc7410e7e 0x2b2629ced718a6 0xcdc39940ad81c6 0x39c25c4ed78dae) (w 0x341f9878d0866 0x3341ec84771c46 0x32d4451478d818a 0x3b7e4a488bf11b2)))) (q (q (q (w 0x1e62777c0f71039 0x8d23ccc3970f8e 0x5a477f404f809e 0x22fc3a988c8846b) (w 0x327e0618c9e9dff 0xa9a616c0e31859 0x21d44a588e902ea 0x80c1b94c5398a6)) (q (w 0x22ca784c09102ea 0x2441984c5398a6 0x7ce04881f28663 0x2962197c091065d) (w 0x2444254a598122 0x8ce04882329097 0x2dfa578c09115e1 0x2445d44b7f8122))) (q (q (w 0x29960488a649753 0x2e421a0c0910681 0x2445ec4b918122 0x2f7e0488bde97b3) (w 0x2fe2558c0911561 0x2445624bf98122 0x2f0e0488bc2958b 0x305a009c0910025)) (q (w 0x24452e4c178122 0x98e048826294bb 0x7200cc0910031 0x244488401d8122) (w 0x30560488c149223 0x80a5f5c09117d5 0x24411f42038122 0x34760488d1c847f)))))))) (q (q (q (q (q (q (q (w 0x2dda5ddc0911775 0x24467f4b778122 0x2e3e0488b8e99ff 0x33ca6c2c0911b09) (w 0x24460f4cf38122 0xe6e048839a983f 0x38e26e0c0911b81 0x2445124e398122)) (q (w 0x38c60488e30944b 0x3c0273fc0911cfd 0x24461a4f018122 0x2460488ac8986b) (w 0xfca16bc27d05ad 0xf643be8161141e 0x16744674a0f804a 0x2b260768eee8b3b))) (q (q (w 0x3c2e1ec80a51441 0x2bc2786c0eb1005 0x5d478483770462 0x2ea2784c7350e9a) (w 0x9041b74f0f8ebe 0x3c4e00988469e23 0xafc161804f02ad 0x13e14180f3066a)) (q (w 0x202a78ac31d0f59 0x2dac3824f219726 0x1d2c6024b6b9836 0x1bf461c4f238e6a) (w 0x30e65dc8f008dfb 0xc2c3628d21182d 0x13fe27f88d89e4b 0x190a796c0d11001)))) (q (q (q (w 0x16a4387846b08c6 0x1b1439f86f113be 0x3c045dc8ab09e5f 0x1b5c3788af90542) (w 0x22fc42b894b0506 0x3cc11a4f338d8a 0x16b279fc8cd1292 0xa8c544810b021e)) (q (w 0x277c60f8183030a 0x43e14186c50e7e 0x13cc7a1c06f136d 0x7400c880c9e8b) (w 0x37344bd4f478026 0x217c64d895e9b9b 0x64a7a5c8c311ba 0x187c637870503fa))) (q (q (w 0x3d6632f8af09ea3 0x384a7adcaf106e5 0x9a478e4f618692 0xdcc1298b5e9e3b) (w 0xdcc1818a249ec7 0x3d9619e874d06ee 0x3db63a6874b1289 0x32406183b30ee5)) (q (w 0x23c424b87d70972 0xa443824f7588ee 0x3e063cb8f509eff 0x3d2c4dd84b31ee9) (w 0x3014791865b0c8e 0xe3c77d87971ea2 0x27a46888c7b0726 0xa3c1ec855308ee))))) (q (q (q (q (w 0x223a32dc5550ab2 0xe3c5bb8efb1f02 0x224c63d81670726 0xa3c1ec8477106e) (w 0x18b437487ae980b 0x2bc43828703042e 0x201c0cc829d05c2 0x59c51480eb01e2)) (q (w 0xe3c1f98d3f10d6 0x3c8e1ec847718f6 0x3c8c6608b3512f1 0x1dcc5b789629e47) (w 0x75c06181a7036a 0x200c0cc8e8f04a6 0x1cc51480eb01e2 0x3bec3cb8f5102ce))) (q (q (w 0x3c8c24a8393071e 0xa3c1ec8477017e 0x301432d85550ab2 0x1d3478441b59342) (w 0x80e41b88850406 0x196e42b8b771289 0x21ac5b7c33d1e11 0x59c7b6865b166a)) (q (w 0x2dae30f8b6a8cb7 0x2f9419e874d1ec5 0x80c32d8b6b1292 0x154c0da8e9302ce) (w 0x196e0658876836b 0x23245f2c2771d0d 0x1cc3b9811701e6 0xe3c06281671df6)))) (q (q (q (w 0x1d2c63d88ad0726 0x2fc1ec84771982 0x3a3e06588ac980b 0x30166028f09966a) (w 0x187c6378f7f1ea1 0x3cc5f288cc9e47 0x388c0b38073022e 0xfcc3cb8f231162)) (q (w 0x12541c9838f1df6 0xf6423b865b180a 0x2fc2aa8559036a 0x3db47844c059342) (w 0x35d42178c629e13 0x2522631c61f1ebe 0xe3c6318f4b90c2 0x196c78483d9092a))) (q (q (w 0x30140b381b508ee 0x2cd445641b5817e 0x6d60da89a0966b 0x238a602c0e50971) (w 0x1e5c7918c639aa2 0x3a9c1c9838f1df6 0x239c1ec847718f6 0x5a4430887a9aa3)) (q (w 0x3d4606588989e13 0x268446c80bf1e11 0x6d60da8d511e13 0x25ea6a8cbe51c45) (w 0x1e5c7918f638c0a 0x3a9c1c9838f1df6 0x22541ec847718f6 0x9a45d78bd898f7)))))) (q (q (q (q (q (w 0x2fc4304ea78ebe 0x252c4d088951e47 0x2604474816718f6 0x2cac10141b5836a) (w 0x80e23b888502ea 0xcc263dcf5906e1 0x3d661bb83790612 0x974578833106e5)) (q (w 0x2fba7accf5904a6 0x1c127bfc37d154e 0x21fe012887f0266 0x17ec4bd4f819efe) (w 0x3e260d88af09f0f 0x3e2e00e80191e25 0xdcc1bc825d0661 0x2ddc7c0888e9f1b))) (q (q (w 0x80c2ac855502ce 0x125401288370aa6 0x125c32d8477092e 0x6d423b88951126) (w 0x3c403488068407 0xdb411b8a2903ae 0x1abc19887330e72 0xa8c1848af10d52)) (q (w 0x66c3648781144a 0x254c4358c2b1a66 0x344c42d4c2b8aa6 0x255a689c1870306) (w 0x3e0623b849510fe 0x1aa4357861d03b5 0x2e8415185d106c6 0x3e040cd86c90f02)))) (q (q (q (w 0x3dfc0ad85911eb2 0x155424a838d004a 0x344c2a984770ab2 0x1d345b741db817e) (w 0x12541c688d286c7 0x1b243c08ba105c2 0x76c49e89490336 0x2fc689836308ee)) (q (w 0x34fc61541db8aa6 0x29ba0edc0bf03b6 0x34fc74743638196 0x2dbe0da820303b6) (w 0x3dfc065887f1161 0x15642aa8495004a 0x6d410181db08ee 0x2184451487f96de))) (q (q (w 0x21fc1b180cb16df 0x80c05f81b503b6 0xd8e7c3895883b7 0x289419cc33906ed) (w 0x21fe699878115e2 0x59c43f80cb1165 0x2fc36f858b0ec2 0xd8c336887512b2)) (q (w 0xd8e0ed81b50406 0x1d865d082e111a5 0x252c43fc17510c1 0x80c05f81db06c6) (w 0x5c0c28f2083b7 0x80e00d81870022 0xa720edc1db1341 0x27ba1b1c6c90ec2))))) (q (q (q (q (w 0xd8a0dac1b503b6 0xd2404841db8336 0x1cca1b1c0f30123 0x3cc1a489ed0d5e) (w 0x369c0ab47618dae 0x3cc1a489ed1ca2 0x15920c0c6d70302 0x2892469c3e107ca)) (q (w 0xa741508a59050a 0x2966362830b1a42 0x293c7c683051449 0x1d0441d81671857) (w 0x4c00e87ec9a27 0xdda6d3ce311a7f 0x1d046154e8f944a 0x3c8641d8a6f1857))) (q (q (w 0x125c05f82a70cb5 0x1d0423b883702ce 0x3e067498a588cb7 0x344c7c3c0cb1341) (w 0x196e0da865b1f02 0xa1c07881991009 0x3a4c1508a29053a 0x59c44a86c50616)) (q (w 0x16745f287729f03 0x12541c780731df6 0x33405f83d908ee 0x17fc4ac459d818a) (w 0x59c44a859d1f1b 0x16764d08f811166 0x314e05f80cb18a5 0x297469986f51d69)))) (q (q (q (w 0x289c1298811144a 0x2046362830b16ea 0xde41b9832d1449 0x2f7c5128c12944f) (w 0x125a513ca27060a 0x11dc32d859d18a6 0x3654660459d836a 0x2dd669c8bf88cb7)) (q (w 0x2ac4609c34b1be5 0x2dd435482a118a7 0x34ce36286f119d6 0x196c6998d9511c5) (w 0x1bec0ad81651032 0x75a32dc8e91086 0xd2c75682311932 0xa741518ab10d52))) (q (q (w 0x3c440080690332 0x196c51480e101d6 0x23a437888430d8a 0x21ec23b80bf1ea2) (w 0xd2c0f9465b9342 0x6d42a9865a9933 0x391c5fc41b58b3a 0x1aa40cb84230c86)) (q (w 0xa8414e8a0d0e26 0x196e36286f10f02 0x3c404782dd02ad 0x16740da8f0885bb) (w 0x167634c8a22836b 0x3272511c4771aa1 0x30b41ad877301ca 0x32843d64c9d863a))))))) (q (q (q (q (q (q (w 0x35461248c8c9a73 0x327469ccc7f1a71 0x3ad644988791c8f 0x2fcc784c0250c0a) (w 0x102c2c88efb0fa6 0x321c4d085550ab2 0x1b7c3b58477092a 0x16627a8c34f0b16)) (q (w 0x6d47a88f8182c2 0x3e3e2e181949ea3 0x3bec14984470f2e 0x1c1438184130d1e) (w 0x3e46449887705e6 0x34e41ae821b06ad 0x23347cac2f31f27 0x34e44584f97912e))) (q (q (w 0x321c7cb8a23193a 0x268423b8495004a 0x6e46a988a69a73 0xd244f582f9034e) (w 0x354e36b88b101e6 0xfcc3e98d3903ce 0x154c20585911df6 0x947c885550ab2)) (q (w 0x11dc24a8c871342 0x3e5e17987049a73 0x265a7ccc897119a 0xd4e54f870506a6) (w 0x3d4469ccd391f01 0x58475a4f51836a 0x15542ac8efb0fa6 0x102c7c04eb5804a)))) (q (q (q (w 0x321c2a987611d6a 0x6d44d08477092a 0x5847234eb59ea2 0x23245b58f7e9ea3) (w 0x9464380bf1e12 0x23344d08477092a 0x30c3be4f9b82c2 0x3dfc2fb89630c2a)) (q (w 0x321c7238f0912f2 0x268423b8495004a 0xfcc3e98f9b02c2 0x321c2aa85591df6) (w 0x2302723ceb5036a 0xd4a784c8cd03b6 0xd4e23b84950826 0xd4c7bfc5ff12ad))) (q (q (w 0x56c51480e11e12 0x391c1c7840b0b32 0x12541c689a1017e 0x2fcc75a8477036a) (w 0x391e347829286a7 0xd4e0da83531a71 0x156477d87d31ea1 0x256269cc0250aaa)) (q (w 0x2fc69c838f03b6 0x11dc24a838d190e 0x3e5a0edc981112a 0x76c4598a2319ae) (w 0x26841a98981119e 0x15546438477092a 0x283a0edc1b50ab2 0x25940618f75198e))))) (q (q (q (q (w 0x23dc0798959186e 0xa0c6888353112a 0x12544d080bf051e 0x15642aa8c8708ee) (w 0x335e0ed82a9036a 0x3e5472881631065 0xd4c4c088b301e6 0x335c7c881db017e)) (q (w 0x125464389a1004a 0x3e5a0edc1b508ee 0x260445987d30826 0x321c66b835303b6) (w 0x11dc2ac8555092a 0x181446441db836a 0x2fc43c8f0916d6 0x11dc24a838d1342))) (q (q (w 0x8d611a888486a7 0x8d466bc15b1451 0x39417c87791f26 0x10cc25c80e1014a) (w 0x11dc24a8025017e 0xbe43e142359342 0xd4c11a8d399aea 0x8d600181db036a)) (q (w 0x224c1a9c16910c1 0x224c1a989489d6b 0x268405f81db046a 0x3c2617c8704846b) (w 0x3d4623b84950826 0x11dc24a838f1efe 0x3dfc7a888929eff 0x21e211ac1b5046a)))) (q (q (q (w 0x230a7bfc8c10bfe 0x10cc21b85dd0bde 0xa4c2e18d751182 0x1c0c3e1868f0d16) (w 0x21e444b8f9905e6 0x8d424a800303b6 0x3bca7c8c477036a 0xbcc22382930b86)) (q (w 0x3145f282771f2e 0x3e5623b8495092e 0x205403684f30231 0xbe43bc8f9302ba) (w 0x38405280e502d2 0x2fc23b84330972 0x3e544518d3910ee 0x9400181db1f22))) (q (q (w 0x8d423b8497092a 0x34e60da8f51036a 0x6ba62ec4f318b9 0x32c4584f518bb2) (w 0x11dc11a84971a72 0x34e65f98894846b 0x3dd44af4f91846a 0x12cc64386050bee)) (q (w 0x2fc5b58f910866 0x18144af4f759342 0x30dc54481a7179e 0xa0c7ba84b901c2) (w 0x8d45b584771f22 0x2dac7b189a1017e 0x3dd67c889a1017e 0x23dc7ba8bf312b1)))))) (q (q (q (q (q (w 0x8d44d080bf1f22 0x3dd42818d069eeb 0x391c3814d07836a 0x3e5c17985c31eeb) (w 0x2a6a7c9c8771f23 0x3e4430288ad05f2 0x17744b84f919f26 0x1a2c6ba8433086e)) (q (w 0xbcc20987030f86 0x321c43b88871f2e 0x11dc24a8d071f22 0x22ca3e1c1b503b6) (w 0x6d468385531aa6 0x6523e1c2350f86 0x1a3c22382930f32 0x3e5c17984130e06))) (q (q (w 0x946838f910f86 0x6d423b89a1092a 0xfd40dc86688f33 0x1f416087491772) (w 0x8441a08c1f1e02 0x440cc803b053a 0x5cc07688b71006 0x1b5c4308a51023a)) (q (w 0x3a4c03984f30506 0x1254449834f071a 0x26040da855308ee 0x8d40ed87991292) (w 0xec56888b08077 0x1ea201dc4770f32 0x62c10b85c70c46 0x9f415082a31562)))) (q (q (q (w 0x185434b877304ea 0x1f636284770b6a 0x24f20edc5f7127d 0x7dc5ff42358bfe) (w 0x9f451e8f4906ba 0x32745078e870d26 0x9443c81610186 0x3bec2aa85591342)) (q (w 0x11dc0da8495071e 0x17dc461479987b2 0x34ca643c3b30f87 0x331c3e14d078e7a) (w 0x30c5078c870972 0x321e23b89a1092a 0xb840c58bff06b9 0x1a4c13e82a10546))) (q (q (w 0x32745078e8704ea 0xec36281610186 0x15644d08025017e 0x12541c78efb0aaa) (w 0x321c1ec8477036a 0x6d42aa85590f32 0x16642058bee84fb 0x15641ec879982c2)) (q (w 0x11dc24a80250aaa 0x9f613e81b51342 0x5a45468d611b4d 0x2ffe29d854309e6) (w 0x221439f84f31e5e 0x9f401d8553112a 0xf7c1d684b8990f 0x3cbc08e85a301c2))))) (q (q (q (q (w 0x233c279807310c2 0x168e1c684771e66 0x3944049824d1045 0x33ac5ba4c9d928a) (w 0x24fc64e86d30e7a 0x154c378835310ae 0x252c5048d7e96eb 0x354e699894499d7)) (q (w 0x26ec0708b7519d5 0x11dc21984370972 0x1f47578d5296eb 0xf6442b80c303b6) (w 0x60c151407d817e 0xd4c03e4d7f830e 0xd4c4a5407d817e 0x1b146bf8d529b4f))) (q (q (w 0x140c03e8da69aa7 0x2fc2d18b751aea 0xf6401d81b50aa6 0xe3c1c98c8704fa) (w 0x172203ec9a10b76 0x1f424a45a38b6a 0xd2c610407d88ee 0x1e041518ab10d52)) (q (w 0x2dd60cd86c51afe 0x22fc460873f1d26 0x3322643c8cf10f2 0x16c24c8c991180a) (w 0x934409817308da 0x264420584130cfa 0x154c27985f9111e 0x264639f888707b2)))) (q (q (q (w 0x1cd4602c23d02ad 0x2fe40f986d30686 0x37d61a58df49b4f 0x2642797c34b0e69) (w 0x11dc44a88850186 0x1c242e84991804a 0x66c3c08b751742 0xd4c49e47098d8a)) (q (w 0x154c4c88f8d0e12 0x125c24a838d017e 0x11dc13e807d190e 0x1f601d81b50aa6) (w 0x9f637886d71871 0x34e40d883451c79 0x2fc1508d7f1562 0x1f414186c51342))) (q (q (w 0xd2c6fc407d8076 0x18543e147098da6 0x21e42aa838f0f1a 0x125424b88971efe) (w 0x17dc45347c388ee 0x30c43b8a0f0c2a 0xc1c783f31446 0x11dc03e8497092a)) (q (w 0x26460da85550ab2 0x1f0c4c881e71149 0x1e623e1c1b500fa 0x15543e185bb004a) (w 0x125c24a80030ab2 0x1ea23ccc477036a 0x92c2de81af05ae 0x24c33a89bb048a))))))))) (q (q (q (q (q (q (q (q (w 0xb5e219842f086e 0x91455f82230ced 0xb8c17787a9063a 0x1a5c2de85c10526) (w 0x9dc16b8d750a06 0x3ac0788f1285af 0x16b462e8b7d0a76 0x1cfc27981691ac2)) (q (w 0x32c2a988771146 0x1f424b80bf0076 0x1cd23e1c79908ee 0x37d46d349918c8e) (w 0x2dd62ff8876941f 0x1dcc2a982d71b99 0x125401287790f42 0x33244a58497018a))) (q (q (w 0x3143f7879911a6 0x233c4598a2317ca 0x125c24a80250f86 0xec0da84770006) (w 0x1cf43b041b580fa 0x1cf444742d7915a 0x154c7c382d68f33 0x56c6ca881485af)) (q (w 0x32c43b818102ca 0x154c4d080bf05ae 0x1e361d9878c85af 0x1f40da82d71581) (w 0xee4d080cb0076 0x1f401d8ad11165 0x314c677403b88ee 0x9f4558407d8e7a)))) (q (q (q (w 0xa0c5308d7f15f2 0x14a401d41b58d8a 0xb5e7a5889284fb 0x2ac23e1ca291109) (w 0x20740b280831c9e 0x34406b88230e2e 0x19d464e824d0c3a 0x251470e80e10126)) (q (w 0x13fc03e86f10d8a 0x154c44288571292 0x13fe21b842f0866 0x35fc3f7cdf51561) (w 0x1bc4362873f0e26 0x1cfc4ef8a0e91a7 0x288e41b889300fa 0x12e407088d31d69))) (q (q (w 0x234e2a984770866 0x184560c4f3136d 0x3845118ba19006 0x3442a984330972) (w 0x30e623b88d301ae 0x1a14120867910d5 0x1fbc30e818503ae 0x16bc2d6829b022a)) (q (w 0x1b1439f870f0e26 0x288c4698c390de2 0x13fc0b484b901c2 0x35d4219842f086e) (w 0x154c23b85350a66 0x9f401d84fb0a2e 0x21c47b244ff8006 0x178c49f467993aa))))) (q (q (q (q (w 0x10dc16081a70372 0x1b5c6ba83490866 0xec27d853311e6 0x9f444284ff0506) (w 0x6645648ac48d0b 0xea3f7c857032e 0x13cc08e48d38a6a 0x43c6884ac980e6)) (q (w 0xec28b868511a6 0x43e27f82a90aa6 0x43c01d85291145 0x1a1627d8d7489ff) (w 0x22c427f873f0b4d 0xec28b855311a6 0x3dc52a410f821e 0x95c13081f289ff))) (q (q (w 0x9861018d8484af 0x224c4738a571005 0x19a41ff815894ab 0xa2c61cc23d02b3) (w 0x1ce40f081e50372 0xd8c39e89eb13da 0x215c75d80f30692 0x314e45f86d70de2)) (q (w 0x9f44a488850aa6 0x59c6154c8791a6 0x9dc71388d9193b 0x221442b8949190e) (w 0x234e08788d304fa 0x37da643c74d0ec1 0x2fc62e4a07940e 0x233439f8e089a23)))) (q (q (q (w 0x35d62798dd89a73 0x6044f680bf1bd5 0x5a4469418181e6 0x224c05988789b4f) (w 0x22d461588cc8167 0x231c4734dcd907e 0x162c0598dcd190e 0x21e4106887a918f)) (q (w 0x154c4634c879126 0x369c01d853511a6 0x2cc0c08d38918f 0x14d46d388c705e2) (w 0x43c01d85170aa6 0x3d4434b40b391a6 0x1a5c2e081948303 0x1df43b687d90f2a))) (q (q (w 0xba409882fb015a 0x27ec14a8499004e 0x9dc00180cb0a6a 0x43c05982a917ca) (w 0x2ce01d84fb08ee 0x43e364819b15d1 0x4c61a2833f03e5 0x14cc13e89130d09)) (q (w 0x33aa01dc0b30076 0xec21984b901c2 0x9f4059889508ee 0x2ce07089868077) (w 0x164a0cac0cd1e15 0x5842ca427d88a6 0x2fc66b8594867f 0x114c40c46859342)))))) (q (q (q (q (q (w 0x1f660af88128edb 0x21ec2ca81671d02 0x14a423b8497017e 0x231e01d898701c2) (w 0x1a164c380e10d09 0x1df42e082d10d2d 0x15fc2c38c4c91a7 0x95c32f86889a73)) (q (w 0x1c4420d83071562 0x1b1437886370e1e 0x231c01d868484af 0x328c469465f8a52) (w 0x231e24c8297052a 0x162469c6051159 0x3592046c1b3011a 0x1d8435781b90b0e))) (q (q (w 0x1b5c1a489ed13d6 0x369e2fb89629acb 0x6526ecc16315b5 0x37e625a8deb8082) (w 0x197e01d8d5b0cbd 0x382645188f71279 0x171a70ec03b130d 0x37d47ad4e4f8316)) (q (w 0x1d340708579067a 0x21ec43b898702ea 0x28a26fac837110a 0x3ad60b389a1017e) (w 0x236475dc169140d 0x3ad64c380e11d6a 0x145c0ba85350cf1 0x19e429a89488cf3)))) (q (q (q (w 0x3aea33cc51713aa 0x19e446c8e1d01c2 0xec32f8df51d6a 0x14d479189a08cf3) (w 0x22644518f211162 0xec6fa867914de 0x2a2441f46798cbe 0x14124eac187030a)) (q (w 0x351424b4df58dce 0x8641584d4588ee 0x1ea46a2831d03da 0x104c3478cc90c5a) (w 0xbe43b987050e06 0x125463f80a50192 0x12d402083d9092e 0x7b629a898708ee))) (q (q (w 0x2b143f7830f053d 0x351636288570506 0x95c2bf85871dcd 0x215c75789451aa6) (w 0xc6461f87a884af 0x95c1268c03063a 0x39443b9815b1046 0x125405f80250f86)) (q (w 0x22fc07180e5092e 0x25244c380e11a8a 0x30fe1ec8477110a 0x354e25a80411e15) (w 0x15e40b48bff1445 0x283a511c8930e7e 0x15e40b4865b061e 0x34cc3628d7f0e7e))))) (q (q (q (q (w 0x1b1439f8d7f0af2 0x2fc5648a228cb7 0x30fc4c380e1092e 0x197c33c81ed08ee) (w 0x5a46884a238076 0x228c4c380e1092e 0x197c23b8a2310ee 0x2bc7774a238076)) (q (w 0x1fbc6a28e9b0546 0x1dca3f7c6c50506 0x1ea449e8bff8726 0x4e417a87810932) (w 0xc7418c835d05c2 0x56c4118c03049a 0x11dc3e18e5104ae 0x22143f788bf07b2))) (q (q (w 0x1dcc1c982348273 0x251430e8cc50fae 0x2345588cef0e2e 0x35c24c881d00c2) (w 0x148409c80bf01a2 0x39425a83ad0a66 0x22fc4c380e101c6 0x252437886c50fde)) (q (w 0xf6423b888510ae 0x1f450741398a2e 0x1cfc4ef857902d2 0x2b2412bc8371126) (w 0x2e823f7c51701c2 0x95c3f780d101ae 0x2323f7c51701c2 0x21ac4038ab100c2)))) (q (q (q (w 0x9040eb4ba181c2 0x45422481850cfa 0x5a42d685af141e 0xa6c3028ba10af2) (w 0x187432d80d101ae 0x1cfc4ef870f143a 0x95c3f786f10d8a 0x261c07084b5075a)) (q (w 0x19e40f684770272 0x288c28b803b0cbe 0x1cfc2bc85a68273 0x145c09c88a31162) (w 0xec33c81ed1446 0x2f844a441398cbe 0x11dc46c81671856 0x1c5a0f6c857110a))) (q (q (w 0xb843508ee70c82 0x35644f6857f0b0e 0x24437888f318a6 0x145c45f80e110ae) (w 0x25240ca84970932 0x11dc25a80411686 0x4e432f8987110a 0x63c14942578076)) (q (w 0x38a412b45a785de 0x7b609c865f03da 0x4e212bcb430271 0x9741bb46418196) (w 0x244503874d066e 0x98232dc0b313aa 0x21ec43c889302ea 0x5a432d8dcc8cf3))))))) (q (q (q (q (q (q (w 0x231c4c7465b8cf2 0x125c24c802703fa 0x261c07189fb052a 0x95c32d827717ca) (w 0x197c01d84770c82 0x7b61ec81ed0272 0x95e1ec82f11ab1 0x126424b865b8082)) (q (w 0x6469f465f88ee 0x12d23f7cb7d0cf3 0x190401d89870cbe 0x4e609c81ed08ee) (w 0xdba0f6c32d03e5 0x28246fb41cd839a 0x162c0ba898701c2 0x197e0b388e88c83))) (q (q (w 0x28a4463c0bf163d 0x252c4c380e10cbe 0x190409c88950076 0x4e444a803b11d2) (w 0x22546ad8cea8c83 0xec320898701c2 0x9141ad403b8272 0x9344824139863a)) (q (w 0x197e0af8b448c83 0x197c44986c50aa1 0x1ac03187ed050e 0x59c74081171026) (w 0x21dc2ad898701c2 0x334c6cf4551817e 0x13cc4c7c11b1ada 0x1544442817513ab)))) (q (q (q (w 0x24022a8c877017e 0x11dc24b85171af6 0x3846b5490189e6 0x35b44808553130e) (w 0x2c7c442817509e6 0xec43d88770aa2 0x24062fb880c8aa3 0x20424efc16f117d)) (q (w 0x2c450f48118eae 0xc2c0cc881d144a 0x295c19a828312a2 0x215c45f89491dbe) (w 0x20fc40888cc92a3 0x60c65a88709413 0x1c841928180941f 0x5f20c0c2b3056a))) (q (q (w 0xb4c37e86970baa 0x1b943928d8f1266 0x1a5c2ea8f1e82fb 0x10d41be8b2285a7) (w 0x1bf623b84b50e4a 0x5f437e82ab05a5 0xdf402084350fa6 0x147c24c84b50e4a)) (q (w 0x26144d089870a62 0xaae01d84770dca 0xb4e558813114d5 0x16740cb80f318e1) (w 0x1f0a298c283053a 0xa740cc887f1c96 0x156c5e6859d82ce 0x156c2ce46fd8076))))) (q (q (q (q (w 0xc2c16b459d8076 0x1bf42cec59d05af 0xec2ad8167017e 0x16723e1cb410dfb) (w 0x1f0c01d855b02ce 0x283c4088a548b3b 0x3afa43fc9511412 0xb2c2da8b650352)) (q (w 0x65c0cd81f3127a 0x69c15c419b8316 0x28941b781d7062e 0x66c14f8275050a) (w 0xeb478f808d0c92 0x156c2b0855f0972 0x3b1c5bf408d807a 0x12640718bfe8337))) (q (q (w 0x268429987d7011a 0x17fc49e819b128a 0x1b1401e806101e2 0xf6423b8949103a) (w 0x156c0b385610abe 0x3443e186fd0076 0x279a046c59d01ae 0x200c03080f109e6)) (q (w 0xec2ad81671022 0x167406b80d10f86 0x2524185808c8597 0x1f0c01d855b0596) (w 0x2d7c3628d20811b 0x21fc04681e910e2 0x1f0c2ce80d101ae 0xec2ad855102ce)))) (q (q (q (w 0x7a60308e04811b 0xec2ad835311b1 0x20040788a068597 0x5a416580d101ae) (w 0x156c2a8808d11b2 0x2dbc2a8408d8076 0x23401d855b14de 0xde412e832e8597)) (q (w 0x28945ec43539c92 0x1d5c1a9830d060a 0xb2c05f8b408b3b 0x29bc44c859d1162) (w 0x156c046883b1146 0x7b2046c5510076 0x311c27f81ed8666 0x10d45e88cc48597))) (q (q (w 0x1bf61c987730fae 0xdba3e1c5290d09 0x2f340e7c29d039e 0x261c18b80e1022e) (w 0x2340b3803b130a 0xcbc0e7487f8aa2 0x65c0c180e1022e 0x21fc16b8987053a)) (q (w 0x154404681670f86 0x251437e893c839f 0x126425a819b0bfe 0x38c28b85330a42) (w 0xec23b89871342 0x22fc01e86c507b2 0x1f0c42b881d0596 0x47a0cdc7c31292)))))) (q (q (q (q (q (w 0x384401806109e6 0x1b1469088108597 0xb5c165898685af 0x1840eb419b8336) (w 0x21c44018a250366 0xc2c1818b5f0536 0x34406b82ab0336 0x15440b381cf017e)) (q (w 0x1f0c46c419b811a 0x2342a881690367 0x38450341cf8336 0x73c0d9858b130e) (w 0x66e04685510336 0x28a20d9c7c314dd 0x154404681b30166 0x1f0c45140b38336))) (q (q (w 0x16740cd808d0aa2 0x2cc05f82ab1162 0x66c41d88990366 0x2752046c551011a) (w 0x156c44280b382d2 0x13cc502419b8076 0x23420e7c1690367 0x35c3f680f109e6)) (q (w 0x22140b4819b01a2 0xeda0cdc03b0ab6 0x6be0d787a10f9e 0xadc2ed82230086) (w 0x158423b84b91d8a 0x232155c03b063e 0x6ba165c03b1bde 0x3cc421a85db0446)))) (q (q (q (w 0x12d4020831f0e56 0x6be01d898708ee 0x34406b81cf0fd9 0x22140d788790166) (w 0x2ce046819b0596 0x16f434b80a70501 0x124c5f78c7f1596 0x29e3e986e5004a)) (q (w 0x11dc05385350929 0x1b9454f85610abe 0x66e3288726814f 0x29a0e7c861117d) (w 0x2d0401d808d07b2 0x22fc0b481ce814f 0x6c40988e3c839f 0xa0c5308af91562))) (q (q (w 0x73c140c6c51afe 0xec2ad80a71e7e 0x65c09840a78166 0x73e55884ff15d2) (w 0x2524165c1691bfd 0x1b1400b81ce8a67 0x1546165881c839f 0x154427f8345039d)) (q (w 0x366a0e7c0f30a66 0x202c0b4807309e6 0x35c5a081cf117e 0x156c05380bf01a2) (w 0x24f2053c0b30076 0x335c1ab45bd9592 0xe3c2de878105c2 0x1df41f98c9f092a))))) (q (q (q (q (w 0x3841ec84770192 0x17fc2de46fd81ca 0x10441f9877d0726 0x11dc37e89a10932) (w 0xc7c61680b30ab6 0x23415580e501c2 0x157c2b083d9014e 0x2b0411a45bd8076)) (q (w 0x1df41c9855100c2 0x268424c841107e6 0x16f405f80d101ae 0xaac61680e101ca) (w 0x15841ec80a7063e 0x23423b855b0abe 0x3182053c0b30076 0x382445f423594c6))) (q (q (w 0x1041bf8d408aa3 0x261c0528477096a 0x154656485508b7b 0x2d4a2dec0a70b79) (w 0x22fa37ec37f0a3e 0xa0429947819592 0x15441c986fd0f02 0x104423b84b501c2)) (q (w 0x3b6c7a483588503 0x16d4395865516da 0x1c7c0d68b6486b3 0x297c1ac45338642) (w 0x2ac2da86970a66 0x146420880e70002 0x10b43c5879f1e3e 0x28a40ad85971056)))) (q (q (q (w 0x126420882810a32 0x38465d85bd1342 0x11dc25a804106fe 0xec04680a7130e) (w 0xb2c45f40e78166 0x261c0708535039e 0x34406b89a11bde 0x29c05980e7017e)) (q (w 0x1012059c03b011a 0x124c67b40e78b6a 0x2ac47041cf814a 0x147c78f85d50d2e) (w 0xc8421a81cf1342 0x1b944c289f9153e 0x12d4020837f1976 0xec046898708ee))) (q (q (w 0x29c0d780b28157 0x3cc56440a7811a 0x225c79d88768167 0x29c01d855b1146) (w 0x228c7078234839f 0x226c2fb8ac9114e 0x12d402080e110ee 0x261c24c80a5017e)) (q (w 0x73c23b803b092a 0x1a1445140a5814e 0x21dc05f84931592 0x3af211ac98701c2) (w 0xf7c48a8ec30892 0x181427988ad1802 0x17dc45380731136 0x229c48a88d28503)))))))) (q (q (q (q (q (q (w 0x225c4c380e10bee 0xec05381cf10ee 0x104414088a30002 0x229c1d782351342) (w 0x1041d680e10bee 0x12d4055838d130e 0x21dc44b803b08ee 0x60e780a5014e)) (q (w 0x11b445685e51029 0x317405f8c5508d6 0x228c07084f302d2 0x6bc2a9855b0556) (w 0x29c43b8001063e 0x601d8477011a 0x2514046c167171d 0x29646c88571292))) (q (q (w 0x1672053c59d1169 0x6145f440ab82d2 0x73e7018000835f 0x239a11ac1ff0525) (w 0xd52140c75f0ea6 0x2c047be8ec9190a 0xd665a180008557 0x1df45f78615127d)) (q (w 0x9d413d8027186e 0xfcc1788e270532 0x841cb427b86fa 0x24fc40e864916ca) (w 0x54c0d381b90162 0x29446c833517d2 0x1e9c3e0803b04f6 0x3cc5148d1706fa)))) (q (q (q (w 0x1016000828f0922 0x10140b3827b11b1 0x154c00084930822 0x156c07985610abe) (w 0x3cec1ac8f870076 0x190213dc1cf0002 0x35d4464881702ba 0x5a42a980010c0a)) (q (w 0x156c28b827b117e 0x20fc05344058076 0x1e3446140a782d2 0x3842fb838f0972) (w 0x2fc2ff8c5d1182 0x233405384051342 0x9ec45f816906b2 0x157c2ad800108ee))) (q (q (w 0x3e3a053c1cf0076 0x1c0414c81ff004e 0x194433b427b85e6 0x9c1558396880b) (w 0x389c14c868f04f2 0x1f4c249800105e2 0x158420887a70f82 0xaae1be803b0abe)) (q (w 0xcd43ab8bdf06e5 0x5a441b887b1792 0x2b4228cc87901e6 0xd6444985190556) (w 0x156c0e780a7110a 0x401d84770aa6 0x3343b98e5e814f 0x73e24c8495018a))))) (q (q (q (q (w 0x1edc0be827b064d 0x397c3d587d30f2e 0x1b9454f84930a3e 0x27e421a81cf044e) (w 0x11dc6fd84b50082 0x3140668ed282fb 0x2a9424b8e671b1e 0x27e4020822702fa)) (q (w 0x26146fd8987096a 0x401d84770dca 0x104510417d814e 0x126425a80c5019a) (w 0x423b8dfb130e 0x196c25a41cf814e 0x24544f7427b88ee 0x18142fb88e311ba))) (q (q (w 0x38413d8dff02ea 0x29c000803b130e 0xa0478e427b839e 0xa062c58979136a) (w 0x29623b8ad30149 0x2945e08ad303b5 0x261c07084b50cb6 0x29c000803b08ee)) (q (w 0x29613d81cf02fa 0x5f60d6879f0fad 0xfec2da85210b1e 0x230c46083af14be) (w 0x12d402085f70bfe 0x11dc30288c9130e 0x10441be80a70076 0x1caa052c0a5039e)))) (q (q (q (w 0x10b421a867b1cba 0x29c6fc8986835b 0x40528477092e 0x95c0ca8498814b) (w 0x11dc25a80410002 0x3c7a0e7c0a7130e 0x2cb44478bc1035a 0x2f8429088930eae)) (q (w 0x46c05f84990822 0x13cc0e7887b02ea 0x21f4000803b0a2e 0x12d402080e110f2) (w 0x29c052898708ee 0x6b40ca8496835b 0x11dc25a80410002 0x2212053c0a7130e))) (q (q (w 0x423b80a715a6 0x17641db40a5814a 0x1e8439087cf0d2e 0x12cc0c082b50566) (w 0x9c77440a78ac2 0x32c24c82970822 0x158405384b901c6 0x11dc5f282770abe)) (q (w 0x401d82a90006 0xc9466a40a7814a 0x7f43be87730f52 0x356414b8d8f004e) (w 0x38c5fd84930822 0x9dc05389c9130e 0xaa4001847717ca 0x2b4405280010076)))))) (q (q (q (w 0xdd2000c00108ee 0x3c44614403b9a3a 0x3a9c635896705c2 0x250446f816f1022) (w 0x1c9c2ad8317063e 0x183c30988650e4a 0x2502052c0011116 0x184c392855b1e76)) (q (w 0x294462888b0c1e 0x256a052c0011152 0x183c0d381b90bbe 0x222c58980a78c22) (w 0xa0c05289730dae 0x60600088a9118a 0x261c07080a70589 0x1a0cac0011116))) (w 0x338c24c894f017e 0xa8c7278cc8800f 0xd6c0bf004a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527567732821),(1,1491011),(2,32040223829836485148057604),(3,604169449632405193528131076164),(4,77380661380287484403196064),(5,17114521813),(6,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,62871669684270893737582734),(22,972868239959949445),(25,604186074244249544311061151885),(27,7342691439533838475398),(29,633898145016045481903791554720),(34,125908847091925),(37,999917878961578119),(39,8191223664072585445536),(58,3394583748518380445701),(62,77078356138423477673042082),(70,1139543209829392546),(72,9408663730893022838934),(73,62128782958640),(76,119859452272786),(82,572023678968700980),(83,100616656707691),(85,1139534413736255650),(86,26297162090371741957390355),(89,123707340431508),(92,75566940623001154357485715),(93,1108005919353659542),(103,8302034753247350358097),(115,463926292661289037),(116,10256777048639016419346),(135,1031427681043259561),(145,9002997515050206584980),(148,8302034753247350751377),(150,1842001937495810054),(152,105015642783906),(156,508942495712141344),(157,9076798003793396162710),(172,39881687938962269401209586782160699534),(188,9445818456959310536864),(189,4685909891720273322016),(190,2150158270771006118239628545024006),(191,9002984003701568602245),(192,544983389372334132),(201,1315079681447600132),(202,74355690216337932374696021),(205,572024230469156911),(209,810742502202318980),(210,1035925232752582793),(214,332145667508776908181847839532411770781702),(215,106115154337942),(217,123707340357767),(218,9408979010355669147796),(221,855784546259615879),(225,105014636109975),(226,1035923583082487942),(227,1035927981531652230),(228,140754200223925),(229,18777597050402363529304283675741339692),(230,7121298999746523095200),(232,69827377856572),(233,1008923427472842921),(234,4686036006804967432240),(239,1806001728584532012),(243,53332018733109),(244,92919471177863),(246,869299743725289634),(248,123615875086332472095555588),(249,102266259734690),(257,140200685887542),(261,76171329511625752231428244),(262,1148557008100139191),(272,30239925592079),(274,990910679573176468),(281,74357940741665912989597844),(282,490925348289396781),(284,35738289086496),(286,131957436235919),(287,1153027619626958993),(296,968366839355850900),(304,9408978994412750372918),(305,869296994543485073),(309,2150158270771006118244577152696359),(312,30830486412040401280090116),(313,572017632124346423),(318,508960090515800081),(320,623989788998452445540986519616),(326,9445746396616225054880),(334,103366241058964),(339,77380587377131808972079252),(351,104465886920854),(355,9076653868809680478247),(357,15100878998),(360,15053110685878018875453),(361,626454788375702787407054389398),(363,76472859994756558921998496),(366,8191336267255999774855),(371,68726725025851),(373,68726724976693),(405,14757962747159199006766),(407,106115691282594),(408,1148524020670759074),(412,1153027619291521184),(415,53332622934081),(416,1148522920622260386),(422,9408979023552627589310),(425,9445602263832808669344),(431,53332018855968),(433,1148518521837527202),(434,4827785482278566801817606686490711),(436,67627347927078),(437,1148557009173881015),(445,80273342496835),(449,125359158239381),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,42041825443638678169279933591151755396),(456,414377900129812485),(458,1459212463857246212),(459,1459221259950268420),(461,125909182636167),(462,972890232742617221),(469,1148557009912430780),(472,463924642990972935),(474,1468220762757849094),(475,1468229558850871302),(482,118761685901447),(484,69823657410009289765077124),(485,1035945575865442438),(487,604181237950603219490953248902),(488,463918595878076423),(492,67),(497,1031445275444158612),(500,792726454290939941),(501,1513271053555212304),(503,1153045214430691536),(505,15053020595190753755202),(507,923326993851793540),(509,572019281996005414),(510,932334193106534532),(512,118207567528072),(513,986377388634980484),(514,572019282331172911),(515,119860593524899),(518,563017031214809165),(522,15053034108739421585474),(530,66800826099900788803485832),(543,9445872495206566863053),(544,9076770979996205965462),(547,563000534513369133),(568,81917978779698),(576,14757800630218742456338),(583,981902380739747986),(593,990910679573102740),(597,633901773527669425848832401556),(609,69521167678161807717236870),(611,999917878962077846),(614,140202229817479),(639,104465886945415),(648,35738289045521),(649,9445872513900143747292),(664,7121289989799294607508),(677,138553499295956),(691,311992929939422362203222278210),(708,972894627567829125),(711,56631426015279),(721,56631627382820),(723,454899300049502253),(731,1121517267924459668),(732,15436906723),(735,4501496501875354517541),(741,108309143920676),(743,9445854496201219940520),(752,1153054010859290784),(773,212945636320753039272520499204),(779,9482770504546537439401),(780,118208842694806),(781,118208842612884),(791,13429734148748914294828),(792,307042983687456031321362907180),(793,13429788191944442740780),(801,1080994217999302828),(802,1031443076219551892),(811,13503521126143398363182),(812,972870438983204997),(815,563003286044188689),(820,1080995317645164718),(821,1144045712428351662),(825,34156176231221088620085280),(828,119860593524904),(835,98531217857769513719308294),(887,972891882010476677),(900,1148555359436914863),(901,636377652720728892674422374548),(902,1013427026294808736),(906,1153060608667254972),(908,9408812373322977894598),(919,633902378359595187678180262094),(922,1153061708313116862),(923,131401304367238),(931,9408965514402811355326),(944,140754602934455),(950,7084198304779726364736),(951,53332018872340),(952,1769950938648330244),(953,1787965337157812228),(954,1153027620096827559),(955,1751958533056086060),(956,1823994134176776196),(957,3318039),(958,1842008532686258180),(959,959366236768223379),(961,3350797),(963,9445881521099398504670),(967,139104663568468),(968,3350807),(969,3350811),(972,1157565308946677872),(973,88517196365909),(977,91816603738182),(978,1769972931565568044),(979,14352044320389790793794),(980,1783483730447679532),(981,14499618272979467206722),(982,1819512527466643500),(983,1842030525603495980),(985,3350833),(986,14794766178158820032578),(988,972894629648466067),(990,3350847),(991,16174612582),(994,3252549),(995,3318085),(996,3099395315889445421062),(998,3252551),(999,3318087),(1001,14942340130748496445506),(1002,14757962780698666025018),(1003,14610298737421724516418),(1004,92368641204257),(1005,69218973125734253294755900),(1006,3187039),(1009,3318097),(1010,9445881516150522241214),(1011,572010485164728352),(1013,80273342496875),(1014,92368775725188),(1015,633901772974222062692798365856),(1016,1026900988382969956),(1017,1643872141999194156),(1018,33853944789819434383802372),(1020,15503909011),(1021,3006791),(1022,954843394345042004),(1023,15053047628335000698926),(1024,864771401797632064),(1025,1134987379439861884),(1026,1143994578694602878),(1027,1080944183911415920),(1028,963850593599782998),(1029,819735405523927094),(1030,1035908187637710950),(1031,1004372544080191591),(1032,76472859994752709825937568),(1037,125908847075509),(1038,1008886589873487968),(1050,1121518367436087446),(1052,127008023134358),(1054,9445881522749001416767),(1056,1148557008569901229),(1058,121501739794485),(1059,810728206269186100),(1061,1040435979809554582),(1062,99515802632276),(1064,140204713124056),(1066,15369674899),(1068,1031448024491663570),(1070,131957302001805),(1072,123706400833684),(1073,9445872508951535780027),(1075,3726679202636424126496),(1076,62128917299217),(1079,968374537145360519),(1081,9335065928322052685958),(1094,563017030409134125),(1102,69521204589670400959856808),(1109,8275485592107166052579144664465474),(1115,1148555906575147156),(1116,864791743903596608),(1123,81920126541909),(1128,118757994446983),(1129,98967388815412),(1142,567041827846159105529970335794),(1144,68726255427661),(1146,2150098844208105591415719610859524),(1147,1031424932129874068),(1148,73752887527039391577047177),(1150,1117012568181407864),(1152,761188610368110694),(1153,887309742778802308),(1154,35737685065760),(1156,5111776360371108724404891375943828),(1158,1116972980930379896),(1160,1148541615004549255),(1168,626471413061253009550160543838),(1185,20771337609745775615891122542405337132),(1198,1080924390957080656),(1204,572024230267854903),(1206,77380587633871627382128813),(1208,15369306214),(1210,119989097627488584571437060),(1217,463924093772251215),(1218,69827377741886),(1219,51682885672982),(1220,68725181653069),(1221,69825297276990),(1222,77077323026176458423279776),(1223,972877036589940884),(1224,1153061707239112815),(1225,572024230469492798),(1226,1153061708313116883),(1227,67624126308374),(1228,1013432525396541492),(1229,51682885394454),(1230,34088551882774),(1231,9445881522748330311893),(1233,9408839395470833500310),(1234,140202229817554),(1235,10134519894),(1236,123709488226454),(1237,1112492474335928453),(1238,9002984002601855647877),(1239,972894631594729605),(1240,495452590168531014),(1241,134702322122872),(1243,123709554868360),(1244,118760209039496),(1245,60480052568134),(1246,14563606612),(1247,14563606624),(1248,7969804170247952400436),(1249,119309091897396),(1250,9408979022452780179644),(1251,2292182188181463838263381710028846),(1253,1116981226327769152),(1254,12950091770787864870978),(1255,119311307178080),(1256,119308286689364),(1257,9445881522748867182780),(1259,77077323035185857238147232),(1260,1148541614803321025),(1261,98967388880948),(1262,12080578612),(1263,869294794445946934),(1264,14563410004),(1265,65288635762665729982890036),(1266,14563410006),(1267,972859992011702336),(1268,106115690905654),(1269,140200014823574),(1270,140200014921878),(1272,119309897203776),(1273,968378385771675798),(1274,12885737536),(1275,1040450275608510614),(1276,69827377872990),(1277,30240126828564),(1278,1139547611433017560),(1279,135255031472338),(1280,572017632124526614),(1281,9003002018649834406093),(1282,118759538032775),(1285,69827377872958),(1286,9445881522748867313852),(1288,999917878961684615),(1289,119309226115126),(1290,572024229194113079),(1291,572025878461554743),(1292,15033368672),(1293,1148541614467235975),(1294,9408979022453115945148),(1298,869296994543542434),(1299,77380587377132908953485472),(1300,92919471194260),(1301,117109263867956),(1302,92368976642100),(1303,819737051435286580),(1304,1116974629257904180),(1305,9445872508951536042172),(1306,139104663273524),(1307,1143996227424780340),(1308,1080945831702069300),(1309,572019281995890736),(1310,262470492037476332793191841836),(1311,77078356138432821710004386),(1312,9408979025203169960124),(1313,1153058410180837559),(1314,1098995419684708499),(1315,9445818439365111021737),(1316,968383332164452484),(1317,9445872513898734330044),(1318,1107986125593690175),(1319,140754602696880),(1320,9076770962401871954055),(1321,1148522370866495638),(1324,9408978994412616229012),(1325,6752310062980900307046),(1326,633901773675207329297907171490),(1327,572019281996005438),(1328,1098981675453816980),(1330,105015844151461),(1331,14563606614),(1332,1148555359906676919),(1333,855784546259771542),(1334,130299711848496),(1335,810736450055700532),(1336,963858837386477632),(1337,9076770979995400429718),(1338,9335065929974743187652),(1339,123706333732928),(1340,1013428677844189334),(1341,15101255815),(1342,2150158273189152981948456065581074),(1343,69825498669118),(1344,116010759012502),(1345,1139534415481462938),(1346,631425893449098665299034153170),(1347,77380587521269540660576461),(1348,1148518522240155798),(1349,1148554810553467073),(1350,1153061707440652496),(1351,572019281996062790),(1352,9445818439365110866080),(1353,4685909891719199383574),(1354,1098981675319574661),(1355,1143997327339405366),(1356,68727664812085),(1357,563012082607030332),(1358,74357940935342691024781490),(1360,118757994446993),(1361,121504424476732),(1362,69827377725500),(1363,508960089911697440),(1364,9371954918370892693659),(1365,45633759518740),(1366,9445881522749001547998),(1367,32038674276312695781498884),(1368,1139514621721690274),(1369,32989040255012),(1370,11990861078954968186946),(1371,563012082606768164),(1372,1121496924677243028),(1373,572010484829143110),(1374,463901001477644326),(1375,34088551882790),(1377,55531042119757),(1378,9408663735841026490518),(1379,5192923329947298464132500059840606),(1381,69827377856604),(1382,571992890495377446),(1383,572008834085085206),(1385,53332018872373),(1386,56630687752199),(1387,1148555905367113890),(1388,563017031214440493),(1389,508960090515308561),(1390,414377898519330836),(1391,103912238432348),(1392,69825498636355),(1393,563017029335531597),(1394,68726725238869),(1395,633901773896676373164203933900),(1396,1098981675453816996),(1397,67623992074260),(1398,563009333223923732),(1399,67627213692996),(1400,869298644079460514),(1401,68725651431484),(1402,21104030009139818081447655068085469228),(1403,53332018757652),(1404,1098977826827509908),(1405,1080995317645164735),(1406,69825297104947),(1407,53332622876704),(1408,454899300049461268),(1409,572010484829167686),(1410,423386199232012307),(1411,869299194305052817),(1412,34156250018197383458308128),(1413,9445881522749001547966),(1414,9002984002601855197205),(1415,1157564209166614592),(1416,563017031214735452),(1417,1148553157192073382),(1418,563000534983155732),(1419,1107989974219931699),(1420,9003002017000365522965),(1421,1144031964371361887),(1422,75566940623001156706558099),(1423,53332153114644),(1424,53332153114677),(1426,118757323317384),(1427,14496743569),(1428,68725181423666),(1429,81919790981202),(1430,1139543211977179296),(1431,563017031214342189),(1432,118211795779765),(1433,66498890031610684440100996),(1434,77380661164107554523840564),(1435,67626274054214),(1436,1040454671507185760),(1437,1013430876867526816),(1438,135252682399922),(1439,69827377668156),(1442,563003286044188704),(1443,307042076661112988414421516332),(1444,7674633757517434462344),(1445,572024230469492830),(1446,68725181661204),(1447,5030607103040759261315188863074440),(1448,1153058410315129045),(1450,74357239914028594649227462),(1451,9076811514592278274246),(1452,9076770979995400183955),(1453,972895730301067411),(1454,9408965501208202059959),(1456,1098981675319574549),(1457,9445881521099733999809),(1458,60480052568102),(1459,9003038032051945513128),(1460,32989040254996),(1461,6678387956154769383516),(1462,314470321470415540720478142508),(1464,9002983985007522218117),(1465,69521019978091384634785926),(1466,15369404468),(1467,9408924951217087725728),(1468,67627347927110),(1469,9445746396616225038496),(1470,9445872500154570481824),(1471,9445818439364976591008),(1472,9445746394417134698656),(1473,14429905059),(1474,77380144799408473029337248),(1475,563017031214735420),(1476,9076870067985174544455),(1477,118757994446981),(1478,972894627433259077),(1479,9335137974922383736992),(1480,1153027620096721041),(1481,1148524020133937318),(1482,9076811516241478590614),(1483,9445872513900143747260),(1484,8855473099851636269140),(1485,81922005573714),(1486,972894631594852533),(1487,636364051456599911014700556424),(1489,136901949841586),(1490,8302021240249378193558),(1491,9408852906269715513494),(1492,77380144655275140729553056),(1493,9445881518350417797303),(1494,1040432131183132807),(1495,9445818439364506919072),(1496,1135012671898640556),(1497,68726725189692),(1498,1031423832416747653),(1499,9445881521099733713007),(1500,1108016912255041711),(1501,77078356174451172697350306),(1502,1040435979809628310),(1503,9408852906269715611798),(1504,6752183940748373975134),(1505,9408663734191759048854),(1506,572019282331623472),(1507,9408965512753543241791),(1508,999899734335553686),(1509,9445602261084432236694),(1510,103912372674645),(1511,56631627399206),(1513,1148524020133961878),(1514,633902378211985178799935684770),(1515,972895731106373767),(1516,9445746381770133438626),(1517,633902378470248625024578281678),(1518,633902378396380561943999946914),(1519,1139516821281816738),(1520,68725181661237),(1521,138551150149807),(1522,391858251249393671),(1523,73752444949314401467441285),(1524,106115154362518),(1525,77078097884006443927306402),(1526,77380661402821421431185430),(1527,262473514794756239832709087236),(1528,9002984002597694365765),(1529,17114259637),(1530,9261364533069014925476),(1531,77380587570812985120686244),(1532,77380661402821424854696098),(1534,117109263868038),(1536,8855473082259450224692),(1537,508942496181780497),(1538,72544367756494956485935254),(1539,9334876759545986842757),(1540,63777589254200074196631684),(1541,77380587620352029118341288),(1542,1157564206750924981),(1543,100616589467780),(1544,824257697989820468),(1545,1153061708514443439),(1546,633901773896662832675353378978),(1547,633901773084789917900367741088),(1548,1747442840008957956),(1549,563009333827960868),(1550,1080994217999302821),(1551,77380661294713593589498018),(1552,9445881522749001416894),(1553,1148524020133937302),(1554,123314603042287727034376258),(1555,9261373529272213880982),(1556,7584178224),(1557,9408978994411810865312),(1559,1130473333042503774),(1560,69825498669088),(1561,572010485097603104),(1562,631425893670518123384773517474),(1563,1040432131183288470),(1564,4868370109736605151514842136494226),(1565,7674777876553801015436),(1566,140204712845505),(1568,1139531666433941652),(1569,1139527816666603701),(1570,7969930302377627287687),(1572,1148536666665402575),(1573,1139529467276443853),(1574,981897982156210240),(1575,69822679752751),(1576,7674638256168252833925),(1579,130299712094288),(1580,9445881489759759892640),(1581,869298094457880736),(1582,1013402835629555860),(1583,7584178256),(1585,12885819456),(1586,122060287959175),(1587,563012082607079492),(1588,138553766846531),(1590,572025879736918076),(1591,4612194980717128228900),(1593,38085074315869460290191404),(1594,9003002018649834405909),(1595,8389484636),(1596,1108004270019068039),(1597,5192928280801462217218529659584674),(1598,972895730905170070),(1599,68725651284027),(1600,8389361723),(1601,9408965508355497582782),(1602,69827176046639),(1603,9408839369076446330934),(1604,9408924951217557602464),(1605,633901773564567414845756317716),(1606,277330608654923736974124138512),(1607,127008492937429),(1608,1108007568553975958),(1609,9408979023553701462238),(1610,1153061709319749815),(1611,7181475876),(1612,1148522920823586978),(1613,77077913330981370322133154),(1614,1148557006153785506),(1616,563000535318634528),(1617,454892702778163205),(1618,56631425687559),(1619,3800484178484821090336),(1620,59380540940324),(1621,463924644199129120),(1622,7181320242),(1623,1153061709319692471),(1624,1459212464192790532),(1625,59380540940356),(1627,9482446177196128600118),(1628,8523702366),(1629,69825297129531),(1630,8117134914162153488436),(1631,1157565308946219072),(1632,1157494381789184064),(1633,3431436709216217350150),(1634,62129655373895),(1635,56631627014151),(1637,572025876515348512),(1638,37782953708079925550268453),(1639,563009333827764284),(1640,972894630118334624),(1644,53330676531260),(1645,127008023158934),(1646,9076766462650871070886),(1647,972895727079120967),(1648,5435913577717680563731221784428548),(1649,7181475908),(1650,69826370846779),(1651,117110136520868),(1652,623995532539951399431013286036),(1654,9408979022454189686972),(1656,572019281391763503),(1657,8043748802220791185540),(1658,2271899778577775274351287710793772),(1660,981902380337037398),(1661,1153027620096893104),(1662,21103644601263457654040081686669410348),(1663,9408924972108614082722),(1664,67103352950408152362049574),(1665,9408979023553500029150),(1666,9445818456959444811989),(1667,77078356138423475055640724),(1668,68727664812097),(1669,122408425186410819356295234),(1670,119688342092277903713206338),(1671,1004420928631717972),(1673,9408978994412549120052),(1674,1004420928095387712),(1676,436895898266763281),(1677,68725987065888),(1678,1085473625552068770),(1679,118757994422408),(1680,134153036538019),(1681,1080983771162443888),(1682,7305658333200229924999),(1683,118211795656837),(1684,68726725247067),(1685,1108004270019068111),(1686,7969930297429825085575),(1687,572025879736934462),(1688,999917878961954951),(1690,9445881522748665798861),(1691,7674638264415596716172),(1692,1148540514217754688),(1693,311992929939422362203423604802),(1694,123709554868372),(1697,1468220762757849127),(1699,463906499438460975),(1700,463901001544548359),(1701,122060287959238),(1702,7674638256168252850309),(1703,9076667379610442653865),(1704,18611342099260499994968268333807706157),(1705,28412966863737468869582852),(1706,563017030878896181),(1707,140754200461527),(1709,53332622876737),(1710,572010485164728400),(1711,9445746397715736682656),(1712,1153045214162182304),(1713,572025879736934494),(1714,77380661375778386613706902),(1715,9187451443338951557268),(1716,20771479616327491572077834781940203566),(1718,118759403815045),(1719,77380661434355418943291456),(1720,11275526276),(1721,76473782561672966145056988),(1722,1013431976714305681),(1723,139104932864183),(1724,9335065929974743072916),(1725,9335065933273747882177),(1726,4612194980715181908021),(1727,134152566628500),(1728,4612194980716792520757),(1729,9076798002144061571255),(1730,9408978994412750389408),(1731,131404995559591),(1732,9408979019154983493822),(1733,972877036052947077),(1734,1139547611432943809),(1735,69825297096763),(1736,508966138030718993),(1737,950348591616041092),(1738,508960090381090833),(1739,136905774923902),(1740,972869889227391121),(1741,118757994332295),(1742,14496702599),(1744,562985691240636436),(1745,508962289807368260),(1746,972895729160028307),(1747,138549807513702),(1748,8412674664949647474820),(1749,959370086871089300),(1750,103912372674652),(1751,9076770979996407218326),(1752,1080995317645303982),(1753,74357424264358147099312296),(1754,97314363261036),(1755,77380661380303427321790624),(1756,1008927827197329615),(1757,1148524020133838998),(1758,1148557009912316094),(1759,123709353894021),(1760,7121298999747663904913),(1761,53332488618001),(1762,1035925232349929606),(1763,103912372674657),(1764,508967236401635345),(1765,563003285842878496),(1767,9445818456959444770976),(1768,52232909922324),(1769,117110941851817),(1770,571992890495377430),(1771,1108001519562055830),(1772,508960090515578897),(1773,9003002018649834406021),(1774,69827377668161),(1775,118760477474949),(1776,981901280825409620),(1777,562985691106394148),(1778,1148557009912447198),(1779,549493036112338997),(1780,563012082741321764),(1781,3136266277794537988117),(1782,69827377725505),(1783,572010484829167681),(1784,35738154827793),(1785,9445881516150320775343),(1786,4612109407376003186714),(1790,571992890830938160),(1792,9445818456959444811991),(1795,972895727750643848),(1797,73752887684667028473561236),(1798,1013430876733325493),(1800,68723168157716),(1801,1040435979809603750),(1802,118760209039508),(1803,35737685082132),(1804,35737819324436),(1805,999917878962151559),(1807,2576128490155799620174094440783916),(1808,10847149439983603335174),(1809,15089819494550180372486),(1810,1148550411231887568),(1811,46733606690866),(1812,46733606707253),(1813,118760209023112),(1814,118758598426772),(1815,118760209195156),(1816,123709689569415),(1817,1148522920622260288),(1818,1153061708312993982),(1819,1153061708514320574),(1820,633901773896676362166604251298),(1821,62127776063527),(1822,12752183462),(1823,508962288599408688),(1824,68723033915412),(1825,8892344075504718643360),(1826,9335065929974743187604),(1827,67623992074276),(1830,118757323341969),(1832,92918800089233),(1833,9002984002601856114836),(1834,14462751783887676211216),(1835,562985691710398496),(1836,131398552535110),(1837,69827377766453),(1840,83017289097266),(1841,9076798002144061571207),(1842,1080994217999245484),(1843,563017029805056045),(1844,1121518367436087431),(1845,8302025743848535875744),(1846,9445746396616225063119),(1847,117108726988936),(1848,4686035998007800373303),(1849,81917643235378),(1850,139102651064525),(1851,117110941753492),(1852,1153061706366836926),(1853,117109331067028),(1854,7969961827575153590407),(1855,869298093988085922),(1856,87970997764241),(1857,596755107654527193536763691024),(1858,9003024536647971258573),(1859,391858251249369095),(1860,1468229559052197894),(1861,972859992817336353),(1862,9335178535359059173437),(1863,77378373754334914192621728),(1864,6973648475517619568776),(1865,81919790997589),(1866,9076770979996205891767),(1867,76473782561602588071436305),(1868,572025879535558743),(1870,121504558719036),(1871,959366238378991749),(1872,4685981953163004616783),(1873,68725181521973),(1874,1107986125593845895),(1875,72846082535908822301819040),(1876,563012082607030308),(1877,117112082702469),(1878,631424986976139899957829845014),(1880,1098994319703179412),(1881,9076811516241478312086),(1883,15503909074),(1884,125908511531156),(1887,18777495625973433720823837405930176548),(1888,1040455223679320279),(1889,69826371084375),(1890,572017629976780822),(1892,2576128491667288936085707345477676),(1893,135252682399907),(1894,53332622811168),(1895,83019436843090),(1896,30830043577577798159613956),(1897,262463237744553761983627837444),(1898,1747451633954234372),(1899,9445881521098123124919),(1900,152464114477142015958780054190553332850734),(1902,792726454291169425),(1904,32038674285319895036256262),(1905,572017632325853246),(1906,972870438983221383),(1907,1008926177124515936),(1908,262470492037476332790507159556),(1909,68725987065921),(1910,999917878961954963),(1912,118211661512887),(1913,247607957346947703477347958790),(1914,9371756706103030153236),(1915,572024230469533775),(1916,105565801316527),(1917,119687567288493311217205314),(1918,68725181481013),(1919,9482765964655509372982),(1920,631424986976139917556459077794),(1921,120960574849172),(1922,14765695109),(1923,8117540287063663362181),(1924,68726725247041),(1926,1134990128218931324),(1927,72846082535909922618753184),(1928,869299194304921649),(1929,65894058146388948185825332),(1930,122105418783589787358388268),(1931,972883632451625096),(1932,972894628238917765),(1933,972894630655205555),(1934,9445818439364641104032),(1935,262474119257666047147430658054),(1938,77380587534764394274947232),(1939,135802303979684),(1940,972895731307405448),(1941,972895729294246024),(1942,7084364957759631818816),(1943,1153061708313116847),(1944,572008833883758630),(1946,9003074083391570214949),(1947,74357129233564150579642518),(1948,123709555138696),(1949,15100993705),(1950,810742502202318997),(1952,103907406004244),(1953,123709554868369),(1954,15100723345),(1955,1035947774888738918),(1956,55531914371117),(1958,2251609936497372893390938420232236),(1959,118210252169382),(1961,572024229798355023),(1962,8302025743299115614368),(1963,122407539720160235898421252),(1964,77380661164108104280064160),(1966,69826370871355),(1967,68726725271643),(1968,1148544910854865062),(1969,139649319157872),(1971,2150158270771006118243477641109550),(1972,563012080190865453),(1973,508967236401504301),(1974,1157565304919687264),(1975,571992890830938144),(1976,62128917159968),(1977,105007723020320),(1978,563000534983155748),(1979,68727664902229),(1980,563017031214735445),(1981,1013431976379195575),(1982,14905541226988472623148),(1984,53332488618049),(1985,4685981961960171290686),(1986,35738289143825),(1988,58337644489923968843964578),(1989,981897982156111924),(1995,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11542b287dd0fbd 0x30a433a824d0b1a 0x2194306807d12ce 0x183c1f883e707da) (w 0x73e28b855312e6 0x338c00386c9129d 0x184c3068f76800f 0x73c0d6849683b7)) (q (w 0x18340ed896f0d8a 0x9fc05288ff07ce 0x1a5c13a80070302 0x11dc44586110c26) (w 0x259a003c0011152 0x1c041a88c290c0a 0x444586130c1a 0x125c5588b60835b))) (q (q (w 0x1bc436281cf0e12 0x256c15b81ad12de 0x39425c83b30086 0x2944b98865000e) (w 0x1a5c13a85530302 0x22a423b86110c26 0x2cac52c40078002 0x76c65e896f0a2e)) (q (w 0x222c23b800711be 0x405289731152 0x177c2fb895a800f 0x11dc4c38697055a) (w 0x1c308860f0c26 0x1e000888b0302 0x2964458f3b1189 0x156c4b986d71625)))) (q (q (q (w 0x60405289408303 0x9dc462888b014e 0x1844309869704ea 0x2960008477000e) (w 0x1c940ca86d712e5 0x231413a860f014a 0x11dc309869704ee 0x600080070c22)) (q (w 0x34f2003c2771959 0xa0c48440a581e6 0x6064df80a4814f 0x60c41d8ab910d9) (w 0x6b60798232832b 0x251c45186d10d7e 0x24320c0c1950302 0x6020e7c10301fa))) (q (q (w 0x60600080bf0ab6 0x1ce424783ff0cd1 0x44ed41db8d6e 0x9ee5f9897e84af) (w 0x2fc1548a970465 0x16e405c81da8557 0x29c3a18bb90372 0x2b141a08c1f1e02)) (q (w 0x66415588b7036a 0x1b4435f8ab915f2 0x124414188f704f6 0xd3c05f8001095a) (w 0x1cdc0ac40a78aa6 0x6e4357828b0e72 0x29ac0f28e510e86 0x3cc3b08e3d14a6))))) (q (q (q (q (w 0x1b441a4836309fe 0x60405388af1166 0x405f81950aa6 0x28a43cd8946814f) (w 0x29c00080f30166 0x14c2053c607017e 0x239419a8e3d1f12 0x3e2440040b3817e)) (q (w 0x40c09880fd0582 0x2be40cc82330506 0x1b4435f8ab90542 0x65414180bf0166) (w 0x2bc2059c9db017e 0x29c05940b99a9e 0x2f344be40a78002 0x2ce0cc8c07053a))) (q (q (w 0x25f41508af905a5 0xa0c0e78b4d1366 0x423b80b310da 0x65c7488f268167) (w 0x13fc0db82c50262 0x35c068890d00c2 0x4436828301e6 0x413d80a70166)) (q (w 0xa0c05c40a78c0e 0x29e05382568167 0x229205cc73b13a5 0x17fc4aa40fd8c3e) (w 0x25dc69789608207 0xc7c00086050bee 0x24320acc0011196 0x261a0c0c0eb01e2)))) (q (q (q (w 0x3de44bb41958ab6 0x56447289cb1d4e 0x21b40708195128e 0x6d600080a70dca) (w 0x28a2053c0a702b1 0x29c47281671736 0x29e0008477036a 0x26fc0b48d6d0301)) (q (w 0xb2c00081598b16 0x73e29a8f08836b 0x73c30f860512ed 0x59474041cf8002) (w 0xdbc170870483b7 0x20bc4bb82670c3e 0x21b40ad815f16ee 0x1cd20f2c33d0a6a))) (q (q (w 0x9ee3a5826918f6 0xdbc050808715e1 0x1124229882f04ce 0x59c039859910da) (w 0x16542a9827b12ee 0x251c29a886d03ca 0x73c472833d0002 0x4053897f036a)) (q (w 0x251c0ac82ca814f 0x6640c041598002 0x73e72881b5853a 0x2840c083dd1b15) (w 0x20bc043825502ae 0x21b4558834b1b2a 0x73a0f2c07312ee 0x7946ca882f1656)))))) (q (q (q (q (q (w 0x365441741cf92ee 0x73e4bb81cf02ca 0x6d659581b51451 0x156c4bf8605039d) (w 0x14a423b85950aa6 0x6d20e7c00102c2 0x73c0ac41b58a52 0x20420acc00112fa)) (q (w 0x239443689471396 0x73c0b381b4839f 0x25f40ac88e50616 0x40c0008477014e) (w 0x19245bc40a78002 0x6d62fb81c682b3 0x26da0e3c0eb1015 0x2c420e7c06101e2))) (q (q (w 0x18440241e595de 0x1a4030880284ab 0xaae07889e684f7 0xfba053c607014d) (w 0xab6573870f083a 0x19da15bcc850809 0x65c0f942d383ee 0xa16150829d050a)) (q (w 0xd6632681a90bbd 0x211a1b1c6251ad1 0xcf43a343e781d6 0x29e053825687df) (w 0x1c9a12bc3930931 0x1b9458843938446 0x11562fb896087e3 0x3e2a247c6670e71)))) (q (q (q (w 0x29a24cc53b0a86 0x355228cc47717c2 0x25f2290c2f315d6 0x101228cc0010a32) (w 0xeb425a4531848a 0x15460788f0c8a67 0x1fc228cc6070a31 0x8f439c456580c2)) (q (w 0x3c4402459d82ae 0x71e07881c68b7b 0x175607880eb1009 0x365222bc16308ad) (w 0xbfc59f45d982c6 0x185617087008bcb 0x3592317c7f30c5d 0x164a048c09103c2))) (q (q (w 0x9341ae46418d0e 0x196e13b8b288c9b 0x23f2342c4670b65 0x3dc3f846878ad6) (w 0x2e8a37ec11f1a3e 0x63c51e47098692 0x2eac0d88db08e43 0x1a8434d8b931dae)) (q (w 0xecc1d78ee88e6f 0x1e060d58ed28e8f 0x9dc18f8e610595 0x1d5c4728f3b1196) (w 0x1e2e28c80a70002 0x1e2c38d834f0c2d 0x29ac5ef81cc8c2f 0x3cc0b3833517d2))))) (q (q (q (q (w 0x185c472800110da 0x297a0e6c0010a32 0xabc5b2478d8ab6 0x258432481950f1a) (w 0x44a380010bee 0x1d544bb81cd1196 0x43c5861711ca 0x73600081030a32)) (q (w 0xb8c1e88e230529 0x1a5c1f987b50faa 0x146437d847701ce 0x39e2da80a704ee) (w 0xae230bc1631805 0x1ebc071831d0352 0x125c17182d10efa 0x1a5c2d382951946))) (q (q (w 0x9dc28c86fb08ee 0x17dc4b085b5014e 0x251c59080a68573 0x14640e6897f0e7e) (w 0x22405041cd8002 0x242c073845485a3 0x388c12b877c81cf 0xae607282b884af)) (q (w 0xb8e0008f3b128d 0x29c1718e291195 0x150c47e42e38002 0x2ac47244558a76) (w 0x14644a382e310da 0x156407340ab8002 0x25fc64a88cb0aaa 0x154c0e685190ab6)))) (q (q (q (w 0x327447240e78002 0x242c45542e390da 0x39c07280e304ae 0x25fc64a88cb05c6) (w 0x2ac2ad85590aaa 0x146405384770aa6 0x261c00081cd1216 0x251c4df8b7c81cf)) (q (w 0xb8e18b8a5e84af 0x25fa3c5c31f0f19 0x3c523cbc0011bde 0x32c053479f8632) (w 0x232c30280908f43 0xae40e6800110da 0x1c6c07080011216 0x3a3a15cc7a10f2e))) (q (q (w 0xd4c1868305065e 0xae4472879782ce 0x21b428c80ab01ce 0x40818001039a) (w 0x39e31f8a0c8157 0x2002081c6070155 0x2420e6c0eb01e2 0x8bc0a7409181e6)) (q (w 0x18c3f680b117be 0x2e2c08d837306ee 0x1e340708317023e 0x223c0b38837032a) (w 0xab2117c4f70c02 0x221430085fd108a 0x26fc37086a308ee 0x8be35c86df045e))))))) (q (q (q (q (q (q (w 0x8ba15cc0e507a1 0x8b452e422f8c0e 0x8bc2fa888887a3 0x8be303887b0c0e) (w 0x146625b80e11781 0xcc23c6c4f71b19 0x365c3c647a19082 0x3082117c22f0c0e)) (q (w 0x1ede3788731088a 0x8be303822f10f5 0x21da3e1c16706f1 0x302c43b47d58616) (w 0x181c3ea878d0bfa 0x8be303887b045e 0x47c08d80631e59 0x8ba3c6cd6d039a))) (q (q (w 0x19e2117c607161e 0x1dd46d947d58a76 0x8dc15f47758582 0x2ac40738bf88fbb) (w 0x2242073cc210696 0x8bc00080ab8156 0x1fce186832e8fbf 0x1e5a408c6631b11)) (q (w 0x44b5482b90d6 0x2f2a117c22f0fbe 0x20423efc16701e6 0x20465ef830d0662) (w 0x3b2a01dc32f0075 0x218c68e4841866a 0x218e31c81f2908b 0x1f5243fc0bf1c99)))) (q (q (q (w 0x22ae6b087d596fa 0x3262470c6011121 0x56c7b948f78686 0x24263348b0a91ff) (w 0x47a48ac31f14bd 0x303c08f493381e6 0x26862bf867892a3 0x3a2a4d9c7d31ef9)) (q (w 0x107457349b581c2 0x24263db89089393 0x1c3a4e5c2d90621 0x192c0e549c99392) (w 0x3cc6028a688397 0x1a1c2d649d38692 0x69611581a48d0f 0x3b02115c6b91481))) (q (q (w 0x3cc0e349d589b2 0x276e2088cc2838f 0x3ca24f7c74d16c5 0x5cc6ba4a0789ae) (w 0x18c60fd86309413 0x3c022e7c6bd0b9d 0x1b7479b4a0f8dae 0x9c61bf8270943f)) (q (w 0x22056c27f0159 0xaa413040098e96 0x9fe690828484c3 0xf3a119cd7f0465) (w 0xdf45f742858d96 0x28861bf8f1e879f 0xa0216ec01505b9 0x59c1a94281869e))))) (q (q (q (q (w 0xd8e306836286a7 0x1d1a4e3c60d138d 0x183c0e5474786fe 0x288e0d48abc8397) (w 0x3a82520c32319c9 0x325c75f4a55885e 0x84c300864294af 0x128421085cd0e26)) (q (w 0x150438784e70d4e 0x1d3c35c8b510d46 0x2b623f80ac8b9b 0x3bf216bc30b05ad) (w 0xffc16e4a5985fe 0x13e0b3804e85bb 0x2142531c3431829 0x16a2428c89509ee))) (q (q (w 0x3582535c56d0a76 0x37bc4424a9f82d2 0xab255cc8791aee 0x37bc44281691156) (w 0x1ae42fe86e10d46 0x2c9c40948ab8c02 0x22140ca861701c2 0x180444788ab0e9e)) (q (w 0x8bc27b8ab9063e 0xa0c5d1419590a2 0x1c5437a8862845f 0x181c0ca48518e26) (w 0x1fbe6b087ee832b 0x218e379853b0559 0x1c3a3f7c1690fdd 0x1abc16448ab883e)))) (q (q (q (w 0x25ac0554ab98d46 0x192413840ab832a 0x1fec32b41958c9e 0x4841c183de84e3) (w 0xe8c481811e8707 0x1c4435585d107b6 0xcb40f68a650c7e 0x195e360837906e6)) (q (w 0x357a343c28d0d0d 0x1a1c22a87118aea 0x95e4a3873f04ae 0x2d9a22ac55b15fd) (w 0x39a183c6c5060e 0x39e39d86cd0d8a 0x123e2c3834b091d 0x1cd2343c8f90239))) (q (q (w 0x7478947fb845a 0x9fa47cc56b1222 0x15b42d6427f9562 0x5a43f789038a76) (w 0x11647354a6589e6 0x1a9435982c2957b 0x2b0618f88788d4b 0x2aa16dc2db02a9)) (q (w 0x3cc35240ab8002 0x9fe362827e8d4b 0x1a76355869d0e25 0x37521f3c0f107cd) (w 0x15ac6914ac581c2 0xa640c888f49593 0x13f425a48f59602 0x2b463e787d31d12)))))) (q (q (q (q (q (w 0x2b9a577c43f1331 0x151433c4b018de6 0x17c6924b0f8a7a 0x1ede19b87b69627) (w 0x128a591c8111389 0x96452e4b27806a 0x25b44cf4a5d86ea 0xb124b6c6c30de2)) (q (w 0x2c5a5a0c187030a 0x2d0e1ab8295062e 0x5ec2cb4b5185e2 0x1df42ad83f316a7) (w 0x259c660851d0a5a 0x11f46124b5f920e 0x2c4a320c5930c82 0xb221e0c1c10782))) (q (q (w 0x10d47a64b1384ea 0x12ec500847d1316 0x156c65d8ecd096e 0x7b40de8b1296c3) (w 0xb841868bdf052a 0x19bc4904b138db6 0xc840cd49218c3a 0x14ec2a18de096c7)) (q (w 0x1a4c1ca85c896df 0x55c21d80a08d27 0xf441bc4b798112 0x77c19543d186e6) (w 0x14f42a288fc83bf 0x8b611681f28657 0x1ab43798c4b11f9 0x161c2bf8f8a9743)))) (q (q (q (w 0x2f361258f7c9747 0x2f4617282f50f59 0x2f361ab8bcd06b9 0x157c23e86eb0a09) (w 0xba417d87ac8a0b 0x312c3568d728abf 0x17469246378c6e 0x17ac3598e1280bb)) (q (w 0x262c1d68647062e 0x1b6c25b84bb1402 0x191c5c484b497c3 0xd725c4c72b1316) (w 0x2fbe177829903ee 0x39415a80430975 0x2ffe21e85ea97f7 0x2f821f1c4e507c5))) (q (q (w 0xe12602c1bd01c2 0xe942038019003a 0xe0425a43a58752 0x17dc43b437f86fe) (w 0x302e3038876980f 0x220260ac5f71109 0x9147684c1f8bee 0x37546fe8acd01ca)) (q (w 0x308623e84b6959b 0x30da582c47f1609 0x30a614a827501e6 0x204a5b1c68f16c5) (w 0x20b2616c24d0782 0xd5c616815d0782 0x704164831706aa 0xa5413a87ed01ee))))) (q (q (q (q (w 0xbc461482f10db6 0xf0605f80d301b2 0x223c614c24d1025 0x30b60ad8173120a) (w 0x1de261bcc031045 0xf040524c3f8182 0xf0660a80ab13c2 0x2f2c5a08bdf158d)) (q (w 0x5d46bd87570aa6 0xf425a0c8051002 0x1b0c43d87571626 0x5c2fb8a770a82) (w 0x2fc27486db1682 0x1b0c2a080d301b2 0x2942589c3c101e6 0x2d02528c4e90db6))) (q (q (w 0x1b6c3618a511bbe 0x391424386b50a82 0x2c4c07984e91af2 0x36440e4a518782) (w 0x2ce45f44b1381a6 0xf0452888d901e6 0x386440543c1980e 0x2ce670c88c894a3)) (q (w 0x3645288063136d 0x34f427480bf01a6 0x2b1a5a0c4e90782 0x1d5c6bd82e10aa6) (w 0x20144008b6902ea 0x1d5c1e84ac79016 0x21e45b482e110f6 0x5a400b811f00c2)))) (q (q (q (w 0x15041e086c3158e 0x34c05f8b4109d2 0xa341d243d181b2 0xbc40087570956) (w 0x121c6bc85410232 0x18c2748e45090a 0xf440b484e90232 0x30a428843d19682)) (q (w 0x47c6ce8061102a 0x36442388ad09d2 0x22cc44b831f01a6 0x2bbc2d9451182d2) (w 0x226453787571af6 0xf4427485410a22 0xf462748d3d0782 0x34c06c80f114a1))) (q (q (w 0x37544024511817e 0xbc0904ac79016 0x35e40708169158e 0x13a42888e45090e) (w 0xbe1e883c101e2 0x9dc0a68f4106e5 0x200440587571af6 0x34c06c810b01e2)) (q (w 0x42e2748541017e 0xad400981a717fd 0x22d40e6841904ee 0x154c1d68d7b0b56) (w 0x5a407084b70972 0x11d43538d790a82 0x13a472284850d62 0xf441e0802f0216)))))))) (q (q (q (q (q (q (q (w 0x3c47828846805f 0xf44017854101d6 0x42e05f8e18805f 0xbc45b480c71599) (w 0x174c0a6cdd501c6 0xf464a5894507b2 0x3c44f08ee51109 0x278220cc1671626)) (q (w 0x106470a45118156 0x2212563c5110156 0x2b1c075881d0cb2 0x236420c81670a22) (w 0x7a444245118156 0x23640b384190a22 0xbc45188bf07a2 0x1782017c3c10156))) (q (q (w 0x5a41e0c7530a82 0x1ffa017c02f07a3 0x301442544198f5e 0x14461b0830d17be) (w 0x1c5437a86390075 0x34c252403b8e26 0x2f7c1b081ba8fff 0xd8636b87b68377)) (q (w 0x12823dbc0c71945 0x212e361853d090a 0x201a563c0f313d5 0xbec6394acd81a6) (w 0x2d0628a88fc95df 0x15fc4e28a3f0e69 0x34d43618679161e 0x1e5c51fc33d1c6e)))) (q (q (q (w 0x267c33f87349797 0x2f2c203853d0afe 0x19fe69a833d1c6e 0x25b4389812b0621) (w 0x3134353853d0a2a 0x34e43618e370e66 0x1a22095c6f11a6a 0x1974506820508b6)) (q (w 0x14f40f98c4d0c72 0x304c0958e390686 0x1b0c33f88431a72 0xd0e69a86f1051e) (w 0x12dc14a847518e9 0x21d43cb46399336 0x53c55481569797 0x305a554c08716f2))) (q (q (w 0x13bc6c64b7982ce 0xc341988c3497ff 0x301617888b48663 0xd2e378834b1c71) (w 0x267c57384210945 0x128260ac6f10d86 0x2fc6454c178d5a 0x12a261ac6c30952)) (q (w 0xa82623c5d11e7a 0x161c6094c5381b6 0x21465ef88509827 0x315629e85451dcd) (w 0x3052630c4ed1895 0x31ae2a084e901b6 0x101c00c83850941 0x1ab406c80d3087e))))) (q (q (q (q (w 0xab425585b310c6 0x150436184e902ea 0x13a40ba828c855b 0x6fc1e385ea8957) (w 0x3043e441bf8cca 0x17140558b6915aa 0x13a454643c78b6a 0x150436186f11392)) (q (w 0x1f2622c85a88ccb 0x218e2a084ab0559 0x39ca638c4630b51 0x1b0c38984a505c2) (w 0x19ae335868898e7 0xe22344c45f1cd9 0x3be44844c75880e 0x1b0c50e896d1396))) (q (q (w 0x15dc2d84c7b8a82 0x96c5ef4c8b88be 0x32662c389a0992f 0x2f4203ec57f00f9) (w 0x28fc44a457f842e 0x364a51fc87b106e 0x327e2528119090e 0x2da431c80bf01c2)) (q (w 0x1b0c782803b05c2 0xb4201dc16709da 0x57c409826d00de 0x2c3c2ca82d188b6) (w 0x20dc0b3803b0a2e 0x1ffc3f6403b8ab6 0x303c28881bb16e6 0x13b45c78f0506e2)))) (q (q (q (w 0x1b0c428833304b6 0x145c43d8879106e 0x21dc01d855b0b2a 0x2e3a0ddc87b147e) (w 0xec43c81bb02b6 0x28fc43d883710ee 0xee41b887b16f2 0x6ee2768f05193d)) (q (w 0x128c07880eb0709 0x116e78284ed0376 0x2212288cf051b51 0x121433c403b8076) (w 0x1b0c1a58c731c6e 0x1ffe41b8d350de2 0x38dc178831719b1 0x13b43ff4851961e))) (q (q (w 0x1ffe13b889510a2 0xd2464a8e371341 0x1ffc44a88791a6a 0x304c53147ff8076) (w 0x1f2428c6f11c6e 0x34d44288679161e 0x1ffc41b889510ee 0x10d413883b680fb)) (q (w 0xac455d85db0446 0x3944c5872b15fa 0x3962ad8a93063e 0x16d46548cab0e41) (w 0xc8431885f11112 0xbc4618835706ba 0x32ec65c8ae10df6 0x5842ad8ecd0cda)))))) (q (q (q (q (q (w 0x165428b85108447 0x156c43c887702c2 0x1f433680e50446 0x382a01dc8870076) (w 0x13b406d828301e6 0xee01d888480fb 0xc34185839f188d 0x144c51986ab0d5a)) (q (w 0xb42111c6350d86 0x145c587859502b6 0x21ec51f855b0446 0x84401442238076) (w 0xe7c61a4211813e 0x12a2138c5130d5a 0xe7c3618bf70536 0x144c356863510ee))) (q (q (w 0x38da138c2711466 0x225458781611ee6 0x225214dc27105c2 0x18d4361829b141a) (w 0xa6c2ad833e8537 0xec11182710a2e 0x147455a403b910a 0x154c2ca85971962)) (q (w 0x32ac2e28191190e 0x22242da8ca9078e 0x21ec44a88771646 0x21f444388371116) (w 0xb8436180ab0df6 0x84c32184090c3a 0x204c1318d368447 0x21ec1828bdf02be)))) (q (q (q (w 0x88c138c15b106e 0x84c3218427083a 0x21c0b5809e8447 0xc145ef881304c6) (w 0x20dc447887b15b6 0x190c213841d0ab6 0x109c13882230426 0x27e1098643083a)) (q (w 0x1ab43798c610cf1 0x27e361809f0e1e 0xec04f830b10f5 0x22c0b88028813f) (w 0x165c409844904c6 0x88e41b83f515b6 0x98c045845d0051 0x88c0ad815f1026))) (q (q (w 0x223c43d830d17be 0x22542ad83f5106e 0xfd457386f10dea 0x27e01d809f0d86) (w 0x88e19d86671c69 0x204c131808b0051 0x164c0ad815f0892 0x2f7c1118b1b0b2a)) (q (w 0x21ec5878305061a 0x151428b84ad106e 0x316204fc09f0117 0x5ac61d422382b6) (w 0x166422484531026 0x190c10482150446 0x27142118517161e 0x82644786c3141a))))) (q (q (q (q (w 0x204a10ac17114b9 0x20dc361821510d2 0x1b8c3948317111e 0x2c6c44a86c30e26) (w 0x204a10ac4ad0412 0x145c2ca815f1722 0x21ec1048b1b042a 0xec04f84ad106e)) (q (w 0x11d429983de813f 0x82663084ed00de 0x1bc44cf8ae70842 0x1b0c44788951852) (w 0x8562cb844906ba 0x1b5c3e9879f10f1 0x155457387330812 0x92c37885530ab2))) (q (q (w 0x222c4478895042a 0xc5c1ae86c310fa 0xec04f82e106ae 0x21e210ac09f02c2) (w 0x113464a8a3d0632 0x222c44788950496 0x1554131c21b10fa 0x16542cc85530ab2)) (q (w 0x584170835d06ae 0xec04f82150a2e 0x19c476187d2842b 0x5ec447835d179a) (w 0x32e457085971d9a 0xb8410a81610ab6 0x2f4210ac03b013e 0x1e7c1ad8357048a)))) (q (q (q (w 0x155422688790fa6 0x161c2ca8599192a 0x190c21581f502c2 0x1c4c2118517161e) (w 0x21f436186f1141a 0x2aea138c88f1116 0x28f4568847d0082 0x7cc0fa8b611efa)) (q (w 0x222443c8365037a 0x2d2c50a83170c8e 0x1b8c37a87290e4a 0x1c4c34e85310d5e) (w 0x3b3428b892102f6 0x20dc43e85950b2e 0x5840deccbb1116 0x223c13888951636))) (q (q (w 0x27c10a86c3095a 0x2c645b4409f8076 0x35bc58588790d4e 0x2fc14c41f58d86) (w 0x93c24281f70952 0x191c33386770cf2 0x30941cf87b303ea 0x16542cb851d08a6)) (q (w 0x1e84445887d0d86 0x187410b887b106e 0x3bca0fac99f0c7a 0x191c14980c105a6) (w 0x1cd413b8b6915aa 0x18740fa8553190e 0x21dc444808b133e 0xc3418587a11022))))))) (q (q (q (q (q (q (w 0x223c43d889517be 0x16ec37d887d106e 0x7d604f803b05c2 0x8565b480bf08b5) (w 0x21dc13088790116 0x20dc43d88950616 0x7d40ad82e10d86 0x191c6da837483eb)) (q (w 0x154c409873502d6 0x9c62cc859508a6 0x90433b85871321 0x145c58782710446) (w 0x1e8450689c50c3a 0x20dc447887b112a 0x27c01d81f50d86 0x18f40d18bf683eb))) (q (q (w 0x21c0b582111a9a 0x1124409839f04b2 0x2f7c2ad859715b6 0xc2c045830d106e) (w 0x96419c408790f6 0x21c0ad815f1026 0x20dc447887b17be 0x22e0798be8810f)) (q (w 0x5ae5a5868d0a31 0x21a0d1c4751d9d 0x21e0fa809f0076 0x84662984ed1e35) (w 0x223c5c88adb1025 0x1282111c55b106e 0x88a12cc39f09da 0x88e04381f50076)))) (q (q (q (w 0x9c64568c431191 0xa6e3618c170e25 0xac632284751575 0x2241ef8425075a) (w 0x1124229881300de 0xa6c28b8b0f0b26 0x56c2ad839f09da 0x6fe0df80188537)) (q (w 0x27c01d829b111d 0x21e111808703ea 0x21ea0facd211075 0xec4474087810e) (w 0xf7c1dd86788447 0x1bc104884b0fda 0xe7c27688551e0a 0x16542cb85170892))) (q (q (w 0x145c62b899e8413 0x1cd413186470b32 0x8242a985590aaa 0xd746148357062e) (w 0x21c04f803b112a 0x30a2131c22305c2 0xb842ad835d0412 0x88c043809f04c6)) (q (w 0x1fea131c08702c2 0xa2118c26f0462 0x1664224823102ca 0x204c0b085870112) (w 0x18fc31e8517161e 0x1bc450687131d2e 0xec1a786c3112a 0x88c1318087013e))))) (q (q (q (q (w 0x156c36181bc8053 0x98c111802902c2 0x36c0d64029810e 0xa601488848077) (w 0x33c2043c8370429 0x328c3bc855f064a 0x59c043845b017e 0x21f413b8bfb160a)) (q (w 0x21ec4458837110e 0x21e2568b1b112a 0x2a3c28c84b11401 0x3c144a8409f8c92) (w 0x204c0b8806f09da 0x3cc58b41ad88a6 0x4dc09a8295066a 0x1b6c0d685930b2e))) (q (q (w 0x21e443d809f1112 0x2c6c44a8887010e 0x10940904087895a 0x13b4409808900de) (w 0x1654224845302b6 0x21c28b8b0f0b26 0x12b43a08b1b0d86 0xa443d8755111e)) (q (w 0x18742e540878b16 0x1ad40c587170952 0x28b4629829d0d5e 0x21ec43b830b0d86) (w 0x56c2768cd0835b 0xc2c0d685170b2a 0x221c055808710ee 0x21ec25687411636)))) (q (q (q (w 0x116a043c58b0052 0x2da405f81ad82ca 0xa520dec2f1106e 0x3c1413c8c0f10fe) (w 0x14742258a3d09da 0x21f476685950b2e 0x85617881611116 0x55c0418bfd0375)) (q (w 0x8542a9816501e6 0x92c18b81bd10f2 0xbc44828357048a 0x204c0b0883710ee) (w 0x1cf444786c31d2e 0x6f6378858b0052 0xd741ab824b0f3d 0x204c41b81ac842b))) (q (q (w 0x6f406d86c31d2e 0x2254378873d111e 0x6b6043858b0052 0xe425486a70075) (w 0x28b41418da919ce 0x6f643c883710ee 0xd741ab8d511ef9 0x1f4c07281bd05e2)) (q (w 0x3b342cb866d02f6 0x1c6c2ad8c310ed2 0x1b7c36180ab035a 0x222c43e858b0052) (w 0x3960438161069e 0xd6c43c831d17a1 0x46412080f306ba 0x22427684250142)))))) (q (q (q (q (q (w 0x204c3e9816500de 0x1cf44478e97089a 0x10ac2aa8b1b0892 0x1c1c58785950b32) (w 0x1b0c25680e50a2e 0x222c43e858b0052 0x6ea043c08702c2 0x22627684a50346)) (q (w 0x2240698d9d108d 0x3c1427688151076 0xdfc58281f08113 0x3944cd8bfa81cb) (w 0x396582837f0efa 0x5ee226852d0b25 0x6b632583af1375 0x21c56d82091025))) (q (q (w 0x223c25687411636 0x162c014887b0eaa 0x12dc0208a208377 0x1d044b94041896a) (w 0x1d5444741bd91be 0x117433c41f190f6 0x2ff4158420988ca 0x8241ef8d9d075a)) (q (w 0xe7c0af881300de 0x13b444a884b09da 0xa443d8741073e 0x6ee0dd80870b16) (w 0x88e2aa851d0b29 0x18c00f8453100d 0x17e41d683df00de 0x3c1412c8475096a)))) (q (q (q (w 0x16542cb85170892 0x8c642a84ed073e 0x98e2c587990051 0x9be1a785f90ed1) (w 0x72c12281a90451 0xbd41728bd10f3e 0x21e456a82150102 0x1e142f689d31112)) (q (w 0x204c3e987ab02ca 0x3dc474b83d91116 0x9bc378873d04c6 0x88c11885530ab2) (w 0x162c01486df0d86 0x223a014c1bb010e 0x58401440818bf2 0xe7c78140298376))) (q (q (w 0x229c62188c2810f 0x8c63aa867e8377 0x98e3aa80291796 0x293a137c6050051) (w 0x21d40af801f04ce 0x1e5c00d8011002e 0x7c13381d68537 0x21ac22982b180e6)) (q (w 0x4400b8183030a 0x165c3cb82d18036 0xa4137829b05a7 0x4dc09a8b68860b) (w 0x165428e8c24826f 0x3642de430d8b2e 0x39ec08f8d1f0673 0x1edc072830d02b6))))) (q (q (q (q (w 0x22cc13b84ed00e6 0x1d0466081bd12b2 0xd3c1ec86fb060a 0x6f6014858b03a6) (w 0x5c0c181850561 0x57c3cb801b0022 0xac6014826f05a6 0xb4e4a987b716bd)) (q (w 0x157c5a38c4f0809 0x1edc4fd8b69031a 0xc343e980e5018e 0x2d4c13b8cb91862) (w 0xf642ca82d31d9a 0x9dc5fd8b05069e 0x367406c8806831b 0x13b473d882d1a3e))) (q (q (w 0xb4e0ad807302be 0x1904182c6491d85 0x164c65c87d1184a 0x75c04181b48677) (w 0x99c0388b490142 0x1edc4fd88250316 0x112419d80e5018e 0xf640af81370b26)) (q (w 0x56c13b8bfb0552 0x9bc37d818d05a6 0x1c615881bd0052 0x165456d85170111) (w 0x63606c88468113 0x270c73d8d1f1b3a 0x2240af881500da 0x9bc03888ad02ce)))) (q (q (q (w 0x162c0e986c30156 0x31c34940718052 0x2260c782990526 0x3c144198a971e2d) (w 0x330422984ed00e6 0x145c16887970e82 0xd3c37d85970b2a 0x2f7c1b741b58052)) (q (w 0x38f413381b1037b 0x21d40af89e91066 0x56c14d8741119e 0x209a0dac029036a) (w 0x205c41285f7013e 0x36456642d395b6 0xcfe07989b88677 0xd3c65b807309da))) (q (q (w 0x47c026880a86cb 0x1365098f051a3e 0xdfe2768f050df9 0x1c941ca866f0b89) (w 0x1a5434686910f6e 0x30c43d387c10082 0x27c76685971972 0x5c4050804d06fe)) (q (w 0xd94169826700da 0x165c2ca84490a2e 0x6f2020c3d916a6 0x136133806d1552) (w 0x57c41680f3066a 0x162c37d886b196e 0x71a0dec15b069e 0x1cc73d811f01b2))))))))) (q (q (q (q (q (q (q (q (w 0xd960ad8a1305a7 0xfec41381af0099 0xcd45f481a70372 0x162c256815f01e6) (w 0x6f41b2815b0e36 0x12b437d82b10082 0x6d438d80290156 0x6ea020c07104de)) (q (w 0x229444b809f0bee 0x9bc0da804104e2 0xa42c581d300e2 0x1361a188e88083) (w 0x1de47798ce30f59 0x8c10d81f70632 0xa4c1ae835713b6 0x3942038c27716d2))) (q (q (w 0x226440c81cd01b6 0x6d606c8800835f 0x21ac4568a3904fd 0x328c072830c8377) (w 0x59413b845b017e 0x3c142298819035e 0x210c46f88db11c6 0x1041ec80290d86)) (q (w 0x165428b859704de 0x2fec178807081cb 0x2c142ca83d904ee 0x15fc10a407181ca) (w 0x28e422d41af84fe 0x4e45e841bd90d6 0x22a409cc7d3042a 0x6f42258e7b01b6)))) (q (q (q (w 0x6f61ec86c30156 0x3c1459980f10239 0x1cc4568a3909da 0x35fc0d7427190d6) (w 0x205441480db0fa6 0x594138844b08a6 0x1b0c0558223037a 0x3b342cb83d90052)) (q (w 0x39403885950a2e 0xfa42e4407184de 0x23a4719838d04be 0x16d40db84ff0942) (w 0x23744008c09013e 0x206408e85f701a6 0x1cc78284531172 0x236c4f888b511c6))) (q (q (w 0x3dc08e409f9086 0x28e42768f051666 0x21ac4648073115a 0x12940d1811c81cb) (w 0x23d20d1c4ed00e6 0x86c05f895f198e 0x4742fb83570c72 0x13b4178890501e6)) (q (w 0x259c464807301ca 0x472072c3d912a6 0x13b4039863901c2 0x25cc4f688c4835f) (w 0x266c3928a3d01c2 0xa5413a868f04f2 0x92c33881af017e 0xbc448283570436))))) (q (q (q (q (w 0x1cc59241af87b2 0x28bc4e188151822 0x6bc0d180db01b2 0x88c072844b08a6) (w 0x3b3428b8071013e 0x1b0c05585970b2a 0x1c613780410052 0x39ec06c81cd023d)) (q (w 0x56c0b089f100e6 0x1c402080290156 0xbc40638b688083 0x1042ff802880e3) (w 0x27e3a0829a8083 0x60c0c28edd003d 0x7e00d8011002e 0x3c1406d81cd0239))) (q (q (w 0x3964f8889900e6 0xb4a0d1c4ed1c59 0x4aa0d7c15b09da 0x210c361873d0696) (w 0x38e07189748257 0x6f637d8cc11055 0xa6e0e98d131165 0xac6306860f12b9)) (q (w 0x238a169cbd10429 0x80c3cb41bd837a 0x217c64e42038e82 0x8c4095430d91ba) (w 0x904536412b851e 0x8c63a08a4f133e 0x1df4243803d0711 0x2da405f80c1094a)))) (q (q (q (w 0xad4159821f15de 0x3bec1f987b701c6 0x15542ac855b0a5a 0x210c782851704ee) (w 0x317c11889f111b6 0x166428b812b037a 0xf6401486c30156 0x132095c0410ab6)) (q (w 0x30aa026c73d04c6 0x3382118c16705a2 0x2bbc194808905aa 0x38c15a82b3043e) (w 0x1ef43c187c50f6e 0x236c46f8c251df6 0x1634229844d0462 0x15541ec80ab0256))) (q (q (w 0x156c02681bd04ee 0x1de2044c0290082 0x2da4097855f015a 0xfcc1278e3e815b) (w 0x1dc43be818f0f62 0x2b409980c10526 0x317c56a85b506b2 0xc32056c2770f6e)) (q (w 0x236c0af80ad0bee 0xf640448591013e 0x1340de85550ab2 0x17fc01480410ab6) (w 0x1db42cc404d8052 0x145c0de815b02ca 0x39406d8d070f1a 0xa6c44c84ed1086)))))) (q (q (q (q (q (w 0xa42c580ab009a 0x136020855b0aa6 0x31cc1ab86a71079 0x1cf467684ed05c2) (w 0x22613b86f10d86 0xc7418c81f70f5d 0x14b41ab829307e6 0xac413b890505e2)) (q (w 0x15642a983d90112 0x145c02680410aaa 0x113c72a40898b32 0x259c04fced90f4a) (w 0x338c2768bf0815b 0x113451e894f000e 0xc7418c81f7015a 0x2da41ab8293017e))) (q (q (w 0x9dc1ec890505e2 0x1b0c044826f0bfe 0x1042aa85590052 0x1e0268161009a) (w 0x123c40386a91d3d 0x47469180eb01e2 0x28e40dd853d0a8a 0x22637888ad04e2)) (q (w 0x20a406d81651cf5 0x3dc409c40ad9152 0x22474b80ad0257 0x2ac30284ed00e6) (w 0x15641ec80290d86 0x13437880410aaa 0x1e0268161000e 0x26e468f83391cf5)))) (q (q (q (w 0x13603984ed02ce 0x23a40b0812b1ec5 0xa40038973009a 0x15542ac855b07b2) (w 0x6d408e40078082 0x3cc27f86a5163a 0x22d403983490dae 0x1bc4361820313e2)) (q (w 0x2b605f8b428113 0x6d636b80f3023a 0x116c03c85170279 0xa5414980bf0046) (w 0x5943c1827905aa 0x92c40b83f3147a 0x20fc4648e971ee2 0xd5c10d81b5118a))) (q (q (w 0xf64361890505e2 0x181403984ed0de2 0x1c04485550ab2 0x6d605580290082) (w 0x211c0ddc34909fd 0x36c06c80d3145e 0x2e7435a8e9e837b 0x71c07983a1112e)) (q (w 0x13b403981bd023a 0x2ac0448161036a 0x13fa044c0070052 0xbc44028357062e) (w 0x47406c80d3146e 0x13407988e9035e 0x22446784ed00e6 0x2ac020855b000e))))) (q (q (q (q (w 0x12bc2ee40078052 0x4c1c440298d22 0x13600388848083 0x22619086550e4d) (w 0x13942a086c30c6d 0x1a245358678835f 0x139423581af0ea6 0x3d1a0d7c04d0a82)) (q (w 0x13a42d9843f1206 0x6d62a081750956 0x223c4438a8f1129 0xab41cf884a837b) (w 0x5d42558b7d0cf2 0x80e27285410eae 0x2a1463586a718f5 0x2d8c14a42318e7e))) (q (q (w 0x2fc51682f111ea 0x6f41d9816908b6 0x2ac4438231112a 0x222c41b887d0d86) (w 0x21ec2728541111e 0x6bc00388850406 0xb241718894837b 0x15c43c85530e7e)) (q (w 0x2da42d585b300aa 0x18c1788c2d07be 0x1ad41c480bf1c62 0x215442588770d4e) (w 0xe7c40d885907c6 0x3c14101887b037a 0x15040d7888f106e 0x6be003888509ca)))) (q (q (q (w 0x22220dec87508b5 0xaac58941af835e 0x1cc00388d91c56 0x5e2101c1af09da) (w 0xf44101417982de 0x9be3ab886284c7 0x271c40c84510ce9 0x63c174805d147a)) (q (w 0x34c14b82951002 0x317413b8359017e 0x3cec0b481cd116a 0x2d9476183ad034e) (w 0x150478281ad151e 0x238c32485b511be 0x39413788e911b6 0x2ac274826f0462))) (q (q (w 0x80c2a083d9035e 0x18840be405d84c6 0xaca072c6751c76 0x1de43cf8215136a) (w 0xbc40388b690182 0x42c13b85a700e3 0x5f627689451282 0x315433385871e5d)) (q (w 0x228c06d827f182a 0x215c03984ed02fa 0x6bc02e83d90c0a 0x5f6003893d15aa) (w 0x1cac0e6c4b31d89 0x252c3248a8f063e 0x174302894502fa 0x5f6003893d035e))))))) (q (q (q (q (q (q (w 0x1c45f88570121 0x80e17888fe8123 0x1f471e811f1146 0x2d944f081a700e6) (w 0x2444a5864901e6 0x1b0c055817d117e 0x6bc02e8605128a 0x1c203ec007127a)) (q (w 0x9dc2d389e100e6 0x25144a080ab0216 0x24f456a83d90c0a 0x1c2c6734071800e) (w 0x30341c685c90316 0x1c445180db13c2 0x1c49e85b50156 0x2c4c079811c80e3))) (q (q (w 0x6ec2768073000e 0x1f43b48071117e 0x1c302834f0dbe 0x3522038c1af00ba) (w 0x1e7c3d4877901c6 0x12cc52f407d8632 0x42c0de4091951e 0x24459c417d8d86)) (q (w 0x37540708c5d017e 0x15040b4817d063e 0x297a048c3d10552 0x1c320beca8f039a) (w 0xc7c45981bb82d2 0x5cc6018832837b 0x25ec459870d02b6 0x22b4600817c839b)))) (q (q (q (w 0x2440de81cd0376 0xd3c0d783d10462 0x24603884e900ba 0x1cac34584b30bb9) (w 0x192418f8ec50e4e 0xf44118895312b2 0x1c41a784e90122 0xf44038409180ba)) (q (w 0x6f6069825482fb 0x3cc0528b8b023e 0x8c446784e902d2 0x1741a781af09d2) (w 0x7360be809100e2 0x295c77081f71789 0x2d9476183b3138e 0x23143248a8f035a))) (q (q (w 0xc8479d85b51192 0x33c07242318636 0x2d9476183b30aa6 0x2a3c52f81ad02d2) (w 0x3cec46488c50c92 0x33e2a084e90462 0x2e2c08f80d30ac9 0x23040b480f3014a)) (q (w 0x2f12067c4e9019e 0x33c0e640e58496 0x1740d7809102fa 0x6bc2ff807107b2) (w 0x1c62ba8ac880bb 0x92c17782351789 0x23743ab81b48123 0x33e02e8007127e))))) (q (q (q (q (w 0x18140bec73f0cc9 0x1c49f81af12ca 0x23ec0a641b580ba 0x230a067c0cf00ba) (w 0xf444af80cf1e76 0x6bc003893f036a 0x6ec45340cf80ba 0x17449f81af019e)) (q (w 0x33e0d785ff000e 0x1320a6c267160d 0x33a026c0cf0bee 0x5f401741af8bee) (w 0x134067800707a2 0x1c5c60e82a4800f 0x21cc0df8ab0805f 0xe641e8802f106e))) (q (q (w 0x1ab435a86b1090a 0x36c7068d790d4e 0x150406786c309d2 0x17b40d7804d000e) (w 0x2b0444a4007819e 0x1bb41918728805f 0x33e2218668809b 0x2ae426782370bd2)) (q (w 0x1b5c39987350d5a 0x15c426c84c482fb 0x6be36e8b5d0d5a 0x6d64ad85f71115) (w 0x1c0a0ddc06b0b11 0x4b43e841bf8a4e 0x17742ef8043076a 0x184430781dd07da)))) (q (q (q (w 0x355446f412d836a 0x375c26441b59152 0xc5c2a9872a839b 0x131a118c2bf143e) (w 0x1a7c2624235820e 0x95608381cc846f 0x125a131c6bf1485 0x14e42d5426f9556)) (q (w 0x105c03c42718ada 0x9fe178829880f3 0x347214dc75f1e39 0x2ebc5bf8bd90606) (w 0xab639f8bda8557 0x1bcc23588591391 0xf4c26342b18a76 0x16b4541814105a3))) (q (q (w 0xac216ac53b0b52 0xac6492878f090a 0xac405582d5126d 0x2722158c53b0b52) (w 0x14ec35c846b0bfa 0x14ec2d482b10de6 0x1c4c170835c8563 0xb544828a3485ab)) (q (w 0x207c2358923049a 0x1bcc055800711aa 0x193449a42d58a76 0xb4446b882105c7) (w 0x56c15882d508d6 0x50417085a902da 0x14ec38985ad02de 0x11ac17142d18de6)))))) (q (q (q (q (q (w 0x2a0c46b882105c7 0x1bcc38982e105a2 0x56c0b782b105aa 0x14ec2d485ad02da) (w 0x228417882e285a3 0x50426488d71042 0x1a6434f86c50a2a 0x5b415882d505a2)) (q (w 0x56c2d486f302de 0x235a0a0c53b0b5a 0x27ba158c8d5000e 0x1a7c71c42d18daa) (w 0x61c0c486b685ab 0x1d5c26c81408313 0x2ac45042e38ad2 0x1c440430d913e))) (q (q (w 0x3b5a19cc0ab0653 0x2ac3fe43438ad6 0xce4441434b800e 0x214c513888286cb) (w 0xb8e0b782e30eae 0xdfe4368a271121 0x139c4208a271101 0x1d5c1bf86d113fa)) (q (w 0xdfe17180ab02de 0x1c4278a270671 0x5bc17180ab06fe 0xee426242e38eae) (w 0xdfe2b787c88673 0xce21d9c0ab1105 0x357a19cc56f09b2 0x19e41dbc4d90ade)))) (q (q (q (w 0x17c47a343c796fa 0x1f7c5ef43d19a46 0x13cc0ba87570cae 0xfb65c1885287d3) (w 0x22021f4c0ab07d2 0x37a1f4c3e90a82 0xedc08d8b8b003a 0x1016279817501f6)) (q (w 0x10141d9c3b31101 0x150417184f316fa 0x5d43ab83e91e4a 0x347c00880de87d3) (w 0x1cc4308a2705ae 0x5d43ab854107d2 0x1b7474a43e989e6 0x37840558cf9080b))) (q (q (w 0xe141c3838914ea 0xa34203801d0026 0x13cc0d98b7d07d2 0xb8e0ba82e30eae) (w 0xfa667c80ab1bc1 0x1b6426286b10bd5 0x107636a8d02882f 0x502213c6b91aad)) (q (w 0x32c5b444358ad2 0x8de34c8236887f 0x1d5c26e8435078d 0xb5c06f43c782ea) (w 0xe1453a83c710c2 0x6400e84070712 0x137421a8b7d0026 0xb5e3ab8175076e))))) (q (q (q (q (w 0x1caa1e3c6a3184d 0x33ca227c55d0c9e 0x11465ac8c910a0e 0x1196313861f1de5) (w 0xd7417c82f11161 0x1b542b8834c88fb 0x1c5c3788768869b 0x1bc40a448f8e2a)) (q (w 0x12be19a89f28953 0x12c635086b51ca5 0x3ac3bf81270625 0x90c1228c8c824f) (w 0x22f405588ba8487 0x144600088d6848b 0x144e3d787f70c65 0x98e27a875904c5))) (q (q (w 0xa6a28cc2891a39 0x1c48c429b82de 0x3cd414c452d8156 0x21c12c80bf0d62) (w 0x1c0c38085170c3a 0x3e2a299c39f0d8e 0xc322b2c5810af6 0x47a186c8a1000e)) (q (w 0x181c436457f934e 0x4400b85878fda 0x1cec48445898036 0x1b0c0c445918d9a) (w 0x13742d845bd8906 0x172600588048b8b 0x10722e5c9cd0ac5 0xc7c762441d8ae2)))) (q (q (q (w 0x17ae2fb87ec8bd3 0x217c00b80110036 0x128c28b87048c23 0x17ae2f5885e8c63) (w 0x2e1c41b8605100d 0xa5434785330fe2 0x6c05f80db108e 0x1fb2299c0170022)) (q (w 0x61c67346338c0a 0x2e3438246378306 0x1814435861f1afa 0x211c3ed87f1106e) (w 0xbe427685330c6e 0x21c40c180010ffa 0x4400d88010696 0x18c2299c589002e))) (q (q (w 0x1ed2318c38d0b86 0x2a4240800d0762 0x21944248ccd09fa 0x2a942e4400d8b6a) (w 0x18c4667862b001a 0x135c13b8ab30322 0x4440482f90ffa 0x202a006c0170036)) (q (w 0x202400683b19706 0x3600b801b0022 0x4400d8b690761 0x2fc00643b1802e) (w 0x4440482f90762 0x31f2006c0170036 0x14f420383b9134e 0x202473a84d71882)))))))) (q (q (q (q (q (q (w 0xec6008801b002e 0x6c36e8b691015 0xe2a240c0170022 0x5c008801b0772) (w 0x13142c184068717 0x12042de86f30716 0x1b0c17883b1017e 0x184400688711cea)) (q (w 0x1ff426b84831002 0x5c00d80111012 0xe2e2ff87ec801b 0x4400d800d10b6) (w 0x18dc41d400d802e 0x4400d87fd001a 0x35fc41d400d802e 0x101e00889a68763))) (q (q (w 0x101c3b782cb10ad 0x1b54378818908ea 0x6c404800d017e 0x7a0c4c0170022) (w 0x37f41ab824102ba 0xc4c0c48875063e 0x78c41b81f505c2 0x5c405880103de)) (q (w 0x201200fc0110036 0x13845528189934a 0x1b14438853505f2 0x2004404801f0d3e) (w 0x5c008883b001a 0x390c42b401f8036 0x201c28b852702b6 0x34bc55283570aa6)))) (q (q (q (w 0x4400d831f142e 0x6c2708189002e 0xa7417080170022 0x200430888710306) (w 0x1b1400b80110036 0x202c00f83b10d3e 0x5c008801b1012 0x2e0c41d8533001a)) (q (w 0x6c00885331012 0x18f42e8401f802e 0x20040658a508313 0x3400b80110036) (w 0x36299801f07da 0x2da200fc4331479 0x11ec07441e3817e 0xb2e23d849683df))) (q (q (w 0x20da189c4e1098d 0x340b388090c32 0x6c00b8011134e 0xfb605f8e408763) (w 0x4400d86070fd9 0x39ec41b4407802e 0x243402e887107da 0x5c008801b080e)) (q (w 0x59c1d882770ba6 0x42c4405d801a 0x1761d8805d109e 0xafa1d8c53f16f5) (w 0x1744058335038e 0x61400b80110036 0x44d3405d801a 0x61c0c18ce7109e))))) (q (q (q (q (w 0x18643f641c78022 0x20240e383ed82ce 0x60c673884f0002 0x5c008800d030e) (w 0x125a0c3c83b0036 0x1740c341c795e6 0xc2c36281f480bb 0x1742c341879076)) (q (w 0x17600b80110036 0x7d63a685710b89 0xe2a203c05d0bd5 0xe2e00b801b0022) (w 0x12062ef8d430bb9 0x5c00d8011080d 0x5e28d8d288023 0x2e0200dc52f0e09))) (q (q (w 0x106c2d6440782de 0x14ce29c85ac89fb 0x1c122c3c535038d 0x11b459d44938926) (w 0x137407a8a788b13 0x171600883870b7b 0x3b9a2e4c4e10995 0xff420185c502c2)) (q (w 0x20122e2c01107ee 0x1b7436a880b063e 0x269c2c284ce8bd7 0x18de4d384ce8c23) (w 0x18e659882f1108d 0x12b41c483870c21 0x132a308c0110daa 0x441c4838701ea)))) (q (q (q (w 0x297c406463f89c2 0x20142a9863f0db2 0x2b3c405463f8c22 0x131426386dd01c2) (w 0x441c4838709c2 0x190631f8611100a 0x1ff426e8aa71dcd 0x18e412584c7147a)) (q (w 0xd5c1ad80e10866 0x140c6a382b30bba 0x264c672868f0d16 0xe141bd87eb0c92) (w 0xff41fb85c5070e 0x190431f80110806 0x18da159c611100a 0x17162568389070e))) (q (q (w 0x1b6440582b31019 0x4431f85c50dba 0x17ac4d385c88567 0x441c483870566) (w 0x12b44d342b3895a 0xacc1f68c4c8b8b 0x441fb840307fa 0x1a4424a43ed8b8a)) (q (w 0x359a2e2c4130902 0x1f3424045c989aa 0x1282308c7d70bd7 0x63c72346378d96) (w 0x72a17ecb2f05fa 0x19d40c786e70a6e 0x32a41758b870e0a 0x1cda0e5c2ff0c3e)))))) (q (q (q (q (q (w 0x72c40646398e9a 0x1cc1ef84490bee 0x13b425086c31006 0xe141bd85ff0fe2) (w 0x1fb40088389070e 0x24341a5854c8c7f 0x100c1f68cf90c0e 0x1fb400883f707fa)) (q (w 0x72c3f8463f8c7e 0x1cc1ef84490bfe 0xdec31f8a751006 0x1fb41c48387070a) (w 0x1fb448084ed0022 0x33e43f581028397 0xfdc1fe840307da 0x72c3fe87ed0022))) (q (q (w 0x1e541ac87768397 0xb8457481931016 0x62c37480271e92 0x2c4465985b50e0a) (w 0x1fc4406861f1836 0x3b9c29785ff0bee 0x1ff4365880309ca 0x181c486834b014e)) (q (w 0xfdc1fe83ed19f2 0x211c3f580110806 0x29c3fe8b9d0396 0xfb467c8389070a) (w 0x441fb83fd0806 0x2a2a0c9c1cb108e 0x64c3f641cb89ee 0xd2e27a8a428327)))) (q (q (q (w 0xbb418082b71479 0x3a9215bc5370a46 0x398a1bdc6a10d32 0x15a473143ed8ade) (w 0x19060ba89d68c7f 0x129a321c73f0281 0x14c5c9464d81b2 0x2e1a029c28317a6)) (q (w 0x1b945658ef7056e 0x35c40442b78c3e 0x3dc404465781a2 0x36c6d5466581da) (w 0x18403488088ccf 0x16d42c78ca68cff 0x348c00981928d13 0x118c718801d0d27))) (q (q (w 0xa342d9856b0d3b 0x1a9627887450b5a 0xd742768e1511d1 0x4f40798079012a) (w 0x1e0c5f28125119e 0x3bec1f987730f26 0x244c4b98599081e 0x1c0c373868d1902)) (q (w 0x31c3828f7503fe 0xa3c17f8ef50182 0x225203cc5590a5e 0x2f9446780f31ca2) (w 0x244c4b98efb0ee6 0x25ec2fd8894812b 0x254315862512b2 0x31c38287030d1a))))) (q (q (w 0xa3c17f8ef50182 0x1e40af88330a5e 0x25643158747096a 0x1a344b989650bfe) (w 0x225438287030dce 0x3bd405f80c70182 0xbfc52c8929051e 0x17cc4bd40798a5e)) (w 0x17bc4ac40958c3e 0x1c1444a8079012a 0x3cc52f05fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,1491011),(2,32040223829836485148057604),(3,139102516093015),(4,9408924951217222000800),(5,17114521813),(6,1573027),(8,163),(9,119860593524869),(11,68726725288027),(12,119860593524871),(13,68726725287996),(14,119860593524883),(15,2150170653798176453410861072367660),(20,495452590235639891),(22,972868239959949445),(23,1144014372185055295),(25,604186074244249544311061151885),(27,7342691439533838475398),(29,9076897079684448559266),(32,65894242622850079749456006),(34,125908847091925),(37,999917878961578119),(38,69825297080375),(39,999905232430735528),(41,1148524020133961863),(46,1335399),(56,9408920465212465315952),(58,3394583748518380445701),(60,9371513511723487911989),(62,1182079706313987707294388824990926874981056516),(64,15369306224),(67,125908847075476),(68,572024229798092847),(69,12953510054),(70,1139543209829392546),(72,38387564200831633959829549),(73,62128782958640),(76,119859452272786),(79,1248986026960004440160805156375748569702187052),(82,123709555138708),(83,92914571714612),(85,16979255381),(86,609121813219348758730610483232),(89,74356059200793093166407842),(92,9408979025203170083004),(93,1108005919353659542),(103,1080995317645107374),(113,14647106643980540108804),(114,4685981960860659621933),(115,77078356174456123116920994),(116,10256777048639016419346),(126,8412526014271543156788),(129,92915846799445),(133,81917978796085),(135,1031427681043259561),(145,9002997515050206584980),(147,76170185813492082727551123),(148,8302034753247350751377),(149,2292174757820739149429402396712992),(150,7181353014),(152,105015642783906),(155,51130982113313),(156,2292174755704676234238833056997408),(157,9076798003793396162710),(160,9445872500154973249752),(166,869299194304995473),(172,572024780225306694),(181,6752080350259691896919),(188,9445818456959310536897),(189,62128917299277),(190,633902377990552206066352316566),(191,9002984003701568602245),(192,136349576364152),(195,139101174259764),(196,76473561133181838802059428),(198,7859123705256610938932),(201,80273342496881),(202,38387564236863727164506116),(205,572024230469156911),(209,117109330985108),(210,126455716831369),(214,508963389520404559),(215,9408852905718818807991),(217,123707340357767),(218,7084360440965059412075),(221,118761551216773),(222,76774648619694612699709566),(223,563017030140862524),(225,105014636109975),(226,1035923583082487942),(227,563000536660934676),(228,140754200223925),(229,140204444647617),(230,74357129233564151049543830),(231,123709555024007),(232,69827377856572),(233,1008923427472842921),(234,4686036006804967432240),(237,10067542161),(239,38085074311363111413989420),(241,81917643251765),(242,4612194984565687418948),(243,53332018733109),(244,92919471177863),(246,869299743725289634),(247,84023517686049007905202226),(248,1157564203730337856),(249,102266259734690),(250,9408852905719489896608),(257,105014165512245),(260,119860794556561),(261,76171329511625752231428244),(262,1148557008100139191),(264,1098995420221636789),(266,122105677222655503660146720),(272,30239925592079),(273,53332421566496),(274,990910679573176468),(277,1148557009912176828),(278,860289795288826018),(279,136901949841589),(280,65289927183391671882604654),(281,9076897063191639670932),(282,999917878962077879),(283,1103503968993730758),(284,35738289086496),(286,131957436235919),(287,1153027619626958993),(289,2150158271677774314969489882882095),(290,1139528367697477686),(296,968366839355850900),(298,9076798002144061407415),(299,77078356169945372502720608),(300,1099004217925476562),(304,1148557006153900192),(305,1121528813467394229),(309,2150158270771006118244577152696359),(311,414377898989232148),(312,8302021240249244057760),(313,572017632124346423),(317,1135000024628928636),(318,508960090515800081),(319,35737684967444),(320,76170628539850152043577456),(322,66498779337645340180627590),(326,9445746396616225054880),(333,1085491218207924393),(334,103366241058964),(339,77380587377131808972079252),(341,77380144799395826363547808),(342,631425893449107672498691563726),(344,9335016377178527531072),(345,7932757550916841644097),(347,4686036006805168758850),(348,463918595878346759),(351,104465886920854),(355,9076653868809680478247),(357,50583239294995),(360,1148555359034204353),(361,122105677222655503324528672),(362,633901773896568270827745034402),(363,139103322169537),(365,8191210156572640805006),(366,122059683528839),(369,139103321989303),(371,68726725025851),(373,68726724976693),(382,563012082606710829),(386,572019281995980887),(387,1139536062601142440),(390,1139528365549494324),(393,122060220711062),(404,1139503072822354004),(405,9335169515514951745656),(407,106115691282594),(408,77078356160951919358484642),(412,1108009217821393103),(413,1080981018557595760),(415,118760209309832),(416,1148522920622260386),(417,77380661420837475651690679),(421,1153058410180911287),(422,1148557008301646014),(425,1153027620096778402),(428,508963389318815791),(431,53332018855968),(432,9445881522746383933623),(433,309519165997544756919495245870),(434,139102583586937),(436,67627347927078),(437,1148557009173881015),(445,134702456709255),(447,9445746396616225120463),(449,68916926151806324590248072),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,1876131),(456,414377900129812485),(457,572024227046481959),(458,1459212463857246212),(459,1459221259950268420),(461,125909182636167),(462,972890232742617221),(466,1031444175731146949),(469,1148557009912430780),(472,9445746394417000456352),(473,139102583947432),(474,1468220762757849094),(475,1153045214095073440),(480,1139543211977121952),(482,118761685901447),(483,1130522268155822230),(484,69823657410009289765077124),(485,1035945575865442438),(487,32040223973969267557703684),(488,981897982155554918),(492,67),(497,1031448024491663508),(499,98966181019700),(500,9335034403677772824780),(501,1513271053555212304),(502,74357239914028594649227399),(503,1148555360644874433),(504,572025879736918108),(505,15053020595190753755202),(507,923326993851793540),(509,572019281996005414),(510,932334193106534532),(512,118207567528072),(513,986377388634980484),(514,972895731106496695),(515,9445746394417134698689),(518,563017031214809165),(522,15053034108739421585474),(523,71939609662750368669941926),(524,277332120402588641210264829996),(526,1148557009174143191),(530,66800826099900788803485832),(531,140754468937943),(538,9445872500154771898583),(543,46733271162933),(544,9076770979996205965462),(547,563000534513369133),(551,572019281593229374),(552,334874573355119859337430002200403122479236),(554,572010484829167648),(555,831929559901757939104627564577),(557,9003002016997144002708),(562,2535581007851001123897026340339718),(568,81917978779698),(574,1135006066506334240),(576,12027772588649064611918),(583,5132063721736688662495436910100668),(585,4612172453921019101205),(588,9335065932723052249140),(593,990910679573102740),(596,98965240840208),(597,9445746396616023728321),(599,968380035039117462),(600,972894631259168916),(609,69521167678161807717236870),(611,999917878962077846),(614,140202229817479),(638,77379554490087315038904480),(639,104465886945415),(642,572007736318550042),(648,963875881494421568),(649,307042076882518952194490089516),(652,8892199938873414262946),(656,563009331411722260),(662,1139533859148005463),(664,572019282331312175),(665,77379554490088964776173728),(677,138553499295956),(680,138548599619708),(687,1819512527668027438),(690,9408843898519966613556),(691,311992929939422362203222278210),(703,972865489570136150),(707,68725181480980),(708,1013430876867133585),(711,56631426015279),(712,77078356174462170967818414),(718,5172633493308612027649046307143830),(721,56631627382820),(723,454899300049502253),(731,1121517267924459668),(732,15436906723),(734,15101255878),(735,4501496501875354517541),(738,6612337910546116370023561327919181),(740,9187446939739324186772),(741,262472306053458114634320543810),(742,139104932864213),(743,1153058408100176040),(746,139648111247486),(748,508960090381361169),(752,1153054010859290784),(754,69827377668149),(756,572017630178107414),(757,14647210247115820941390),(773,212945636320753039272520499204),(776,2231327530823468069538875275051074),(778,103912238432364),(779,508960088569397265),(780,118208842694806),(781,118208842612884),(791,277331515939669825596911108140),(792,534854477731978009061391564837),(793,132500950139012),(795,8117540287063797563573),(796,631423475597468443238395732137),(799,74357239927539943622721671),(800,9408852909568586088641),(801,9408979012007554146520),(802,1031443076219551892),(806,9002984002601856041093),(811,963869836059918422),(812,972870438983204997),(813,68725181440053),(815,563003286044188689),(818,963870935705747542),(819,117110606307506),(820,1080995317645164718),(821,5192925804921273132636621099106478),(825,34156176231221088620085280),(828,119860593524904),(831,963863238788849750),(834,77380144799410672119685280),(835,604183655912792297256621621396),(836,463926291318824992),(841,8855419053362740609158),(846,1080987620258488526),(850,9408961005855583207584),(887,972891882010476677),(900,140204444147890),(904,9445881507353825239200),(906,1153060608667254972),(908,9408812373322977894598),(919,633902378359595187678180262094),(922,1153061708313116862),(923,633902378175100719843279036585),(931,262474421489161483201370275844),(944,140754602934455),(951,53332018872340),(952,1769950938648330244),(953,1787965337157812228),(954,5192905994554511962466671706652840),(955,1751958533056086060),(956,1823994134176776196),(957,3318039),(960,17614360195764928077432756408097587204),(963,9445881521099398504670),(965,38387564200849228427698231),(966,972883084776308800),(967,139104663568468),(968,3350807),(973,88517196365909),(975,14905446628856175190060),(977,91816603738182),(978,1769972931565568044),(979,14352044320389790793794),(980,1783483730447679532),(981,14499618272979467206722),(982,1819512527466643500),(983,1842030525603495980),(987,55528894382085),(988,972894629648466067),(991,16174612582),(993,140750441906352),(994,3252549),(995,3318085),(998,3252551),(999,3318087),(1001,14942340130748496445506),(1002,633901772974235573491680477344),(1003,14610298737421724516418),(1004,92368641204257),(1006,1076464776828543126),(1007,140750441865391),(1009,3318097),(1010,9445881516150522241214),(1011,572010485164728352),(1014,92368775725188),(1015,9445872500154704789672),(1017,1139516821416157346),(1018,33853944789819434383802372),(1020,15503909011),(1024,864771401797632064),(1025,1134987379439861884),(1026,1143994578694602878),(1027,1080944183911415920),(1028,963850593599782998),(1029,819735405523927094),(1030,1035908187637710950),(1031,1004372544080191591),(1037,125908847075509),(1038,1008886589873487968),(1050,1121518367436087446),(1052,127008023134358),(1058,633901773564567400001813487778),(1059,810728206269186100),(1061,1139531116745236676),(1062,99515802632276),(1066,15369674899),(1068,1031448024491663570),(1070,131957302001805),(1072,123706400833684),(1075,3726679202636424126496),(1076,62128917299217),(1079,968374537145360519),(1094,563017030409134125),(1102,69521204589670400959856808),(1109,77380587633871627314897093),(1115,1148555906575147156),(1123,81920126541909),(1128,118757994446983),(1129,98967388815412),(1136,16174612600),(1142,567041827846159105529970335794),(1144,68726255427661),(1146,2150185501824687082370019671310342),(1147,140200551743650),(1148,77077323039681759478710324),(1150,1117012568181407864),(1153,9445872500154771898528),(1154,35737685065760),(1156,633902378470275652120437309614),(1158,1116972980930379896),(1160,1148541615004549255),(1162,4685981958111276572727),(1177,118759538032776),(1185,20771337609745775615891122542405337132),(1204,572024230267854903),(1206,9445881522747256512685),(1208,15369306214),(1217,463924093772251215),(1218,69827377741886),(1219,51682885672982),(1220,68725181653069),(1221,69825297276990),(1222,77077323026176458423279776),(1223,972877036589940884),(1225,572024230469492798),(1226,1153061708313116883),(1227,67624126308374),(1228,1013432525396541492),(1229,51682885394454),(1230,34088551882774),(1231,9445881522748330311893),(1233,9408839395470833500310),(1234,140202229817554),(1235,10134519894),(1236,123709488226454),(1237,1112492474335928453),(1238,9002984002601855647877),(1239,972894631594729605),(1240,495452590168531014),(1241,2576128490155799620174094575067180),(1243,123709554868360),(1244,118760209039496),(1245,60480052568134),(1246,14563606612),(1247,14563606624),(1248,7969804170247952400436),(1249,119309091897396),(1252,633901773896676373164203933905),(1253,864796144500637868),(1255,119311307178080),(1256,119308286689364),(1257,77078245453459833969107104),(1258,127008694296791),(1260,1148541614803321025),(1262,12080578612),(1263,869294794445946934),(1264,14563410004),(1265,65288635762665729982890036),(1266,14563410006),(1267,972859992011702336),(1269,140200014823574),(1270,140200014921878),(1271,1148555360443572417),(1273,968378385771675798),(1274,12885737536),(1275,1040450275608510614),(1276,69827377872990),(1277,30240126828564),(1279,135255031472338),(1280,572017632124526614),(1281,9003002018649834406093),(1282,118759538032775),(1283,118211795378312),(1284,123709958094993),(1285,69827377872958),(1287,77078245444448234050519202),(1288,999917878961684615),(1291,572025878461554743),(1292,15033368672),(1293,1148541614467235975),(1294,9408979022453115945148),(1295,8191327264456335212694),(1297,56628540219439),(1298,869296994543542434),(1300,92919471194260),(1301,117109263867956),(1302,92368976642100),(1304,1116974629257904180),(1307,1143996227424780340),(1308,1080945831702069300),(1309,572019281995890736),(1310,262470492037476332793191841836),(1312,69826370822199),(1314,1098995419684708499),(1315,9445818439365111021737),(1316,968383332164452484),(1317,9445872513898734330044),(1318,1107986125593690175),(1319,140754602696880),(1321,1148522370866495638),(1322,572019280922157135),(1324,8389304373),(1325,6752310062980900307046),(1327,572019281996005438),(1328,1098981675453816980),(1330,140754468741288),(1331,14563606614),(1332,1148555359906676919),(1335,810736450055700532),(1336,963858837386477632),(1337,9076770979995400429718),(1339,123706333732928),(1341,15101255815),(1342,2150158273189152981948456065581074),(1343,69825498669118),(1344,116010759012502),(1347,77380587521269540660576461),(1348,1148518522240155798),(1349,1148554810553467073),(1350,1153061707440652496),(1351,572019281996062790),(1352,9445818439365110866080),(1354,1098981675319574661),(1356,68727664812085),(1357,563012082607030332),(1358,74357940935342691024781490),(1359,140752589619407),(1360,118757994446993),(1361,121504424476732),(1362,69827377725500),(1363,508960089911697440),(1364,42207532655818064223487422742362464392),(1366,9445881522749001547998),(1367,32038674276312695781498884),(1368,1139514621721690274),(1369,32989040255012),(1371,563012082606768164),(1373,572010484829143110),(1374,1013430876934627488),(1375,34088551882790),(1377,55531042119757),(1378,680113367083835445),(1379,17114259622),(1381,69827377856604),(1385,53332018872373),(1386,56630687752199),(1387,1148555905367113890),(1388,563017031214440493),(1390,414377898519330836),(1391,103912238432348),(1393,563017029335531597),(1394,68726725238869),(1395,633901773896676373164203933900),(1396,1098981675453816996),(1397,67623992074260),(1398,563009333223923732),(1400,869298644079460514),(1401,68725651431484),(1402,21104030009139818081447655068085469228),(1403,53332018757652),(1404,1098977826827509908),(1405,1080995317645164735),(1407,53332622876704),(1408,633901773675297423283573186764),(1409,572010484829167686),(1412,34156250018197383458308128),(1414,9002984002601855197205),(1415,1139532216055480488),(1416,563017031214735452),(1417,1008923424519667808),(1418,563000534983155732),(1421,1144031964371361887),(1422,75566940623001156706558099),(1423,53332153114644),(1424,53332153114677),(1427,8117540287062857785477),(1428,68725181423666),(1429,81919790981202),(1430,1139543211977179296),(1433,66498890031610684440100996),(1434,77380661164107554523840564),(1435,67626274054214),(1437,1013430876867526816),(1438,135252682399922),(1439,69827377668156),(1440,5071216486275903656476699322957944),(1442,563003286044188704),(1443,307042076661112988414421516332),(1445,572024230469492830),(1446,68725181661204),(1447,5030607103040759261315188863074440),(1448,74355690090206353730830356),(1450,74357239914028594649227462),(1451,9076811514592278274246),(1453,972895730301067411),(1454,9408965501208202059959),(1458,60480052568102),(1459,9003038032051945513128),(1460,32989040254996),(1461,6678387956154769383516),(1462,314470321470415540720478142508),(1463,9335065932723455115348),(1464,9002983985007522218117),(1465,69521019978091384634785926),(1466,15369404468),(1467,9408924951217087725728),(1470,9445872500154570481824),(1471,9445818439364976591008),(1472,9445746394417134698656),(1474,77380144799408473029337248),(1475,563017031214735420),(1476,609136323133165828765366542398),(1477,118757994446981),(1481,1148524020133937318),(1482,9076811516241478590614),(1483,9445872513900143747260),(1484,8855473099851636269140),(1485,81922005573714),(1486,972894631594852533),(1487,636364051456599911014700556424),(1488,76473819473161766634635384),(1489,1148540514217656372),(1490,8302021240249378193558),(1491,9408852906269715513494),(1492,77380144655275140729553056),(1493,9445881518350417797303),(1494,1040432131183132807),(1496,1135012671898640556),(1497,68726725189692),(1498,1031423832416747653),(1499,9445881521099733713007),(1500,1108016912255041711),(1501,77078356174451172697350306),(1502,1040435979809628310),(1503,9408852906269715611798),(1504,6752183940748373975134),(1505,9408663734191759048854),(1506,572019282331623472),(1507,9408965512753543241791),(1508,999899734335553686),(1511,56631627399206),(1512,1819512527936528430),(1513,1148524020133961878),(1514,633902378211985178799935684770),(1515,972895731106373767),(1517,633902378470248625024578281678),(1518,633902378396380561943999946914),(1519,1139516821281816738),(1520,69822218338743175975985174),(1521,138551150149807),(1523,73752444949314401467441285),(1524,106115154362518),(1525,77078097884006443927306402),(1526,77380661402821421431185430),(1527,292763115857379348),(1529,17114259637),(1530,9261364533069014925476),(1532,77380661402821424854696098),(1533,423386197420032007),(1534,117109263868038),(1535,1139547611432919233),(1536,8855473082259450224692),(1537,508942496181780497),(1538,864791188107345973),(1539,15503622196),(1540,63777589254200074196631684),(1541,16711581748),(1543,100616589467780),(1544,824257697989820468),(1548,1747442840008957956),(1549,563009333827960868),(1551,15503884372),(1552,51683154124822),(1553,1148524020133937302),(1556,756683909819277361),(1557,9408978994411810865312),(1559,1130473333042503774),(1560,69825498669088),(1561,572010485097603104),(1563,67705159069672000947994656),(1564,4868370109736605151514842136494226),(1566,140204712845505),(1567,14942159966418610733060),(1568,1139531666433941652),(1570,7969930302377627287687),(1572,1148536666665402575),(1573,1139529467276443853),(1575,69822679752751),(1576,7674638256168252833925),(1581,869298094457880736),(1584,139102516822221),(1585,12885819456),(1586,122060287959175),(1587,563012082607079492),(1588,138553766846531),(1590,572025879736918076),(1591,4612194980717128228900),(1592,9445746397716005191885),(1594,65894242622850078675615876),(1595,8389484636),(1596,1108004270019068039),(1598,972895730905170070),(1599,68725651284027),(1600,8389361723),(1601,9408965508355497582782),(1602,69827176046639),(1604,9408924951217557602464),(1605,9445818456959042052256),(1607,127008492937429),(1608,1108007568553975958),(1609,9408979023553701462238),(1611,9335137974922786513058),(1612,140202699489448),(1613,77077913330981370322133154),(1614,1148557006153785506),(1616,563000535318634528),(1618,56631425687559),(1620,59380540940324),(1621,463924644199129120),(1623,1153061709319692471),(1625,59380540940356),(1628,8523702366),(1629,69825297129531),(1631,1157565308946219072),(1634,62129655373895),(1637,572025876515348512),(1639,563009333827764284),(1644,53330676531260),(1645,127008023158934),(1646,9076766462650871070886),(1647,972895727079120967),(1650,69826370846779),(1651,117110136520868),(1652,623995532539951399431013286036),(1657,8043748802220791185540),(1658,2271899778577775274351287710793772),(1660,981902380337037398),(1661,1153027620096893104),(1662,21103644601263457654040081686669410348),(1663,9408924972108614082722),(1664,67103352950408152362049574),(1666,9445818456959444811989),(1668,68727664812097),(1669,122408425186410819356295234),(1670,119688342092277903713206338),(1671,1004420928631717972),(1674,1004420928095387712),(1676,436895898266763281),(1677,68725987065888),(1678,1085473625552068770),(1679,118757994422408),(1681,1080983771162443888),(1683,118211795656837),(1685,1108004270019068111),(1686,7969930297429825085575),(1687,572025879736934462),(1688,999917878961954951),(1690,9445881522748665798861),(1693,311992929939422362203423604802),(1694,123709554868372),(1697,1468220762757849127),(1699,463906499438460975),(1700,463901001544548359),(1701,122060287959238),(1703,9076667379610442653865),(1705,28412966863737468869582852),(1709,53332622876737),(1710,572010485164728400),(1711,9445746397715736682656),(1712,1153045214162182304),(1713,572025879736934494),(1715,9187451443338951557268),(1718,118759403815045),(1720,11275526276),(1725,9335065933273747882177),(1726,4612194980715181908021),(1728,4612194980716792520757),(1729,9076798002144061571255),(1730,9408978994412750389408),(1731,131404995559591),(1733,972877036052947077),(1735,69825297096763),(1736,508966138030718993),(1737,950348591616041092),(1740,972869889227391121),(1741,118757994332295),(1742,14496702599),(1744,562985691240636436),(1745,508962289807368260),(1746,972895729160028307),(1747,138549807513702),(1750,103912372674652),(1751,9076770979996407218326),(1753,74357424264358147099312296),(1755,77380661380303427321790624),(1756,1008927827197329615),(1757,1148524020133838998),(1758,1148557009912316094),(1759,123709353894021),(1760,7121298999747663904913),(1761,53332488618001),(1762,1035925232349929606),(1763,103912372674657),(1764,508967236401635345),(1765,563003285842878496),(1767,9445818456959444770976),(1768,52232909922324),(1769,117110941851817),(1770,571992890495377430),(1772,508960090515578897),(1773,9003002018649834406021),(1774,69827377668161),(1777,562985691106394148),(1778,1148557009912447198),(1779,549493036112338997),(1780,563012082741321764),(1781,3136266277794537988117),(1782,69827377725505),(1784,35738154827793),(1785,9445881516150320775343),(1786,4612109407376003186714),(1790,571992890830938160),(1792,9445818456959444811991),(1795,972895727750643848),(1797,73752887684667028473561236),(1800,68723168157716),(1801,1040435979809603750),(1802,118760209039508),(1803,35737685082132),(1805,999917878962151559),(1807,2576128490155799620174094440783916),(1808,10847149439983603335174),(1810,1148550411231887568),(1811,46733606690866),(1812,46733606707253),(1813,118760209023112),(1815,118760209195156),(1816,123709689569415),(1817,1148522920622260288),(1820,633901773896676362166604251298),(1821,62127776063527),(1822,12752183462),(1825,8892344075504718643360),(1830,118757323341969),(1833,9002984002601856114836),(1835,562985691710398496),(1836,131398552535110),(1837,69827377766453),(1841,9076798002144061571207),(1842,1080994217999245484),(1843,563017029805056045),(1844,1121518367436087431),(1847,117108726988936),(1848,4686035998007800373303),(1849,81917643235378),(1850,139102651064525),(1851,117110941753492),(1852,1153061706366836926),(1853,117109331067028),(1854,7969961827575153590407),(1855,869298093988085922),(1856,87970997764241),(1857,596755107654527193536763691024),(1858,9003024536647971258573),(1859,391858251249369095),(1862,9335178535359059173437),(1865,81919790997589),(1868,572025879535558743),(1870,121504558719036),(1871,959366238378991749),(1873,68725181521973),(1876,563012082607030308),(1877,117112082702469),(1878,631424986976139899957829845014),(1880,1098994319703179412),(1881,9076811516241478312086),(1883,15503909074),(1884,125908511531156),(1889,69826371084375),(1892,2576128491667288936085707345477676),(1893,135252682399907),(1897,262463237744553761983627837444),(1898,1747451633954234372),(1899,9445881521098123124919),(1900,152464114477142015958780054190553332850734),(1904,32038674285319895036256262),(1905,572017632325853246),(1909,68725987065921),(1910,999917878961954963),(1912,118211661512887),(1913,247607957346947703477347958790),(1915,572024230469533775),(1916,105565801316527),(1917,119687567288493311217205314),(1919,9482765964655509372982),(1922,14765695109),(1923,8117540287063663362181),(1924,68726725247041),(1927,72846082535909922618753184),(1928,869299194304921649),(1932,972894628238917765),(1941,972895729294246024),(1944,572008833883758630),(1948,123709555138696),(1949,15100993705),(1953,123709554868369),(1954,15100723345),(1956,55531914371117),(1959,118210252169382),(1961,572024229798355023),(1962,8302025743299115614368),(1963,122407539720160235898421252),(1964,77380661164108104280064160),(1966,69826370871355),(1967,68726725271643),(1968,1148544910854865062),(1971,2150158270771006118243477641109550),(1972,563012080190865453),(1973,508967236401504301),(1974,1157565304919687264),(1975,571992890830938144),(1976,62128917159968),(1978,563000534983155748),(1981,1013431976379195575),(1982,14905541226988472623148),(1984,53332488618049),(1985,4685981961960171290686),(1986,35738289143825),(1989,981897982156111924),(1995,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fa04ac5d50345 0x20c04e41258c0e 0x4960928894827b 0x2c9a0ffc16f1ac1) (w 0x106c23944b58072 0x47c0de811a8d57 0x36401641bd8baa 0x2e1a016c169037a)) (q (w 0x120c2e441bd8d1e 0x3fc08288048b93 0x20145eb88ce820b 0x62c51b885513f6) (w 0xd405f84d30906 0x26022eac9291d72 0x2bc228854505fe 0x233c36e8bd7100a))) (q (q (w 0x120c43a829913f6 0x131a14cc0bf09a6 0x2d52222c443088a 0x25921e1c6d90786) (w 0x120c0c589f70b46 0xe4082838d12b2 0xe649485d509a6 0x2602082c6051129)) (q (w 0x129c28b86c31d52 0x62c01a84b508a3 0x128a01ac97b0906 0x2602228c97b08a2) (w 0x28da25ac97b1bd2 0x12d436184a10532 0xd42fb896508a2 0x2564241818b020a)))) (q (q (q (w 0x24a42ea88950072 0xe629f8684806b 0xd649484d30069 0xa6610081fb06b9) (w 0x114618086270e09 0x201225ac2771bc5 0x65c0cc8a61024e 0x24ec00388b3146e)) (q (w 0x49e0928929006a 0x1a3c0ef82990e01 0x25cc0938de304f2 0xd7410d834f0316) (w 0xd5c18b88cf09fe 0xd449d80071302 0x260417c81251252 0xd449d8929000e))) (q (q (w 0x13a40164127824a 0x28dc0cc8094805b 0x26040c584b51166 0x24a401a893b000e) (w 0x1a8459e4095824a 0x25446781270d32 0x260417c8357062e 0x24a401a893b000e)) (q (w 0x252a04ac895024a 0x25444a8161005a 0xb449440959252 0x74c03c88b2805b) (w 0x1c4c0802d1296 0x49449480351276 0xb644a809511d2 0x4ea01ac2f91be1))))) (q (q (q (q (w 0xe8432640798ad2 0x49617c8f6e812b 0x1662093c27b1125 0x153213dc5271312) (w 0x4a14cc3f507fe 0x3e2a27fccf30772 0x1756283843b0836 0x754120861506f1)) (q (w 0x21da0eac6e50c3e 0x11847c54615814e 0x1ad44ff446988d2 0x185630a889e8c9b) (w 0x1a1607c80ef108d 0xd2350c07310ed 0x1bac5a546b79852 0x1f2c3e687ab1a1a))) (q (q (w 0xeb453982c88dd7 0xb262ef85dd034e 0x18465538cab0c21 0x132a2f5c5eb0f51) (w 0x39d4648857d09fe 0x3e2a376c1070906 0x1cba37ac45f08ce 0x32a237ec3b9077a)) (q (w 0x1c1e3118bc503ee 0x64c069865f113d 0x2e2c08d84a900c6 0x3641f3465f823e) (w 0x187c659470b913e 0xef454788a68e1b 0x14641b84721875a 0x14fc2ba8f8a8a33)))) (q (q (q (w 0xcd412a47698a0e 0x1bac24042558aa6 0x228c53781f48edb 0x2f7c422477d869e) (w 0x3c14342425b84b6 0x1dfe2be8f8a8d0b 0x227a2b2c5651345 0x137427488a10002)) (q (w 0xf5e1eb84a28f07 0x17543c2c4e11a95 0x47a3c9c439061a 0x3d40a8809709c2) (w 0x16640ad815f102a 0xc342ea85170892 0x228c20d8f8b0a1a 0x360a04bc7930932))) (q (q (w 0x1e5627087938dba 0x1e5e22c89d51f15 0x106c7c584590a99 0x191407e4799812e) (w 0x54c323870b0cea 0x22cc369833d0e72 0x22644e185930ab6 0x228c2cc815b02c2)) (q (w 0x121429c850b0a1a 0x124464788a10f32 0x22c42ea85170892 0xf7426240fd812e) (w 0x1b642ea83bd0a12 0x22843cb80970a8e 0x22b407e889f0002 0x151e23580fd8836)))))) (q (q (q (q (q (w 0x1e123cbc74b0f0d 0x22623c2c5d5077a 0x142c3cb879982c2 0x164c2ad88b30a9a) (w 0x11243c288a10b32 0x3f420d85d50a2e 0x3f604b85471146 0x175427083d31a95)) (q (w 0x54604181508a8f 0x39e23c2c9950e31 0x168429c8f8b067a 0x2284000889f0836) (w 0x129a2d0c8990a8e 0x1c2c39c83a10d32 0x5540a9823d07ce 0x14240ad84ed067a))) (q (q (w 0x15342cc850b0a1a 0x112444c85a11146 0x3f420d85d50a2e 0x151c4508001113e) (w 0x3e020a9c0970cda 0x54c0aac5170892 0x168612680348a13 0x228c29c8469102a)) (q (w 0x227c04b88b10a12 0x54c2a388a10002 0x142629c86f482a7 0xcf43a586830e69) (w 0x142445181551132 0x227c2ea8153115a 0x54e2a388a10002 0x189433d82471d91)))) (q (q (q (w 0x300464088151696 0x14e42848469115a 0x2b2c1008d5d1146 0x54c45986e5154a) (w 0x151c4508001113e 0x25c45880fd114e 0x145c22488a91136 0x10e43c2409793ba)) (q (w 0x120c26240fd887a 0x3e0a0a9c6cf09aa 0x12a41ef41558c92 0x13842cc844908a6) (w 0x5845798495071a 0x4450853505f2 0x122c5c58388848f 0x20ec0b489a501ea))) (q (q (w 0x445083bf09b2 0x10e455288b28873 0x22842de853505f2 0x1b8c39744398002) (w 0x91c36a83b90e06 0x165455285531166 0x10e4451876b02c2 0x1bec336834f0dbe)) (q (w 0xbe429a80011142 0x10e41de82468873 0x228a123c0011142 0x10e41de82470b7a) (w 0x1c12123c0011142 0x58429782f90ce6 0x12841cc877e8873 0x131c265843b0d32))))) (q (q (q (q (w 0x134c24180970d0a 0x1426302887688d3 0x3e2a2a3cca51a91 0x96a2eac57d0b06) (w 0x941e7425b8eaa 0x19ce2f68c00879f 0x3932341c0f51371 0xaec267468581ea)) (q (w 0xeb42ee42bb8d6a 0x1bd623a8691098a 0xc32385c06307bd 0x8d660588af046a) (w 0x38411a85e9112d 0x302c457830d098e 0x22bc18684e1046b 0xc3439085531816))) (q (q (w 0x302c4578b75114a 0x2294390830c8bd3 0x1c8660588af16ea 0x70440a839d0325) (w 0x229c35a8cdd1bb2 0xb2426588a30baa 0x13842de823516b6 0x1c9434583170dba)) (q (w 0x17a4390872b020e 0x70660588af061a 0x225a11ac0431dc1 0x7062f481c104e6) (w 0x19b40e08c071801 0x22bc07a830c8383 0x39d42b242739816 0x22bc186848309a6)))) (q (q (q (w 0x26ec45342c99816 0xf7c21088aa873b 0x26ea210c69f0982 0x20e426588a7075a) (w 0x138436a8b75114a 0x7044598273061a 0x2722260cc0b115e 0x1ac6c94565812e)) (q (w 0x1cb42b284208bd3 0x2dd460588af061a 0xe72210c69f0de2 0x108426383ad077a) (w 0x122c2448f8b0bd2 0x20ec32384450982 0x13843368b75114a 0x7044598273061a))) (q (q (w 0x2c221cecc0b115e 0xef445389bb0a52 0x1ce42638317075a 0x1bc436a8b75114a) (w 0xb2444f830d09c2 0x22bc0e088b304e6 0x22ca164c39d1816 0xc3416481c10b0a)) (q (w 0xb52164cc0b115e 0x26a45df84990476 0x228c20e834d0e7e 0xc3441d84e10592) (w 0x22cc3788c0b115e 0x228a164c2730382 0xee41de82ad02c2 0xb242708585098e))))))) (q (q (q (q (q (q (w 0xc340e088b304e6 0x7063368c0b115e 0x211a139cc330c21 0x186443b42ad81a6) (w 0x22bc186816701ea 0x7060e088991816 0x22b2164c6d51925 0xb220e0c1c10a12)) (q (w 0x47a164c65d0b02 0x228405389c307ce 0x37a16ac061001e 0x3e408b811f09ae) (w 0x16b200ac00f002a 0xb5206fc5b1012e 0x560b38061002a 0x2a628080a914f9))) (q (q (w 0x131c1ef83990ba9 0xefc03180f908d2 0x3645f342d589a6 0x10763a680de873b) (w 0x1244256871b13c5 0x632210c0f509ae 0x59c08c80d305aa 0x7044588a171132)) (q (w 0x3d435084d70aa6 0x63621088b3112e 0xd540ae82411d05 0x342417c88a306ae) (w 0x5a42a6435580a2 0x46472984a50246 0x1aa434c80d3017a 0x111628b8dec817b)))) (q (q (q (w 0xd5405e88471bb6 0xc7c34c86fb0dca 0xd560e088b0817b 0x225c35089c1017a) (w 0x132426384211166 0x3d426b8483031a 0x36416a8386817b 0x1a8441d8a07023a)) (q (w 0x3d426b86dd0996 0x37a05ec0bd0906 0x10e4451857302d2 0x1b7c26b834f0ec6) (w 0x1bec05e88ad0842 0x1a8426b89c0817b 0x27741aa80bd01ea 0x63629f8f8a817b))) (q (q (w 0x363c51e82f7064d 0x1b9439489f9044e 0xe216ac7d30f76 0xdc28a42f78ebe) (w 0x14bc1aa40378942 0x108637b872e864f 0x34d2234c3271145 0x8ec55644998e7a)) (q (w 0x8ee37887331c72 0x1ce20c6c5390319 0x28a225ec4bd097e 0x151c23244bf82ce) (w 0x30438187050d16 0x119617f827716d2 0x8b616c82050459 0x3372019c0330851))))) (q (q (q (q (w 0x131c35a83ad0f46 0x23aa16cc1070992 0x2a72214c90f000e 0xbe446a448d891a) (w 0x14060c988068983 0x68400983a70311 0xe9c2e841898d92 0x220a1d3c6c90342)) (q (w 0x3dc5d64565800e 0x228459489388bab 0x2ca44494611922e 0x444046a19102) (w 0x22ba396c8830e43 0x4450477f8f06 0x24da3c1c89f115e 0x37d23c2c9250156))) (q (q (w 0xff228fc4790a3e 0x19e23cbc0d301b2 0xea3d0c5390a7e 0x13b40dd403b8d96) (w 0x86c2078a3c8377 0x31fc1ae83570e0a 0xa1c0c947a39942 0xa7436481a10542)) (q (w 0x1ece00088528f53 0x1ed64c2822713f1 0x1eee0b484f51265 0x2dba1b0c74106c1) (w 0x1d4421347bd8a82 0x1f0607d8664884f 0x3dea3e4c6cb1489 0x15ac32147cd8ae6)))) (q (q (q (w 0x1f462798a9e8c87 0x9620f4c16703d1 0x139474242598d8e 0x1fae0ba81f48fb7) (w 0xdfa1a1c6f70685 0x41c257437f89b2 0x18fe244863e895f 0x3f22c4c16d0b11)) (q (w 0x1b7466e40fd8b02 0x1dfe605877e8fe3 0x842140c2e30501 0x183428942118d96) (w 0x106630784188a27 0xaaa12bc9bf04ad 0x13cc3f742ab8ebe 0x3b640ee82428fdf))) (q (q (w 0x90e65c82d483bb 0x1e8a095c1610255 0x3c428042d598ee 0x125c63b83ce8f47) (w 0x18340da43cf892a 0xcf40068340836b 0x1fde18081d08c1b 0x202a3fdc1e11761)) (q (w 0x10161c38389080a 0x13ee37384fb0e05 0x23523fec0ab1235 0x1ffe47285118a22) (w 0x89c33784310831 0x26144fc859316da 0x19be06b829c8833 0x1d5431a8bf5172d)))))) (q (q (q (q (q (w 0x13f45c046358d82 0x1c48e44fd8ae6 0x10bc4fc48058156 0x36c73748078862) (w 0xca4449480b80de 0x14ce2b685328653 0x40a408c6071125 0x249c081c89312de)) (q (w 0x20963e688cc9033 0x2162414c6af13d9 0x1a12415c4850a72 0x351c03e468589c2) (w 0x20b627b893280fb 0x154474f86b5135d 0x40c49384ed0346 0x1ad45b845519126))) (q (q (w 0x3bc401439d873a 0x1ee4093483d81f2 0x49e06d811d0346 0x36c07a85511271) (w 0xd72093c4ed024e 0x3d430d455182b6 0x49c49381031272 0x239c6ec88308c37)) (q (w 0x5a40b38d9d1292 0x131c2a9861912f2 0x13840688803077e 0x40c49c80d7107a) (w 0x186c3028127124e 0x186e34f8eb0824f 0x200e07c84e111a1 0x1374077848b177d)))) (q (q (q (w 0x49e0938892907b 0x17aa420c36d0e65 0x29c42bf48439eba 0x35c404806313ca) (w 0x1e44074457f81a2 0x11e423d83f31c3e 0x361c25e40e98d2a 0x12f62fd88a487e7)) (q (w 0x7423c8c46b1c49 0x2a92422c62d1e92 0x146c2828595025e 0x156c3da45058ab6) (w 0x2264537841c8a37 0x2dd4452441d9146 0x2126382861f0f6b 0x37c3a488ad0a2e))) (q (q (w 0x34123bfc8a30efe 0x93423e48518e92 0x16a40ad846d102a 0x12b43c184e501be) (w 0x11b4094447d8dbe 0x4a627285a1102a 0x306242dc1711541 0x1a9c6b347a78f4e)) (q (w 0x1e0c3ed8f8a90c7 0x1cd435685710aea 0x1d341a18bab0e62 0x5e2398c3370dae) (w 0x1d341a141798ebe 0x219618b82d88687 0x274c4598c0102aa 0x5a42de86ad075a))))) (q (q (q (q (w 0x19b426e89ff0ae6 0x21ae36e8c07114e 0x229c2f181a71c79 0x21b6603866d1802) (w 0x229c07985531781 0xc4c3c14871980e 0x21c460580f30922 0x55418b886c8627)) (q (w 0x301c4538313075a 0x5f40e0876a8627 0xc4c45983490b0a 0x302c336878310d6) (w 0x5f60798491069e 0x287c0d38bcf0979 0x3cc26383ad10ee 0x12443c1817d115a))) (q (q (w 0x13846058c07114e 0x5f660584910f06 0x154c2b98d5b1145 0x302c248878302fa) (w 0x22942fd887682fb 0x12f612383548627 0x228417c8e9d08f9 0x227c05e830d1162)) (q (w 0x229c4078c0b115e 0x1d8c45688b10dca 0x22bc44f80bd061a 0x11f61a7871b1816) (w 0x228a2fdcc011d31 0x22c445085fb08fa 0x22bc44f80bd061a 0xb1c34b447d9816)))) (q (q (q (w 0xa418985b516ca 0x1c9c18b89f91142 0x1b9460388a708fa 0x227c05e830d1162) (w 0xa660588af02fa 0x5a427284450b55 0xc3445889850aa6 0xb1e05e8c0b115e)) (q (w 0x216467e888d1149 0x2a9428b85230a6e 0x1b9444d88a905f2 0x22bc05e830d1162) (w 0x11ac16387231816 0x229c01486550ca6 0x301c0be847d113e 0x22842ad8eea8053))) (q (q (w 0x227c05e830d1162 0xb1e60588af02fa 0xa434c84e91405 0x228c17c8aa50a2e) (w 0x2f418688b1058e 0x5f444f8c0b115e 0xa44cc8e428053 0x2a9428b84e902d2)) (q (w 0x11f416388a305f2 0x2f418688b1180e 0x302c457817d113e 0x10e4456402981e6) (w 0x2f418688b10a12 0x302c457817d113e 0xb542cc43139146 0x178a16ac52f05f2)))))))) (q (q (q (q (q (q (q (w 0x1f6a10ec219043a 0x211c094891106f6 0x304443b81a301a6 0xc4c01488b31e0a) (w 0x227c05e830d1162 0x302c45788ad02fa 0x145c17c88488053 0xc3445888ad0052)) (q (w 0x22bc0be889f017a 0x472014c5091816 0x21dc60480d900d2 0x227c01484871076) (w 0x5f444f84e902fa 0x1ad44f6431381e6 0x228c16388b30052 0x156c459437b8626))) (q (q (w 0x38415e84b71d5a 0x228423a86ad0d4e 0x5f444f80290906 0x191c1bd83131146) (w 0x69c2ff88a516ca 0x22ca0becc07114e 0x1ad407982c71512 0x5f418988a30052)) (q (w 0x103c37f402990ee 0xab20bec52b0b26 0x22ca156c1a30376 0xfca163c8770012) (w 0x36ec26787930d5e 0x1b7407d8ef11846 0x59c44c4313866e 0x2b7c644437b8052)))) (q (q (q (w 0x2fac76b82650dc6 0x156c45986d70e96 0xa444c883b0aa6 0xc9c0e088b106f6) (w 0x1d2c0048db684cb 0x90a004c0291132 0x1b940be87030a0a 0x22c4154889b100e)) (q (w 0x99416385930382 0xdec0148899064e 0x262c2800884cb 0x90c09784791be9) (w 0x22cc40386e50e06 0x16542c989890012 0x149c1bd82a91136 0x99445080bd113e))) (q (q (w 0x1e52004c1c11162 0x242a982c79de2 0xcd445682651142 0x197a004c0291132) (w 0x154c2c2878309da 0xdec61186af13a6 0x2433681c11162 0xa444c8c071816)) (q (w 0x138412a426581e6 0x17ec6b188a10dba 0x2433682651166 0x301c45381c11162) (w 0x2262004c0291132 0x95643b80290536 0x26dc1bb81a5057d 0x69619a84e901e6))))) (q (q (q (q (w 0x95600482551145 0x2f8c102866917a9 0x10741b983770aea 0x20ec36b83370e9a) (w 0x95445182e3180e 0x240148a6f1132 0x634231898c840b 0x1d3406f85751f16)) (q (w 0x2194697426589ca 0xb8c45888a71802 0x95445680291132 0x228c26c86dd180e) (w 0x22ca193c5530012 0x13641938205840a 0x2445184910f06 0x358c10243279816))) (q (q (w 0xb8c45888a7064e 0x136445680291132 0x301c12a84910f06 0x81600488a31816) (w 0xc9e10280bd113d 0x3004761840d0f4d 0x18e401388b30dca 0xe342508ca9035a)) (q (w 0x139444d88a918ce 0x229c2da83271142 0xb8c458861f180e 0x229443b80291132) (w 0x228c102889f10b2 0xc9e12a88ad0012 0x22cc2ff82b71149 0x353c334873107e7)))) (q (q (q (w 0xb8c458889b1152 0x95445680291132 0xc9c35a8c0b180e 0x227c00488a3031a) (w 0xc9c43b86a7040a 0x227c00488a3031a 0x9941f94327840a 0x22c444d88a906f6)) (q (w 0x226400488a305c6 0x227c12a88ad0052 0x21dc19383ff040a 0xa6099849a8013) (w 0xe5a099c31d0eed 0x1a540f74205804a 0x14242fb85fa83df 0x228445181c11162))) (q (q (w 0x147a12ac877017a 0xc94097ca3d025e 0x27e44c285930862 0x22a42ca817d009a) (w 0x149c56582011136 0x2444b86e5037e 0xa62098028809b 0x226c4548e1f04f6)) (q (w 0x6fc2938acb0402 0x155c00488970dca 0x1a0a026c04d0aba 0x19cc452426589c2) (w 0x704458866d07e2 0x149c0268a0b11a6 0x7044588255113e 0x2a42026c8a310ee)))))) (q (q (q (q (q (w 0x1d2c59a42558e96 0x21dc02688b30cda 0x112c2ac8592863b 0x14bc45188ad064f) (w 0x12b418688b1063a 0xdee4518c0b115e 0x12b41868eeb1161 0xdec44c88a30ab2)) (q (w 0xb521bdcc0b115e 0x1b9c095439782c2 0x226c45482f90e06 0x22bc256830d1162) (w 0xdec00488971816 0x228c28488ad08d2 0x45c749889e86f7 0x226400a8469055a))) (q (q (w 0xab643b807306f6 0xf9c30a80d91cf5 0xdec44c8167055a 0x2cac12842ad90ee) (w 0x56c4d280f508ea 0x13445988770b2a 0x704458852709c2 0x228405e889f1146)) (q (w 0xc4423437b855a 0x99c68f81210146 0x205425484e102e2 0x2284451844908a6) (w 0x5643b8015055a 0x166400a84bd1131 0x228c2948509115a 0xab445080bd113e)))) (q (q (q (w 0x1bf200acc0b115e 0x2694263876b0d5a 0x1cc27080f51372 0x1b5443b8c0b0382) (w 0x13445982ad1142 0x1e6418e837b0aa6 0xb4200ac8a3002a 0x12ac47c40318dee)) (q (w 0x13600a874d0c82 0x1345d181291131 0xc344588509115a 0x2284000889f012e) (w 0x118c00a8c0b115e 0x1da44c6404d802a 0x543a6817701be 0x5de2bc801481bf))) (q (q (w 0xbe4094816d0efd 0x162c06f889902ee 0x544508001113e 0x1424456830d1162) (w 0x37e0268c0b115e 0x22b418685a11161 0x205460588af0a12 0x276444c40df81be)) (q (w 0x16c2094c01501be 0x4a40c6857502de 0x13406f88990e9a 0x544508001113e) (w 0x227c2728c0b115e 0x302c45788a10002 0x52026c8b3002a 0x168444c40df88da))))) (q (q (q (q (w 0x25c459801513b2 0x37c40a8509115a 0x25e026801509b2 0x22ba06fc3ff0841) (w 0x14244568c0b048e 0x4a602680bd113e 0x25c094877d1131 0x13445980150b16)) (q (w 0x189c3fb404d86aa 0x227c05e88a11d92 0x1b94206889b1152 0x27e450583250646) (w 0x1342848c01115a 0x1e0a004c009112e 0x301c00484910b7a 0x261aa8c0b002a))) (q (q (w 0x1ed200ac1691c0d 0x229c00483ad151e 0x13428488ad180e 0x3a0406888088013) (w 0x52c041807b009b 0xd9c19780a10146 0x220a04bc853047e 0x1bc04b80a3829a)) (q (w 0x56c6ad88d70616 0x57c41085930892 0x2f649585290b2a 0x1c9417d84311c3d) (w 0x11e42058b691316 0x32c569849b0d1a 0x220a094c5290b26 0x202404180a104ce)))) (q (q (q (w 0x1bc22480d101ae 0x5de5cf8af08297 0x9b44968b6b1269 0x5dc14e836f0342) (w 0x1bc0a58e81134e 0x52e429823f0892 0x362c6ce89a70099 0x1bc04b814a809b)) (q (w 0x112441080bd024e 0x164c46b815b02be 0x24ac2948d5b0b2a 0x13cc6b689a6817b) (w 0x2daa0a5c1671e8a 0xc1c093818d8a4e 0x1ea46e0814d125a 0x3c495891710a6))) (q (q (w 0x59c405814b01ae 0x8fc1ee81768297 0x59c026806f10a6 0x52c0ce832e8343) (w 0x214c49a81a10cde 0x5de0bb836e8297 0x8fc136846f012e 0x6760b3806f10a6)) (q (w 0x53c28780990145 0xf7404b409982ae 0x34440480830132 0x6740a589a71d02) (w 0x1360b3806f009a 0x20e2c5834f0afd 0x1b1412d8b671a39 0x1f0c04bc2690616))))))) (q (q (q (q (q (q (w 0x266429830b0eaa 0x28e5be890319f1 0x17720a5caf10011 0x150c67c414f8866) (w 0xc2c00441578a76 0x15ac2ba8cf8833b 0x7060b288208343 0x6211fc6071105)) (q (w 0x249a123c63f07da 0x1d4c543425b8a52 0xb4600387fc855b 0x220acc1591695) (w 0x4441ce4307916e 0x339a088c6cb0226 0x181c44741138506 0x18c6cd430d8c02))) (q (q (w 0xc8e0758500863b 0x206449c4355863a 0xc2c04b837886cf 0x1c46af8d2286f3) (w 0xe762bd80de86f7 0x8a21f3ca7b0a01 0x88432a81a91446 0x2ac49141a9864a)) (q (w 0x44914221800e 0x946128888e8453 0xcec2808659111d 0xfb627080ef01f2) (w 0x1fd20d1c1a3111d 0x3dd438285c30826 0x1a340668495088e 0x9dc29381bf162a)))) (q (q (q (w 0x2fc73b888e87e7 0x9dc1f98923052a 0x39ec44743f392f2 0x25e417f83f2883b) (w 0x2fc717888e87e7 0x11d475b442189c2 0x87c3c0443195a6 0x10e613b899d056a)) (q (w 0x1b542a9812912f5 0x241c4b384cb098e 0x28f2222cad308ea 0x25ea234c1a91ea6) (w 0x10c44af8469187a 0xba4569868d08f2 0x10844fd8b6903fa 0x9dc48389670812))) (q (q (w 0xe72210c221126a 0x1de2234c6d5197e 0x25ec0d4855f0a8e 0x38422284ff08d2) (w 0x10c4013895f0872 0x1a4423d81fd05d2 0x2b4c4fd8b690936 0x259c00880cb0a52)) (q (w 0x24d42708277120e 0x10861a784210442 0x3bc19d817f0a01 0x68c0bfc4e101f2) (w 0x32cc7468b688347 0xe341cf849f12a6 0x10c605f895f0d86 0x212c1ef843b1a45))))) (q (q (q (q (w 0xefc26383c70862 0x336c0d1833b00c6 0x248c3618e7502fe 0x88449a84e10842) (w 0x1b542bd813a82ff 0x25dc0bf83f28347 0x196c491417f861a 0xfb412843c78a72)) (q (w 0x25e432d89230676 0x25140ba82d7077e 0xfb60f184a284a3 0x13cc1e38271079a) (w 0x2a8c55e427185fe 0xf360ba84f3078f 0x348c29f839907d9 0x1b9417f8271079a))) (q (q (w 0x248c279817512f6 0x9c611089790002 0x1c41bd85390c81 0x248c1388f6d0762) (w 0x5d412889350002 0x3842038c94509e6 0x2d43d14251817e 0xf5c34d81190a2a)) (q (w 0x1214008825108b6 0x35ec2d589791e0a 0x15b4279853902ea 0x42de893484e3) (w 0x9c6138892306f7 0xdee4a2807106f5 0x15dc16e833b0839 0x18c19d42dd82ea)))) (q (q (q (w 0x14fc1cc83df0946 0x248c16e8d2308c6 0x13cc038827106f6 0xc344bb817f128a) (w 0x5fe29f822480e3 0x1402112c4f301b6 0x9c66b68da51006 0xc8a16ec0ff1351)) (q (w 0x6640f4c4bf03d2 0x449a437b853a 0xd521e6c30d12ee 0xfb608d83d79ada) (w 0xf344918dd3111d 0x9c21e6c0710012 0x16621f9c4e102ce 0xfcc004441d885e))) (q (q (w 0x1c61e680710843 0xb7a1e6c4e104e1 0xb7e0f9833d15ae 0xa2c3fc848b1139) (w 0x200c30c8b8b0a02 0x46a218c0fb09c2 0x8a42768a050676 0x59c21880f3126a)) (q (w 0x134c376422992ee 0xc3411488c88677 0x1241ef407180e2 0x14643ba422980ae) (w 0x11ac3af84068877 0xbfc0e8440789b2 0x11a652c8916888b 0x4441447d8e42)))))) (q (q (q (q (q (w 0x12a6302872c890f 0x14fc0bc44ab880e 0xf2a255c4ab02f3 0x4c29c8f070be2) (w 0x7fc272800f08d6 0x24a2007c75f09ca 0x12f649d81ff8002 0x101c255800f0951)) (q (w 0x1ecc427400f80e2 0xb8c23e83668957 0x5bc5d480090536 0x69214dc4ab0ebe) (w 0x6962f8875f02ea 0x1260248047057d 0x69603881a50535 0x4045ad807909fd))) (q (q (w 0x6203cc6dd09b2 0x1364084863f1352 0x1e4319429b8dba 0x181441b40798536) (w 0x1c40d280790537 0x4244f94079801e 0x69626c8bd70d6a 0xccc68e863b0cd5)) (q (w 0x6940f6c32d03da 0x11ac3af81091436 0xfd40f6410987ea 0x4042458bbf0586) (w 0x174c08483f70516 0x1b7426c846b0ebe 0x18143df41018536 0x13940bf41018202)))) (q (q (q (w 0x24bc000891c8213 0x4040bc84a882ff 0x3e038800f00f2 0x1d1a03cca590011) (w 0x51c5e9410188fe 0x10620a3cb771936 0xbb42828acb02fa 0x14bc3728aa50602)) (q (w 0x11bc037817682f3 0x1f620bbc16704da 0xcd46d6836f04d2 0x2ea40bb859500e2) (w 0xafc0c2852f02ce 0x5de0048071066a 0x5dc2a98605009d 0x49c07980710012))) (q (q (w 0x181444241778012 0x7b60008918834b 0x3c03881770349 0x291c67f8dc4801f) (w 0x6140a3417786e2 0x61457881b1112a 0xa0c5c98104828f 0x4140384147828e)) (q (w 0x2e4c7658176820b 0x1b5c19b874b00a6 0x1c40078147020a 0x33ea007c0090506) (w 0x61c3aa830b012e 0x3e0388009001e 0x24ba015c02b07f9 0x14b44954097900a))))) (q (q (q (q (w 0x51e36e833a820b 0x1d5452386dd0875 0xcd43aa8a4706ca 0x5de03885f100e2) (w 0x6165ef87550fbd 0x5da0c3c2d11259 0x1c414d8071030a 0x6162958af482ef)) (q (w 0x6963a784db0869 0x23d2136c0ab1255 0x2964440432d807a 0xcee39d8cae8667) (w 0x20b21b8c15f1a35 0xb52037c06f02ca 0x35415242d589f6 0x15546104419850e))) (q (q (w 0x79630f81e48877 0x2462191c3230235 0x35c343426d84da 0xacc1f443c98792) (w 0x15040098019003a 0x3d463e42b38a86 0x333c3188ab687d3 0x362c191446f8c3e)) (q (w 0x8ea191c1651b3a 0x58411c447d8e76 0x116471880408473 0x4c63a404188c6) (w 0x12ae17c88928953 0xbe446b44cf90f6 0x26c103807e89b7 0x64349407f8142)))) (q (q (q (w 0x2ac46b409b803a 0x6425440a191aa 0x12a63278362840f 0x13ee29e85450135) (w 0x376c28a80b10709 0x4d414a40b18942 0xbe413b8125154a 0x333c2498294824b)) (q (w 0x1d740ba81d4826b 0x26dc0b483d683ab 0x1d3c0a043d78012 0x187c0de81348927) (w 0x122c07f84c8826b 0x141618f8e56837b 0x1426311818f1951 0x1d1435287110f41))) (q (q (w 0x4ce18c81328a1f 0x11ac40985a1111d 0xd140e2451988da 0x1fb414582c3058a) (w 0x15a433c41c5981e 0x13642d985ad08c6 0x1b5406f4345876e 0x1b0c01b84a481bf)) (q (w 0x292a01bc6f30a7a 0x19b4186451f961e 0xbb61768b6c861b 0x19e22afca990011) (w 0x29dc29982f71916 0x17f4443457f869e 0xfbc44a81d50bc7 0x1f5433c88930a16))))))))) (q (q (q (q (q (q (q (q (w 0x22242d685b10836 0x3584186888f0bea 0xfbe3ae816f09e2 0x22541d98d631125) (w 0xfbc2a985790ae6 0xc3444785f51112 0x14cc1d8867887df 0x5bc2788d6107de)) (q (w 0xfe458043ef8eba 0x31242b8872e89e3 0x224a285c69f0d36 0xfc42f145fb987a) (w 0x1e22f1c8950a4e 0x178c27b8a8b0d7e 0xfbc442830d111e 0x220435e81ca8bc7))) (q (q (w 0x173c00441cb8bc6 0x36745fe8d988c2b 0xfbc442815f1026 0x56c2f1888109ee) (w 0x64c693855e8c33 0x1b3c2418e6301fe 0x16542a98b1b106a 0x225437288850a5e)) (q (w 0x223c1f781cb0c32 0x13dc2f18881061a 0x72c21388928397 0x212c1cf84f0884f) (w 0x1a9c37044f18d72 0x13ec27886791896 0x13dc3a886b9061a 0x72c44984270766)))) (q (q (q (w 0x17f46178ae689e3 0x17d4444855b0d72 0x38aa2afc893111e 0xfd42af849f07b6) (w 0x220c18683b309e2 0x13dc1f78885084e 0xf6e0e588930ea2 0xf7c104827d1025)) (q (w 0xffc5fe80630776 0x218c5ff45e38ab6 0x157c28b83db0bc6 0xfbc442830d111e) (w 0x220c1d984f70ea2 0xfd40e58893084e 0x2a2c44a43db89e2 0x72c44986b907b6))) (q (q (w 0x110c55641cb89ee 0xf6e36a85810e32 0xcc42bd83a51cc9 0x267c11d896d0942) (w 0x120c1ed8b0f0a3e 0x1c36188830daa 0x224441b87410de2 0xefc38543318396)) (q (w 0x33a42508bfd0836 0x22521d2c3990906 0x18ac3eb43db8016 0x31c74387731de6) (w 0x1c1434686e70182 0xbfc223870316d2 0x210409043ef84ee 0x1ee42f482110d4e))))) (q (q (q (q (w 0x2dac443839f0c8a 0xcc4449852f106e 0xc9c1f74211911e 0x21f444782110012) (w 0xcc4449852f1116 0x1a344c14327817e 0x14bc17f83ef0e06 0x67c2d18886884f)) (q (w 0x2bc415282df0316 0x48c1c684270012 0x1a9c3548ce9094e 0x1e1c6f987331112) (w 0x222c43e83270e96 0xcc4449858b106e 0x1bdc6744123817e 0x2fc091819f8d5a))) (q (q (w 0x48e198833d0b16 0x67c0b38b770421 0x48c7088009145a 0xcf4248858b106e) (w 0x3842091c3311126 0x1ccc004874b064e 0x48c34c869b0d96 0x48e1988893067a)) (q (w 0xfbc381842d166d 0x2ddc191419f85fe 0x204c0cf8009145a 0x16542c9815b02be) (w 0xf6c44181230aa6 0x124419888930a5e 0x225441b888b10fa 0x2ddc05f83ec8247)))) (q (q (q (w 0x29640048167169a 0x20dc05584771126 0xa9607a8e148423 0x241f9816716ed) (w 0x844441883714b2 0x220410888830bf6 0x2242091c8950246 0x84627081cb090e)) (q (w 0x84610884ed1101 0x56c409880b0011 0x16542c9827d033e 0x9f6297888b10fa) (w 0xd92091c2110245 0x8460e58891187a 0x19e473a85291101 0xd8410683650af6))) (q (q (w 0x224a16fc1cb1122 0x21e416f83278a5e 0x21e42c2831285bf 0x16742f38dba8627) (w 0x1d2c39c815b01e6 0xcc636b83370e66 0x216c00484ed0665 0x114c409804f01e6)) (q (w 0x1d2c44783310b32 0x224c19b86d70e66 0x2a54004404f841a 0x303c17082ff0663) (w 0x1abc3718c230e06 0x834449804f0d36 0x31c6a984b6809f 0x9d438182950d1a)))))) (q (q (q (q (q (w 0x224c0048c2305fe 0x154c1088bf301e6 0x220c16f8879009e 0x13e44a81230626) (w 0x225402781f51109 0x22142bc88948247 0x13942d841f5809e 0x220444a874d03ea)) (q (w 0x221409188830002 0x48e0e58891009e 0x16c42d985750f41 0x3f4018867883eb) (w 0x48c3a6859f0836 0x13c44280011106 0xd1444a81cb1122 0x72c44880011106))) (q (q (w 0x225402788850e9a 0x220402789ce8063 0x1e844ec42118062 0x22143a6833d1cf2) (w 0x22041088123009e 0xd3c53b88950062 0x16b2018c04f110a 0x117c3d086790ad6)) (q (w 0x15fa01cc03903ea 0x220c000888109ca 0x101c0e588910ebe 0xee427083e8809f) (w 0x224400088830247 0xee41f441f58396 0x2c6c0bc83288423 0x220427682111106)))) (q (q (q (w 0x221438d887d03ea 0xc40e58891009e 0x2fc270811a82f3 0x14a42ca849702b6) (w 0x5dc43c899701c2 0x2614394898b1126 0x224402788850cda 0xdca0fac0310396)) (q (w 0x56c16fc377192e 0x20dc0f885290b2a 0x4ba189c66d069e 0x5f42ca8d8f0402) (w 0x224c2938acb037e 0x7d418b871f0626 0x13c442888b10fa 0x4be01886550ca6))) (q (q (w 0x2b8c34b82cf16d9 0xb3e2fc888683eb 0x1eb443c877b03dd 0x1a543508c81001e) (w 0x2b2c0df820103ea 0x222c43e86fb0a4e 0x72c44884910cda 0x22142ab8655095a)) (q (w 0x4bc38e8723009e 0xe420fac5d70062 0x1e243d587710192 0x22064c47b03de) (w 0x125c6f380bf054e 0x21e40d581670192 0x224c0f881770a52 0x222c43e85d703ea))))) (q (q (q (q (w 0x2244336834f106e 0x155c32984ad0396 0x1c74391804f110a 0x1fb2064c031025e) (w 0x59c6b6831d1b4a 0x2afc0d5c00909c2 0x5dc72d889283df 0x19b40f78879001e)) (q (w 0x72c448804f110a 0x4bc39180c90062 0x992007c7bf0062 0x3d43fc88390bd2) (w 0x387c1c788868193 0x7f417088790c6a 0x3d4c393838d0316 0x126c56e829502ee))) (q (q (w 0x224c34a868d08f2 0x6ac72d8ad30196 0x222c43e80c91112 0x72c448866d106e) (w 0x2214294800f0062 0x72c4488487009e 0x5f46c78a3c801f 0x21f44418b1b0a36)) (q (w 0x1c0c100871b1116 0x32601886e50dfe 0x4be4c28e1f0485 0x22242da82ed0901) (w 0x1f2c0978553191e 0x222c43e8cf50f56 0x12b410080310cda 0xb3a097c00f1102)))) (q (q (q (w 0x1c0c064812f0c56 0x1b9402788850dfe 0x57c1f540c98062 0x363c11387a50fc2) (w 0x29fc4fc85950b26 0x804336888b0aae 0x13c44286ff0e06 0x164a097c0310dca)) (q (w 0x4bc06488070aba 0x14bc018804f110a 0x2c2064c04f110a 0x19e4379857d18ca) (w 0x120c2698e751882 0xca458786c31106 0x4be44088371126 0x22440bc800f0192))) (q (q (w 0x119444440c98396 0x21f407a81ab19b6 0x9f20bbc0c9111e 0x1c6c0bb88831636) (w 0x14bc01880c9111e 0x28145fe811a82ef 0x59c0bb887901e6 0x17b4443417789da)) (q (w 0x7be30f844482f3 0x2ccc1f18009110e 0xc441b87a11e0a 0x2ff427280c9111e) (w 0xf1a0f8c177110a 0xc4372800905fe 0x7d60bb888509ca 0x7d46b687b90fd9))))))) (q (q (q (q (q (q (w 0x22140ba84e503e2 0x13940ba831d02ee 0x4bc0bbc177110a 0x4be0e588910922) (w 0xca444184d30789 0x12440e5889102ee 0x224c620812f17fa 0x22440bb83291106)) (q (w 0x131a097c4910396 0x134c10840ff81fe 0x2244194888303e3 0x4bc58784910396) (w 0x39f2097c1771126 0x8745e841778772 0xf3a0faccd906b6 0x7d210ec527081a))) (q (q (w 0x419441f58e46 0x12444e88e4284fb 0xa9e44281690f42 0x2fc5fe832d110d) (w 0x42426780090bf2 0xbdc43d8321044a 0x15b444a8679130a 0x21f415385530af2)) (q (w 0x224c24889d11116 0x89644281690782 0x2cfa0bcc61f02f1 0xb3e37d82a7899e) (w 0xab2176c6fb099d 0x15c4164867908ce 0x1d9c0e48078855b 0x224c2c581cb0e36)))) (q (q (q (w 0x131c02b84c28393 0x15e07d8793143e 0x17a408e80d700f1 0x3d426688370fda) (w 0x72444a89a50916 0x224c30084df1102 0xfe42c583a480f3 0x72603c84d50d7a)) (q (w 0x1d0c44783231851 0x33646d9835d005e 0x1a9c10587fb02c2 0x12c4729866705f2) (w 0x21ec2fa84ef0b9e 0x28ac00486bd0396 0x14bc58a420b9126 0x21e217bc2f30593))) (q (q (w 0x3bec3b987090572 0x2224445887d0b2a 0x31c3f388950bea 0x394c23a852f0182) (w 0x1af420480bf0962 0x72c43d82f709de 0x224c10581611106 0x82e0e481cb10f6)) (q (w 0xae60e5816110f5 0x204c30085d9111d 0x72c43d898f02ca 0x82c44088930a4e) (w 0x22044498a590012 0x12e2189c4f70416 0x2c7c44143238e8e 0xbcc58a432d817e))))) (q (q (q (q (w 0x220419683128667 0x28b20e4c1c90416 0x21ec44988c705ee 0x223a105c0bf0396) (w 0x15f433c42f78c02 0x2ff473180f90882 0xb3a189c8810906 0x160470d42cf8396)) (q (w 0xb3c44a81a30cf2 0x35c06887ed01f2 0xc4c29383330012 0x82c44186cf09c6) (w 0x7240e5887b1126 0x1894382420b817e 0xc4e2c18678859f 0x2dc246432d8a0e))) (q (q (w 0x39a40a987ed09fe 0x1af43678837106a 0x3ae41d085b9065a 0x17d403c85c90b6e) (w 0x2203cc20b0392 0x18ac38240b7850e 0x17f46c0888682a7 0xc5c117802e8393)) (q (w 0x21ec66c81cb10f6 0x72443d420b8396 0x224c19382f70396 0x15542ac81388393) (w 0x2fcc43c82cf0b2a 0x21ec445887d0416 0x72400488830396 0xc9c15c84cf05ee)))) (q (q (q (w 0x7260e5889300f2 0x82e3288c850cf5 0x8be4b78007123d 0x2aea143c7d10f79) (w 0xae6771898b0bb6 0xc5c52f85f7012d 0x207a193c4ad059f 0xc2c193814d10d2)) (q (w 0x1d5c136855b0156 0x3844cd430b895a 0xb845ef82951552 0x21a440f814d04ce) (w 0x1c6c055884f017e 0x59c039826d0ab6 0x53625680070012 0x22ec23f8bfb0329))) (q (q (w 0x12ec25b899b1402 0x7a407080f30042 0x6562ad866d097e 0xc2c0ca82cf0299) (w 0x1d5c136855b0156 0x3f20a6c4ad000e 0x4fa07ec7eb0e9a 0x65c004413f8a6a)) (q (w 0x65e14f8008832b 0x220f4c2a30011 0xc0c004429f8542 0xa8e18480088543) (w 0x2206dc0db0011 0x344004429d853a 0x35606a800881a3 0x2206bc0d70011)))))) (q (q (q (q (q (w 0x1b1400440dd81ba 0xc0e3658008859f 0x22184c6c90011 0xa0c00441998332) (w 0xc2e14783148507 0x22188c28f0621 0x2ba4004430f861e 0x8ce1198008862b)) (q (w 0x22193c9ab0011 0x2fcc004432d97a6 0xd165ce80088667 0x221b2caf90011) (w 0x2ed4004438d9562 0xe965dd80088723 0x221e0cd6d0011 0x213400443c79036))) (q (q (w 0xf8e7058008879f 0x221f4cd270011 0xa1400443eb9d56 0x74e0e98008850b) (w 0x3be21f6cda50011 0x2dac00443f3851e 0x101e5de800887f3 0x22059c0b30011)) (q (w 0x3d64004410f821e 0x10b67878008884f 0x22221c78d0011 0xa3c4e540e781ce) (w 0xaae155800888bf 0x22131c2630011 0x1f2400444678c6e 0x14e029800888f7)))) (q (q (q (w 0x220dac28f0369 0xe9c004403b8076 0x6260c48008874f 0x1842019c28f0065) (w 0x49c004428f851e 0x11fe30d8008824f 0x22089c1130011 0xf34004437b86f6)) (q (w 0x20e0418008879b 0x2205ec0bd0011 0x9c4004437986f2 0x26604c800884e3) (w 0x22243c6570011 0x1064004404d809a 0x44608880088833 0x221e4c3c90011))) (q (q (w 0x18140274009831a 0x55c3ab8d60809f 0x15dc2d7415789e6 0x13cc051418d88b2) (w 0x5bc3ab8157031a 0x5bc04188608147 0x55e2ff892c8107 0x28c0418277051d)) (q (w 0x29641b34083917a 0x220a0c6c9170146 0x43c44140838106 0x154c4968bc90296) (w 0x24bc3248d6316ca 0xcd415f8407034e 0xd9c429832d097a 0x20c0c6816f0146))))) (q (q (q (q (w 0xa3e1708bb2821f 0x12f432785cb0485 0x1a6c12089ef0cee 0x24c4198832718b6) (w 0x20c14182a911de 0x2b94478858b02de 0xd9c0c6861f051e 0x12f2193c9170146)) (q (w 0xdcc193874d03a2 0x187c14783350cca 0x43c0518367122e 0x161a147c16f0106) (w 0xcc41c882e1017e 0xa3c49686650612 0x245c0c68283021e 0x43e04180a306ce))) (q (q (w 0x43c49a8a590859 0x28c1b3816f0106 0x3d9a087c853122e 0x19dc7af82cd190a) (w 0x27e450581d11dee 0x43a0c6c6e5081a 0x220a147c92b1b7e 0x46c08f80d30cfe)) (q (w 0x43c274828f0f82 0xa3e1a78a711256 0x1cdc49a81d51275 0x24bc17189390c06) (w 0xd2c35d892d0bea 0xa3c49b88830eba 0x14bc1f741d59256 0x15640cf8592851f)))) (q (q (q (w 0x14bc3818613051e 0x67e17f82a90006 0x1a72147c5a1105d 0x2ee4334430988b2) (w 0xd2e1798134864f 0x373c18489d501bd 0xfea1c8c5710b62 0x16146a543ef8ab6)) (q (w 0x105c0e18738880f 0x1ab426386610bee 0x70e1de86d9098a 0xc2220bc57110a1) (w 0x10b626c8f0716ae 0x26a202c00d0809 0x23721e8c3d10cda 0x25943af815b0a0a))) (q (q (w 0x11ac20b8d050b56 0x2754461856909b2 0x10441ca448d8f9a 0x378c6be8f970322) (w 0x1d3406f41918c3e 0x64446e844512ca 0xbac10f87ad0f8e 0x187c4ce82b505fa)) (q (w 0x9dc4b1848d12be 0x4ec142803701c2 0x124426c824716ae 0x1144a6895b0906) (w 0x2754461856910be 0x29ec05840df8f9a 0x37c34c86a3094a 0x13644ea856910be)))))))) (q (q (q (q (q (q (w 0x29ec40640b18906 0x3c1c34c84a5015e 0x11641e183390772 0x37e24184d91352) (w 0x375446e816f1ea9 0x3842b98b948323 0x118c3e688c30322 0x1a6426c839908ce)) (q (w 0x23720c8c4830fb6 0x142c3a68b6905f2 0x1a640c88965082e 0x1f6c4b18467017e) (w 0x136473a83990212 0x6463e688c30906 0x2c606f80b107a1 0x11c28040df8322))) (q (q (w 0xef421680af07be 0x1a6406f85f119b6 0x118c1cc81090fb6 0x2be24184d90162) (w 0x2c61df8d2d1b5d 0x3c14069805d070d 0x34c02e83f681bf 0x1f6c34c80b11e0a)) (q (w 0x136423183990906 0x62058c0af0212 0xefc26c89a9174a 0x18040868b4e8213) (w 0x14041c28daf0c0a 0x120c26c824701be 0x3c1405885d3008a 0x116057805d01a6)))) (q (q (q (w 0x12841c280f90211 0x34c02e80450d32 0x2bc24184d91e0a 0x1741c240458162) (w 0x91c25183a1015e 0x120c02284a50d32 0x1452057c4d90162 0x742b4813b016a)) (q (w 0x1a6434d8339015e 0x13640588045094a 0xb7400e40458906 0x2be022853f0a72) (w 0x127c1ef804b0055 0x12e03888e28057 0xac25383a107cd 0xc2427f856f046e))) (q (q (w 0x120c26c80110136 0x2bc022853f0a72 0xac4d683fc8163 0xa6c1dc82370906) (w 0x2bc235856f14f6 0xae05884d9008a 0x2c401586050f41 0x150c27f402b808a)) (q (w 0x181444040458a76 0x2c660f891c815f 0x2202057c0af1245 0x261418f88bb1e76) (w 0x249c3af855311aa 0x11ac59685e10b56 0x9aa05ac16909e6 0x6b465d8a5f1d86))))) (q (q (q (q (w 0x235406fc50907f6 0x245c6b183670eae 0x16cc2d58b3b0aa6 0x247c04d83090812) (w 0x5a42798abd11d6 0x174c05a8b991246 0x207c6e488d4816b 0x16ac5048d7b0892)) (q (w 0x174c5cc816909e6 0x102c33a41099246 0x235406f86211966 0x35841088757122e) (w 0x5a427988eb123e 0x358c49385d31732 0x15b408440df9246 0x249c06f87bd016a))) (q (q (w 0x91205ac9231ac6 0x12cc6ea86091e76 0x1d5c48b88d51376 0x1ef46b082110e9e) (w 0x2e640b484f30212 0x246c05a85530ba6 0x4261f8892281bf 0x145c2d584490ce9)) (q (w 0x37c493861f0212 0x13cc48d80b50aa6 0x174c5cc892302d2 0xeb472c8994816b) (w 0x13642b88ba7177e 0xf5426440df8e92 0x24a2084c6d5132a 0x24941a98c9d029a)))) (q (q (q (w 0x67442789230c0e 0x59c1bc410d922e 0x436427810d0eaa 0xc741aa83cf0235) (w 0x9c557413b8782 0x187c60d81e51902 0x91417182b0829b 0x646256852d000e)) (q (w 0x249c4a488251271 0x23543e682b083cb 0xac45e421185c6 0x84610882379176) (w 0x24ac48c8147117d 0x51e0f2821110ae 0x2d946d341e58652 0x19ec52a840f168e))) (q (q (w 0x10a40f28ec30cee 0xca20f2c1470322 0x239c4a481e50502 0x51e0a38191119a) (w 0x12ba081c0ab0205 0x15cc08386dd1d66 0xd9c4a488e7119a 0xb8c43c41918922)) (q (w 0x2d9449e41e5910a 0x2fa40dc893f0bfe 0x84649588bf020e 0xedc5be81410135) (w 0xdd4134814189b2 0x20fc4ef857317be 0x84405182e30eae 0x51c0c8810303ca)))))) (q (q (q (q (q (w 0x41c26c81cc8147 0x28446c85730dba 0x12440c880a3116a 0x86c10f8227028e) (w 0x85c0ec8321064a 0x1aa40f440a3862e 0xa0c44e41478d32 0x220c30289348323)) (q (w 0xffc2a7828c839b 0x106c32041d987ea 0x3a20f2c5710fd6 0x84624b849b0826) (w 0x24aa05cc6b90171 0x85e2488527021e 0x2dfa10dc7c10659 0x89e3aa82df0fe6))) (q (q (w 0x3b5211fc23f126d 0x39ec48b41338266 0x52c5b480bf0196 0x55a0a5c85305c2) (w 0x24e449a8d910c3e 0x904133892b1042 0x52c1b9836f0e9a 0x214c615833d04aa)) (q (w 0x2fc0e3414b9276 0x14bc48b892d07f2 0x24ac17081d30bfe 0x111c374843882af) (w 0x85c0df80c5019a 0x39ec08b891701c2 0x55c13b8b69017e 0x24c42fb8073125e)))) (q (q (q (w 0x24ac170823f11de 0x1ba430f8004818b 0x33638184470e0a 0xddc1b7874d0189) (w 0x30ac49c814b04a6 0xcf412a893510a6 0x220a062c8831276 0x5bc155414b8bfe)) (q (w 0x71e2b2889082af 0x21c09081690532 0xf7c2fe83bb0f2e 0x21542f485ff073e) (w 0x91e1c584ed0906 0x133c2ca855905a9 0x47212ac883110a 0x91c1e5805501b6))) (q (q (w 0xe7c1ef85ed0906 0x21541c585e909da 0x15424e811c84d7 0xf7c2f684830796) (w 0xe2c2f484ed073e 0x1c02140c855048e 0x2da414a88cd0d1e 0xa1417f8892850b)) (q (w 0x1ad435380bf058a 0x21c019861d0c7a 0x8a402a826b0502 0x17b412382070796) (w 0xe7c36385ff07be 0x120c24286b109da 0x15642a838b0bd2 0x2242103c41b0a99))))) (q (q (q (w 0x10410342298bfa 0x2154242838b00aa 0x9ae17f82c8848f 0x21c05f8893110a) (w 0xe2c02a8041048e 0x71a043c855090a 0x17fc04385fd0906 0x220c0038206810f)) (q (w 0x21c1e385fd1122 0x120c02a80410bfe 0x10642a838b090a 0x106c23985650531) (w 0x21e2298dc280ab 0x221413589791062 0x1541ef83bb09f6 0x311404d40558a2e))) (q (q (w 0xe7c415853f1c62 0x2154280806304b2 0x1b1c2768041012a 0x91e22e8c44838f) (w 0x1461ef80510849 0x141c28680f102a1 0x13ec0b28051040e 0x2fc2768055048e)) (w 0x5180c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,1491011),(2,32040223829836485148057604),(3,139102516093015),(4,44734867520721996592357428),(5,17114521813),(6,1573027),(7,132504104534101),(8,163),(9,119860593524869),(10,1013428677843779720),(11,68726725288027),(12,119860593524871),(13,68726725287996),(14,119860593524883),(15,2150170653798176453410861072367660),(20,4021804585968812400673),(21,15101255893),(22,139649050722388),(23,1144014372185055295),(24,12953387134),(25,40546241087151246336802813209816137781),(26,68723839205393),(27,5131999341297973902823682334802054),(28,633902378027459205563952726176),(29,1108002618603749428),(32,15369674963),(34,9335065932723656384674),(36,104465886683271),(37,16107044928),(38,963876432860856372),(39,16175079617),(40,326708295110925327695646011024742464561205),(41,1148524020133584948),(43,8486502191785355698344),(46,1335399),(55,16711606417),(56,16107708528),(58,3394583748518380445701),(60,1135044009724805217),(62,144296839149656702550584573363150118862852),(63,62871669612198455084646532),(64,15369306224),(65,8301998720050741559382),(67,62128917282833),(68,572024229798092847),(69,12953510054),(70,1139543209829392546),(72,38387564200831633959829549),(73,62128782958640),(74,1098997070630109317),(75,1139537163924217958),(76,9335137986467926294580),(77,131956026753228),(79,1248986026960004440160805156375748569702187052),(80,1139528367697559616),(81,4686031507602916499503),(82,123709555138708),(83,92914571714612),(84,2150170652589545835751205056823317),(85,16979255381),(86,609121813219348758730610483232),(87,14227996756),(88,14227914836),(89,74356059200793092361044020),(90,594280135930690231930739916853),(91,12013690932),(92,1148557009912299708),(93,1108005919353659542),(94,8265105167024954974260),(98,7896075746245157240887),(100,16174817448),(102,20771479608895618989079653222183116804),(103,1080995317645107374),(104,10000425012),(106,117107988783156),(107,10000310324),(109,14295408692),(110,117107988668468),(111,77077913344504261616918626),(113,14647106643980540108804),(114,4685981960860659621933),(115,77078356174456123116765236),(116,21103644581454906052675932435790618668),(126,9408852906269715587265),(127,999917878962077843),(128,262474421489161487049996951556),(129,8322211925),(130,1139533865389334624),(132,77380661366792630587416726),(133,81917978796085),(134,76472454251958078204969012),(135,8301998720050741059670),(136,959349742952816692),(137,117110270623796),(145,1761487),(146,572025876515315765),(147,16912449588),(148,314468810091798112895806922805),(149,279806488991789446951831347255),(150,7181353014),(151,14295769256),(152,105015642783906),(153,262473513872351470606270898180),(154,4612194980716322717749),(155,51130982113313),(156,2292174755704676234238833056997408),(157,1080982668562825268),(158,7674638247921580048519),(159,4612068857383210876940),(160,77380587588825184741286048),(163,135800693096500),(165,15369683030),(166,309519165886913839768780783660),(167,495452590437032015),(169,563005484933161020),(170,572019281995808830),(171,1085491218207752244),(172,572019281996005446),(181,6752080350259691896919),(187,972895730905153671),(188,1040423881288851565),(189,62128917299277),(190,563017030140936269),(191,1035945576267456614),(192,136349576364152),(194,2576175538225075449395465035399212),(195,1139536064412590180),(196,76473007717344430653481012),(198,38388006967750141965844546),(200,69521204589670400959774772),(201,80273342496881),(202,95119098552372),(203,1098981675118133300),(204,92919806599220),(205,572024230469156911),(206,139101174472756),(207,563003285574180917),(208,9408852910117939150934),(209,1148538315999994006),(210,1139547610023682263),(212,572013781216280623),(213,118210453372980),(214,508963389520404559),(215,9408852905718818807991),(217,123707340357767),(218,864759856120029237),(221,14295416965),(222,1108007568621101203),(223,563017030140862524),(224,117658549403664),(225,9408879931166081867983),(226,9076834012795983937668),(227,131956765106389),(228,138555176583265),(229,16711688360),(230,14362214486),(231,123709555024007),(232,69827377856572),(233,1008923427472744500),(234,963876435411075158),(236,77380550627778094438146208),(237,10067542161),(238,18611342099260499994968268333807779889),(239,38085074311363111413989420),(241,81917643251765),(242,9408852906269715570881),(243,53332018733109),(244,1098976176620339252),(246,1008922872884494423),(247,572025879736918069),(248,14430150863),(249,102266259734690),(250,67128589928012644399826487125329059872),(255,1144030862041358423),(257,105014165512245),(258,1459221259950268437),(259,1135030266232520913),(260,119860794556561),(261,572024230469304367),(262,1148557008100139191),(264,172881555277442533867509609379641036210196),(266,122105677222655503660146720),(267,64684652355611592850325589),(269,9408708772934126846004),(270,20771662167918654046234764700537208910),(272,1139542655241158743),(273,53332421566496),(274,1085484622010450016),(275,1139543209829220512),(276,15369306232),(277,1148557009912176828),(278,105016045478050),(279,558512881428783188),(280,65289927183391671882604654),(281,9076897063189559279668),(282,32039153918684608174850087),(283,1013409977488539702),(284,53330676531253),(285,633902378470275654318923940002),(286,131957436235919),(287,14362280022),(289,2576175533086661015109635825705014),(290,1139528367697477686),(296,81922005327925),(298,41875225656872439422798155742125236256),(299,9408979024647776305248),(300,125908847075538),(301,1135023662652203101),(304,1148557006153900192),(305,1121528813467394100),(306,14429986952),(310,1139533865390080096),(311,414377898989232148),(312,1080982672254435380),(313,172882219972604732199567167914137847611424),(317,563003285440143392),(318,92367299223639),(319,35737684967444),(321,12282388532),(323,1153060607929065556),(327,9150233647633809678401),(332,138553499295951),(334,103365100077108),(335,1098981675118002228),(336,106115557187636),(337,106115557072948),(338,118761685786772),(339,9298023796645569732693),(342,631425893485978638799280464040),(345,76472860120873842840051777),(347,4686036006805168758850),(348,38387195238944507204976679),(349,74357129229051205103542439),(351,104465886920854),(355,122060220645559),(357,50583239294995),(359,16980549684),(360,1139536058171293783),(361,122105677222655503324528672),(363,139103322169537),(364,609133602681357525397862727783),(365,8191210156572640805006),(371,68726725025851),(374,105564391579709),(379,16711483504),(385,16443416628),(386,572019281995980887),(387,1148555906574876724),(388,131956496613585),(389,1135011022429847605),(390,2040049),(391,139100905906228),(392,864795044787617845),(393,1004422578101125288),(394,1098981675453677620),(398,14496825479),(401,2150190460839210897409972111556612),(403,74357793419941843433873586),(404,756672915240050772),(405,9335169515514951745656),(407,106115691282594),(408,1098981675117879348),(409,17114259508),(413,1148557009912258743),(415,118760209309832),(416,1148522920622260386),(417,1148541614736023735),(418,972894631594852404),(421,4612194980716322758709),(422,1148557008301646014),(426,1080982668563374212),(428,508963389318815791),(431,53332018855968),(432,1148557007093506231),(433,309519165997544756919495245870),(434,1098976177224319028),(435,138552828133500),(436,67627347927078),(437,1148557009173881015),(440,68725987065873),(445,8855306453474102902836),(447,1153045214430683343),(449,68916926151806324590248072),(452,950348591616016516),(454,1139514621251829812),(456,9445881507353825304736),(457,572024227046481959),(459,4612122917074501124161),(461,125909182636167),(462,77380661402831324217827543),(466,77078356174451172697194548),(467,8707894651364148551732),(469,1148557009912430780),(472,9445746394417000456352),(473,139102583947432),(474,1468220762757849094),(480,118757994307636),(482,118761685901447),(484,332153976198153330086034440659073936572468),(485,1035945575865442438),(486,131955825049652),(487,81922609545268),(491,1080987620123672628),(492,67),(493,118211795550334),(497,73752887684665377327054900),(500,118211795263540),(501,117112082309172),(502,972895727750635572),(503,4685981958111478079526),(504,572025879736918108),(505,105565801275445),(507,923326993851793540),(508,5460799257900634308660),(509,572019281996005414),(510,932334193106534532),(512,118207567528072),(513,986377388634980484),(514,65289927223913072338960438),(515,140202229817542),(518,563017031214809165),(522,15053034108739421585474),(524,9002970478055991173172),(526,436901396831920160),(528,131955825319988),(531,77380661164101506740518964),(536,131955825238176),(538,9445872500154771898583),(540,17614360195764928077464281604348329988),(541,53332421566486),(543,46733271162933),(544,9076770979996205965462),(545,972883083366236212),(547,563000534513369133),(551,572019281593229374),(552,68727060791341),(554,572010484829167648),(555,831929559901757939104627564577),(557,9003002016997144002708),(559,864796144500572213),(562,37783101291039163651907637),(564,963886876879142965),(567,65289853238766847614820412),(568,81917978779698),(573,117110606028852),(574,631425893781221133864861925538),(575,116009483796532),(576,12027772588649064611918),(579,963852242866847796),(583,5132063721736688662495436910100668),(585,9335174021314206458072),(588,1148557009375371469),(596,2576175538829833561149505236582446),(597,138549739921469),(602,562985691240636452),(606,1144031967324389497),(608,954868682508107837),(611,999917878962077846),(615,138551351377981),(621,963875881762865213),(637,1139542661952872654),(638,9445746394417134674080),(639,981902929958592674),(640,131951194325124),(647,631424684523265534922973315232),(648,963886881375723584),(649,37480722248663321169739820),(652,1013424826398777409),(656,563009331411722260),(662,1139533859148005463),(664,572019282331312175),(665,9445746396066469290144),(675,463924641380319239),(677,138553499295956),(680,88515048603696),(691,311992929939422362203222278210),(708,123709823836305),(711,56631426015279),(712,77078356174462170967818414),(720,68727060570129),(723,454899300049502253),(732,15436906723),(734,15101255878),(735,4501496501875354517541),(738,6612337910546116370023561327919181),(742,139104932864213),(746,127005875388551),(748,508960090381361169),(752,1153054010859290784),(754,69827377668149),(757,2231327530823468051520077376634924),(773,212945636320753039272520499204),(774,140200551833772),(778,1153058408100069428),(779,508960088569397265),(791,277331515939669825596911108140),(801,1148557008301678808),(802,1031443076219551892),(806,135255031472307),(813,68725181440053),(820,1080995317645164718),(828,119860593524904),(833,118761685786760),(834,14429618321),(836,463926291318824992),(853,8855446083207178076304),(859,6198754595839811264529),(885,6632662411320140293001569326694466),(887,972891882010476677),(890,74357129233564145680179283),(899,572019281996062765),(902,563012082741321796),(906,1153060608667254972),(918,117661972627577),(919,633902378359595187678180262094),(922,1153061708313116862),(944,140754602934455),(950,172882219972604732199567167914137377931330),(951,53332018872340),(962,1139547059529613432),(965,38387564200849228427698231),(967,139104663568468),(968,140203907621080),(969,999917878962176183),(970,122060220809399),(971,959380530956247174),(973,88517196365909),(975,14905446628856175190060),(976,1013431426489106600),(978,1769972931565568044),(979,262470492258846274375257702404),(982,1819512527466643500),(983,1842030525603495980),(987,55528894382085),(989,136904298651784),(992,100615448461398),(994,3252549),(999,3318087),(1000,17181712591),(1001,14942340130748496445506),(1003,14610298737421724516418),(1005,1099002018432434381),(1006,1076464776828543126),(1009,3318097),(1010,9445881516150522241214),(1014,92368775725188),(1015,1153060607929041064),(1016,968378385771675814),(1021,138551351550127),(1023,1117010369560707136),(1024,864771401797632064),(1028,963850593599782998),(1031,1004372544080191591),(1032,16913473660),(1038,1008886589873487968),(1044,140204578365590),(1052,127008023134358),(1054,140202833797267),(1057,21103725760616362950399457159796867116),(1058,572025878931587117),(1066,15369674899),(1070,131957302001805),(1072,123706400833684),(1075,3726679202636424126496),(1079,968374537145360519),(1136,16174612600),(1142,567041827846159105529970335794),(1147,140200551743650),(1150,1117012568181407864),(1153,9445872500154771898528),(1154,35737685065760),(1156,633902378470275652120437309614),(1158,1116972980930379896),(1162,4685981958111276572727),(1185,20771337609745775615891122542405337132),(1204,572024230267854903),(1206,9445881522747256512685),(1208,15369306214),(1218,69827377741886),(1219,51682885672982),(1225,572024230469492798),(1230,34088551882774),(1234,140202229817554),(1235,10134519894),(1236,123709488226454),(1240,495452590168531014),(1241,2576128490155799620174094575067180),(1244,118760209039496),(1245,60480052568134),(1246,14563606612),(1247,14563606624),(1257,77078245453459833969107104),(1258,127008694296791),(1264,14563410004),(1266,14563410006),(1267,972859992011702336),(1269,140200014823574),(1270,140200014921878),(1271,1148555360443572417),(1274,12885737536),(1276,69827377872990),(1277,30240126828564),(1280,572017632124526614),(1282,118759538032775),(1283,118211795378312),(1284,123709958094993),(1285,69827377872958),(1287,77078245444448234050519202),(1288,999917878961684615),(1292,15033368672),(1294,9408979022453115945148),(1298,869296994543542434),(1304,1116974629257904180),(1308,1080945831702069300),(1309,572019281995890736),(1310,262470492037476332793191841836),(1312,69826370822199),(1316,968383332164452484),(1318,1107986125593690175),(1319,140754602696880),(1321,1148522370866495638),(1324,8389304373),(1325,6752310062980900307046),(1327,572019281996005438),(1330,140754468741288),(1331,14563606614),(1332,1148555359906676919),(1336,963858837386477632),(1339,123706333732928),(1343,69825498669118),(1344,116010759012502),(1350,1153061707440652496),(1351,572019281996062790),(1357,563012082607030332),(1362,69827377725500),(1363,508960089911697440),(1369,32989040255012),(1375,34088551882790),(1377,55531042119757),(1378,680113367083835445),(1379,17114259622),(1381,69827377856604),(1385,53332018872373),(1386,56630687752199),(1388,563017031214440493),(1390,414377898519330836),(1397,67623992074260),(1398,563009333223923732),(1403,53332018757652),(1405,1080995317645164735),(1407,53332622876704),(1409,572010484829167686),(1414,9002984002601855197205),(1415,1139532216055480488),(1416,563017031214735452),(1417,1008923424519667808),(1421,1144031964371361887),(1422,75566940623001156706558099),(1423,53332153114644),(1424,53332153114677),(1437,1013430876867526816),(1439,69827377668156),(1440,5071216486275903656476699322957944),(1442,563003286044188704),(1443,307042076661112988414421516332),(1445,572024230469492830),(1448,74355690090206353730830356),(1454,9408965501208202059959),(1458,60480052568102),(1460,32989040254996),(1462,314470321470415540720478142508),(1465,69521019978091384634785926),(1474,77380144799408473029337248),(1475,563017031214735420),(1476,609136323133165828765366542398),(1477,118757994446981),(1485,81922005573714),(1488,76473819473161766634635384),(1491,9408852906269715513494),(1497,68726725189692),(1499,9445881521099733713007),(1504,6752183940748373975134),(1505,9408663734191759048854),(1506,572019282331623472),(1507,9408965512753543241791),(1511,56631627399206),(1517,633902378470248625024578281678),(1518,633902378396380561943999946914),(1519,1139516821281816738),(1520,69822218338743175975985174),(1526,77380661402821421431185430),(1527,292763115857379348),(1532,77380661402821424854696098),(1534,117109263868038),(1537,508942496181780497),(1538,864791188107345973),(1553,1148524020133937302),(1556,756683909819277361),(1560,69825498669088),(1563,67705159069672000947994656),(1564,4868370109736605151514842136494226),(1567,14942159966418610733060),(1568,1139531666433941652),(1573,1139529467276443853),(1575,69822679752751),(1576,7674638256168252833925),(1584,139102516822221),(1585,12885819456),(1586,122060287959175),(1588,138553766846531),(1590,572025879736918076),(1591,4612194980717128228900),(1592,9445746397716005191885),(1596,1108004270019068039),(1599,68725651284027),(1601,9408965508355497582782),(1602,69827176046639),(1612,140202699489448),(1620,59380540940324),(1621,463924644199129120),(1629,69825297129531),(1634,62129655373895),(1637,572025876515348512),(1644,53330676531260),(1647,972895727079120967),(1650,69826370846779),(1664,67103352950408152362049574),(1666,9445818456959444811989),(1669,122408425186410819356295234),(1670,119688342092277903713206338),(1671,1004420928631717972),(1674,1004420928095387712),(1676,436895898266763281),(1679,118757994422408),(1685,1108004270019068111),(1687,572025879736934462),(1688,999917878961954951),(1693,311992929939422362203423604802),(1694,123709554868372),(1697,1468220762757849127),(1699,463906499438460975),(1709,53332622876737),(1713,572025879736934494),(1720,11275526276),(1730,9408978994412750389408),(1744,562985691240636436),(1745,508962289807368260),(1756,1008927827197329615),(1757,1148524020133838998),(1758,1148557009912316094),(1759,123709353894021),(1763,103912372674657),(1765,563003285842878496),(1767,9445818456959444770976),(1768,52232909922324),(1770,571992890495377430),(1772,508960090515578897),(1774,69827377668161),(1778,1148557009912447198),(1781,3136266277794537988117),(1790,571992890830938160),(1792,9445818456959444811991),(1801,1040435979809603750),(1803,35737685082132),(1808,10847149439983603335174),(1811,46733606690866),(1812,46733606707253),(1817,1148522920622260288),(1821,62127776063527),(1830,118757323341969),(1833,9002984002601856114836),(1835,562985691710398496),(1837,69827377766453),(1843,563017029805056045),(1848,4686035998007800373303),(1849,81917643235378),(1850,139102651064525),(1855,869298093988085922),(1856,87970997764241),(1870,121504558719036),(1873,68725181521973),(1897,262463237744553761983627837444),(1904,32038674285319895036256262),(1909,68725987065921),(1910,999917878961954963),(1912,118211661512887),(1915,572024230469533775),(1919,9482765964655509372982),(1922,14765695109),(1924,68726725247041),(1928,869299194304921649),(1932,972894628238917765),(1941,972895729294246024),(1944,572008833883758630),(1948,123709555138696),(1953,123709554868369),(1959,118210252169382),(1961,572024229798355023),(1963,122407539720160235898421252),(1966,69826370871355),(1968,1148544910854865062),(1972,563012080190865453),(1973,508967236401504301),(1976,62128917159968),(1982,14905541226988472623148),(1986,35738289143825),(1995,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c27d8507040d 0x3e41df8177098e 0x17fc028806309da 0x14040e38645068a) (w 0x1b1c276809510aa 0x8a41cf804104b2 0x412020c5f90bfe 0x5f412140518a82)) (q (w 0x17e02f813c80ab 0x156432583af1361 0x156c3248a00812b 0x21f412a8892827b) (w 0x546442887b02c2 0x27420c80670325 0x39c42e820f00be 0xb8417882410756))) (q (q (w 0xd5c1ad843d1026 0xc5c57d88f70c2e 0x20dc6f28dbd047a 0x21ec0b085f50d86) (w 0x19b400388910396 0x26f40b2813a80bf 0x185c1ab881305e2 0x584248805f005e)) (q (w 0x1c44881cb10f6 0xc441d2405f8cda 0x7840f585450456 0x22446de85911932) (w 0x1bec05583b30652 0x1c6c0188349106e 0x14bc0a840679106 0x326204ec58b1126)))) (q (q (q (w 0x17d46de80670932 0x2ac1d983291122 0x19e44183490df6 0x21ea073c27514a5) (w 0xd8c0c6413b825e 0x16c042807e82a3 0x20dc3cb817301b2 0x48402dc46107ea)) (q (w 0x35c408d407f82e6 0x5cc02d807f00ca 0x1fe3a487e480b7 0x2a9429b85231365) (w 0x92418b807f112a 0x57401a8357111e 0x222c43d84cf0b42 0x1c097842b10fa))) (q (q (w 0x204c015888304fa 0x162c112403580b6 0x1adc409405b806a 0x21ec3d085791412) (w 0xd402d888f025e 0x1fe015888304fa 0x5e42a98d631111 0x22543b181d10b52)) (q (w 0x1e8400386df00fe 0xd402d888f05da 0xac441827d025e 0x9f4097887b0a32) (w 0xd6272802b1106 0x12b409d834f0139 0x16e01a8885000e 0x225402d800b1105))))) (q (q (q (q (w 0x2162be831280ff 0xd44428e5b00fd 0x133c55283da80ff 0xd4442852f0df6) (w 0x36c152805b1106 0x1fc02d888309ae 0xe5c2178eea806b 0x1fe38186e70b32)) (q (w 0x7c4587409d8a5e 0x16c44180351126 0x2146328bfc825f 0x134c625812f1882) (w 0x220c24180351126 0xdc262403580b6 0x34ac63c80850136 0x120c41b86011896))) (q (q (w 0xd444886cf09aa 0x1e4015888480b7 0x16e01a889100b6 0x158419083630e01) (w 0x2d2c7ae8727060a 0x220c0e5887b10fa 0x222432486e500b6 0x1e601a88910bea)) (q (w 0xd444887591a09 0x223c01a88e0810b 0x22440e584cf00f2 0x21ea03cc6fb006a) (w 0xd444881cb0d6e 0x22440b682f71026 0xe4287412f806a 0x1e444a8745025e)))) (q (q (q (w 0xe601a889109ce 0x21403cc3090b51 0x20443a785410926 0xd444884e70072) (w 0x223c033805e8073 0x1b3411d8b0f0cba 0x379435e873b106e 0x220c01a88910392)) (q (w 0x17e01c888500b6 0x21ec6ec806f1025 0x18044478b1b0396 0x221402d80351122) (w 0x2222033c05f0072 0x2c6c44a85f514be 0xbc01c888500b6 0x72c43d805f00ce))) (q (q (w 0x224417b80351122 0x1b3423e4039806a 0x22540178a5e80b7 0x17d448a888880bf) (w 0xe42a981cb10f6 0x19e43c80351122 0x19c44a873b0c29 0x3262037c0351122)) (q (w 0x1642042c0390a8a 0x2e44b683f308be 0x225439d806f010a 0x19b40e585f500ce) (w 0xd72033c0351122 0x2ff450281651852 0x72c43d816105e2 0x19c01a889109d6)))))) (q (q (q (q (q (w 0x6ec03181c480df 0x17d403780f3023a 0x224403386d109d6 0x1b4441b803b006a) (w 0xee01a889100ce 0x224401d85cd1109 0xd444882f7006a 0x22142bc80388077)) (q (w 0xec01a88910392 0x22546b182f680c7 0x154c2fa888900c6 0x224401d88930072) (w 0x1bac1da4035806a 0x192433a8cc5089a 0x1c5c569819c8073 0xb5c44280390c3a))) (q (q (w 0x564371868d0086 0x21f444583fb1696 0xe644180351102 0x1fc477080910505) (w 0xc5c017831f0086 0x5640d3821f0d1e 0xfec65d8b4b0e56 0xee324871b1116)) (q (w 0x1b0401c887b1106 0xd444081031126 0x21ea01cc0811ac6 0x356c4404043801e) (w 0xe4018887b006a 0x1b542b8823a80c7 0x20dc1d986c10e7e 0x13646384067806a)))) (q (q (q (w 0x15c4700406f8ae2 0xe741bf8678810b 0x1b542e9806f010a 0x204c2b88a0880df) (w 0x216449887b0b42 0x19c0378749111e 0x22540188063110a 0x411440398072)) (q (w 0x220401c888300c7 0x7dc5594039806a 0xe601c897080cf 0xba037c4dd0f25) (w 0x1c6c0aa831705b2 0x38ec1b440918c92 0x220205cc6490416 0x21e2097c0350a6a))) (q (q (w 0xc5c192813b858e 0x1124788867a82b3 0xc5c43d8a771676 0x1b7416c416d910a) (w 0xc5c2a9816d005e 0x1eb4685888509b2 0x103469782cd02b2 0x154c43e888b0c92)) (q (w 0x1c0c10082e10e36 0x204a0accacb0dca 0x58c0b6c0bf0d0a 0x1fa42b1827b0936) (w 0x1e941f083e50826 0x31fc256888b0c5e 0x220444780c910f6 0x32443d8089006a))))) (q (q (q (q (w 0x2b2c1008159111e 0x16ec372812f0e06 0x2262f688890072 0x136426283ad0121) (w 0x1c5c24786a30d5a 0xda2048c34f111e 0x1c9c0aa87cb1a86 0x3941a8842f0f4a)) (q (w 0x18745e286750a62 0x154c4458f5d0122 0x192417086df095a 0x1f2c2404091911e) (w 0x339439387a50d16 0x321410c8368825f 0x114c16b888482b3 0xb343d287b1049e))) (q (q (w 0x7e42178159025e 0x12b44458bc50cea 0x5de43d86491126 0x2d1c55385250051) (w 0x1d5c44285570aba 0x5dc30e82010e2a 0x17e4447809110f6 0xe42dd887d05c2)) (q (w 0x17b444480351102 0xa604488930d82 0x144c3e584150b89 0x4ea048c7a50f5e) (w 0x29dc59d413b9482 0x1124229888502f3 0x1ec45e28675049e 0x21f409d87a50122)))) (q (q (q (w 0x192409783170aa6 0x222c25680351102 0x22142268d0a831b 0x1b7416c867509b2) (w 0x3d740178f7d0122 0x222c0978317031a 0x1c6c256855310fa 0x24632480351102)) (q (w 0x144c39383170275 0x10bc2ee86750d16 0x154c04883e10866 0x3dac04940918c92) (w 0x81424b4093885e 0x1db43e28691092a 0x4ee324858d1a1a 0x221459d855102f1))) (q (q (w 0x7ec33d84490276 0x12b443e888b0c52 0xd444086490126 0x2214226813a831b) (w 0x19d4072844902f2 0x21f44458093031a 0x192401a8881095a 0x140c05187268127)) (q (w 0x2f142078b470276 0x24405c8159085e 0x21f444586490126 0x20401a8881095a) (w 0x222401c85bb0052 0x1322014c0890bda 0x8a2040c6cf01ea 0x2f1c1ad40298052))))))) (q (q (q (q (q (q (w 0x30a444281630cf6 0x112410483091026 0xcc0c44089911e 0x2143b540338c7a) (w 0xee427f872f0066 0x22444783a30d62 0x1a7c2fe88370bf2 0xc443d86ad0912)) (q (w 0x17b401488950daa 0x22437780390aa6 0xe42a983a30bf2 0xc443d88950daa) (w 0xce01484890d5a 0x122c0198c650711 0x269401c8553106e 0x1cb42708029112a))) (q (q (w 0x2672014c229006a 0x111a019cabf007e 0xc7c66c40398d1e 0x1660478058807f) (w 0xbd41728c4f013d 0xbc01f812b06b6 0x1c6c43e888b10f2 0x220457f855d1862)) (q (w 0x15c042c161006a 0x16642a984c7077a 0xecc27080f515fe 0xd4440854b02c2) (w 0x2262c580290a2e 0x1744065818b04fd 0x1fb4211841f074e 0x34c477686b10a92)))) (q (q (q (w 0x138407d87930346 0x152c36083b31102 0x2bfc2a980350052 0x162c4408089112a) (w 0x3742044c161006a 0x223c095845302da 0x22421788790bf2 0x5841d98aff0b32)) (q (w 0x145c43e888b0a96 0xd4440858b0052 0x1a3440786f48113 0x3c4478ad30c92) (w 0x21ec01a88810062 0x22240d584e10112 0x23e044887b0bda 0xbec2ae821102ed))) (q (q (w 0x1084065843f0252 0x1b6436e888910f2 0x21f444586fb011e 0x3c44780290a2e) (w 0x220c01a88810062 0x872047c08910f6 0x3d4c3b685570d22 0x17b444486491ac6)) (q (w 0x224c3728acb0c4a 0x16ec43e888b011e 0x3c44780290a2e 0x2204044887b0062) (w 0x72c4488001006a 0xd4440808910f6 0xd403188808113 0x23e74e802880c7))))) (q (q (q (q (w 0x23c44a81690721 0x220c044888509b2 0x246267889300c6 0x15c2cd85f90861) (w 0x221426c85ed0052 0x15e03188830112 0x16943a4843f04e1 0x21e40478091112a)) (q (w 0x220444984cf00ae 0x220c26c8029006a 0x15e044888500c6 0x3bc3f683a30ddd) (w 0x11433c84591352 0xa441b85430a76 0x224442839b09b2 0xf32014c0631106))) (q (q (w 0x15c007817514b2 0x18c44180351102 0xa44498089110a 0xef42708406801f) (w 0x15e00786088053 0x18e00781c30c11 0x2382044c64904e5 0x23e01a88810002)) (q (w 0x22440e584cf0e09 0x23c447861f0e5a 0x12b405581030a6a 0xd4440800f110e) (w 0x224c2678a9a811f 0x2460e5800f110e 0x220c3a781a50fdd 0x14d40484093811e)))) (q (q (q (w 0xd444080931126 0x36e402d4091911e 0x1cec1ce86b917b6 0x20dc2c286cf0bea) (w 0xd40e4808f1106 0x17c43d405b910a 0x17e2fa88890396 0x122c1c480d707c5)) (q (w 0x319407a80810d6a 0x16c714805f0aa6 0x223c007883710f2 0x2204047888309be) (w 0x1ae40e5887b006a 0x16e04888850392 0x222c19d80891129 0x16d4047888310fa))) (q (q (w 0x3c44385f51112 0xd444081c9111e 0x21ec048888502c2 0x16e300805b0396) (w 0x220453282a71125 0x21e202fc0c9006a 0x133c38180fb17da 0x23c44186d51126)) (q (w 0x10d4156408181c2 0x145c2da80df0102 0x15c42f88e011112 0x32426c805f112a) (w 0x23c441800f110e 0x16640c8808480bf 0x269407a88951072 0x220c24a847509c2)))))) (q (q (q (q (q (w 0xd44408529011e 0x342c0fa408182c2 0x26ec3238109112a 0x131c1d683bd1112) (w 0x356c2a984e101ea 0x3c443887d1116 0xd4440808f1106 0xe3c02f888502c2)) (q (w 0x220400788870102 0x79c02f8885006a 0xd4440805f110a 0x17e01a88810086) (w 0x10e01a80431101 0x224c2558b3f1129 0xd444087530e92 0x2dca044c04300be))) (q (q (w 0x1e4c69882830792 0x154c04284e101ea 0x1d941678d5b0b32 0x220c00788370e36) (w 0x14a41a7805f011e 0x221402d81e702c2 0x10c01a88810112 0x16643738d3a8123)) (q (w 0x224c25587031ab6 0xe3c04888950e7a 0x14a40b081e70102 0x17c0218089110a) (w 0x3c443887d1116 0x10e04780351102 0x15e021805b00ad 0x131c44a80fb0109)))) (q (q (q (w 0x154c02b83bd0052 0x5842cc8d5b09c2 0x220c01a88810a52 0x10cc4214029811e) (w 0x1c1c3448a8f0c92 0x221c44585b50076 0x223c0478883001e 0xef42de403b8086)) (q (w 0x221401d888900af 0x17e04788830052 0x204c2de80450b11 0x220c41b805f02ba) (w 0x224c0148885011e 0x21f40078887056e 0x17e021888f1116 0x221c44984ab1535))) (q (q (w 0x206021888f001e 0x16c04780631105 0xacc2d4405b8086 0x1cfc321805b0612) (w 0x17c44a85710102 0xa444284d9111e 0x16e021808f1106 0x15c439f864300f1)) (q (w 0xec444405f89b2 0xc2440989d502ba 0x224c02f889508da 0x145c01a88810a6a) (w 0x10c014888500b6 0xba031c08f1106 0x220c4098c03020e 0x5cc021888f011e))))) (q (q (q (q (w 0xec44483bd098e 0x225426c85ab02b6 0x220429a889300be 0x221402d8517006a) (w 0x23c44180430052 0x23c441857300c6 0x1082014c029110a 0x2214294849b0196)) (q (w 0x220c01a888105ae 0x221c15b8893011e 0xc4445887d001e 0x10c447802910f6) (w 0x22242c7819a805f 0x11e477b8839147a 0x17042e1868d08ea 0x2b7456982e905f6))) (q (q (w 0x108407a80cb04de 0x220c16b88850a52 0x21f415b8893011e 0xa443d80311116) (w 0x22041c78043111e 0x3c4438035005e 0x1244055810e801f 0xc22014c0ab047e)) (q (w 0x1d5c2f085b31206 0x1d5c143817509e6 0x3a014c2d70052 0xfcc389402f84a6) (w 0x2842018c6f11212 0xd607c84ad14ce 0xee1928393157d 0x10e32483691325)))) (q (q (q (w 0x3a02dcb0d0e05 0x17cc00740638372 0x2062938aec80f3 0x22ea042c52f04b5) (w 0x2ac49d40898a52 0x445e408f9252 0x1b400740919176 0x207c055882080db)) (q (w 0x27e303800e8127 0x1c3a051c5ef001d 0x3a055c6f10e7e 0x74c00740b98c0a) (w 0x3241af89168193 0x5c4410845301bf 0x7340ad817514e2 0x14bc1fc40e591ae))) (q (q (w 0x98410d893901ae 0x73406288bd03aa 0x235c0a5892d0e36 0x48408889a68213) (w 0x732088c0db0236 0x24b411f821707e2 0x394084412b8296 0x32448b40e59276)) (q (w 0x162c1a780e50256 0x114c0af80de81cb 0x24d42c5804d1042 0x13607289390132) (w 0x75404184e90221 0xd3c026892b14e2 0x20e0cc800e809b 0x3a04cc195001d)))))))) (q (q (q (q (q (q (q (w 0x1cc132406180c2 0x13602680df801e 0x39607780f91219 0x1ae06b806b0239) (w 0x3a077c1d7001d 0x9a473f40f98bfe 0xa740c1819506f6 0x2141fc4109801e)) (q (w 0x44648c891b1246 0x4ae0ba8861001d 0xcbc1bb8a25001d 0x4415082a302ce) (w 0x4ac064413b8212 0x6746e381268193 0x29c08841598212 0x4240ce81270bfe))) (q (q (w 0x446095804d03a6 0x4443a580a71251 0x4ec095804d03a6 0x46c1e083548223) (w 0x444007415f89ee 0x29c007411182b2 0xdb43ad815e82b3 0x7b2084c1090276)) (q (w 0x44408489470192 0x3a064c04d0256 0x5d40d940b38166 0x3240268001079e) (w 0x158419281508213 0x2d2c1828d2f1482 0x36c000891f07b2 0xa409386490dca)))) (q (q (q (w 0x13400081091176 0x28e2084c0c901b6 0x402e810902ae 0x3a084c0c9009a) (w 0x42425e874d084e 0x17406480db095a 0x248a084c175009a 0x36c026830d02b2)) (q (w 0x55c4bb41118192 0x176084805d0222 0x162c4df81cf001d 0x42406b80d10326) (w 0xc7202ec05d0192 0x1814025410982ce 0x132088c00f069e 0x22ea053c00f014e))) (q (q (w 0x1144029814d06b2 0x49c2da82b71252 0x247c086891b010a 0x4440c980a71232) (w 0x12b41ec800f0bfe 0x32406880db01ae 0x1752026c05d009a 0xe0c2d940538506)) (q (w 0x17dc007405d89e6 0x29c02680b0821b 0x2da2026c0c901b6 0x104460405b80b6) (w 0x6e17f801a814f 0x13fa058c6050a01 0xefc2418e75006e 0x32626e80fc806f))))) (q (q (q (q (w 0x207a07ec1611039 0x4ae410882f0002 0x121a09dc15b0365 0xf3c26e890d0002) (w 0x47c3dd80d701a2 0x23f20a8c0f3022e 0x100c13184870002 0xfdc28083fd080a)) (q (w 0x35c0688115079e 0x4aa006c00d0552 0x13d426e815d03b6 0x54400680a509d2) (w 0xd3c0ad80f30276 0x5840ae8822801b 0x56c06b811700ca 0x208a032c0f3001a))) (q (q (w 0x34079815d03b6 0x9b46ee8126822b 0x21bc007413b9232 0x34407e813b02a3) (w 0xa0c4a5811501b6 0x584032800d0666 0x1961418150801b 0xc5207ec1b7001d)) (q (w 0x1c12241158132 0x2c4007413b917a 0x546081822e8163 0x6820abc46b0611) (w 0x1aa415d41598ae2 0x5b630981b482bf 0xe720b9c4f30f21 0x13941d841778daa)))) (q (q (q (w 0x60e26c839082f3 0x40a0c4c4dd03c9 0x373c0a0418b968a 0x63602684428283) (w 0x1e9a054c3810151 0x1944254419186fa 0x6565cd8a308327 0x3a0ccc5e50205)) (q (w 0x97c007419b84ba 0x686133800e833b 0x3a039c073001d 0x6c4007406980d2) (w 0x236c02088d4801f 0xb636b802c8347 0x69645a80fd1001 0x6ae280830d1219))) (q (q (w 0x6ea0d8c2e1053d 0x67462841b381e6 0x4344b0407b80f6 0x16341058a3c833b) (w 0x6d6372852b0aba 0x46a08cc0730231 0x3dc05841b781a6 0x6da0dccd1f023e)) (q (w 0x18405841b781da 0x2c20e2c1b90387 0x712024c1b90092 0x1acc5c441c59b7e) (w 0x38415f82c5062e 0x72636d806317c2 0x2c20e5c0d30161 0x2c20e7c0f701da)))))) (q (q (q (q (q (w 0x2512078c0f101d6 0x1cc08e41d38172 0x2edc5b241d581f6 0x36ec61181a70d5e) (w 0x36a0ebc3370dae 0x11bc5c380bf15d6 0xb0c13a8e2683b7 0x79636a8357062e)) (q (w 0x7ae07b80fd1b75 0x7b65b480bf08dd 0xeb407c8bcf1279 0x3ec6dd84cb034e) (w 0x252417f8b69117e 0x13448c80cb0daa 0x154c0d38d0083e3 0x7d63248bc10462))) (q (q (w 0x7e60848b130241 0x55652f8cdf02a9 0xa720dccf190371 0x29220fdc0d70106) (w 0x3c0f942018916 0x2f0c1a08289057e 0xa2c07e81aa840b 0x6aa103c9ed13d6)) (q (w 0x7e207bc0f701da 0x448c89e100e6 0x6ae0b3809f128e 0x7e64f08073067d) (w 0x251c00080411231 0xa2c6114209813e 0x9c01289fa8417 0x82e076820a804b)))) (q (q (q (w 0x76a104c2091279 0x824000891913c2 0x4144a480b9128a 0xbe404f8947095a) (w 0x4144a481ab11b2 0x6ae04f8947095a 0x26ec4fc858f003d 0x1b942da8b6d0e4e)) (q (w 0x18b40c785c6803f 0x6400e80b0831f 0xa446a40138026 0x13640a28ba68033) (w 0xd34008805f008a 0xa2c0d2401d8306 0x5dc0c4809a80bf 0x198c0cd81f28137))) (q (q (w 0x1ccc39a83750df2 0x26e064809a828b 0x5d46df820b0091 0x4a024c33709d2) (w 0x32627e8533170a 0x13a40ba81b70389 0x32626880c882ef 0x60e29985770025)) (q (w 0x16c42d6853902ad 0x15ac009418989ca 0x6960bc81890aea 0x1cd41de86af064d) (w 0x15c419b81af16ba 0x1a405841b78daa 0xc5c073406180c2 0x3b4068823281cf))))) (q (q (q (q (w 0x76e5268356838b 0x456167830f0229 0x25ba0f9c1ab1255 0x130403f416d82da) (w 0x10e203fc8eb0a5e 0x1e7c099c1331eae 0x80c52942098632 0x1bc07d86b5023e)) (q (w 0x18426e8571119a 0x4d44604203907a 0x3cc41441359192 0x76a107c57913a6) (w 0x1bc79586b502b6 0x52037c4dd01f6 0x1bc45d8b69017e 0x15c441e84dd00c2))) (q (q (w 0x5a410740158daa 0x20f4030806e83b7 0x1192037c6d50ae2 0x83e49388eb010a) (w 0x84645f81e71169 0x2bfc23a85530f29 0x8660ad88d915a6 0x3ec10c82f103c9)) (q (w 0x13840398f2b02b6 0x151c76941e58422 0xbec174802506b2 0x10fc165849b0d22) (w 0x238c065852915a6 0x38a413b88df11ba 0x2362108c1e507b2 0x2e40f282111c52)))) (q (q (q (w 0x846070843883cb 0x4d200ec73f0039 0x80c179806f01f2 0x79471480b9003a) (w 0x7452c88e680df 0x1be03781e50172 0xbc470b80e719b1 0x138407d81d5017e)) (q (w 0x4d6179892681cf 0x8220eac2f111a9 0x241466c80c103ee 0x2da4559802302c2) (w 0x247c07388bb03aa 0x247448c88d511d6 0x4d400a40e780de 0x1bc46a80e7003a))) (q (q (w 0x3e449640158172 0x40f3892a803b 0x400e406f802a 0x190c0ab8a8c803b) (w 0xd9c073c73f09e6 0x449a801d0696 0x144400a806f0172 0x3e448d401d802a)) (q (w 0x45c13c8e7280df 0x207c079816503be 0xd74344824b049a 0x22ec0b082f119b2) (w 0x1cc48c891f0e36 0x385c3db8c3e826b 0x351c56a816105a6 0x23ac48f813504ee))))))) (q (q (q (q (q (q (w 0x30fc3cf41359232 0xbc466c8e170f6e 0x1bc09a80ae83ab 0x58403f406f923a) (w 0x1bc48b407f91aa 0x1be00e801511aa 0x248a09ac66d03b5 0x4d627981350f22)) (q (w 0x19ec33e864b06c5 0x55c09584f9049a 0xc642d58a090892 0x384066899d0a2e) (w 0x15e40b981191246 0x351c01180bf02d2 0x22ec13b84b51b42 0x39c49382f3026a))) (q (q (w 0x23ac48f86df09e6 0x5400e88d5123a 0x1ac100401580de 0x138407a8407134a) (w 0x25e200ec011002a 0xe3c6d1406b8172 0x33600a833280df 0x19c413a81b106b9)) (q (w 0x140c24080bf0d2e 0x16643e784791ba2 0x2f429482d30272 0xd6447789311956) (w 0x24b42da806f0122 0x24ac28882cf0296 0x144449581610002 0x2fc040406f8002)))) (q (q (q (w 0x1bc1b380090c3e 0x4495814b125a 0x44978015019a 0x400e81cd003a) (w 0x187c26d8bb28013 0x52c49680e706ce 0x7400081cd0002 0x58411140098012)) (q (w 0x4e419988ba80df 0x58404a8f7100de 0x247c46a80151232 0x248c00e891711d6) (w 0xf5a004c009123a 0x1cc004801d89e6 0x14dc0c84009802a 0xaf411680ee802b))) (q (q (w 0x21604285948103 0x37c004c0b90011 0x20842948086812b 0x7cc04880c502e2) (w 0x1c438d8001012a 0x26c08740878012 0x24043874d0002 0x256000892a810f)) (q (w 0xdac04281f1127d 0x3c0ad85530cd2 0x3ec21882c70882 0x1b5c2708ef11e9e) (w 0x2160438009066e 0x1d340d783b9036d 0x2160438009010a 0x8346c285530f35))))) (q (q (q (q (w 0x1a341488496818b 0x2c4430f8c6f0e0a 0xd9a066c001042e 0x3e449680cd018a) (w 0x25404380110002 0x21e0048071010a 0x2140438001021d 0x216004804d0012)) (q (w 0x13cc0ba82510241 0xd3c00c892700e6 0x2f7a043c009010a 0x59c5278373005e) (w 0x441078741067a 0x21448c891d00e2 0x343c163402f8012 0x12dc21d8100812b))) (q (q (w 0x154c070817b0976 0x3163a0820d03ae 0x314493861f0035 0x247c38d8095122e) (w 0x7ac0588021066e 0x1c401788bb0416 0x3e448d891d0012 0x21c00dc0851232)) (q (w 0x1740ec83ca8043 0x26c279817503d6 0xd0c0ab874d00e6 0x6c00c80211176) (w 0x24042834f01f2 0x2605c8009009a 0x3ac030401b821a 0x107409c40218242)))) (q (q (q (w 0xaa400185291ab6 0x18c7b0402f954e 0x112c2ac859680bb 0x5840378f710272) (w 0x293c5ee814480df 0x1b4c2bc833d13de 0x1f7450740718e9a 0x57a042c1e1068e)) (q (w 0xafc5298c83019e 0x2922042c6af010a 0x1cc0dd84cb140e 0x21e269848301f6) (w 0x27204ac53d0025 0x214161409b85f2 0x6a042c0110daa 0x58404d409d8016))) (q (q (w 0x31606c80b08137 0x120c26b80db1ca5 0x59c11340cd8606 0x25a409640cf8022) (w 0x4a073c6130c1e 0x2b140aa40eb8afa 0xd642f540ef863e 0x4e05d80128203)) (q (w 0xe3205dc01117bd 0x445fc410f8022 0x4d600884fe8257 0x232098c0110261) (w 0x4422d408d8022 0x1160088044828b 0xda0a5c0111491 0x4404040378022)))))) (q (q (q (q (q (w 0x2ce00880b28103 0x1c20aac0110409 0x4404340718022 0xbec17480048023) (w 0x32c21f82970076 0x34c030400584ee 0x21e03986828077 0x25fa0afc4e111ca)) (q (w 0x13844bb80ef0016 0x38a4492400b92c2 0x13840fa400b8016 0xd2404240ef81f6) (w 0x25dc077897f0b0a 0x2c46580fb12c2 0x25f2005c10d02be 0x31c30540858bca))) (q (q (w 0x2a063c2770182 0x692005c09f0172 0x162077c74d02de 0x3640c040598776) (w 0x3660b389b90242 0x57e27688e500e6 0x8f40cd82db0615 0x59c39a8a4f06e6)) (q (w 0x13b406c417b867a 0x2c590893681b3 0x239403980d9124a 0x36418f823881b3) (w 0x34c062419192fe 0x50c6308b40818b 0xafc5408ba10292 0x25f407e80590656)))) (q (q (q (w 0x4740698371121a 0x24944de81bb0372 0x156c06c816308aa 0x1cc005893712fe) (w 0x1660c888cb01e6 0x47c05f8b1f1379 0x1644178165022e 0x232c005893701e6)) (q (w 0x4e202cc0730322 0x34e2ac855502c2 0x1d8453486811871 0xb0c14582890d5e) (w 0x3c03186d70692 0x8520a1c0f313d6 0x3dc406941498fa6 0x2c49b896b1216))) (q (q (w 0x522069c0d91196 0x3dc42cb851d0896 0x242c06982f10b2a 0x25dc06c88cb12d6) (w 0x31409040d38172 0x3640b080d28243 0x3cc0dd820681a7 0x2d120a4c0d300b2)) (q (w 0x154c0a1416382c2 0x40c069805902c6 0x2c49b8149124a 0xa4042405981b2) (w 0x21602c894711ca 0x5d4038857902f5 0x2494042897f0e9a 0x251c472802902be))))) (q (q (q (q (w 0x1644a3804f00b2 0x5e447e407191ca 0x13cc0b485330fa2 0x15040f18144810b) (w 0x124404287630f1e 0x251c1a7816905e2 0x664492408580b2 0x2c49b897f010a)) (q (w 0xa3a005c8cb00e2 0x25dc02c89471412 0x21428b8f96810b 0x25dc0e389550c3e) (w 0x5a412b897d0af2 0x164005894700e2 0x2c71389248017 0x2e403888cb04ee))) (q (q (w 0x29401d81b88017 0x182038c4e902d2 0x1cc79c408581da 0x2c069c4f3014b) (w 0x2e04f8059128e 0x4f41f782af14bd 0x366020895680b3 0x3b6060807d19b1)) (q (w 0x164a09ec52b1285 0x1c920a1c59508ae 0x258a0a2c64f0aba 0xa446b4097812e) (w 0x6600c89268053 0x5262ee82350bbd 0x16a014c0291271 0x24ba02dc4830d8e)))) (q (q (q (w 0x233a0afc965013a 0x24fa0b1c8bd013a 0x27446b417b80f2 0x2744a5419191d2) (w 0x2744b941999256 0x14b44a4419b9262 0x4ee09d88cc834b 0x6be5b481fd13f5)) (q (w 0x19e17780671bf9 0x2520c7c5b5031d 0x16fc14940958a8a 0xa6014892a8363) (w 0x24b200cc0191231 0x12a0dbc959013a 0x2744bd404b8172 0x2e411041c7926a))) (q (q (w 0x5460a8893083af 0x53a047c01b011d 0x25a4097872b0d16 0xed2097c31f01ce) (w 0x1f3c0a48e210ca6 0x5263d2879d0f5a 0x2744a5802b1251 0x1a9c22f8030829f)) (q (w 0x16a40ac84990fb6 0x190c39f821302ae 0x139449d80ab143a 0x41400386c300a2) (w 0xc6005814f011e 0x13940c481790305 0x14405c876280a3 0x64c0da8aca8157))))))))) (q (q (q (q (q (q (q (q (w 0x55e505898514fe 0x24a2075c58301d5 0xe473341598036 0x1460b780508073) (w 0x7a0b7c10d127d 0x63c29185370636 0x7e1798aa506ae 0x160c1e280ff0161)) (q (w 0x14f404a83a1026a 0x120c2698c41094e 0x2fc29040958d86 0x3fe179861f08de) (w 0x4d649a8079125d 0x9dc1ec80c71c2d 0x4d2019c31f0066 0x193416140c780ae))) (q (q (w 0x5e636e80fb062e 0x209c0bc82f11f09 0x5e626e80fb1e86 0x57c0bc80331185) (w 0x2cfc48e41798016 0x1d7c4b180c905fe 0x5e446e82d702ea 0x2c063815f12be)) (q (w 0x5ec4a240c7826a 0x43449740c9818e 0x4d402b8178826b 0x60e02b813482f7) (w 0x237416b81ef12c5 0x3240bd8183129a 0x15c0af40c9826a 0x5bc00581350192)))) (q (q (q (w 0x15c051892e80af 0x4d605180568193 0x5be0ba84311185 0x5bc32d805b1239) (w 0xb5c4b186e505fe 0x15c09a817911ba 0x32426e80c70cda 0x16c051815e80b7)) (q (w 0x24fa02dc0570016 0x15e02b805b0bda 0x12b409d80ff1181 0xec08f405b8016) (w 0x28e078803b8236 0x4340d5807102fd 0x31e0058057095a 0x230c05c81ed12bd))) (q (q (w 0x6ac0bf84e9018e 0x15c256809705e6 0x326086894d0016 0xea40b480f10235) (w 0x9dc6d088ed017e 0xbcc06480c71186 0x4340bf84e9012e 0x15c0d584ad0016)) (q (w 0x5d46df80a2818f 0x5fc27480c711ba 0x15c25681ab021a 0x393440b40a38016) (w 0x3260cf80a2818f 0x1cc084c1090241 0x422090c16709da 0x261a084c4ed02ce))))) (q (q (q (q (w 0x2c0c2ad8b1f1bd6 0x3d40918012826b 0x3244b1401389c2 0x7b447140c9821a) (w 0x23a4276817305fe 0x842091c4910346 0x4dc08c803918fe 0x2da406083d902b6)) (q (w 0x7dc03e403985e6 0x30401c835d1cae 0x2da4559816d0046 0x13b413b83d90216) (w 0x1c064812305e6 0xe60cf81f30016 0xbc470b87b701d9 0x239c13b85a707b2))) (q (q (w 0x30403e899c81db 0x4645b480e10f6e 0x3b40f9816905e2 0x239c06c810b0b4e) (w 0xf64064803902a2 0x2c00384ed04ee 0x71a01cc0730212 0x235c27680ff0172)) (q (w 0x2c01c8041036e 0x169c1ec81d480fb 0x1f449c803104ee 0x151c498849111ae) (w 0x9dc02081b70b6a 0x2c086803902be 0xea018c0730212 0x7ca01cc1b9010a)))) (q (q (q (w 0x6ec02f403b80e2 0x22d40798ac713da 0x232202fc03111d2 0xc402d80718172) (w 0x16e02f804109da 0x17c01d83d90135 0x594418403b80b6 0x25e40ad8905049a)) (q (w 0xe405c800b000e 0x17c01d813b00b7 0x484005803109da 0x241412681c08077) (w 0xe405c815b038e 0x22f400588d709da 0xf7a02fc0310076 0xa6203ec3cb0d56))) (q (q (w 0xe40b8807d06c2 0x19b427683a11e0a 0x82c0e6880900c2 0x22f402f81eb0092) (w 0x434018803b1276 0x1b7c0b480aa8063 0x7cc00580070e36 0x1cc08480311cb6)) (q (w 0x38469e81f28077 0x239c0858dd501da 0x4ec06c815109da 0x25c084800b000e) (w 0xc408680730076 0x5ac08840498016 0x239c276805a80bf 0x12400580070076)))))) (q (q (q (q (q (w 0x156c0b5806a80b7 0x25c02d817703e6 0x43400380490076 0x2a201dc0310016) (w 0x282c31581b1086e 0x24b40e88b69130a 0x124413b831f0082 0x12617986e51262)) (q (w 0xe4496815b003d 0x12445e84ed0082 0x24bc498803107b2 0x235a00fc10d0076) (w 0x7e01d801f0242 0x19c09786490399 0xc4020c2770352 0xc6086803b125e))) (q (q (w 0x1cc018810911ad 0x3f40e540318076 0x3cc15f81bb023a 0x1cc1788357062e) (w 0x4ec276803902b6 0xe6005801f0062 0x1cc01c833f11ad 0x7c018813b09da)) (q (w 0x7fa00fc00b0076 0x2c086801f0012 0x24409287fe8063 0x2c018801f0dbe) (w 0x156c15c8f308073 0x11c408c403b863e 0x278413b8dd501c2 0x2c01d810502d2)))) (q (q (q (w 0x25c081813b0142 0x2c086803906ce 0x24201cc031003e 0xee00f800b033e) (w 0x402780f90169 0x2c01d80a303e6 0xee01c8031003e 0x156c06780591245)) (q (w 0x25c081813b0032 0xe41a7803b06ce 0x7c086800b0062 0xe609a891c8033) (w 0x1fa01dc5110015 0x7c01d82f3037e 0x7ca01dc0310dca 0xee00c803b01a6))) (q (q (w 0x642ad816b03ad 0xd9c08680970062 0x126005801f0076 0xd9c02480d30209) (w 0x6400f800b0076 0x43401c80a28077 0xc400c82a9003e 0x642ad805e8073)) (q (w 0xc601d80390062 0x401d81f90031 0x11a200cc00b0062 0x24ba018c019003e) (w 0x434004893b0082 0xe600f80190016 0x7c00c81e7122d 0x24ac4f280a48077))))) (q (q (q (q (w 0xe409d80190076 0x40201cc00b0062 0x1dbc0d7855d0d22 0x192452080cb0252) (w 0x24ec1ec80cf126a 0x24bc49889170012 0xa41b380a1021a 0x7c00c80390062)) (q (w 0x114c049403b8016 0xdbc12081a10cf6 0x3c49a80bb0c92 0x22c046833502ce) (w 0xa449780091276 0xec09d83670142 0x6401c810d0062 0x1eb2004c00b003e))) (q (q (w 0xd7418c81f70266 0xf640b08cd90182 0x259413b8d4712e6 0xbc45598b690046) (w 0x58c086809d0322 0x53c0058009095a 0x6600580090922 0xdc263401f9cb6)) (q (w 0x135c07a8c611a2a 0x7c47380090906 0x12b400c80330047 0x2fc06340298012) (w 0x522018cbef0492 0x2542da80c5007a 0xc6c01880a718c2 0x58466c835d0642)))) (q (q (q (w 0x230c46680f5180a 0x8c073801f0052 0x120c26b810d095a 0x236200fc0190012) (w 0x8dc45f40238056 0x2425680328053 0x7c01180290057 0x642488009095a)) (q (w 0xac0f388ba8033 0x38a40b1401f8032 0x274256801f1252 0x7e00580190012) (w 0x3a4012838f0009 0x6bc2ae849b0d1a 0x32c094852915a6 0x23a446f84ad07b2))) (q (q (w 0x235445a8009013a 0x160058019003e 0x3bfc224824d1475 0x28240a085ab102e) (w 0x16f40b48573008a 0x22fc26e84ad00ae 0x1401588cd0012 0x1141e98b3a803f)) (q (w 0x236447385bd02d2 0x160048005003e 0x24a40b18e290321 0x2c04e8005003f) (w 0x1600484ad0032 0x8e0928ea31175 0x640118a5911a9 0x12b400c801f000a))))))) (q (q (q (q (q (q (w 0x160058009013a 0x1600280df0011 0x43448e81f51245 0x1b7400884e101f6) (w 0x1dba008c009000a 0x2bfc2a9879308ea 0x3cac0ad80b90022 0x1384039811d017e)) (q (w 0x46004800501f6 0x2fc0088b5113cd 0x1cc795811d02b6 0x1407d86dd09c2) (w 0x56c05640118012 0x3ec36e8f2b023a 0x24a426b8009000a 0x9d41458e2700c2))) (q (q (w 0x2c004809d000a 0x13747a1401985e2 0x33640ae81991066 0x64161831706ae) (w 0x12b4008819105e2 0x3ec36e800b013a 0x22002c009000a 0x242708005010e)) (q (w 0x2673a8094800b 0x2e05b80d503d1 0x2a008c0030135 0x2a9c09c400b800a) (w 0x7e00281968033 0xa7a011c00503d1 0x1414e4025800a 0xae00280d08053)))) (q (q (q (w 0x35a018c00501a9 0x1406e4033800a 0xe600282ce806f 0xa0a01dc0050605) (w 0x14518403d800a 0x11600283148083 0xcca024c0050465 0x141b2404f800a)) (q (w 0x166002810e80af 0xc1a02dc0050329 0x141e0405f800a 0x19e002833080c3) (w 0xfa2035c00507c5 0x141f5407d800a 0x21600283ec80ff 0x632043c00507f1))) (q (q (w 0x1423d408b800a 0x246002847e811b 0x2f2049c0050225 0x140934095800a) (w 0x28e00283cc8143 0x36a052c005090d 0x140a640a7800a 0x2ae00281468153)) (q (w 0x14a026c0050099 0x140414053800a 0x36002800c8107 0x7ea04cc0050131) (w 0x140e240ad800a 0x2de0028114816b 0x19200ec0050039 0x140594065800a))))) (q (q (q (q (w 0x1600280cc8167 0x3c4058802b0235 0x72030c31d00c2 0x27c3c2401d80e6) (w 0x56449240bb86ce 0x3060cc8946817b 0x31e49b801b1275 0x2ea064c1ab0181)) (q (w 0x2c2047c367011e 0x2ee03e84d318ca 0x3d400986a900d5 0xec053800509ae) (w 0x734057800581f2 0xc407580ba8027 0x24aa004c0091cea 0x2c2018c919000a))) (q (q (w 0x19e01d808d00ce 0xec03280c50091 0x182035c1070dba 0x20c01140af89c2) (w 0x19a011c03b006e 0xafc00780fd00b2 0x19e01e80b70262 0x187c7b482e702ad)) (q (w 0x59433680a28177 0x22ec18f8617103e 0x182002c013000a 0x185c410816509da) (w 0x1445e8917063e 0x239a002c0310026 0x237c46d8009056e 0x1446a88d701f2)))) (q (q (q (w 0x1ac002c0130006 0x18c021891c8013 0xb0c1628317034e 0x4c36e8009020e) (w 0x4f2004c005007a 0x2b6466581450642 0x24e437280bb07e2 0x3401187c100ce)) (q (w 0x245c477892d1256 0xf4096800911ae 0x3e400980050552 0x157456181dc800b) (w 0xb946ad859906b6 0x29fc2948161007e 0xc05c8953063e 0x1c407c800501ce))) (q (q (w 0x56c00c400983a6 0x29fc22780e7015e 0x140048003063e 0x205c0b280ae8027) (w 0x124400980890bb2 0x30da009c0050012 0xc7c057815b02ca 0x260048013117e)) (q (w 0x2bda009c52510cd 0x1b40b28117017e 0xc60ad808a8033 0x131c01580330295) (w 0x2bfc2a980f5023a 0x236427080730062 0x2c2004c0050012 0x47401580318066)))))) (q (q (q (q (q (w 0x19407d84e100e6 0x2082004c0090057 0xe3c68c89a70032 0xb8417281dd015a) (w 0x33642ae835b0b32 0x2542948161005e 0x29fc49888ef125a 0x235c07c892b063e)) (q (w 0x92002c009000a 0x3c07e8059014a 0xe405b8131057e 0x3cc01e809b0142) (w 0x1445e892b11de 0xa2002c00911ae 0x23405880370106 0xc0403b813e8013))) (q (q (w 0x1602680048033 0xb44012ce710141 0xa607c895511b6 0x25dc47182210049) (w 0x282012c0050172 0x3dc033402f83ae 0xbc49288cb0366 0x9400280a10206)) (q (w 0x6143f18142805f 0x194c422817d1efa 0x26144fc831b0c1e 0xce372855b0b6a) (w 0xf6401980b912a5 0x2d4058403381f2 0xde02986db0366 0x232201cc0791185)))) (q (q (q (w 0xec05c895f006e 0x156c0c5891c806f 0x3601c800d00f2 0x344af81c91191) (w 0x318c019855b006e 0x360128005005e 0x22012c1c9012d 0x3e00780fd00b2)) (q (w 0xbe4b081311c25 0x239a006c09f0019 0x232a019c8e5000e 0x44400640378276) (w 0xcc3c5819c801b 0x140508007001a 0x235448f806e8073 0x3415480030072))) (q (q (w 0x255a01cc0050206 0xfe07c8955030e 0x25f4012c16b0049 0x156c0b54043895a) (w 0x1c00780b7005e 0xf4006855b0086 0x142568039006e 0x24942568024801f)) (q (w 0x40c01c8037001e 0x34002855b095a 0x39c446f82b6801f 0x1401482a90006) (w 0x152012c00f001a 0x5e77b8c6d002e 0x3e42ad8eeb11b5 0x156c63480168053))))) (q (q (q (q (w 0x3e430f86e50df6 0x3400280250052 0x36026809f001e 0x3400281a51431) (w 0x3e00681d2800b 0x3c4a088f3056d 0x3e4006893d000a 0x36010811a800b)) (q (w 0x21408f8b8b0385 0x3e26e816901ea 0x3200bc0e50239 0x360b484e9014e) (w 0x2392010c16900c1 0x13cc0104025809a 0x202002c0050043 0x2cc00440298106))) (q (q (w 0x3404d893c8013 0x256404e803f0036 0xc00280f912aa 0x20c048807e805f) (w 0x13b408e89a7006f 0x60201cc0a700e6 0x1cc276811d006e 0x1c01bc4910082)) (q (w 0x100201fc0a10072 0x159c6e880bf00e6 0x5846ad80131956 0x66c00780f50192) (w 0x40c04785b50006 0x1401f802f017a 0x4740de80308027 0x3d4533803500e6)))) (q (q (q (w 0x4c4bf86d50b0a 0xfc05e808f0206 0x460088013800a 0x1400880210331) (w 0x29c03e80168023 0x187c2938f08802f 0x2e44bb802f0026 0x1cc5338017017a)) (q (w 0x5e0028011126e 0x24dc00b800f0181 0x322007c0050022 0xc006c09b001a) (w 0x3c00080bd0026 0x5e01b8011800a 0x3baa010c47700b5 0x643cf40318ab2))) (q (q (w 0xc8c17c80c306ae 0x54c3e987d701c6 0x372c293847700ea 0x6601882f902c2) (w 0x2ac3b5807b0255 0x2e41ee85530ff6 0x6042ca80ad0106 0x20bc0b28e8100c2)) (q (w 0x149c0b080210032 0x1bec001834f0192 0x25fc4b5802f0026 0x5c05e80111196) (w 0x72007c005001e 0x444bf800f02e6 0x1f040aa400f800a 0x29c01180571276)))))))) (q (q (q (q (w 0x1401e803b00d6 0x4401580c68023 0x17c58e4011800a 0xb402440138162) (w 0x8c0538093039e 0x1401e84910076 0x5c00080bc802f 0x6002800f0022)) (q (w 0x1b5c01d80c50025 0x26404080448023 0xb1416080470c1a 0xec011801101fa) (w 0x25fa008c6d7007a 0x3c0008005009e 0x408689648003 0xe400d400f800a))) (q (q (w 0x340504013801e 0xc002801b000e 0x672001c00f0026 0x6a001c0030002) (w 0x1e0028965002e 0x73c03480290159 0x1c0318a5b1c26 0xc0008005007a)) (q (w 0x2c40238080800f 0xf401d800b003e 0x25fc02e89608017 0x4001803d000e) (w 0x23a2000c09f000a 0xe0028001009a 0x21a003c0010095 0x3e446d80a70a5e)))) (q (q (q (w 0x2f400088d70066 0x14001809d000e 0x4012400d809a 0x2a2006c00d001f) (w 0x148c00a401388a2 0xd6465480270026 0x187c2da81ad0e1a 0x446f88db13ea)) (q (w 0x235c45a803301f2 0x27400380bd0002 0x322003c0050006 0x1c0778005001a) (w 0x1e0028003017a 0x251c3a680510179 0xc00088e5001a 0x2a003c005000e))) (q (w 0x384c1628e330132 0x8c36b800100c6 0x7ac0044001807a 0x1b5c00085b90022) (w 0x3e400180bd000e 0x6c0074001800a 0x27c00180010922 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h20 h28 h44 h58 h59 h64 h76 h79 h92 h100 h116 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z4023 u20 20),(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1256,Z2086,(R u116 Z2890 116)⟩,⟨⟨Z554,Z4092,Z554,Z554⟩,(R u14 Z1520 14),(R u37 Z2287 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4167,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2425,Z3372⟩⟩,⟨⟨⟨Z35,Z3908,Z35,Z35⟩,(R u21 Z1141 21),(R u101 Z1937 101),Z2765⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,(R Z1337 u92 92),Z2164,(R u121 Z2934 121)⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4119,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,Z1562,(R u14 Z2336 14),Z3227⟩,⟨Z929,(R u100 Z1753 100),Z2475,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u101 Z1995 101),Z2799⟩,⟨⟨(R u14 Z465 14),Z4057,(R u14 Z465 14),(R u14 Z465 14)⟩,(R Z1389 u92 92),Z2207,(R u121 Z2977 121)⟩,⟨⟨(R u79 Z751 79),Z4135,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1592,Z2367,Z3294⟩,⟨Z982,(R u100 Z1801 100),Z2551,Z3632⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4005,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1221,Z2046,Z2849⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,Z1500,(R u100 (R u76 Z2258 76) 100),(R Z3101 u92 92)⟩,⟨⟨(R u14 Z793 14),Z4151,(R u14 Z793 14),(R u14 Z793 14)⟩,Z1635,Z2399,Z3311⟩,⟨(R u85 Z1060 85),(R u37 Z1873 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3870,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1106 85),Z1905,(R u116 Z2695 116)⟩,⟨⟨(R u79 Z335 79),(R Z4027 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1274 121),(R u121 Z2102 121),Z2909⟩,⟨⟨Z558,Z4096,Z558,Z558⟩,Z1537,(R u101 Z2307 101),Z3199⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),Z2429,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3912,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1154 u151 151),Z1957,Z2769⟩,⟨⟨(R u1 Z415 1),Z4044,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1341,Z2168,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z657 79),Z4123,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1577 u15 15),(R u14 Z2342 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z954,Z1758,Z2482,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,Z2011,Z2811⟩,⟨⟨(R u14 Z477 14),Z4061,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1393,Z2219,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z760 79),Z4139,(R u79 Z760 79),(R u79 Z760 79)⟩,(R u79 Z1598 79),(R Z2377 u78 78),Z3298⟩,⟨(R u116 Z1019 116),Z1811,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4009,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1226,Z2052,Z2855⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4078,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u14 Z1506 14),(R u76 Z2262 76),(R u57 Z3112 57)⟩,⟨⟨(R u79 (R u76 Z810 76) 79),Z4155,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,Z1646,Z2409,Z3315⟩,⟨(R u85 Z1065 85),(R u37 Z1878 37),Z2639,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1110 85),(R u37 Z1910 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z349 u69 69),(R Z4031 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z596 76),Z4100,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1547 u78 78),(R u101 Z2320 101),Z3206⟩,⟨Z903,Z1730,Z2444,Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),(R u37 Z1961 37),Z2777⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2185,(R u121 Z2942 121)⟩,⟨⟨(R u14 Z681 14),Z4127,(R u14 Z681 14),(R u14 Z681 14)⟩,Z1583,Z2346,Z3259⟩,⟨Z967,Z1784,Z2486,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u20 20),Z2027,Z2815⟩,⟨⟨(R u76 Z488 76),Z4065,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u21 Z1456 21),Z2250,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z772 79),Z4143,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1608,(R Z2381 u78 78),Z3303⟩,⟨(R u116 Z1028 116),(R u116 (R u100 Z1847 100) 116),Z2592,Z3651⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4014,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1231,Z2057,Z2869⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4084,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u14 Z1512 14),(R u100 Z2266 100),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z820 76),Z4159,(R u76 Z820 76),(R u76 Z820 76)⟩,(R Z1654 u92 92),Z2414,Z3319⟩,⟨(R u85 Z1073 85),(R u37 Z1885 37),(R u116 (R u100 Z2679 100) 116),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z400,Z4035,Z400,Z400⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z613 76),Z4115,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1554,Z2330,Z3210⟩,⟨Z923,(R u100 Z1749 100),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u101 Z1985 101),Z2794⟩,⟨⟨(R u65 Z447 65),Z4052,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1367 u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2973 121)⟩,⟨⟨(R u14 Z690 14),Z4131,(R u14 Z690 14),(R u14 Z690 14)⟩,(R u79 Z1587 79),Z2356,Z3263⟩,⟨Z971,(R u100 Z1796 100),Z2537,Z3610⟩⟩,⟨⟨⟨Z139,Z4001,Z139,Z139⟩,Z1216,(R u100 Z2042 100),Z2830⟩,⟨⟨(R u76 Z500 76),Z4070,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1475 85),(R u100 Z2254 100),(R u121 Z3039 121)⟩,⟨⟨(R u79 Z776 79),Z4147,(R u79 Z776 79),(R u79 Z776 79)⟩,(R (R Z1630 u64 64) u160 160),Z2387,Z3307⟩,⟨(R u21 Z1044 21),(R u100 Z1859 100),Z2610,Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4018 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1242 57),(R u57 Z2070 57),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u76 Z547 76),Z4088,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u14 Z1516 14),Z2276,(R u121 Z3144 121)⟩,⟨⟨Z830,Z4163,Z830,Z830⟩,(R Z1658 u92 92),(R u79 Z2418 79),Z3325⟩,⟨(R u21 Z1078 21),(R u101 Z1891 101),(R u116 (R u100 Z2685 100) 116),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3865,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1103 85),(R u101 Z1898 101),(R u116 Z2691 116)⟩,⟨⟨(R u79 Z331 79),(R Z4024 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1265 121),(R u121 Z2093 121),(R u116 Z2891 116)⟩,⟨⟨(R u79 Z555 79),Z4093,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1527,(R u37 Z2290 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),(R u79 Z2426 79),Z3380⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R u101 Z1939 101),Z2766⟩,⟨⟨Z405,Z4041,Z405,Z405⟩,(R Z1338 u92 92),Z2165,(R u121 Z2935 121)⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1566,(R u14 Z2339 14),Z3231⟩,⟨Z930,(R u100 Z1754 100),Z2476,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,(R u101 Z1996 101),Z2802⟩,⟨⟨(R u14 Z466 14),Z4058,(R u14 Z466 14),(R u14 Z466 14)⟩,(R Z1390 u92 92),Z2211,(R u121 Z2978 121)⟩,⟨⟨(R u79 Z753 79),Z4136,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u79 Z1595 79),Z2369,Z3295⟩,⟨Z983,Z1808,Z2560,Z3633⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4006,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1222,(R u100 Z2048 100),Z2850⟩,⟨⟨Z528,Z4075,Z528,Z528⟩,Z1501,(R u76 Z2259 76),Z3105⟩,⟨⟨Z797,Z4152,Z797,Z797⟩,Z1636,(R Z2404 u15 15),Z3312⟩,⟨(R u85 Z1061 85),(R u37 Z1874 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3871,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1107 85),(R u37 Z1906 37),Z2700⟩,⟨⟨Z336,(R Z4028 u20 20),Z336,Z336⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z592 76),Z4097,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1539,(R u101 Z2310 101),Z3200⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),Z2435,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z1958,Z2770⟩,⟨⟨(R u1 Z420 1),Z4045,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1353,Z2169,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z660 79),Z4124,(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1579 u15 15),Z2343,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z956,Z1763,Z2483,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1197,Z2019,Z2812⟩,⟨⟨(R u14 Z478 14),Z4062,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1447,Z2220,(R u121 Z2982 121)⟩,⟨⟨(R u79 Z767 79),Z4140,(R u79 Z767 79),(R u79 Z767 79)⟩,(R u79 Z1599 79),(R Z2378 u78 78),Z3299⟩,⟨Z1021,Z1817,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4010,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1227,(R u100 Z2054 100),Z2858⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4081,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1507,(R u100 Z2263 100),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z811 79),Z4156,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1647,Z2411,Z3316⟩,⟨(R u85 Z1066 85),(R u37 Z1879 37),Z2646,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3900 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,(R Z4032 u20 20),Z353,Z353⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2135,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z600 76),Z4101,(R u76 Z600 76),(R u76 Z600 76)⟩,(R Z1550 u78 78),(R u101 Z2322 101),Z3207⟩,⟨(R Z904 u20 20),Z1732,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u37 Z1969 37),Z2778⟩,⟨⟨(R u65 Z441 65),Z4049,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2188,(R u121 Z2943 121)⟩,⟨⟨(R u14 Z683 14),Z4128,(R u14 Z683 14),(R u14 Z683 14)⟩,Z1584,(R u14 Z2347 14),Z3260⟩,⟨Z968,Z1785,Z2487,Z3551⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,Z2031,Z2823⟩,⟨⟨(R u76 Z489 76),Z4066,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u21 Z1458 21),(R u100 Z2251 100),(R u121 Z3036 121)⟩,⟨⟨(R u79 Z773 79),Z4144,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1609,Z2382,Z3304⟩,⟨(R u116 Z1031 116),(R u116 (R u100 Z1850 100) 116),Z2594,Z3661⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4015,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1232,Z2061,Z2875⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4085,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1513,(R u100 (R u76 Z2267 76) 100),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z821 76),Z4160,(R u76 Z821 76),(R u76 Z821 76)⟩,(R Z1655 u92 92),(R u79 Z2415 79),Z3321⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R u116 Z2680 116),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R u101 Z1933 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,Z1331,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4116,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,Z1557,Z2332,Z3211⟩,⟨Z924,(R u100 Z1750 100),Z2465,Z3496⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,(R u85 Z1170 85),(R u101 Z1986 101),Z2795⟩,⟨⟨(R u65 Z450 65),Z4054,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2974 121)⟩,⟨⟨(R (R u14 Z692 14) u142 142),Z4132,(R (R u14 Z692 14) u142 142),(R (R u14 Z692 14) u142 142)⟩,Z1588,Z2358,Z3291⟩,⟨Z979,(R u100 Z1798 100),Z2541,Z3611⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4002,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1217,(R u100 Z2043 100),Z2837⟩,⟨⟨(R u76 Z501 76),Z4071,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1481 85),Z2255,(R u121 Z3040 121)⟩,⟨⟨Z777,Z4148,Z777,Z777⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2388,Z3308⟩,⟨(R u21 Z1049 21),(R u116 (R u100 Z1860 100) 116),Z2613,Z3668⟩⟩,⟨⟨⟨Z285,(R Z4019 u20 20),Z285,Z285⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z548 76),Z4089,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u14 Z1517 14),(R u37 Z2278 37),Z3158⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4164,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1659,Z2420,Z3326⟩,⟨(R u21 Z1080 21),(R u101 Z1892 101),(R u116 Z2686 116),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1104 85),(R u101 Z1901 101),(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨Z333,(R Z4025 u20 20),Z333,Z333⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R u116 Z2897 116)⟩,⟨⟨(R u79 Z556 79),Z4094,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1530,(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),(R u79 Z2427 79),Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1143 21),(R u101 Z1940 101),Z2767⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1339,Z2166,(R u121 Z2936 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4121,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1571,Z2340,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z932,Z1755,Z2477,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3989,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,(R u101 Z1998 101),Z2803⟩,⟨⟨Z469,Z4059,Z469,Z469⟩,(R Z1391 u92 92),Z2217,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z756 79),Z4137,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u79 Z1596 79),Z2372,Z3296⟩,⟨Z985,Z1809,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4007,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1223,(R u100 Z2050 100),Z2851⟩,⟨⟨Z532,Z4076,Z532,Z532⟩,(R u14 Z1503 14),(R u100 Z2260 100),(R u57 Z3106 57)⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4153,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,Z1640,(R Z2406 u15 15),Z3313⟩,⟨(R u85 Z1062 85),(R u37 Z1875 37),(R (R Z2620 u59 59) u179 179),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3872,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z343 79),(R Z4029 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z593 76),Z4098,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1541,(R u101 Z2311 101),Z3203⟩,⟨Z900,Z1712,Z2437,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u37 Z1959 37),Z2771⟩,⟨⟨(R Z429 u137 137),Z4046,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1355,Z2170,(R u121 Z2940 121)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4125,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1580,(R u14 Z2344 14),Z3245⟩,⟨(R Z957 u20 20),Z1765,Z2484,Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,Z2025,Z2813⟩,⟨⟨Z479,Z4063,Z479,Z479⟩,(R u21 Z1449 21),Z2221,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z769 79),Z4141,(R u79 Z769 79),(R u79 Z769 79)⟩,Z1601,(R Z2379 u78 78),Z3300⟩,⟨(R u116 Z1022 116),(R u100 Z1845 100),(R u116 Z2579 116),Z3645⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4012,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1228,(R u100 Z2055 100),Z2859⟩,⟨⟨(R u76 Z541 76),Z4082,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u14 Z1510 14),(R u100 (R u76 Z2264 76) 100),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z812 79),Z4157,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1648,(R u79 Z2412 79),Z3317⟩,⟨(R u85 Z1068 85),(R u37 Z1880 37),(R u116 (R u100 Z2676 100) 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),(R u37 Z1913 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z369,(R Z4033 u20 20),Z369,Z369⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z606 76),Z4102,(R u76 Z606 76),(R u76 Z606 76)⟩,(R Z1551 u78 78),Z2325,Z3208⟩,⟨(R Z906 u20 20),(R Z1734 u36 36),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3981 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R u37 Z1970 37),Z2790⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R u14 Z684 14),Z4129,(R u14 Z684 14),(R u14 Z684 14)⟩,(R u79 Z1585 79),(R u14 Z2348 14),Z3261⟩,⟨Z969,(R Z1787 u36 36),(R u57 Z2490 57),Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,(R Z2033 u36 36),Z2824⟩,⟨⟨Z495,Z4068,Z495,Z495⟩,(R u21 Z1461 21),Z2252,(R u121 Z3037 121)⟩,⟨⟨(R u79 Z774 79),Z4145,(R u79 Z774 79),(R u79 Z774 79)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2383,Z3305⟩,⟨(R u116 Z1034 116),(R u116 (R u100 Z1852 100) 116),Z2606,Z3663⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4016,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1235,Z2064,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4086,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u14 Z1514 14),(R u76 Z2268 76),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z822 76),Z4161,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1656,Z2416,Z3322⟩,⟨Z1076,(R u101 Z1889 101),(R u116 (R u100 Z2681 100) 116),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R u101 Z1934 101),Z2753⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,(R Z1335 u92 92),Z2150,(R u121 Z2932 121)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4117,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1558,(R u14 Z2333 14),Z3225⟩,⟨Z926,(R u100 Z1751 100),Z2471,Z3500⟩⟩,⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R u85 Z1171 85),(R u101 Z1987 101),Z2796⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,Z1384,Z2201,(R u121 Z2975 121)⟩,⟨⟨(R (R u14 Z695 14) u142 142),Z4133,(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,(R u79 Z1589 79),Z2361,Z3292⟩,⟨Z980,(R u100 Z1799 100),Z2547,Z3612⟩⟩,⟨⟨⟨Z173,Z4003,Z173,Z173⟩,Z1219,(R u100 Z2044 100),Z2840⟩,⟨⟨Z505,Z4072,Z505,Z505⟩,(R u85 Z1487 85),(R u76 Z2256 76),(R u121 Z3041 121)⟩,⟨⟨(R u14 Z791 14),Z4149,(R u14 Z791 14),(R u14 Z791 14)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2390,Z3309⟩,⟨(R u21 Z1052 21),(R u116 (R u100 Z1861 100) 116),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),(R Z4020 u20 20),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1248 57),(R u57 Z2076 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z550 79),Z4090,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1518,(R u37 Z2281 37),Z3166⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4165,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),(R u79 Z2421 79),Z3327⟩,⟨(R u21 Z1081 21),(R u101 Z1894 101),(R u116 (R u100 Z2687 100) 116),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨(R u79 Z334 79),(R Z4026 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u116 Z2903 116)⟩,⟨⟨(R u79 Z557 79),Z4095,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1533,(R u101 Z2304 101),Z3187⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),(R u79 Z2428 79),Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1941 101),Z2768⟩,⟨⟨(R u1 Z414 1),Z4043,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1340 u92 92),Z2167,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z656 79),Z4122,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1574 u15 15),Z2341,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z936,Z1757,Z2478,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R u101 Z2000 101),Z2806⟩,⟨⟨(R u14 Z476 14),Z4060,(R u14 Z476 14),(R u14 Z476 14)⟩,(R Z1392 u92 92),Z2218,(R u121 Z2980 121)⟩,⟨⟨(R u79 Z757 79),Z4138,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1597,Z2376,Z3297⟩,⟨Z988,Z1810,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4008,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1225,Z2051,Z2852⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4077,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1504,Z2261,(R u57 Z3111 57)⟩,⟨⟨(R u79 (R u76 Z809 76) 79),Z4154,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,Z1641,(R Z2408 u15 15),Z3314⟩,⟨(R u85 Z1064 85),(R u37 Z1876 37),(R u116 Z2627 116),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z344 79),(R Z4030 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1288,Z2112,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z595 76),Z4099,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1544,(R u101 Z2317 101),Z3205⟩,⟨Z901,Z1729,Z2439,Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),(R u37 Z1960 37),Z2776⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1358,Z2181,(R u121 Z2941 121)⟩,⟨⟨(R u14 Z674 14),Z4126,(R u14 Z674 14),(R u14 Z674 14)⟩,(R u79 Z1582 79),(R u14 Z2345 14),Z3258⟩,⟨(R Z959 u20 20),Z1782,Z2485,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1203 u20 20),Z2026,Z2814⟩,⟨⟨(R Z483 u12 12),Z4064,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u21 Z1452 21),Z2222,(R u121 Z3028 121)⟩,⟨⟨(R u79 Z771 79),Z4142,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1606,(R Z2380 u78 78),Z3302⟩,⟨Z1027,(R u100 Z1846 100),(R u116 Z2583 116),Z3649⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4013,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1230,(R u100 Z2056 100),Z2862⟩,⟨⟨(R u76 Z542 76),Z4083,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1511,(R u76 Z2265 76),Z3129⟩,⟨⟨(R u79 Z813 79),Z4158,(R u79 Z813 79),(R u79 Z813 79)⟩,(R Z1653 u92 92),Z2413,Z3318⟩,⟨(R u85 Z1069 85),(R u37 Z1882 37),(R u116 Z2677 116),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u37 Z1915 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4114,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1553,Z2329,Z3209⟩,⟨Z920,(R Z1735 u36 36),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u37 Z1972 37),Z2793⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨⟨(R u14 Z687 14),Z4130,(R u14 Z687 14),(R u14 Z687 14)⟩,Z1586,(R u14 Z2349 14),Z3262⟩,⟨Z970,(R Z1788 u36 36),Z2511,Z3608⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R Z2034 u36 36),Z2829⟩,⟨⟨(R u76 Z499 76),Z4069,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1462 21),(R u76 Z2253 76),(R u121 Z3038 121)⟩,⟨⟨(R u79 Z775 79),Z4146,(R u79 Z775 79),(R u79 Z775 79)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2385,Z3306⟩,⟨(R Z1036 u92 92),(R u100 Z1857 100),Z2607,Z3665⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4017 u20 20),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u57 Z1239 57),(R u57 Z2067 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z546 76),Z4087,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1515,(R u100 (R u76 Z2269 76) 100),(R u121 Z3143 121)⟩,⟨⟨Z823,Z4162,Z823,Z823⟩,(R Z1657 u92 92),(R u79 Z2417 79),Z3323⟩,⟨(R u21 Z1077 21),(R u101 Z1890 101),(R u116 (R u100 Z2683 100) 116),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),(R u101 Z1936 101),Z2764⟩,⟨⟨Z403,Z4039,Z403,Z403⟩,(R Z1336 u92 92),Z2161,(R u121 Z2933 121)⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4118,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,Z1560,Z2335,Z3226⟩,⟨Z927,(R u100 Z1752 100),Z2472,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R u101 Z1988 101),Z2797⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,(R Z1388 u92 92),Z2204,(R u121 Z2976 121)⟩,⟨⟨(R (R u14 Z697 14) u142 142),Z4134,(R (R u14 Z697 14) u142 142),(R (R u14 Z697 14) u142 142)⟩,(R u79 Z1591 79),Z2366,Z3293⟩,⟨Z981,(R u100 Z1800 100),Z2548,Z3613⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4004,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1220,Z2045,Z2841⟩,⟨⟨(R Z510 u78 78),Z4073,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1496,(R u100 Z2257 100),Z3052⟩,⟨⟨(R u14 Z792 14),Z4150,(R u14 Z792 14),(R u14 Z792 14)⟩,Z1634,Z2394,Z3310⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z1866 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4021 u20 20),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R u116 Z2886 116)⟩,⟨⟨(R u79 Z551 79),Z4091,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u14 Z1519 14),(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4166,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),(R u79 Z2424 79),Z3328⟩,⟨(R u21 Z1083 21),(R u101 Z1895 101),(R u116 (R u100 Z2689 100) 116),Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
